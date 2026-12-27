import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s35694 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 211114555015264) (lf 6936642382528994508814) (lf 286725)) (node (lf 4228112411) (lf 15301927012) (lf 4228112411) (lf 4228112411)) (node (lf 9224227823600260169882) (lf 8264961095818015064110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 9371981940512506298464) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1006739467) (lf 3309873) (lf 6125057704176870785044) (lf 1006739467)) (node (lf 88858040197222780681601030) (lf 1135026961791287386) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311491) (lf 1144039658134208564) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1022401787874983958) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3457383) (lf 6125057707475405668378) (lf 10134659219)) (node (lf 103915460059277) (lf 1026932871938015260) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980237) (lf 125358016593996) (lf 13758980237) (lf 13758980237)) (node (lf 1941733) (lf 1022421580158320678) (lf 1941733) (lf 1941733))) (node (node (lf 1269787) (lf 981871589245796382) (lf 7231979461982978293816) (lf 1269787)) (node (lf 33538930286629) (lf 119857371365406) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 9371972922318135263308) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712114405) (lf 6051171644292049518604) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204363) (lf 3244301) (lf 7010456380421731205134) (lf 1204363)) (node (lf 720663361889681550) (lf 112159246417996) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138551150198956) (lf 8043708253324154880046) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523571287) (lf 1022420478901846028) (lf 8523571287) (lf 8523571287))) (node (node (lf 42333143965709) (lf 3473723) (lf 7231970434992514236436) (lf 42333143965709)) (node (lf 8486322024707295297670) (lf 1144040758250029158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 8265060179407863906358) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 1044959918186889238) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 6493992592248802672672) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 138546787287068) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 15301640276) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958119) (lf 1022438073504071728) (lf 1958119) (lf 1958119))) (node (node (lf 120409073868947) (lf 1144008872278605868) (lf 8117450202418946539582) (lf 120409073868947)) (node (lf 93696104730988573316399126) (lf 9298086841542593069086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930377) (lf 9298140911126400680014) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440295513) (lf 6936651388628737638412) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 122887) (lf 3227927) (lf 8117360104038119899150) (lf 122887)) (node (lf 88521290481808) (lf 1117005966212005966) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911309471) (lf 963872580610506804) (lf 105015911309471) (lf 105015911309471)) (node (lf 794657) (lf 1130494775464869902) (lf 794657) (lf 794657))) (node (node (lf 96217938911371) (lf 3375437) (lf 8117261029244364079126) (lf 96217938911371)) (node (lf 11879653541) (lf 94563637493788) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 123157785346106) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 1022407286104293408) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782161559) (lf 86870344319004) (lf 7010609512704666730528) (lf 118209782161559)) (node (lf 7010555477762724118670) (lf 1144050653250650140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 138553095848026) (lf 1728595) (lf 1728595)) (node (lf 1908913) (lf 1022421581634715708) (lf 1908913) (lf 1908913))) (node (node (lf 51129237069837) (lf 12214902838) (lf 51129237069837) (lf 51129237069837)) (node (lf 11511025036863824265240) (lf 8412724190796216795166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 1026943867054456916) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 7969714092754625363980) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1187975) (lf 3195173) (lf 6936669407425293664276) (lf 1187975)) (node (lf 55528357437477) (lf 981902375571374166) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 963883575726948404) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022407285298987028) (lf 1859779) (lf 1859779))) (node (node (lf 9731956877) (lf 3342681) (lf 7010609507207108591638) (lf 9731956877)) (node (lf 11611234443) (lf 13690830876) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 8043744288718243676218) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 1022408385884373028) (lf 1958115) (lf 1958115))) (node (node (lf 3825410069) (lf 123154228576284) (lf 6936804524210208047140) (lf 3825410069)) (node (lf 11879702673) (lf 1026907583170379806) (lf 11879702673) (lf 11879702673)) (node (lf 51132995510293) (lf 9150512914241415659596) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 1022435875822960708) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 13825531982) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 119858310889516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 8486511197877514797142) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 7231970430594467725324) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 548875) (lf 3326211) (lf 5903633721598635327502) (lf 548875)) (node (lf 4228112399) (lf 16643981317) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860085) (lf 102266258800686) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 9372063007504822370404) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 10403029131) (lf 3473717) (lf 8117306064141126238228) (lf 10403029131)) (node (lf 96218610196643) (lf 1026943869269082208) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026932878448541828) (lf 9150422830154240180278) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 1022408384944848918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3457387) (lf 8117360110635189665818) (lf 10403111059)) (node (lf 130304812916909) (lf 963883575726948380) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738445) (lf 13825114190) (lf 14832738445) (lf 14832738445)) (node (lf 16980484325) (lf 1130512369261789222) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738724379) (lf 1134993976442454046) (lf 7969885253729721565240) (lf 50031738724379)) (node (lf 93091568025198314593337380) (lf 138549069316126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 981897974504915022) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597587) (lf 3211535) (lf 6789122473134578204686) (lf 1597587)) (node (lf 855771350710796430) (lf 1008918475643289676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576148527) (lf 1144009971320127534) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523571231) (lf 1022425976460066828) (lf 8523571231) (lf 8523571231))) (node (node (lf 112711552835723) (lf 3350935) (lf 7231979442191768993812) (lf 112711552835723)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 8412724203990356328502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282196222757367775272) (lf 1022408385213284378) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 83572884127876) (lf 3375485) (lf 8117306070738196004896) (lf 83572884127876)) (node (lf 34637770711055) (lf 1026938369496236060) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695945) (lf 17046683732) (lf 1695945) (lf 1695945)) (node (lf 17114718439) (lf 855785090914435128) (lf 17114718439) (lf 17114718439))) (node (node (lf 981886983952621714) (lf 11678048302) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107859607) (lf 1134993975838146590) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570648) (lf 9150611994532729618510) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8120901689) (lf 6493947545257412608012) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1171591) (lf 3162395) (lf 7010609502809062080526) (lf 1171591)) (node (lf 1008894837821472912) (lf 1144027563976278094) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866527) (lf 688180) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510288929) (lf 1022421578547707918) (lf 6510288929) (lf 6510288929))) (node (node (lf 6420178585566483398790) (lf 3539277) (lf 7010483406417541988374) (lf 6420178585566483398790)) (node (lf 15637815465) (lf 5637570588) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 139650460008506) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 1022420480244023328) (lf 893027) (lf 893027))) (node (node (lf 118209782210711) (lf 9060122652) (lf 8560136014899087638560) (lf 118209782210711)) (node (lf 8781505959783715618958) (lf 7600833264370896437278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933395) (lf 136354475212896) (lf 5704933395) (lf 5704933395)) (node (lf 958515) (lf 1022435875286089788) (lf 958515) (lf 958515))) (node (node (lf 51129505521685) (lf 12483354682) (lf 51129505521685) (lf 51129505521685)) (node (lf 11511308765289616048152) (lf 9371972897029367824414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224362949183415074970) (lf 1117018059967332436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 6936714439023520940044) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1187973) (lf 3211559) (lf 7969687075554907602964) (lf 1187973)) (node (lf 88255274414891845003001860) (lf 1026938371710943318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 123151745450036) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1022418280415428628) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715085) (lf 3490139) (lf 8117450180428713984022) (lf 10805715085)) (node (lf 12550758563) (lf 14630469660) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 9371927876426256826426) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 1022421580024102948) (lf 1859787) (lf 1859787))) (node (node (lf 5973155865) (lf 774706006252159006) (lf 7010609514903689986084) (lf 5973155865)) (node (lf 1466419) (lf 7527091324072197799966) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 1026932871938080844) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1126034062429536434) (lf 1044959921273897028) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 2214846491) (lf 1106004) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 139649520484396) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725987057741) (lf 9371972927815693402198) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089087) (lf 7231979437793722482700) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 6936651389728249266190) (lf 1138821)) (node (lf 88521357582479) (lf 16912523388) (lf 88521357582479) (lf 88521357582479)) (node (lf 33538661785629) (lf 11677630510) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510305311) (lf 1022398488668962828) (lf 6510305311) (lf 6510305311))) (node (node (lf 11476787339) (lf 3408183) (lf 7231916391796985692180) (lf 11476787339)) (node (lf 100617059360931) (lf 1135030260460388448) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687948871) (lf 12214501430) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1022420479572934678) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161240211) (lf 3482023) (lf 7010609509406131847194) (lf 14161240211)) (node (lf 130303739076749) (lf 1135020364117164060) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 125358150811726) (lf 5302181903) (lf 5302181903)) (node (lf 16980484269) (lf 1044959919260631078) (lf 16980484269) (lf 16980484269))) (node (node (lf 85232590831888008332066826) (lf 94561490010119) (lf 8560145037491505184828) (lf 85232590831888008332066826)) (node (lf 93091568025198314593222676) (lf 8043699237328807100446) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103971162662587912732344344) (lf 8043744299713359953998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 6936642381429482881036) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 106501) (lf 3178773) (lf 8117288046444081840142) (lf 106501)) (node (lf 10625473221738958618640) (lf 113258623828046) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705583) (lf 9371954891426951331886) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523472927) (lf 1044959917515800588) (lf 8523472927) (lf 8523472927))) (node (node (lf 918828891447050372) (lf 3260741) (lf 8117450179329202356244) (lf 918828891447050372)) (node (lf 7046766629) (lf 10603446300) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 9150620988537844842550) (lf 5973286983) (lf 5973286983)) (node (lf 16712016103) (lf 1130506870898262042) (lf 16712016103) (lf 16712016103))) (node (node (lf 84022336846697872777953286) (lf 3473789) (lf 6789194540624220913696) (lf 84022336846697872777953286)) (node (lf 97318524510351) (lf 1135026961187029020) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101173961) (lf 126458199326806) (lf 15101173961) (lf 15101173961)) (node (lf 17114718383) (lf 1130512370469748792) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236565) (lf 102258474123269) (lf 18143888236565) (lf 18143888236565)) (node (lf 855785096552530070) (lf 8412679154799943008286) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1794139) (lf 9372081009808703979598) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 7305604284502109274124) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 139271) (lf 3440925) (lf 5903633724897170210836) (lf 139271)) (node (lf 11476967587) (lf 119855693643860) (lf 11476967587) (lf 11476967587)) (node (lf 140200551768223) (lf 15301640244) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101272225) (lf 1022435872199081998) (lf 15101272225) (lf 15101272225))) (node (node (lf 7600842271574514024582) (lf 3473749) (lf 8560009908611962896406) (lf 7600842271574514024582)) (node (lf 3154485291) (lf 125351036878876) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 1130511269347491872) (lf 811051) (lf 811051))) (node (node (lf 7896026205551489900678) (lf 1089564) (lf 8560145022098342395936) (lf 7896026205551489900678)) (node (lf 1369121227842879528) (lf 6862972508620426952734) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134419) (lf 136354743648356) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1130531062436134972) (lf 679987) (lf 679987))) (node (node (lf 33537050976269) (lf 963872583764852794) (lf 33537050976269) (lf 33537050976269)) (node (lf 136351858475176) (lf 11543150636) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817037) (lf 1135043453861691476) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056379) (lf 8117315066942334484492) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253521) (lf 3375405) (lf 6493974571253223391252) (lf 1253521)) (node (lf 125905692598437) (lf 1117010364258517078) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505150531) (lf 981902372551442484) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 1022424877485293588) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1319057) (lf 3514795) (lf 6493974574551758274586) (lf 1319057)) (node (lf 26941055082509) (lf 16643981340) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 9298276008120105762874) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 1022435873675477028) (lf 1663147) (lf 1663147))) (node (node (lf 14563877015) (lf 10603446279) (lf 8117360117232259432486) (lf 14563877015)) (node (lf 12550856883) (lf 102265185058846) (lf 12550856883) (lf 12550856883)) (node (lf 5973401623) (lf 8265105227498765598796) (lf 5973401623) (lf 5973401623)) (node (lf 8121131061) (lf 1044959921408114758) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 14630469637) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399583387) (lf 1144008871808499756) (lf 103916399583387) (lf 103916399583387)) (node (lf 51132995575837) (lf 9298167939321234718810) (lf 51132995575837) (lf 51132995575837)) (node (lf 17114808510) (lf 8117450174931155845132) (lf 17114808510) (lf 17114808510))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 8559964868217642598414) (lf 1138823)) (node (lf 105014032031895) (lf 17046683655) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100906021037) (lf 136351119769646) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523620431) (lf 1022407284762116108) (lf 8523620431) (lf 8523620431))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7231952420594004721684) (lf 7453250302387237781643)) (node (lf 6715398561535624495238) (lf 1035953267681312868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768226848774) (lf 126456051843126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1044962122311188646) (lf 1130512368188047382) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 29139004497941) (lf 3506547) (lf 8117459189826991996954) (lf 29139004497941)) (node (lf 8707655931444491223180) (lf 123151745450012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893165199) (lf 139651802185806) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 1130511270421233712) (lf 7449927727) (lf 7449927727))) (node (node (lf 120407194820755) (lf 927836090164428844) (lf 8117459208518689669180) (lf 120407194820755)) (node (lf 31339772698647) (lf 7896134291938117009438) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 9298122896727891165262) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 8117234002149041668108) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1155205) (lf 3293461) (lf 7010501416418004992014) (lf 1155205)) (node (lf 10625756950164884619280) (lf 981897977524863054) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216672799) (lf 1116992771199516724) (lf 69823216672799) (lf 69823216672799)) (node (lf 794717) (lf 1022401787338113038) (lf 794717) (lf 794717))) (node (node (lf 43433863667727) (lf 3260743) (lf 6789095455934860443670) (lf 43433863667727)) (node (lf 11342766245) (lf 1144001175226662940) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 113262180548666) (lf 7047159881) (lf 7047159881)) (node (lf 16712016101) (lf 1022435873004388378) (lf 16712016101) (lf 16712016101))) (node (node (lf 100615582834835) (lf 3309953) (lf 7010591498306157215776) (lf 100615582834835)) (node (lf 131404458762415) (lf 1144037459110920220) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679505) (lf 123159932829786) (lf 1679505) (lf 1679505)) (node (lf 1958065) (lf 1022438074040942648) (lf 1958065) (lf 1958065))) (node (node (lf 15944730714125) (lf 113258623778868) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 8412697169198452523038) (lf 1515577) (lf 1515577)) (node (lf 6107586635) (lf 1008926169741606996) (lf 6107586635) (lf 6107586635)) (node (lf 136905574121656) (lf 6493974566855176880140) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 598041) (lf 3211553) (lf 7969669061156398088212) (lf 598041)) (node (lf 8338730055520019054755) (lf 139646903238740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019321196232862) (lf 17046683700) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 843875) (lf 1022399588717477908) (lf 843875) (lf 843875))) (node (node (lf 3288473615) (lf 3211609) (lf 6936804516513626652694) (lf 3288473615)) (node (lf 3959775243) (lf 12214255644) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 9371873833230728282170) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 1130522264463933472) (lf 1941731) (lf 1941731))) (node (node (lf 2214797335) (lf 113258623778844) (lf 6494001601647080685604) (lf 2214797335)) (node (lf 97318524526761) (lf 9150368773764572102686) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972369429) (lf 139653412798566) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 1022435875420307518) (lf 2007251) (lf 2007251))) (node (node (lf 85837127663781805736280084) (lf 13691297868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 102266124582956) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 9150566962934502342742) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 7010591487311040937996) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1646745) (lf 3178801) (lf 7231844334202947633172) (lf 1646745)) (node (lf 1026915284114751620) (lf 1144031962022789206) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 1026940568519524404) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 1022435872601735188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812111379) (lf 3457381) (lf 7231844337501482516506) (lf 1812111379)) (node (lf 103915728511147) (lf 112155823800348) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285601153036) (lf 13690896460) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315693613) (lf 1022413883576811558) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416458905) (lf 927828393717252126) (lf 8117414165925346115632) (lf 12416458905)) (node (lf 12550824083) (lf 112160789856286) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 9298140910026889052236) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 1044959922884509788) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870935) (lf 15033475168) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150620029098) (lf 1144009971319865390) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 9371981937213971415130) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849825) (lf 5682263785514463297550) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 7010429358823966933006) (lf 155655)) (node (lf 34636696838159) (lf 15435874309) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 8486322024702932336686) (lf 1548349) (lf 1548349)) (node (lf 138553499295962) (lf 9372081019704308629600) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 1812045835) (lf 3326257) (lf 6936714443421567451156) (lf 1812045835)) (node (lf 88859811084653856798556166) (lf 1135026961925505114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 1144040757645852724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 65427989127207) (lf 1022405086409916438) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10403094675) (lf 3309929) (lf 8117306067439661121562) (lf 10403094675)) (node (lf 103915728511141) (lf 1135019264605519900) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 136353133035596) (lf 121509793849485) (lf 121509793849485)) (node (lf 2072813) (lf 1130507971215212582) (lf 2072813) (lf 2072813))) (node (node (lf 32437673631771) (lf 1008893186875850782) (lf 8117423177522647384120) (lf 32437673631771)) (node (lf 33538930286613) (lf 123155906297886) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761685827734) (lf 9371981929517390020684) (lf 118761685827734) (lf 118761685827734)) (node (lf 16980549861) (lf 6493893502061884063756) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 3260685) (lf 8117261024846317568014) (lf 1335435)) (node (lf 855771900802187414) (lf 963882479369502796) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138551150198956) (lf 8265069182209072152622) (lf 138551150198956) (lf 138551150198956)) (node (lf 6107619359) (lf 1022421578413490188) (lf 6107619359) (lf 6107619359))) (node (node (lf 42334217805837) (lf 3506491) (lf 7969840197942238478356) (lf 42334217805837)) (node (lf 1384489) (lf 1135043454599921784) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1008906378532257846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 1022405086678351898) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 6789140497428692369440) (lf 83418980840614172431630340)) (node (lf 34637904994343) (lf 139646433132572) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101190349) (lf 15435874388) (lf 15101190349) (lf 15101190349)) (node (lf 2089199) (lf 1130524464560963632) (lf 2089199) (lf 2089199))) (node (node (lf 120409073868939) (lf 819750798753185838) (lf 8117540274411494113342) (lf 120409073868939)) (node (lf 105015777091763) (lf 9371873817837565493278) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930329) (lf 9371927887421373104206) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440164409) (lf 7010438364923710062604) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 188423) (lf 3277079) (lf 6936804512115580141582) (lf 188423)) (node (lf 1008894837821472912) (lf 1117005966346223694) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866551) (lf 1144016568389681204) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321753) (lf 1022413881966198798) (lf 6510321753) (lf 6510321753))) (node (node (lf 113810124955787) (lf 3440973) (lf 6493974572352735019030) (lf 113810124955787)) (node (lf 12416524453) (lf 11677319196) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 126456320278586) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 1022408385615937568) (lf 16712016073) (lf 16712016073))) (node (node (lf 100615985488019) (lf 86870478536732) (lf 7231970441589584003104) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 1144052852273938460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 139652607492186) (lf 5839167571) (lf 5839167571)) (node (lf 130857723297968) (lf 1022424880169648188) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 51131384569883) (lf 1135007170716205110) (lf 51131384569883) (lf 51131384569883)) (node (lf 11511308765289750364184) (lf 9371954882630858309662) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1126020867820241098) (lf 1035951066443415636) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1024123) (lf 8117288045344570212364) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253511) (lf 3260709) (lf 7010456383720266088468) (lf 1253511)) (node (lf 55528894308389) (lf 1008923970718318597) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 1026933971449659444) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022408384810631188) (lf 1859747) (lf 1859747))) (node (node (lf 10805715087) (lf 3359067) (lf 8117414151631694954518) (lf 10805715087)) (node (lf 11745452195) (lf 13825064988) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 8265105217603160948794) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 1022413883442593828) (lf 2056431) (lf 2056431))) (node (node (lf 5972893717) (lf 125353251864604) (lf 7010591500505180471332) (lf 5972893717)) (node (lf 11879686313) (lf 1144001175226843166) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 9371873843126332932172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 1130522266879852612) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454295) (lf 688133) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178115550791936065562) (lf 123156845821996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767885) (lf 9371954913417183887446) (lf 53332555767885) (lf 53332555767885)) (node (lf 1139548161054572732) (lf 7969840193544191967244) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 6124994650483552600078) (lf 286739)) (node (lf 88521357615255) (lf 16644087928) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064438813) (lf 9150422825756193669166) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510305367) (lf 124807187226684) (lf 6510305367) (lf 6510305367))) (node (node (lf 11476770955) (lf 3506485) (lf 6936723450620822208532) (lf 11476770955)) (node (lf 100616656707747) (lf 1026943869403299936) (lf 100616656707747) (lf 100616656707747)) (node (lf 1026932878649892996) (lf 9371783759039157452854) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 1130494776001740822) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013723795) (lf 3506539) (lf 6936804518712649908250) (lf 12013723795)) (node (lf 130304007577741) (lf 981897974504865820) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 117661569302606) (lf 15906480269) (lf 15906480269)) (node (lf 15906676941) (lf 1022435873809694758) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738740763) (lf 1144001175697211422) (lf 8117540271112959230008) (lf 50031738740763)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 1008919572671791182) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597603) (lf 3244303) (lf 6936696425724523053070) (lf 1597603)) (node (lf 1318945) (lf 1135019265209892940) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 9371909855430677545006) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523538511) (lf 1022435872064864268) (lf 8523538511) (lf 8523538511))) (node (node (lf 112711552868493) (lf 3547567) (lf 7969849205141493235732) (lf 112711552868493)) (node (lf 7046766631) (lf 1144052852877934716) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 8486529194683838267446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757233557544) (lf 1022413882771505178) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10000416900) (lf 3391869) (lf 6494001599448057430048) (lf 10000416900)) (node (lf 91277957943850287122169894) (lf 1135024762163740700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1843407) (lf 119861129461846) (lf 1843407) (lf 1843407)) (node (lf 16040911055) (lf 1022421581366280248) (lf 16040911055) (lf 16040911055))) (node (node (lf 981886983952621706) (lf 927837189810274350) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015642841239) (lf 1144001175227105310) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018962432152) (lf 9371972923417646891086) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 6789095450437302304780) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1237127) (lf 3195163) (lf 8117414147233648443406) (lf 1237127)) (node (lf 123156108083344) (lf 1144027564110495822) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015642808479) (lf 14362001460) (lf 105015642808479) (lf 105015642808479)) (node (lf 15101305049) (lf 1022424877082640398) (lf 15101305049) (lf 15101305049))) (node (node (lf 7600770206283894702214) (lf 3375445) (lf 7305631311597431685142) (lf 7600770206283894702214)) (node (lf 15637881001) (lf 117653515960348) (lf 15637881001) (lf 15637881001)) (node (lf 1777865) (lf 7600977394952135344186) (lf 1777865) (lf 1777865)) (node (lf 893003) (lf 1130506871300915232) (lf 893003) (lf 893003))) (node (node (lf 6715326495144419672198) (lf 102258473926661) (lf 7231979448788838760480) (lf 6715326495144419672198)) (node (lf 8781505959233624260750) (lf 774706002963824670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 138553498501216) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 1022438074309378108) (lf 974947) (lf 974947))) (node (node (lf 33537319477261) (lf 918836583665713157) (lf 33537319477261) (lf 33537319477261)) (node (lf 136901614297257) (lf 9298275992726942973982) (lf 136901614297257) (lf 136901614297257)) (node (lf 1126020317460381850) (lf 1135032458745249876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072827) (lf 7010501415318493364236) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253509) (lf 3227943) (lf 8117261028144852451348) (lf 1253509)) (node (lf 88255274414894044227608580) (lf 1026938371845161046) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 125351037141044) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 828743703551475732) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11879456909) (lf 3539291) (lf 8117459187627968741398) (lf 11879456909)) (node (lf 12550758539) (lf 15033171996) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 8412724206189379584058) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 1022424878559035428) (lf 1859755) (lf 1859755))) (node (node (lf 10268893333) (lf 86870344499230) (lf 8117414159328276348964) (lf 10268893333)) (node (lf 3691421747) (lf 8412535039611866890270) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 1117004865827668044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 1022435875957178438) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 14362001413) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 927836086876094508) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555702301) (lf 9150621006130030886998) (lf 53332555702301) (lf 53332555702301)) (node (lf 1040447) (lf 8117423153333391573004) (lf 1040447) (lf 1040447))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 7010438366023221690382) (lf 1204357)) (node (lf 105014166282391) (lf 16912539772) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570810925) (lf 117659421818926) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510272591) (lf 1022399588180606988) (lf 6510272591) (lf 6510272591))) (node (node (lf 13624270987) (lf 3424567) (lf 8117360107336654782484) (lf 13624270987)) (node (lf 127005338427555) (lf 1144037459580928096) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 117659958689846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1022424877619511318) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 8117414153830718210074) (lf 7748434236364146507923)) (node (lf 130304812884109) (lf 1144027563506122780) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198023) (lf 126457662455886) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 1022418282294476848) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590957989897477251090) (lf 11543085061) (lf 7969876248729490063420) (lf 85232590957989897477251090)) (node (lf 1499191) (lf 9298077834343338311710) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 8265105228598277226574) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800631) (lf 7010429357724455305228) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 172037) (lf 3195157) (lf 8560009904213916385294) (lf 172037)) (node (lf 87046200935750735069642768) (lf 963883578881130574) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705567) (lf 9371972905825460846638) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913153246644708950046) (lf 1022398488803180558) (lf 12913153246644708950046) (lf 12913153246644708950046))) (node (node (lf 918828891648401540) (lf 3342661) (lf 8117459186528457113620) (lf 918828891648401540)) (node (lf 3825606697) (lf 927828389891653660) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 9371981917422762115126) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1022421579353014298) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517438318590189256710) (lf 3506557) (lf 6936768493214165762080) (lf 84023517438318590189256710)) (node (lf 105015240155303) (lf 1144034160575987740) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679561) (lf 136353804124246) (lf 1679561) (lf 1679561)) (node (lf 16040714415) (lf 972878681226281016) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888236557) (lf 425989) (lf 18143888236557) (lf 18143888236557)) (node (lf 828762948696850582) (lf 9298122870339612098590) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241869851) (lf 1008923970718318676) (lf 6241869851) (lf 6241869851)) (node (lf 136905641107641) (lf 7969687071156861091852) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 204817) (lf 3490077) (lf 6789077440436839301140) (lf 204817)) (node (lf 12013838499) (lf 123154228576340) (lf 12013838499) (lf 12013838499)) (node (lf 860289795624386718) (lf 15435874356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709823844512) (lf 1022438071222370318) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1187857) (lf 3490133) (lf 6936714444521079078934) (lf 1187857)) (node (lf 3959791659) (lf 126450682724380) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 927843783457488954) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 1022425977802244128) (lf 614443) (lf 614443))) (node (node (lf 7896026205551422750854) (lf 229383) (lf 8117450185926272122912) (lf 7896026205551422750854)) (node (lf 11215841098488869093392) (lf 95668115193886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 138553766936676) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 1022424880303865918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237020685) (lf 1135009369739460666) (lf 51129237020685) (lf 51129237020685)) (node (lf 136351858475160) (lf 981879282806980652) (lf 136351858475160) (lf 136351858475160)) (node (lf 68725987057755) (lf 1144050653250650196) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 6936768482219049484300) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384593) (lf 3440941) (lf 6789122476433113088020) (lf 1384593)) (node (lf 774711505958748292) (lf 1117010364392734806) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 1008923970718318644) (lf 46734412161093) (lf 46734412161093)) (node (lf 134705812644037) (lf 1130511268542185492) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1450129) (lf 3375461) (lf 6789122479731647971354) (lf 1450129)) (node (lf 33538124849165) (lf 16912449564) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688525) (lf 9372062984415078187066) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023323630321834) (lf 1022438072698765348) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780629) (lf 10604306462) (lf 7010591501604692099110) (lf 10805780629)) (node (lf 12282388643) (lf 837756397747126302) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 9150548943038434689100) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 1022438076188426328) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214846479) (lf 14630821978) (lf 2214846479) (lf 2214846479)) (node (lf 105015911276699) (lf 8265105209906579554348) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718556701) (lf 9371954915616207143002) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204511707326) (lf 8117459182130410602508) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 5903651735997144842254) (lf 1204359)) (node (lf 105014032031887) (lf 17046757502) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685099180) (lf 138550143057966) (lf 12685099180) (lf 12685099180)) (node (lf 6510207007) (lf 1022408384273760268) (lf 6510207007) (lf 6510207007))) (node (node (lf 1155085) (lf 3309881) (lf 7969822183543728963604) (lf 1155085)) (node (lf 8486285992611741450374) (lf 1144039658604183652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 136351656640566) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071983720075411622) (lf 1022435872735952918) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46731190542357) (lf 3539315) (lf 8117540254620284813338) (lf 46731190542357)) (node (lf 8707709976289488486540) (lf 125351037141020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714383) (lf 14362001492) (lf 16040714383) (lf 16040714383)) (node (lf 8523735119) (lf 1022425978875985968) (lf 8523735119) (lf 8523735119))) (node (node (lf 102815008776331) (lf 94566926155820) (lf 8117540273311982485564) (lf 102815008776331)) (node (lf 34638307581975) (lf 8043708244528061857822) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 9371909873022863589454) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1220741) (lf 3326229) (lf 7305649321597894688782) (lf 1220741)) (node (lf 10625756950164750401552) (lf 1008919575154917454) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216607263) (lf 1144014369366392884) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321697) (lf 1022405085873045518) (lf 6510321697) (lf 6510321697))) (node (node (lf 81604190059559036492267526) (lf 3293511) (lf 6936669408524805292054) (lf 81604190059559036492267526)) (node (lf 11879653543) (lf 94561490010140) (lf 11879653543) (lf 11879653543)) (node (lf 12101532535098123534404) (lf 12482936890) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638241481) (lf 1022438072027676698) (lf 15638241481) (lf 15638241481))) (node (node (lf 118207768879251) (lf 3342721) (lf 7231952427191074488352) (lf 118207768879251)) (node (lf 105015105904783) (lf 1035953265466703900) (lf 105015105904783) (lf 105015105904783)) (node (lf 1843401) (lf 125358956118106) (lf 1843401) (lf 1843401)) (node (lf 1941737) (lf 990893081346408504) (lf 1941737) (lf 1941737))) (node (node (lf 33537051025429) (lf 117656670355508) (lf 33537051025429) (lf 33537051025429)) (node (lf 31339772813353) (lf 9150566932148176764958) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584816600607743361050) (lf 1026940568519524436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905573990584) (lf 6789122472035066576908) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 598057) (lf 3244321) (lf 8117243013746342936596) (lf 598057)) (node (lf 1351717) (lf 139646433132551) (lf 1351717) (lf 1351717)) (node (lf 1144019320927797406) (lf 981896874993221684) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 811075) (lf 1022401787740766228) (lf 811075) (lf 811075))) (node (node (lf 2214731789) (lf 3227993) (lf 7010591492808599076886) (lf 2214731789)) (node (lf 11745468587) (lf 1144014369366392860) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 963872580610719802) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 1022438072430329888) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 5637373959) (lf 6936723459416915230756) (lf 3825410071)) (node (lf 97318524526737) (lf 9371729702649489375262) (lf 97318524526737) (lf 97318524526737)) (node (lf 51133264076869) (lf 138555109113976) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 1022438074443595838) (lf 2007219) (lf 2007219))) (node (node (lf 85837127663781805736280076) (lf 13691314252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638710399003) (lf 113261241024556) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398294557) (lf 9298140915524447191126) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 7969822179145682452492) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1646761) (lf 3211569) (lf 7969714097152671875092) (lf 1646761)) (node (lf 1026915284316102788) (lf 1144031962157006934) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 97926090784102505085681668) (lf 1144034160575987764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 1022438071625023508) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3422724115) (lf 3506533) (lf 7305631313796454940698) (lf 3422724115)) (node (lf 97318390292621) (lf 963882476215304220) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 117661435084876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 1022418281623388198) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563942553) (lf 86870344761374) (lf 8117423173124600873008) (lf 14563942553)) (node (lf 837769598262853778) (lf 113260301500446) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211661586583) (lf 9371927886321861476428) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 5460875833932270125068) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (node (lf 9224227824150620029082) (lf 6863008546213539004462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 9372063002007264231514) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523817057) (lf 5903624714399380570126) (lf 8523817057) (lf 8523817057)))))) (node (node (node (node (node (lf 155659) (lf 3195139) (lf 8117234003248553295886) (lf 155659)) (node (lf 2080563215) (lf 15436128358) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504365) (lf 9150404811357684154414) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520908) (lf 9150621013826612281444) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 1812062219) (lf 3375413) (lf 7010501419716539875348) (lf 1812062219)) (node (lf 88859811120682653817520134) (lf 1144034161046044762) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1144050653250650164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1130491477466808342) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013707411) (lf 3359083) (lf 8117315074638915878938) (lf 12013707411)) (node (lf 97318390243469) (lf 1144026463994478620) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 138552156323916) (lf 14832738501) (lf 14832738501)) (node (lf 1941709) (lf 1022424878693253158) (lf 1941709) (lf 1941709))) (node (node (lf 50029859676187) (lf 1008893187010068510) (lf 7969876246530466807864) (lf 50029859676187)) (node (lf 31339638464533) (lf 125354929586206) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211594469526) (lf 9372081008709192351820) (lf 118211594469526) (lf 118211594469526)) (node (lf 138555110105316) (lf 6936615359831718608908) (lf 138555110105316) (lf 138555110105316)))) (node (node (node (lf 1597579) (lf 3293453) (lf 6051252710184853962766) (lf 1597579)) (node (lf 855771900802187406) (lf 963882479503720524) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16912982188) (lf 9371873826633658515502) (lf 16912982188) (lf 16912982188)) (node (lf 8523571279) (lf 1022424876948422668) (lf 8523571279) (lf 8523571279))) (node (node (lf 80999653353768227677749252) (lf 3522875) (lf 8117414150532183326740) (lf 80999653353768227677749252)) (node (lf 2751782949) (lf 1144050653720461432) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 1144014369366638646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1130491477735243802) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840616371656237060) (lf 3187075) (lf 6936714450018637217824) (lf 83418980840616371656237060)) (node (lf 26941189316623) (lf 981902372551442460) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695949) (lf 16643981396) (lf 1695949) (lf 1695949)) (node (lf 1958095) (lf 846777891659677752) (lf 1958095) (lf 1958095))) (node (node (lf 837756402512576650) (lf 11677319173) (lf 8117540278809540624454) (lf 837756402512576650)) (node (lf 105015777091751) (lf 963857187447930910) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570696) (lf 9371954909019137376334) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121032793) (lf 8117243009348296425484) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 319495) (lf 3293463) (lf 7010591488410552565774) (lf 319495)) (node (lf 123156108132504) (lf 1135020364721520718) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911243935) (lf 13690830900) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332555800609) (lf 1022418280012775438) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 113811198697611) (lf 3457357) (lf 6789122477532624715798) (lf 113811198697611)) (node (lf 15637749925) (lf 102258474123292) (lf 15637749925) (lf 15637749925)) (node (lf 1646789) (lf 136351925076026) (lf 1646789) (lf 1646789)) (node (lf 16712016041) (lf 1022413883174158368) (lf 16712016041) (lf 16712016041))) (node (node (lf 118208171532435) (lf 3489890309) (lf 7969840204539308245024) (lf 118208171532435)) (node (lf 8781442908838841073806) (lf 774706000816341022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 125359358771296) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 1022425979681292348) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 1144014369970962486) (lf 18143888187405) (lf 18143888187405)) (node (lf 94300641405253634983526424) (lf 8486529181489698734110) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126020867820241050) (lf 1135030259721961556) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1040507) (lf 8560009903114404757516) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384583) (lf 3309861) (lf 7231817312605183361044) (lf 1384583)) (node (lf 55528894341157) (lf 1008923973201428566) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1144027563506122804) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1022413882368851988) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 3440987) (lf 7231979443291280621590) (lf 11879456911)) (node (lf 12550791339) (lf 688156) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 8412679170193105797178) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 1022418281489170468) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 125353386082332) (lf 7231952429390097743908) (lf 3825475609)) (node (lf 11879686289) (lf 6863008537417445982238) (lf 11879686289) (lf 11879686289)) (node (lf 102762089264516544363790356) (lf 981896874993287244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1859763) (lf 1022438074846249028) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 1089620) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124557991190806554) (lf 125355869110316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057749) (lf 8486529212276024311894) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548160517701820) (lf 8117414146134136815628) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 6493929531958414721038) (lf 548899)) (node (lf 88521357615247) (lf 16644104312) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860077) (lf 9371783754641110941742) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305359) (lf 124807724097604) (lf 6510305359) (lf 6510305359))) (node (node (lf 13624254603) (lf 3522869) (lf 7010510426915794632724) (lf 13624254603)) (node (lf 100617059377319) (lf 1035951068658057312) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 1022413882503069718) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161207443) (lf 3539307) (lf 7010591495007622332442) (lf 14161207443)) (node (lf 103915460010125) (lf 1008919572671741980) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 119860592590926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1022438072832983078) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707979) (lf 1144001175831429150) (lf 8560280143281303289912) (lf 50031738707979)) (node (lf 93091568007182266614972436) (lf 7600977379558972555294) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769431) (lf 1135020364117213262) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 7010483402019495477262) (lf 7158066364012550996100)) (node (lf 18144022470673) (lf 1144026464464650316) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705591) (lf 8265123225404600696878) (lf 69823216705591) (lf 69823216705591)) (node (lf 5839118367) (lf 1022438071088152588) (lf 5839118367) (lf 5839118367))) (node (node (lf 774698310208405636) (lf 3359043) (lf 8117423157731438084116) (lf 774698310208405636)) (node (lf 3288670245) (lf 86864908501020) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 9150611981338590085174) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 1022418280818081818) (lf 15638257893) (lf 15638257893))) (node (node (lf 10201768068) (lf 3416479) (lf 6936723457217891975200) (lf 10201768068)) (node (lf 91277957943850287122137102) (lf 1144031961552699420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101190289) (lf 123159664394326) (lf 15101190289) (lf 15101190289)) (node (lf 16040911023) (lf 1022424879901212728) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983751221386) (lf 1008901982968873006) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015642742935) (lf 8043744273325080887326) (lf 105015642742935) (lf 105015642742935)) (node (lf 9150593986187843141784) (lf 9371981930616901648462) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643491687329514818043960) (lf 6936669403027247153164) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1368199) (lf 3277083) (lf 8117423154432903200782) (lf 1368199)) (node (lf 2617548835) (lf 117656670355540) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 14630469684) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890961569) (lf 1022425976594284558) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 7969714098252183502870) (lf 7600842263877932630150)) (node (lf 8560118009301034123428) (lf 119852807651356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1908937) (lf 7896125300132025040954) (lf 1908937) (lf 1908937)) (node (lf 892971) (lf 1022421579755667488) (lf 892971) (lf 892971))) (node (node (lf 7895918115861830975622) (lf 102263507337244) (lf 7969849211738563002400) (lf 7895918115861830975622)) (node (lf 1450033) (lf 9150359766565317345310) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 139653010145376) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 1130524465366270012) (lf 811091) (lf 811091))) (node (node (lf 51129505521677) (lf 927843786745823290) (lf 51129505521677) (lf 51129505521677)) (node (lf 136901614297241) (lf 9372062969021915398174) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810525) (lf 1144039658134208596) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 8117306059743079727116) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384581) (lf 3260711) (lf 8559982885914686996500) (lf 1384581)) (node (lf 95119098552483) (lf 1035945570965700694) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 136347495596084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 1022420479438716948) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187981) (lf 3277151) (lf 8117540252421261557782) (lf 1187981)) (node (lf 6862972516324592599178) (lf 15301640220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 9150611983537613340730) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056395) (lf 1130511269615927332) (lf 2056395) (lf 2056395))) (node (node (lf 10805780631) (lf 837756401035460638) (lf 7231979450987862016036) (lf 10805780631)) (node (lf 3959857203) (lf 9297978755151535980574) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 1022438074980466758) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121431) (lf 14362386518) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648939) (lf 963864884029325356) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 9372062999808240975958) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114808558) (lf 8560145011103226118156) (lf 17114808558) (lf 17114808558))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 7969669057857863204878) (lf 1335429)) (node (lf 105014166282383) (lf 17046683653) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 119858445107246) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523620439) (lf 1022401787203895308) (lf 8523620439) (lf 8523620439))) (node (node (lf 11476885643) (lf 3178809) (lf 6936804515414115024916) (lf 11476885643)) (node (lf 127005875298467) (lf 1144037459715145824) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 119858981978166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999238) (lf 1130511268676403222) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1220629) (lf 3391859) (lf 8117423161029972967450) (lf 1220629)) (node (lf 6936768500368374268044) (lf 117653516222492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197967) (lf 136353267253326) (lf 13893197967) (lf 13893197967)) (node (lf 8523735143) (lf 1022420481317765168) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590957989897477251082) (lf 11543814188) (lf 8117450201319434911804) (lf 85232590957989897477251082)) (node (lf 34638441930791) (lf 9371864810638310735902) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297449857048) (lf 8412679181188222074958) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 303109) (lf 3227925) (lf 6125057700878335901710) (lf 303109)) (node (lf 10625756950164884652056) (lf 963883579015348302) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 34638307647519) (lf 9372062977818008420398) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 1022399588314824718) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3162439) (lf 8117540251321749930004) (lf 1171471)) (node (lf 7046832169) (lf 981871586225405980) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 9372062982216054931510) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 1022424877887946778) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 8117360113933724549152) (lf 84023517546404981246148614)) (node (lf 97318524477583) (lf 1026943867054456860) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843405) (lf 138552827412566) (lf 1843405) (lf 1843405)) (node (lf 1958121) (lf 1022435875017654328) (lf 1958121) (lf 1958121))) (node (node (lf 33537319477275) (lf 1089588) (lf 33537319477275) (lf 33537319477275)) (node (lf 855785096552431766) (lf 9371909846634584522782) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51133398278219) (lf 1026938369496236116) (lf 51133398278219) (lf 51133398278219)) (node (lf 136904835801273) (lf 8117261023746805940236) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335889) (lf 3522845) (lf 6936651393026784149524) (lf 335889)) (node (lf 11476983971) (lf 123154362794068) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298414) (lf 16643981364) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859683) (lf 1130524462279262222) (lf 1859683) (lf 1859683))) (node (node (lf 1140973581) (lf 3539285) (lf 8117306065240637866006) (lf 1140973581)) (node (lf 3959808043) (lf 138546787024924) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 8043708259921224646714) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 1130512368859136032) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1253401) (lf 1105948) (lf 8117459193125526880288) (lf 1253401)) (node (lf 1369121227842846736) (lf 7527055295275178770462) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698569875) (lf 139653278580836) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 1022425979815510078) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569877) (lf 1144016568860000314) (lf 51131384569877) (lf 51131384569877)) (node (lf 1116994424628641944) (lf 1144008871808237612) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555816989) (lf 1144052852273938516) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389369917) (lf 8117360102938608271372) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1646737) (lf 3457325) (lf 6936696429023057936404) (lf 1646737)) (node (lf 8412490009117514285188) (lf 1135024762768031830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505183301) (lf 1144031961552699444) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705812644005) (lf 1022425976996937748) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1204243) (lf 3391845) (lf 6936696432321592819738) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 17046683676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153092) (lf 9372080998813587701818) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389501029) (lf 1130524463755657252) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393365) (lf 918821194328277022) (lf 8117423167627042734118) (lf 12416393365)) (node (lf 12282388627) (lf 9297996769550045495326) (lf 12282388627) (lf 12282388627)) (node (lf 5839052823) (lf 9371909871923351961676) (lf 5839052823) (lf 5839052823)) (node (lf 8389566549) (lf 1130524467245318232) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 11677368366) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718491165) (lf 8486529214475047567450) (lf 68725718491165) (lf 68725718491165)) (node (lf 140204511707326) (lf 8117540246923703418892) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 6789095451536813932558) (lf 1335431)) (node (lf 105014031999119) (lf 927853682350473292) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 139649654702126) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523620383) (lf 1022413881831981068) (lf 8523620383) (lf 8523620383))) (node (node (lf 42333143932939) (lf 3359035) (lf 8117396136133673811988) (lf 42333143932939)) (node (lf 8486322021408760414342) (lf 1144039658738401380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393151171) (lf 138550679928886) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1022438071759241238) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3252619) (lf 8560280126788628873242) (lf 46732801187861)) (node (lf 8707709974640019669132) (lf 126450682986524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 14630469716) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735087) (lf 1130512369932877872) (lf 8523735087) (lf 8523735087))) (node (node (lf 120407194820747) (lf 963864887183458348) (lf 7305793463174249873470) (lf 120407194820747)) (node (lf 93696104730989123407855654) (lf 8265069173412979130398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043081) (lf 8265123242996786741326) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147481) (lf 5682272791614206427148) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1351813) (lf 3162391) (lf 8560027918612425900046) (lf 1351813)) (node (lf 123705863954585) (lf 1008919575289135182) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732412989545260630046) (lf 12482723892) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 794713) (lf 1022407284896333838) (lf 794713) (lf 794713))) (node (node (lf 81605370651179753903570950) (lf 3342663) (lf 7010456384819777716246) (lf 81605370651179753903570950)) (node (lf 12416524455) (lf 837764092583575580) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 117660227125306) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 1130524463084568602) (lf 15638241449) (lf 15638241449))) (node (node (lf 100615985504407) (lf 86870344318983) (lf 7969822190140798730272) (lf 100615985504407)) (node (lf 105015105872015) (lf 1144039658134208540) (lf 105015105872015) (lf 105015105872015)) (node (lf 1843345) (lf 126458467762266) (lf 1843345) (lf 1843345)) (node (lf 15906709681) (lf 1130524465097834552) (lf 15906709681) (lf 15906709681))) (node (node (lf 51129237069845) (lf 123154228576308) (lf 51129237069845) (lf 51129237069845)) (node (lf 31339772813337) (lf 9298140884738121613342) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 1135026961187029076) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121530463204868280) (lf 6936696424625011425292) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 79791760605869320014184452) (lf 3277089) (lf 5903651739295679725588) (lf 79791760605869320014184452)) (node (lf 55528357404707) (lf 139647037456468) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 1026932871938015284) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1022405086275698708) (lf 1876195) (lf 1876195))) (node (node (lf 3288473613) (lf 3277145) (lf 7969822184643240591382) (lf 3288473613)) (node (lf 11611234467) (lf 12482723868) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1008908577555513402) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 1130524463487221792) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 9060384796) (lf 7010510435711887654948) (lf 5972893719)) (node (lf 11879702701) (lf 10603626526) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 139654620758136) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056419) (lf 1044959920871243838) (lf 2056419) (lf 2056419))) (node (node (lf 85837127663780156267462668) (lf 13825064965) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665770) (lf 11543412780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605901) (lf 9371927891819419615318) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104127525053) (lf 8117396131735627300876) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7379454317793767374980) (lf 3244337) (lf 8117288049742616723476) (lf 7379454317793767374980)) (node (lf 1368103) (lf 1008926172224684122) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1035951066443415604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 1130524462681915412) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5570207763) (lf 3359079) (lf 7969714100451206758426) (lf 5570207763)) (node (lf 103915460059301) (lf 981896874993221660) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285601103884) (lf 119860458373196) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389500973) (lf 1022420480646676518) (lf 8389500973) (lf 8389500973))) (node (node (lf 14564139161) (lf 963857190602063902) (lf 7010609525898806263864) (lf 14564139161)) (node (lf 33538661834773) (lf 10603888670) (lf 33538661834773) (lf 33538661834773)) (node (lf 118761685926086) (lf 9298167931624653324364) (lf 118761685926086) (lf 118761685926086)) (node (lf 7852433461) (lf 5682236762817187397644) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696870927) (lf 15301640197) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150619963546) (lf 100067235512366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218701) (lf 9372081016405773746266) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389599329) (lf 6124985643284297842702) (lf 8389599329) (lf 8389599329)))))) (node (node (node (node (node (lf 286731) (lf 3260675) (lf 5682272792713718054926) (lf 286731)) (node (lf 4228112407) (lf 15436144742) (lf 4228112407) (lf 4228112407)) (node (lf 33539064504349) (lf 9371765740242601426990) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944780) (lf 9371981942711529554020) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 9597722763) (lf 3424565) (lf 7231862348601457147924) (lf 9597722763)) (node (lf 88859811120685952419553286) (lf 1144034161180262490) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026930679425286276) (lf 102266795671606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 1022407285433204758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161191059) (lf 3441003) (lf 6936768489915630878746) (lf 14161191059)) (node (lf 103915728511117) (lf 113255335444508) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906611405) (lf 139651667968076) (lf 15906611405) (lf 15906611405)) (node (lf 1941677) (lf 1022425978204897318) (lf 1941677) (lf 1941677))) (node (node (lf 32437539397643) (lf 1026907585385365534) (lf 8117450199120411656248) (lf 32437539397643)) (node (lf 33538661720085) (lf 136350046027806) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 963883575726997582) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 8117206980551277395980) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335443) (lf 3162383) (lf 6493974567954688507918) (lf 1335443)) (node (lf 855771900802154638) (lf 981896877879017548) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 1008901980485746734) (lf 1564735) (lf 1564735)) (node (lf 6107553823) (lf 1130511268005314572) (lf 6107553823) (lf 6107553823))) (node (node (lf 81000833945388945089052676) (lf 3309887) (lf 8560136008302017871892) (lf 81000833945388945089052676)) (node (lf 3288670247) (lf 1144050653854679160) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 9371927874227233570870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 1022407285701640218) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83572884127876) (lf 3219847) (lf 7010501426313609642016) (lf 83572884127876)) (node (lf 34637904994319) (lf 1008923970718318620) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101190345) (lf 16912449620) (lf 15101190345) (lf 15101190345)) (node (lf 1958063) (lf 1022420481854636088) (lf 1958063) (lf 1958063))) (node (node (lf 981871590588432522) (lf 11678031918) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091735) (lf 1116979577060229150) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905540248) (lf 8486529207877977800782) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121032761) (lf 5903651734897633214476) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 581639) (lf 3326231) (lf 8117396132835138928654) (lf 581639)) (node (lf 123156108132496) (lf 1135020364855738446) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551866543) (lf 13825065012) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321697) (lf 1022420479036063758) (lf 6510321697) (lf 6510321697))) (node (node (lf 113811198828687) (lf 3490125) (lf 6936696430122569564182) (lf 113811198828687)) (node (lf 12416589993) (lf 426012) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 138550948364346) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 1022418281220735008) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118209782145171) (lf 3489890311) (lf 8117414157129253093408) (lf 118209782145171)) (node (lf 8781505959783715651726) (lf 94568603549726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933443) (lf 126458870415456) (lf 5704933443) (lf 5704933443)) (node (lf 958547) (lf 1130512370738184252) (lf 958547) (lf 958547))) (node (node (lf 33537319477269) (lf 12483338298) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308765289750265880) (lf 9150611968144450551838) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126020867820175514) (lf 1144037459110920276) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007707) (lf 6125057699778824273932) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646727) (lf 3162407) (lf 7305604288900155785236) (lf 1646727)) (node (lf 88253503491431971867082756) (lf 1008923973335646294) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 117653516222516) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 828743701940862996) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1187983) (lf 3473755) (lf 8117423158830949711894) (lf 1187983)) (node (lf 11745452171) (lf 14362001436) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 9371909862027747311674) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 1022420480512458788) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 139646903238684) (lf 8117396144929766834212) (lf 5972959257)) (node (lf 797232803100295312) (lf 100066161770526) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632852) (lf 1008918473160163404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1728691) (lf 1130524465903140932) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121435) (lf 688135) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559987) (lf 138550008840236) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332555767837) (lf 9150611998930776129622) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 8560136003903971360780) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 6789077437138304417806) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 16912449541) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860061) (lf 113261375242286) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620443) (lf 1022395190134030348) (lf 8523620443) (lf 8523620443))) (node (node (lf 10403045515) (lf 3359031) (lf 6936768486617095995412) (lf 10403045515)) (node (lf 127005875314855) (lf 1135030260326170720) (lf 127005875314855) (lf 127005875314855)) (node (lf 56629748359235) (lf 113261912113206) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777063) (lf 1130500273559961622) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013756563) (lf 3285391) (lf 8117396139432208695322) (lf 12013756563)) (node (lf 130304812884133) (lf 1026933971449659420) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 123159127523406) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 1130524463889874982) (lf 16980484301) (lf 16980484301))) (node (node (lf 85231410240267290920763402) (lf 94566925893676) (lf 8117423179721670639676) (lf 85231410240267290920763402)) (node (lf 93091568025196665124454420) (lf 918821191039942686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769429) (lf 1144027563506171982) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 6789068428839538032652) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1089541) (lf 3293455) (lf 7969714093854136991758) (lf 1089541)) (node (lf 53328528793629) (lf 1144026464598868044) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576082975) (lf 9371927869829187059758) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523538463) (lf 1130524462145044492) (lf 8523538463) (lf 8523538463))) (node (node (lf 918813498284261508) (lf 3195205) (lf 8560145015501272629268) (lf 918813498284261508)) (node (lf 3825541157) (lf 837756396002066460) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 9371972910223507357750) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 1022420479841370138) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 3441021) (lf 8117315077937450762272) (lf 1237015)) (node (lf 105015240155307) (lf 1008926169741606940) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695889) (lf 125358687682646) (lf 1695889) (lf 1695889)) (node (lf 17114718415) (lf 1022425979412856888) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539877081226) (lf 1144009971924451374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855785096552530086) (lf 8265105202209998159902) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1117015867454455960) (lf 9372062995410194464846) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 7010456379322219577356) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1630343) (lf 3375389) (lf 8117450176030667472910) (lf 1630343)) (node (lf 11208532131) (lf 117656804573268) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 15033172020) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101304993) (lf 1130512367651176462) (lf 15101304993) (lf 15101304993))) (node (node (lf 7600842271574581174406) (lf 3424597) (lf 8117288050842128351254) (lf 7600842271574581174406)) (node (lf 1400875) (lf 123151745187868) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 8265060181606887161914) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 1022424878290599968) (lf 811083) (lf 811083))) (node (node (lf 7896026202252887867526) (lf 229381) (lf 8117423164328507850784) (lf 7896026202252887867526)) (node (lf 11215841098488869093392) (lf 6715398556030482104350) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 126459138850916) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1044959920737026108) (lf 811059) (lf 811059))) (node (node (lf 51131384602653) (lf 102263507550266) (lf 51131384602653) (lf 51131384602653)) (node (lf 101717040758936) (lf 9372080983420424912926) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555817045) (lf 1144040757645852756) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056411) (lf 6936723446222775697420) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646725) (lf 3309863) (lf 6051252713483388846100) (lf 1646725)) (node (lf 125905424130211) (lf 1035945571099918422) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 139646433132596) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1022421578950361108) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879587985) (lf 3318163) (lf 8560280124589605617686) (lf 11879587985)) (node (lf 1417261) (lf 15435874332) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9371972912422530613306) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 1022425978070679588) (lf 2056363) (lf 2056363))) (node (node (lf 12416393367) (lf 10604290078) (lf 8117450188125295378468) (lf 12416393367)) (node (lf 3959873587) (lf 9371765731446508404766) (lf 3959873587) (lf 3959873587)) (node (lf 5973401671) (lf 1144026463994544204) (lf 5973401671) (lf 5973401671)) (node (lf 8121131093) (lf 1130524466037358662) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214846487) (lf 14362402902) (lf 2214846487) (lf 2214846487)) (node (lf 103916399648923) (lf 1116987273641623596) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556749) (lf 9372081014206750490710) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204511707326) (lf 7305793435686459179020) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 8117243010447808053262) (lf 1597573)) (node (lf 87421577519247) (lf 17046741118) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 123156980039726) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510272543) (lf 1022405085738827788) (lf 6510272543) (lf 6510272543))) (node (node (lf 13624369291) (lf 3227961) (lf 7010591491709087449108) (lf 13624369291)) (node (lf 127005875364007) (lf 1035953267547095140) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 123157516910646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166999206) (lf 1022425977131155478) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 29139004465171) (lf 3424627) (lf 8117450182627737239578) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 119852807913500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 138552290541646) (lf 16040714439) (lf 16040714439)) (node (lf 7449927759) (lf 1022424879364341808) (lf 7449927759) (lf 7449927759))) (node (node (lf 102815008776339) (lf 11543830572) (lf 7969885255928744820796) (lf 102815008776339)) (node (lf 34638441930775) (lf 927828390294700062) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509769) (lf 9150548944137946316878) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 565253) (lf 3277077) (lf 6936714440123032567822) (lf 565253)) (node (lf 10625756950164884652048) (lf 981897977390645326) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216672815) (lf 12214255668) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321753) (lf 1130485979371716622) (lf 6510321753) (lf 6510321753))) (node (node (lf 25840603766799) (lf 3211591) (lf 5903651740395191353366) (lf 25840603766799)) (node (lf 7046897705) (lf 1008893184392282140) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 112162668904506) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 1022425977399590938) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 84023517546408279848181766) (lf 3277185) (lf 6936804522011184791584) (lf 84023517546408279848181766)) (node (lf 105015240155279) (lf 1135030259721961500) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101173905) (lf 139652339056726) (lf 15101173905) (lf 15101173905)) (node (lf 16040927409) (lf 990893079735795768) (lf 16040927409) (lf 16040927409))) (node (node (lf 51129505521691) (lf 1105972) (lf 51129505521691) (lf 51129505521691)) (node (lf 855784546461073558) (lf 8265123216608507674654) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398278171) (lf 1144031961552699476) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905574121688) (lf 6051252709085342334988) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 598033) (lf 3178785) (lf 7305586274501646270484) (lf 598033)) (node (lf 12013887651) (lf 126452763508820) (lf 12013887651) (lf 12013887651)) (node (lf 1144019321196298398) (lf 16912449588) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 827491) (lf 1044959917650018318) (lf 827491) (lf 827491))) (node (node (lf 2214731791) (lf 3178841) (lf 7305658333195195957270) (lf 2214731791)) (node (lf 3959775267) (lf 139646432870428) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 8412643141396086767674) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 1022435873407041568) (lf 1958125) (lf 1958125))) (node (node (lf 1677910037) (lf 112159246352412) (lf 8117540257918819696672) (lf 1677910037)) (node (lf 1369121227708629008) (lf 783713202218582046) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 981902380672499858) (lf 138553901154406) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 972881979761164350) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569869) (lf 13690830853) (lf 51131384569869) (lf 51131384569869)) (node (lf 136351858360472) (lf 9371765739143089799212) (lf 136351858360472) (lf 136351858360472)) (node (lf 51133398294605) (lf 8265123247394833252438) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852565098911132447113276) (lf 6936804511016068513804) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384601) (lf 3457327) (lf 7010483405318030360596) (lf 1384601)) (node (lf 1026913085091496068) (lf 1135024762902249558) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55531042054213) (lf 1008926169741606964) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 972858890016981012) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1543675923) (lf 3424613) (lf 7010483408616565243930) (lf 1543675923)) (node (lf 90673421238057828838834188) (lf 927853678659469340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249052438445024641036) (lf 113263388508236) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315693645) (lf 1044959919126413348) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877013) (lf 927828393583034398) (lf 8117396151526836600880) (lf 14563877013)) (node (lf 12550824099) (lf 9371783745845017919518) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 8265123241897275113548) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 1044959922616074328) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044242358287) (lf 15033171973) (lf 17044242358287) (lf 17044242358287)) (node (lf 102816351084699) (lf 1008901980485484590) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977997) (lf 9371972930014716657754) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523849849) (lf 5534689832924518449166) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 6936669404126758780942) (lf 1597575)) (node (lf 7010483411371519295630) (lf 112159112200268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16912982202) (lf 9371864819434403758126) (lf 16912982202) (lf 16912982202)) (node (lf 6107619407) (lf 1022418279878557708) (lf 6107619407) (lf 6107619407))) (node (node (lf 24740957921293) (lf 3440955) (lf 7010609506107596963860) (lf 24740957921293)) (node (lf 8486322024707362447494) (lf 1144040758115811430) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023044291) (lf 139650191573046) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1130524462816133142) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 6125057710773940551712) (lf 83417800140907063963435012)) (node (lf 8707709976289488437388) (lf 136347495596060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 15033172052) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 1022435874480783408) (lf 7449731119) (lf 7449731119))) (node (node (lf 120409073901723) (lf 1008900883457245228) (lf 7969876249829001691198) (lf 120409073901723)) (node (lf 93696104730989123407855638) (lf 8412643126002923978782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043033) (lf 9150566958536455831630) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147449) (lf 5903633720499123699724) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1613957) (lf 3211543) (lf 8117315068041846112270) (lf 1613957)) (node (lf 123705863954577) (lf 1026933973664432206) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911309487) (lf 927843783054671924) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510288929) (lf 1022408384407977998) (lf 6510288929) (lf 6510288929))) (node (node (lf 96217938927759) (lf 3375433) (lf 7305604289999667413014) (lf 96217938927759)) (node (lf 15637749927) (lf 11543085084) (lf 15637749927) (lf 15637749927)) (node (lf 1646791) (lf 119859250413626) (lf 1646791) (lf 1646791)) (node (lf 136904835899593) (lf 1044959918455324698) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118208171548823) (lf 1089543) (lf 8117396142730743578656) (lf 118208171548823)) (node (lf 131404458745999) (lf 1144040757645852700) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008919579920498832) (lf 136354072559706) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1941681) (lf 1044959920468590648) (lf 1941681) (lf 1941681))) (node (node (lf 33537051025421) (lf 139646903238708) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279136309) (lf 9371927861033094037534) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 1144034160575987796) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904768684216) (lf 7010483400919983849484) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1106053) (lf 3293473) (lf 6789095454835348815892) (lf 1106053)) (node (lf 55528894275619) (lf 981902375437156438) (lf 55528894275619) (lf 55528894275619)) (node (lf 97322144410151951708749891) (lf 1144026463994478644) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892579) (lf 1130491477332590612) (lf 1892579) (lf 1892579))) (node (node (lf 3288604689) (lf 3293529) (lf 8117396137233185439766) (lf 3288604689)) (node (lf 12550774955) (lf 1144016568389681180) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 1144016568389894202) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 1044959918857977888) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 117656804573212) (lf 7010555471708161441828) (lf 2214797333)) (node (lf 11879702697) (lf 927828389891833886) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 139654889193596) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 1022425980218163268) (lf 2056403) (lf 2056403))) (node (node (lf 85837127663781805736230924) (lf 13825515598) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 117659287601196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 8412724221582542372950) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703836) (lf 7010609501709550452748) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1138699) (lf 3260721) (lf 8560009907512451268628) (lf 1138699)) (node (lf 56628540203047) (lf 1008926172358901850) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904068) (lf 1144037459110920244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 1044959918052671508) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3408231) (lf 8117288053041151606810) (lf 1812127763)) (node (lf 95119232770189) (lf 1008918473160097820) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738507) (lf 123158993305676) (lf 14832738507) (lf 14832738507)) (node (lf 7315497005) (lf 1130506871703568422) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969822190145161576596) (lf 963857190736281630) (lf 8117414170323392626744) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 117658348077086) (lf 29140480991253) (lf 29140480991253)) (node (lf 118761685926038) (lf 9371954907919625748556) (lf 118761685926038) (lf 118761685926038)) (node (lf 16980582645) (lf 5903597691702104670220) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080595983) (lf 15301910628) (lf 2080595983) (lf 2080595983)) (node (lf 9224218816401005428890) (lf 7527091332868290822190) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232520908) (lf 9371972933313251541088) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 211114689232992) (lf 6789068429939049660430) (lf 211114689232992) (lf 211114689232992)))))))
set_option maxRecDepth 524288 in
private def p35694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209e4928826a5b3247442d52b38f9a1d7c37786e30fa20d141a18457018e15fc3e787cd256637f46d8861f1bdd4ace96c92b31bb54b66310862b1b414b5e3e787cd1abe35043128d16a5ab1d044cb4f039e06355c60d827f19394b4e663842d19394b4694e88a0a59f249c40f52c79a4e341423c85d71ecd4b160a483b2a58705ec95dc0ef00f9265e7a892cd0dc61d543a187b9258a0b1c079899714223bfe509807c948f14ac3128a46932f1f3c3e68997142e27cc3fc89f90a5627d631289de932f1dcc37a80f30eaa1ee496286570dc61d749048697058e01f402787d11392281c2dc835d132e103420e8efe8b731f3450d878f0e2a1f3c4fa87d113921f044d4843105aa26dc204836d07ba228444f89111242242448b86d50b721d4a7a8d2cd0eba1b8c3e88755257a4b0c95d86b90e8619dc3dc82c701e600fc03e9209009e1a5c50989c9140e3bfc20489b69dff3d4477f86851e8d4aee96686e3258e4aec16386c50e854b363aa92cb8d86132c3db52bba5864aea964c0f100f94b1e3aa87bb1aa61f3c3e68d551a764b042cc86211a5d4b0e96286b925854b163aa87b702fa1ee2961cd530f9a35543e787f91a8a34ec29586251a214b066aa87f91a89365631086251b294afe465856695172a24545807ca577354c3e692baa57b1f4420f4f038f9a1f4422a829f1e054aee6aa87f91a8a27fc29e8a0100f94ae6024834a953b2a6c54e807ca56f039c03e52b582fa01f20d5c75f256906a60d5802103514ad62cc857ea56718946cc52b185a610341f052af86ba4ab63938346a557153423484a2a5530edc1d7810902de0532953c37906ee1382452c8a5115623aa3f7c7cd0e521fba952c0ef04914a8e0be82c7254303cc03e51e98f9206242ef91e8a53f22ac452529d9222240291dc7c9085a48ea94dc7c906de10ac1ee529989421a5294bd1d112514a5692686f2a47f196491f529381ca032a948c6e90ec61722947c4910d0d4a3638187e0a49317ac37f9248a51706dc0e49062a4af0b1c1eb51ab814611e427d51a98fa246a41ff91ab06ee0de492b4849924a2122944c85d1033206402e51a98fa21bc417482eb23514a1e48e8896913723bc44d52858d221b1a941c9090da94a062208240a4ff1c8c3f6527d8e0e139493152538bf21f8c3ac85c292571f443b3837706f2494c2e5480b901624aa93dc371248149e617286f2a4ef1f4422387310fe949d649a88e2a4e71f4417581a307fd1fce39187f2a4e31c94908526f8212054a91ec7d106e248f22d4c7d106e211041fd45a58b4a01e42d4526d8fa211243f9526b8fa211243f852698fa2067c1e9526782920eda932c70708490a26144834aa4c71c94379526189ce138c016525f89421a6c290833d01ce032292ec6590d15496e32f872b09421a6a226c44d0fdd496615f82b90cf1241632f86630535204640889050da923a63eb86d5125224d4482480f901e23a292bc4eb24a5495604b81a124a713a401644e189c2137401652518052069a235c09708d60444016524f88321c4418b524d8cc2198c016524b9262231648888c4a37b17f48de524989a6028c27c52478e264842922c0c705ca11141a352438cba1c34908524182920ec291fc4910d1548f622083f8a4770dbc1ee523985aa0dbc1f252358dc21b5c91a52378a9a05242c252358f0619e2919c4f911c624d4460523182fa0f5a917c64d044d48b649a8928a457013414c872d23dd48a61e3805d113220664878818a44f11842525225807a0ae41278276a4470e9c1e7522181de092a90fc04d05760ccc14c40ad80720c1c056521d924e21620cac54d0b89064e0ca80050325041e08381050ed1486e39380b3015a1c1404682e70de504b601d812ca4331d9c2be5217807605d403e51ff8d22130c8ff52158cbe1a4c379521385760ae418b52118fa20b7c379520f8e56483626d86f2a4170a9c156911ea3ff01348ff5209809a0af403e41278206049a903c4530e62115a902c10302ea049a901c2db0e26480626f86f2a3ff0a7401584a6a3fb05e412051fb809e130c03e51f9861a47d28fbd1f5015e1c4c18b51f5807202b28f9c87b10c3249c43051ed809a47b28f7c2b923dd47c60bc8248a3df0134127829ca3d70ccc8f551ed853a005403e51eb809a0aec14f48b5924a22d2298c53100f947a61f187518ea216ea8f3c265082220328f2c7cb0e121e0c3f051e3899a01f28f0c7750f8a1e442a186c98d921f5c4948811113a244c1ee86d10ea51b2636486cd0ea60f748efc9171242227a8eec101025546de3e791b6901b17c423c87790146195c33888f7101a21cc46182f70da613ea8edc0710b4d476646386d5101e242a8ebc7330a4147560cc819d0059474e2a687cf235e172c27484a4a3a324d444e51cf829208a28e6c4d309f1469e8d385caa397127401642f78dfe0bda8d8c6570ef61be48d851c9829215fa8e3c6570bc61bdc23c856b070a19c28e2c223066e08828e1c65d0ced47063e784df0b9146fe3e5870f09be1f9c3ac85c8a37b1c3c3f251bb898e1eda8dcc7cf0a9a46de27285c2a36b1f3c8d742f781460bda8d9c36d07b946c61328670a35f13941e9c54d0b950f461e9807707a146b623084bd0f02121a8d5c5c90ece0ffa8d4c5c9234f154c2aa802c848f197c39682970d3509161228071048d) (ReplayFast.packedGroup 6 0x34f61328ee6996f0cc419b8400951f40d481e868520752a061ae842494af01a40368366939f273c01c803d1f02036c81249cf807200f44e74a2b807200f43a186e70631289e01d8039007e3e6c3348f94939f035c06a8fb693371c8434b49978b321eda3e0c65d0f021ae433b437d86fa00e401e89971ea21f3c3e686ef0e820c643e085351336285c3fc89f893372a044cd8aa88f831ac43e787cd139e1f045408aa9133614ac3128a449337183c54747c18dee1a7432b87cf0f9a1f043e88773196e266a50fc91111f1273e5168a2b144e1fe4514852b0c4a28724cdc9cf1336287c52c8a5714a21034169871509aa17744744cb78ee61bd401d8039007a00fc32b87c108f217bc3368e271ce63bb447b8921125e1f5c1798387131d329e0b883b2994310e464346878e2a1a1a40bc91d102e017264ccb5308622dc24e9c8f7124224ba4e1c16f00f926ae199829a922b04fc2bf475582ce1d5246dc7eb1a99235e46b883d924a20f23ffd29d11cd1d562c988db123a08e642d82388ddb05e495d45ff925a24543a9437d9ea2270c4cb92cd0bfe0df2371c6e317b210245e846e3881a104c61e45b984664b64420455986462ff21bec6ed0e821ac4362869d0ab21dcc37a86570dde1b8c2dc87550f76199403e921702f205bc1e68e5f1db20df4243848b0a0a14d476e855d0c8611847428ed90ebe160476a85731b650df672f8ed91da2157c3e68d291a461fe468f853506f915663aa86ed0f761d043b986f50d621b1434e86650cae1f3c3e087d10f3626ac31a85350916274c03e921702aa05bc1e687ff06fa34f46618d2318a632642ec854506da102421687930d910df63b987cf0f821d7c3e8878f06fa347467c8cbb189232442ee836d081210b42bf86c90a96346a1bec78f0e2a1dcc3e787c10fa20df423c8c45191a33f465b836b081210b42ec85450d910df63b986f50cae1f043af866d1ec639cc74a88f311ee15742ac8935124223f4489892f0d0e1d4c3eb857f0ae60df462547ff8f9a1ffc6948c591a0e24e423c88ef1e3239cc42f80df023a08ea546ca8302422364419c9271065274e3b986f50cae1bbc37185b9809201341a285b9140d26ae3e787cd0f821bbc37187d1135601240268a8d068a16e24d5c07d079a274c4d587f91ab2327c6948c591a8633243cb836f081215143a987d7245a244a4d5cd1f1a9a351c6608d39189e325c3c78545194d17fe9668f51132e270c37686650f9e03c429e852f0a72122c2ff89ab1eea3d9c76e8649194211e467f4ca786da102421686c899431f3c3e68db91b1618946e34a83896a165244bc85b04751bb63a086b10d8a1f3c3cd87b50dda018406980ed01e214f407385390bfe26ac7918f3d1caa3b7471782b3008207cc0b28641010220bc11c83211942216c14f891d0726225c1e349ab994e268e2e992e6905f0d5405d888111de20ba376c7b50e821ac436286ef0dc61bb42d1852b0b322a0c8fd804b009201341a28e4113463a3c71b8e99064a14444d549a38092268c7458e4e934739044d18e8b8aea3a2a4d1c04b0ec201341d986e30dde01241a28f1d13463cc2745c7cf0f9a28d453d862514c139060268049009639047458f09194715d42888a34951b2a843fc8a8c99433c8c72a83251e1d1bb63e792d50a7e17fc332848b0f361bb403e81550b3e05ec0b881771dea329c7b38e9f1e463cf476e8e7d1942010c06f8ca2994f1f3c6538d779b7217bc6bb4ca78f9e1f342f487f91af532863b083b30f9e1f347b392e119421fe46534ef58f9a1d8477a85d30ff23d9c74f8f231e7a3b7473e803700860acc06f8ca307664b84652847724513bd69738f671d3e3c8c79e8edd1cfa037c650804319470acc651832106aa21f448e8897078e0f241c9838523de3bd2651c037053e0a6c1c9802b2452129c2578f6e99431d841d992e1194211e465152e78bba17646b352e19e1e3a7c1cc8f3c8ddb1bb43718049009e148296ac75f0a4a4b54025804f00c616142d349a387320c944d152df81ee04ca96ac07d0b3e1f3496a92dda5ba182c306860f1b354b7696e8da50c3e378a96ec6210c4a364a96ac7cf0f9a4b546f992d79b3a18ac6eb52d58f9e1f3496392d39bba184c6d152c78c2a18646c84f479a9a34e43108d2c93a7191c69c85d91a3d270e4cb86c51ea24b343e787cd0eaa270c3dd89d315063d1c29292d69e8f19943e7848b1e8d4ace95992c71afa175c6e252c78b9e17446b652b39be235e42f18dbca43b05c40a54f03a50e21f240fd21d103d355e25385209507168c523c53d00f9274e5418aab148e183c54849c38dc64b544cb86c5259a1bbc6ab84271386274c1e6807d01ce0d1c3e687d1198e357c2188c1a93a71f343e892d31abd270e21387cd0ec21f44025804d1556274c1db842d13853bfe49088929aaf265c3da92d50d621b147a892cd25ba4b7c77f806302de0f3478192b3053a00ac6ab86650f9e14ac29284851e8f17fc9634d579e064acc14e802b1aae1d7c25285811a6a1f4420e8cc717ce345c62b8491080a3d1a96fc7cf0f9a14f46af92df1a814b764cb87b525aa1ac436292cd0f9e1f3496e92e0a5cb1dec971c921122e1d4a970ca131abe350403e853d25bf183c6a552dd8dde1f44031816f079a3c0c959829d049e107c18b52c7a58e350296dc91d11b5)) (q (ReplayFast.packedGroup 6 0x1c9c35886970666238a195c9b509e20cac508803f0f820df43bb87c313fe269c4e386f5081213cc3eb8929126a227448b842708623a52279c6e9007200fc2e6850d13b217bc4f244f1936a0cac32f8a05134e017c036890500d600ec01e84f113820f3c13f8efb1cc60e1477044f1807e1f044ff805f00da0cac482865f142201a41be8751142e13c44398e9f09e521ce375876508021d4450b89a700be01b448289511db210ec4b79267033e1a2e4f6862113e513c6508803f0f8227fc195865f0dd600e401e837d10e6289c18e43a183723a8a196c03b007a39b477383851e4d0cae4da8a11007e1f0402f801500da0cac14c88f711fa224c1d089ff09e227044d38a0504fe10dc3c9805f00da005414c832c89e300e401e84030826265416f831c865b1bd432b8a05134e1ddc01e832d12122652196c71d0f8601ac0348039007a0b7c18c834d0496254427887d71262244443b8901065a1a2c288852b13bd224e3f4806b00da0f3c02f8015053200ec01e8455134e271c4e08a05086209fc44943a180d601b41e7805f002a0a6401d803d13fe269c4e08a05086e09fc1d08893a2e642341c2915c874327044d38a0504fe0dac37a83d90fd2017c036801505321ddc034803b007200f422d81e107420d9c4ca841304ca4564840911f1f8e456c3fc80df02be07141f5823b2202215c04180f91092063a1d0c4370f261c743e18039007a0b7c18c831d069a100c1f5895109e21f5c498892f1222248443b8893065a0e8405a812f044113c627885ed13f1245e16a91b292130994212915a91ef1ac44cd432b807e1f0447e832b13fe284437a87770f86269c4e3843108120b541b683dd113a24d449487d70ff227e42788950865723f41958a11007e1f04034806d06fa23dc1b388e313fe13ce036805f002a0a6c034836706e21ddc4ca841304ca269c279842708760edc4b7820b084a16a247ec37d24fe285a47cc2f90de523de1b8806b00d2004402f8015002e01b416f8e991d3e100414d824b04821c840cf92110a6a14ac276432b807e1f044ff8a1100d201b41be832b06ce238c439841d007600e401e8995082609948928fc9210607144a8487380d201b41b386f50cae1ddc1b88751142e26542098265134e281438e82d10f1e13cc2138e850dce1d0c34e866f11e623dc49a892111fa21cc344832305e913ce4d3806d00be005414d86f500d2004401e84f322be457419287f9207227e429580cc89e728143c789a705a21c74036805f002a0a6c32b8069002200f422080c912de23e434e866f11e623dc49a892111fa21cc34482f509e60c941f5903691f3281402f8017007a01bc3a1872513be129405c8a8e91c71ac43f9c7210e851d4622187f2865728441be832b0ea2238c47c89a70862271a47cc6f50cae1ddc3e18039007e269c4e3871d08120b541b683dd113a228449a891111e624a448489170ce1238e1be8e9506fa284419587510dea195c1c987770f8601a4017801100be1e6c213893f134e285c4e3844f08120b541b680c907ba273c44e893511e62214338866f07120e3c25b8161056e48a23a8c6f50cae1ddc3e1803900be005401e806d06e20b7c18e8403144e10040c08e95134e254471b843b12de067c4f985e10fae24c449789291222248449a88f9110e238c33786210d3a27b4933924105360ee43908695242a0e2426887509d2b1fcc50b4e37807600e401e8e94944f110c22083eb142e25bc279c6290c6218bc4f989df235e27b2278c5f50a6a2762195ca110dea195c3bb87c3007200fc1be832b0fe6285c4d3871d144e271c20482d506da10c41ee889d114224d4488892912121f5c36a85cd09a214344ec84f309e23fa2513c039007a0b7c18c89510e820dc420089a700be00540368a27087625bc0cf89f30c4227b4933829b0e421a5425089f4944f00ec01c8a270cd242bc7f681c522a1289e01d8039007e42a48a581c51fd10cae19586b1140a0cac34e842714221bd432b87770f8600e401f89a70e3238dc4e3840905aa0db451383dc9c6f00e401e82df151b1d0418c4a2b8b6a3ef40dc90f48b6b06c40e28fac865728441be832b0b6a279423c89d90a6a27e493f87f9142d16d621386f50eee1f0c50289a713360e9471b89e50b6a271c20482d506da0f7444e893512521f5c2f7864713b214d44fc45b5807200f416f831d07d6254408e8eec8657109c50886f50cae1ddc3e18039007e0cac2da89c7134e102416a836d07ba1c64513c89d114224d448888f31252242433689178fae1b542e684f109a214344ec46838abe2a322dac039007a0b7c18e83eb12a23bd401d8a2720fe06cc836432b94560d342138a110dea195c3bb87c306fa3c244e389a708120b541b683dd0e322274450889f126a2444490892910ee242448b87d706561b542e6868309a21d4c2a085b50b8627ca784c669007200f416f831d07d625447768ef5823a2792776c03b007e289c83c81b320c93b6601d80391d9b39bc71181c51d993b5610691fc9da319349104e9f86e20b7c1db8401075e082c8fe4e9980d601a49404e95a10a449c0e28fca9d1f23e448888889d170dc421f8e85884a0fe2739d19f233a15cc8724e5f807200f41ae82db0631395617a88f7124221ca727c41f063939068ef87529c6f00ec01f9079070a44ea713c6510495) (ReplayFast.packedGroup 6 0x247e3e79252923b013c8e9480d8dfe20323a8c7cd0ea111363e6844c9237072474a49198fa232da2dac1c70b69245e3e489169227010c96f46878cb21a1a488c04d13551bb616386ec921f1f24958490d82de488a144c2e3051123d6214923891e30b0c1e743e18f920f82336c6570cd9047e019811e84d300d41344267806a099a23dc03708f511f601b847c814b00c405240a78062029a09ac043026904ce0218132826f010c09b4131808604c2091c033024502ee02080ba817b010405e4283808a0a0a142c04505090a060228280824b00cc092447f806e11fa135c03504d50a1e0228286824300cc0904495808e125224bc047092d124e02384928933011c24c46898cb21a22466c92d119922e649688f4915b24d4456445f926a117a447c935111d201e48788069163243c458486d921e21b2431c90f10c5208e487882290ff243c43f482d921e20b2455c90f117121ae48e886a908324744204835923a20d2446c8ab11192156455885491a723c446948c791e2231a429c8f110a5242e4889282919f248448f48879242221a459c921119d22a645488b291c322a44704903915224ea45ec8a9117923be4778902914f23bc453488191de2202437c8ef10dd21964778864920f23bc49c4805924e2012457c927115d212e493884a900724944014867924a219a3a9c91b0ea522fe48c8752915b244c3a946d5921a1b5240ec90b0da9206e48386d4897722fc25d445f915a117a02ec81d00b9205640d805c9027205402e480990260172007c809001d201e403800e900b2014007516188f21bdc3bc84fb01360c7412d867087bb1f241ee43e58f920f921efc7c907bd0f8e3e483e28faf1f0c3eb45bb8f8e16ea337c6570cdd19c632b8670a2bf1bfc8f34f6f809e3dba289c04f0a253d8e0248f62a2bb012c90e515b80924a4a4cdc65f13350df63e5837ca2b3013c955515185b64aba8a5c7cb251944ee3e6927ea24f0ae491540ad81d602b288fc65d24b144060279226a1cb0b7c92750d38e664912857c04b24dd420e3e591bc87a71f3c1e941958f9e0652840c03b240941b615f91fe824f00ec0935065811247e214cc04d05310a6e026829a853b013414e42a1809a0a82253c04f094d12ae02784aa894b013c25244a3809e128a254c04f09511fc63e687f08fdb1f343f647f58f9a1fd214fc04d053d09d601e82748b8f1f3c2e345c58f9e1712200c7d10801172e3e785ca8b871f3c2e145c98f9e172281ec5fb237d1f8e3e587e2816300e405840af807202ba12cc66304b111b6330846c825700ec09540cd80920332068c04901a11a6e32f869aa07700ec8ee414d809605320a7c04b029d054e025815282a3012c0a840cf8092033a064c0490191032e02480ca816700e40594129807604a20a5c04b029519e632e86788cfb197433e46998cbe1a6234bc65f0d2d1a5632f869484e700f4139427b807a09ea13bc03d04ed09e601e8278890b00fc2424483807e120a244c03f0911121e01f8486891700fc24543f98fa20fe21fdc7d107f50ff63e883fc87ff1f441ff467b8cba19ea33fc65d0cfd1f9e3e587e68fcb1f2c3f247e18f961f823efc7cb0fbd3ede0248fb6803b00f400e47c18e021f0272fc7071cbd40e63e79290920b01344825037807e46b2401c803001d40d60648091204b024c3794469894e198423487689fe31da40898fc69fdb1bac17582e90ed23fa62a7855100593f1e3758fc68d07058c01b86829f8f1ba404c924c9f6f039c28a8f629f030b6c07380ed068a3dd68f783188a27144c7b7c46709493d9e3ab87b69ec7024c0654f5185ca10fc1a34f3d809201341a248f78cbe0a5c47b4f318f02197433c87b90586289a6cccd990c5618c45d94d99974218bc6cc4f238f021ae43db4f1d87ea1bca78cc3710882499a787c7250cbe1ac494c4e999d323c2602785829deb198c3758277063124261e68908994f0f3465387be8cef1e048dd86769ddb15fc76cc7590f753a7e09f859f1d3d355e01284e71aad3a662c18e990afd3a7e2c1857f097e3a6623484a49af33fac85681c5229d35b627380c301312c0e0bd824a90e721cc5818d6d0bb635e274ac1b1038a3ed2745c17102de1eea742c59f0b012a3e3ad8a278f6e1ee40be83ce939f167c2c14909879601f2480c6c507961ee200ec065003a09da47ecfbf20ee074c8a7489d809601341db48938be211e44384877a1fe433c0fb903090eb006400d81a690e721cc2f885df1b7921ce59085d7166121c6858911703723fc209ec3cd027a0ec238cc7f9130513c632c87190f2e09fc344441d8eb215dc3dd432b8cae23cc442866f07121a741dc87b885eb197c47b405f936a0cac72f872714221f0c01f87c1007600e401e877713fe265437a841304ca017c20e89c721063f241b682d305ea24d444e83e30372254217ac65711e621c433782f50d3a0d343a1405f8656017c93b8a1680bf0cac72f8a11132a104c01f87c113fe099402f8425007a1fac8b4405f80d601b41be832b007e1f044ff8e5f132a099443983cf138201a4009805f007a01bc222814b09e2197c7728e8723da0e6477044f1865611141be8a11007e1f044ff8e5f132a0994439801300d6017c0a5806d079e27042098069007a01bc27891ed084a4584869839922b521ce1728e5f1d1513ce488887489e3))) (q (q (ReplayFast.packedGroup 6 0x49aa14c0e32521509e39f87390de5509602580490451507e0cf892b283d508ea0e83fea843137c2fb85c6a83f067ca0e840092571d9c495541d8de20ba41758926a83703bc581541988f24fd2a01c2f511c60aeca0153458efe4d12490c6591241505e3bf914aa82b080c815541382da0532a08c72f24d924ae2e584eb1255503e2a6857ca81b12842be4897902e225aa05d269033e1bc4200520f8cbe483aa04c4df07a5501e0cf939aa80b0b041b3540381e60d9aa00c37107f14ffe46284f4a7fb1e942b153fba5c2120c230857ca7f3287c47353f7a7e213ea9fac66d27e713d49f8c8c711f54fbe162827aa7db0dac45653eb8772161c3dd53e985a60f729f3c24f05314f960bd93e381e209229f0c6c500be01f29efc65104851ebe3d78768a7bb009c010813b27054f6e086810b0ed122a604380e123ea02bc9d080c909b61ccc45453d986ee0ba41ff483b895e1174090883b08f54f5e3428282a7ab1a3428f84a4a7a3036c018804301ee204c41993d0a7a71cec39a86f2a7a3071409053cf81f206c4090520d89861a44382920d09494f3645e8846a79701ec03c83cea79305e4125473185921efa228c73108a21fd2454c713265520ee454883aa78f05ec2d653c581d22c0a9e1c4b3102d4f0639682970d2d4efe36e86f1062d4ef6280850b0de54eee15780350086056c40c53b982c603dc2b9813494a328c43128a50a76f146406653b5821e1da29d9c25304ed4ec633a827680b7016402b805b04ce219441c8825275f047c002c005014923b641688eca75b0224057467388c219cc29a8484a757353468385e91abd4ea63fb87fb1a954d9608f936502654e9e3fe8d5ea74b345468787fb1a3147ce02b805b04d647cc1ab53a38a1202ba9d0c08701c2032a9cfc76507654e7607680aea73713942e551cb9fd24e0c2be814523954e661608276a72f0b0c13a539583d605649c680ff10562104099539388aa031c22b53918a9a15fa9c7c17507ad4e3604280bca10f00cc01b8035210d4e2e7b58f0b0d0a3dda9c4c55d02414e1e43288148d57205447786aaa70b4e14642877d1ba54e163b7877118dd4e0e7f4857ea5ab1ddc96a53818ece15fa9bfc11300594df61268266860b0c1413a537b88162b1a5eccbd9080a101c55f4bd997b2104456e5379866e03941b35377882a2afa199c3a506664c1a9b7c2df26de4d129bac12b05be4db299cc7d126714dce0bb812ca6e30b7c1fe536f8eb60ffa9a9c37126a54db61bc83fea6d7162408e85430acd4da607480b2a6cf038c0675365906620fa9b1c72b0de54d8604481a6a6bf023c0d3535d81c202ca9adc1f720594d6608e838aa6af0ac440c531f8eea4c7a99fc417249f1dd4927533d86e2110c99e933ea6ab1bdc9945353887e0b94200535189aa13ea9a7c11d0ad14d3693a884ea69704442ab8025034d4d263bf87b6a68f3fb41fc53458e2210643f05343852e0eda9a0c10902994cfe22187f4a67b1b9c200533b8e221f8299cc3710ed14cde237867ea66b1cac2508694a66709943bd866ea607102448b5301a6024c0c3f0444d8e621132998c77f0f754cbe16d831aa65b0b6c1a3532b85b61bca994c4790ce14c9e1f78768a64b498437953239fda0ffa34cc7810d314c663bb86fd26314c86043802ca5331ddc94c531f8df61f5a98ec58b0ac54c6e0b5814aa633104c3eb53178cb21e5c971531585d60ff294dc2d3081a4a6a989c8ad12514a269448230a623205c415530f80f64c3603b85aea6170dbc1ef530982e20542983c2bd053d4c16039807704854c0e36b87f4a6031d6c3fa86e707f14a560d181a107ea4a5297fc17907a94bf60c183dea5f70fac0d4430f861e1bca97cc16d02954bde03885aea5eb0db41f152f387d6115a978c2df07f14bbe1ff82e508b54bb604880d0a5d7022c8fa52e982f201f28f3c4df23cd4b9e3b492e188ca120a96fc7290fd94b36011837a8d331abc34a86990dae1cb488f92cd05314b661298272a5ab047420a85690fae234c49952cd849e19e295dc46109454ac623c856309ea4abe46288d0a55717f491546b78b421adc3db52a9857e0a6294cc4150fad017623d88a900b94a4e38487830fbd19de35f8676a45b1c249165291811e0322947c77f238e133c3dd48e989a623a2946c10902de052a941c17d0b5d4a0616383cea4ff20544378280a4ef0d1c1a482e3053949be0ba8128a4cf0b941fc432b84ca0caa92fc08f01a1496640a888106a9494e34f91ad8dee46b2927c6fd0fad491609a9239907a2022916c783238548ae38787dea453023c06552278dba1f7a911c1090349487639887eca43719b490ac56311a623ea902c6010fbd47fe38785fb0fbd47e627285f90b8547de07380cea3db1c3c3f051e98e1e1f928f3c5f70b85477e37287ec91d31f0c16a840f11d147761599228a3a70b0413d51c78efe1ee28dfc029029546f6084814aa37720544408356a367160c2be8551029546be2a685c2a35b11e433651a78dea1f5a8cec72f0fd945ce07280cea06b05949144f8190062022195c77b06553bd6395925e905f036441746c98f861b2274fc77b238d3a5602490349aaf0d6c7c04cb78cba3bd24d5c0631d3d24ee00c8d56927313548f44935913a4aa2496c0392435249e3e791a6924b00e48fb46778cba19da490c795251d) (ReplayFast.packedGroup 6 0x35146278d1f025a520c67f530d804202ba8f9cead1d4e0e1472d448786b61e6c32e865f23e6132c243930d0d8d20be192882ea917146425254878cd23b3aa3ec1590265519e4588842890f47cc265946706b61e6c32e86630cc21c4424385af26e601dc0be827728fa3b7c3d38ec6a8fb1b84a3e8e7f28d62b1c3a181c5060e38c2a3ec6e10e860c1c3d3865d28ae39a4a3e8e1ea8f7037c8dd54718baa34728f9c35b0f3647cc03c807b099a0f5c4d4546f815e008409451f3a8ce0d6c3cd865d0cbe1984177848728de163c76b8f61006e51c4a4686c705960afc1648ef100ee0a8c79a8f0b1e3e04b40b2804501be39e48dd838508ee47caa38c58f0f3619743318f7728e209dc778866928f60c1c71589a9271e39e4a3ec1c515d951ee37087110e8551be1ad946f28f651c6370871128e151eea3d8077025a519ca4682cb18921924a2e547b80ee04b473c947b1eee52341658ef11e6a0e14624547b8dc21c4434e947186c61d0aa37c6610cba121c3cd865f0cc609dc363946f1ec23bc47bb86691a4151be32f865d0f361b1c2c689a907ae05bca308d1aa8cf1c44a32835b0f36197432f94511606092c03c80770d8e26a2a30c7630afd26a64d487a50f4e3cd24d4cf3f0f523dda1add471259626a4a4687110dd6518438889a906b651bc2e6947128f61d5ca33947d0f76521c362948aa9230f8ca47c6d30b75522e563865d15da1dec20c8add06da1f244aa865f15de161c32a875700fa167c5728ae70f2a150c45688cb0ac611e457091ff0c162ba2a44c52515c5521ea37875728e21c441ad947b28ce26a4a3e87bb26e65234a4394891892522ca2e548d8cba198c1628276a91706c432e86630d8a1d0413b8cb70a1202bc0448ead070a3a9aa43c75728e21c441ad947b28ce26a4a3e87bb26e6521ca44c6411cb9521e3ab946f28e21c441ad947b28ce26a4a3e87bb0b0e1a742e6865d023a31443bc94870b3e312c2a19489188a486e37b8479243552263ab91ff0c163132a43c11d136e5216362807ca8fb1ed4a3e547f9d9e157c76b547d8c8218f476b49c99cba192473c49a98e2251c437087570f7251d4a37875728e21edc9b987b90e2251eca33841908061b8432e8a27259651e4a3e947f0e860c1c1ae89a9121226d44e485fb13b22794a41c11d08f239c24e4c9c7002600440d689f303123a8c72d81c51c2926a63ab87b907721d944e489b7113a26a41b6877b084e245c44f8887071604744f4548183123afaa3fc95512a22422a3eca0113fe2422a3dc71128c951e632e8661090d5196034807301da5192a3bc8ef1029519ea349466a8e351c41ad547586c60b2c3a154718dc251c4a3a87ed1ab951d637487630c1e172c69f5471a88a51c46ae54738c1e34faa38ca0b141a183c69f93930c3a2e1aa37c7570e221f7aa27c03b289d51b63b2865f0cc60ec41d9844b053551ae77b8e7f070a3cfaa34c06900d6092aa31c175025951267bc8edf036e07249478ebf1cfe018c093435b9a920d6ca24545ba8b638b40e28e7aa8b707240e68e10a8af3b943348f2ca8a3515c0bc806904954a3e7bc81b728a10d6ea31830706b6516c3ab87110fbe51ac8e3928f13f627e437087650cbe198c3ab86c501da142403e80af1d16021c1d8932d054251a2a35c9fb060e27e437086eb0cbe198c3a186c50d861ed4076890928d60a741a14239902e08e2a31d2cb0e2251b44fd9462a8db27e4039946586ca32daa31d46528b60d6c4fc86eb0eca197c331871128d6518ca37829b28d951be8e3835b28b61d9415f946d875e51a2a31c17d00fa0b1ca31546b93f2197c33187571ece1eec1658909053651a632f8d47182e325c218827f1e01519e3ab945716061eeaa32c35b0e220d7437086eb0cba0c649128342a8c70b0c18c545f81da14fa1adc9ad06b64b2e3ab92caa8b318ac5ce5393833a066492652d78c62364a4d6c6e10dd21d8c0258049009e16142908a670c5628f21adc7570e221f7c3f484190dc21bac32e865f0cc626b422c845706b61eeca2f827706ba397c18c850901da14fc057807d010e167c49d435b8cba198c1d283cb04ee4b5c1ad89f912114b5e37086eb06320d1401c80e1121126b632e866328b226b4653c2c304ed26b64d694590eae1c443ef87e908321bac18c803928ae00e437087570a1203b429f8909015e1d0c9c9945301123a2c11049ada8b2109ca2d875708061d9432f8663058e24443a08a27194e112c07989ac95171fa496e92d6935b0ee432e8909151626f44b089ad0ef60db448b889f110e0e2c08e8a52a8b31d5c38887df0fd21064375865d0cc6471ca2f827728b2518601c8a8ca8bf1b148e3545d9d8e3b041c28e5ca8b7106466054598eae1eec370865f28b232dc28480ed0a7e01f4057859f018624eaa2cc65f0cc61d5c488835d06ca115403e8e8b273d515ea2593c8a8ab0d743a1545385960f3aa28cebf1ef207240e68e7f1c62513e081944d81124932a25c07301de03a465b5449a88a3532a23c7570fbd511637087eca8871e0c3f3472f8e5e1fd2942c4c32509510636b86df068d50fe38691c2a50b0afc942543d88c2121aa1dc8b111b915ee2bd8768a8730af414e54378d221edaa1ac24f04e550ce07591f4a8630dc41d8542f86ee0ba41fc52a98d364aa434a542d8cfe0b148e1542b82ee)) (q (ReplayFast.packedGroup 6 0x2be628f8b170bea359228fc5e10bb2177457c451d8a3a147c379483b8ac220eaa5cc573026552de26186911edd52d633a9224a6af00d40ae804309724d5aa59c10922b952c601280cca95f05dc09451db80ea476aa54c29b2947008c0645457854a0934134544585960b0c33c423981be08e2198c091066203328f1c0f323c54f4619a829b004603329d7c037096a20629ccc085017516d62da8f89036a3e429cac78304ed00163888757000a1f82577caef039606d470a538b862e0c7407580aea70f22e447f52338c7e3dda843c08f24993ae606b93949cdb012c026939e9bd723647728f27070e39a265dd21305392c760ab80f702612c6e3b2821504220eda577ceaf03663882546c03d00720c72541c0db13cf020c052495b8cba198c9cc490782ee16ba46fc1730495236646c8e6d0702398246cc383070a3b9a42fd38704d520be01b80351dd5207e40f81c7036a396a40fce6d03623aba341c833275d19ae01980371ce10d6e1ad8e21038a39b21adc1c706b5165600c8061015d0dfe04380cc86b7072c7084357908604ca002c00506b61d5c388864b0fbd098e76781b11d690016a2b8357292a0d6c31a84190cba19843ab871105de1f4c3ef92ab0bf21224a319087163a1e6c3db82cb0b2a51940028e791cc239c40b384b504c6396c3358e11036620bc1bf8e5903ce2434737466b860e02bc732808701be0ab4719804103ca08e2131c7570f6e1bac9d68a8c800b51940af800504c607140d88e2b275a3ae2131c2cb05de098c75c866b1e3e0c1c715882f06fe3a6c0f3890d1eb119ae06f885e86ff036c041881e84c74eb471580db10bd00160af865d0cc212242e6949505de098c1bf8eeb1c32157c54180db11b2071496780050d050dfe2e6826308060dfc46f426382be5194a4a94630cba19842449087060e4eb41318f171d6a037c0d8885e84c719742af82631a3a32ec57281891d4d098e0af84b50abe2a0c636866b19f2279c69088dd04c6097c08b84711032201c069807f015d19ae2af8b1b12b62b2457c8b170cd6098c577437f82be1974330848906fe157c71280db038a217e11d890710bd0dfe0af949528c619743308489210e19546248cf913ce348468e8cbb15ca097c1bf81170dee1f1c26a8189038a3894a228a8308e234a446e88070e2a0b64629c90b11420f8a577c4d502be12d4541868311ba03e407e88190b76036c91948df8cbe237c629811d15dd237e32f8d228b2b3b5c32e866109123b3c25a879b28c639740b1855f0b2a237c483c90710012c761ab835b28c61974330875725561224a2b949529322c747608ed71dbe3b3c72e86690f4a157c6e44b1d86ae52aca4c871106b6518c32e86610eae4aac24494950dc2197c331852b28ea1d0c25283d7060e0d740aa816f05362c7473c8e7f1cc239c473a8e630f4a19a43428e04963b1d8c2be865f27a22c740e28e2b1c52386c2b78dea963b197432f8b1d29463bc47b0938b0cd22ceaa51c65f2946157ca548f050ae637ae34287a51bd52c7632e865f163a2c6c34f8b1ea7a33ddc77b8ea11ed238c478884b50abe0a949e854ad80e601c41eb54ab80f201ec1eb54a99cea157c7af54a782da52961098240a94739642af8e92a89701a4a2554a19cde157c7a9549f8b663a72a4ec1730259524e1ef948183b2214c451435786ae515e1ad87570e22121e32787de86af0d6c32e86610eae1c4417784870fbe4aac2448f2d28ae52347728741006e3b1c32f86611e2614ac32580df055a14ec1ab8f35094a21f40b384b51e5e011c40b54578cba1d5c1ad92ab0cc21c4424484870dc2197c3318f3f0f7214ac3a194810a760c0c1b1835d094a515c14d8f2f1c0a1a1477d5483820604aaa40c7570fbe192c4d44903824e018ca27482f836620ba243c903090e0d6c20c865d0cc21d5c38887a70fbe4aac3dc85f909125204095810315e235446628d3f1a0634940c484791d6952063d3865d0cc212245788d5118aa340ca418d249207121c1ad84190cba19843ab87111dbe1f7c95585f909123da44818e7f18da51ac1868e31038a48c65708ae508f22bb2636cc4918a211e462249038eae1ee49b9812b1352040c5788cc5290234fa441c827017520be06d808303c6207e052881f0465121e266948d06b618d4375865d0cbe1d5c38882ef0fa61f7c955947918da1b1c039807705460afc164812d0c960c6424380af00fe022404388831cca398c72d8e33008a07a4417488382ca48c406f835711062204481885f100208ec3d481b11d7148c678f8eab0f5206c45784c6d8eae192c3dd44879dae3974a2e87a928fe31b21adc65d0cbe1c441ad879b090e524c918949d293e3b1c76f94a10d8e133c3d48ed6a94301dc09694930e220d6c2439231293a527c76f948d28ba313aa4fc79b0cba197c33194692896092c03c807702e609dc363946b189d5276243835b0cba197ca4dcd470d3e3512a28c4c528f148c6a49871128a20d6c3cd949924623b7aa4cc65d0cbe525e16586c700f20f5a918c79b0dc21e94a3a92311dad525632e8663194d524ea49848706b61b8432e865f0e222bac6a28d470d3e525471883070e8552560e281b31cfe3afc9b990811351524e1ad879b0cba197ca4984cd0d8d524e3ab87110fbe1c44375948d05920c6403b807b0cba121ca3c850915d6) (q (ReplayFast.packedGroup 6 0x72c7c7559baabe069aaccd38b01120c72acbc8ad11e54fe69fc8670ab2b03ac0595593858e0f52a8ac43f2a295646a1684c9090549460129250a5df4bbc1fd467d8f021abc34c86790cfa12f4230870b090535e603a8079048123f66bc88fd039207347c9558fa13a443c0dc8fdc893f013c24f802cab1b0af414d558b81da37c2ac4c17102993cee07782409e6f3cec79b88aca31343742ba9188ab0f462c84e855f230d561618d94d70681560e18d94d7265956060258049044d48d66fd8daf0c3e37b2347c34322b60d2a2abd21922ba1612235c3772aba1002232c7090f0650b401f865d0ed24ed423584650de6155cac083af286a1a3c91a55818f061c24a22827307ae48d40a0868f076d1326a16807b0992560288fd11f053556061398678aaff50744958400a85b19fca168272926b0dc49a9854d0346154c49a8291005955f61b88441080124e6172844508011b5626a86d512164a7c4738938aaf702240585423833e508a6b5c10102992fbe26f870525292c7e58f8d6b01462fbaabcc4df0b8d55de2e285c70aaa55d6275802caae70a5412c55718aa613a42e1556f8a6a14f49d645318a6e14c2ab6c7072ad70b7c18b5569aaba4f62629c7c918a5559e34f84f0aacb1c9c16d835d0e0e0d0c9128316aac70b7ca00556185b61c1c3794247848e4f0426184a2a4e31c1c2729270aabf15348f3555d8046009c0d3491f8fca1b7448f4fc9814610447e4555b8ca21efa523c53b148d4bf61b6840725f94fa61b6840527d119be3bd88a1113e287c443866f0f4e0e229f0c6c327c14c8e3e89322a68f1f449a352958fa24a5277ac65f1de950ee25a943a80bb12bc02e4fed8fa23fb2234c04f08d15536385954caaab01c4093553d897254f22dcc0ff0b7111f6258847ca97f0214a5f53dd80d64f72339c4bf0ce532de36c8cb6aa870dbcaaa553582ba550aa5cc1612a694b2602592c88a1714242854495896e1252347c2bf0d1d51d60ae94b89acf17b46b353d181ca4f429ebc70728e94dee15593d6a6ef10149bd465b88264dda22fc65b08bd550626195408a2f130c28b53b1858a4ec2a68c0e129a1534e0b594d2a98b1944a62537d854a4df2a25c6d92895519636c9464950706cc54153d589864f52490c71712414dbe20c936ea67f17cc99f430585820c12489c15712251a1e3c7868692230aec48848f58f9223d2441c0d906aa220c43c4d77810e35da9f3c2b927cd55660b98126a87b12f4a1e437f81c20dfa95dc44f0e5d1b6e25e92ba8a2712fc289437d8db60df2893c24f224d440625e9100aaaf1ccc063834aaaab0b4c21683dcaaa7110ca005551838a4252997c35d265d553ea728694aa9b1ab428291c2aa9722941f15549899e16ba95ac2c72569224616082728bff17fc448839caa8f03b40595545899616aaaa1c57301fe04d2812c7810cf10cc607280cd06624092aa0c691094954fe2cc8582a71303e40b181bd271154f615b8169102d54ee0758df0aa73039494855378dce1bc42905535870a0492a99c0f1049553be07694eeaa5f1944a9755318dae1b9c18b4b3185e22afa231c46309052c5e5908b2f162e1794598552f81e22c0a8f1c2c923c51a3604b80950de5145e3468517094954b6073853e89b71c9426d952b8e0a1bcaa94c9272a4f068401652c982da4b22a1dd43b08f5549626984f4aa471dfc9555521a5320dac989551f8b0610742be551d8cc2197c3b1857d2a3712fc2525519aa322ed45d1861f177d5466a8c8d9b0c4e3772a8cc62d0c46368a1a4c17304810d061a486e70681510e3849442aa2f10ec05c90028a171f3c28580892072022aa8ac37124cd544e0719228aa231d6c1d8550b81d237c604491f49643542c2e785d50ba62c826dccb2f1b7217cc6f8550f9ace2c642f78afe9acf17d42f98d66aa1b1d643db550baa162cdc2ec8b18aa1717842ed8dc4aa1305bc1d3814aaa0f206446e8592aa0b16cc5925503a9c204c2a60c4a32982129a9dac1112769540603b8073049553fe17f86f2a9fb01dc0398240a9f7093414054f9a77a02ba009c01b002605dc265807ca9ef130403e54f5897e146425153a381da4e8aa79c17d299d53c6326817b0b5d53be28493ac863f0e4c3cd83c4862b0c5436f831ea8cf4f3424b447d8abe11749dc946708f953b60bd8afc8d1f1a3c393829aa9d700848fa543ba8761642053c1b9014d53a626184a6a87f09cca1f8276a9cf03a405754e588c212f424140a78106029a2dcc15903c616e409954e3859601f2a70c89b1089537e15e83cea683082c9a054dd81aa02f2a6dc6b90e021d0aa6cd3db0299535e04380e1015d535622e85750925534e080821d02990e8e1d18768a9a34e84222837e931b0b148fd498b931a262c03e54cf85960f5aa66c08912494f0e02393c2a997004c00d807ca993094c1bd54c78022006403e4683a59e1a0aa62c4cb01e214fa02ec04708ba0172a61c1ef28f953063958696a79f057c9e7408b811602343795435857250d290fc3ad243d52fe0fb8325017552f60fb938c892b11743428494a977086c94852b382e24d02559cab3156a189455c4d7781c247d257ec03901d201f228ac5150a361bca57cc4af08ba124c23d88af116d268e232848890e721cc9598d770bca17a46b2487393464aca28fc8730a3e2be42f985ef15f9) (ReplayFast.packedGroup 6 0x493493c8c1724be545ab52c5fb0fc959d605184790df25a92af7c7870f8a195cb47876f13f227ec57595ef189e0474203836d2d5233fc2f88479257e34b42a69675182e10c448b88a1113e287c45991ad0f4a15aab54c4df0bf647fcb53c7590b8557be1ec841b2bdd5a9646284fcabdf2f8c1698aeb08165a3c3b78c4f023a0db48af8265071e33fc442903d23a257bab51cd4d0ea23302b4dc78b257d4cdeb4d84032d1e1dbc5758d391a8a1c0c32e8783266e330420c96a117c6313c696811d0a86162c8ff929319fe173405186ff0ace234446a88c509e621540ee818126a6305c16882f785ee096c33f846f09f94cdeb4787830cba1c0c57589fb13f2100c3e583d922763534b5185cd0bf6313c20d811d266e305cab085bd2ce94cde1b6876f0862245c44f88b3110e0e2c1c787a904b64cdc2b556a3a5265a3ab50c54d26715a7e34681a4ad375a6c6a252bf8ede150c2c588ad257d206e37b84d50cae1f143b7871d05aa206c40887a511e646b2b4ec36d080a4fa4132866ea7fb11e49fe91acad374794b4756998e3a1c5460b96411a8d5a5e38187e4ad2b4744479568fad1e352ab49c1f320915a463568742a49f1c7c2698810921f1034487924e8887110c660568f8fee390689d8d4c8f3f103c575479d8a8a1dbc1b686cf023a1e743cf85672c160e2a367c545023a1dbc1b68189080e22fc2dd86d30d9e39041f1568d818e089ab45c60923715a26373831aad0f1c1c18c56858ece57c427485caad0707d40ec4481890211b2abad5712aea170ab40c707063557e632c95f8acff0feca4190a4975f18845d7567daa2a50bc14d567b85aa0f8a45fc36d0ede2394475880f1166221c94f856707160f8c3d186d1117d59e626f91aea7a30aec9e844c98992592403e56778a9a4722b3ac0050e221f3c16d872706ba57ac995874309d213ac266945f0a7e57c418c80e70ed252d41a255f186e657c2893c35d224d59ce37283d2ace302c4abd808d0b9159be0cf8194a40f1fc490387ecacdb1c0c3ef490fa52e243ab35c58509823dbab1ec75b0fc52cde2f88b36aa9f477c8d74fe381463d24b1e8fe29ad705ac6b553f78e424fda8e7c44b239d4fde356954f23854ca637b84790e061f2c393835d26560b6c26893bf0636096c04d93f7265159a63178dd6accf112cab2566585b61c1c1ae9582a3d317ec8f45459833e24e296bc4df033e17ec2e34e77a90639da6cecd9d0c5e51626ced2d7175d2e765ce96650c6218a46ce56659be6189c6d25663844e088c04780cc973b2f0c5db8625173949e63939278aac31c9cab056618986160ab2fc37f0441597615d8366acb7068c0d0924c889f113c3f85635ac6a1002b2cc3f10de5595e82690e703d6453ab2ac4c50915594e20c9562abc31a34af0565183a23e9a954c49f2551593e581817b00ea16bab26c41925e13bd677a80910a41554e16f9552a7db1e349f6532b8e2200149955647898e122a8ecd1d92a49206e26a85d70a8a195c37b84792c8e206ab25c7830e1219fab24c03f007a19fa941d4ab250557561b58f368d1f150caea42918d1e0a4492a56479166158ab22c5ef0be62c12b21c1470aa2044ab20c6ad278158fe393845aaafb0dc4220957d033622740cb924cac7b022c058563b8dd21da2b0cc36f0eea5862b1cc441283d541e25c9506ac6f067ca10563585be1092b19c1890b7558c63ba87c32c5f150caeb562d8da21d3c1ee56198a865862b15c18b03062ccab14c5992721589e21283fcac4b1d642e4562383723f0ab10c4792a49587e08e89beac3b067cabe54a1a9423d62b0dc75b0f7923a637d871f11d158663cc86c8ac2f06248685615809a013c34d56138de20c62b08c28110db21b442150d18a8a4342b07c033006e15a2aebc6592bad4c36038930c820f041c095560d89ca171ab05c8d3111558262259342ac0f4a7449056058df219b2b01c5632c03234c45f55ff8312579cafec8a507c157ee2a68768abf31c5c40855f78b3605faafad2752b0d57ce0158481285957c61ba802cabdf06041f1531d8a864c72af6d525118e222aaf5c73309ca1bcaaf4c0890359579e0c49586abcb0a5c1d95143a28607148505491a4ea4744a4855e3841e0902af0d3b503594d36ac3934d03b9552eaa59586abbf06c488755dd913e16ec36792e2abb7443ca41909cab0b15140c49584abb306245df5585ab6e561a893c2db2b0a560c8938316abaf1e5497155d58b16159aadbc7c911ca23ac971929f0da20f92ad2c4c70905561e2eb95a4a30b4614adb9586aba715142ed90d189ae16ea819d033040a4342ae8c02500520692900c70524014fe62eb93f8ab9f07cc89c55cda95a47f2ae5c88b10a60772ae4c07700e20d9aae3c4d309f557168528fe5038a451aae1c6ff121557061638366a05f4334102902eab7f40ac10290c6ab7b0424a8455bb83a2074c8a35185ab0e15742b09184ab7340c410290ceab6b07bc0f99010ab6756ccada55b7a132156c84d55b5a18a081481455b383de07cc80755b1a1e607ec86255afa0a208147fd55ad9efe08147cf55ab837643ca806c1f3201956a6a0e892b07fd569e2b090aaa127424c88481b91fa94fe63bc847927f256962a295a0ab47443c89f81b31fb9458650f88c522c13e6e0e381cb1f35568626a85baab3f022c057559d838e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab42018aeb189e0efc1b5811d07162224442929d111e3bd479b46ad88d61ab48ce8d0e8d5b1ab43678d388d5b5a3c8f28d4505ee119423584470d593cde96f8d468d9f119417b846b0892189c5c1446bad1e1e340d0876f0f3635343e286cf1a72151462783d1077e0dac235840315d6176c08e838b110a4fb479b86570cb21f6c3008d452a9a351a235d68f1a9a1c0c62786cf1a7215143e2876f23ca1f946a285cd0cae4fb447988cb27fa11aa367cd4d0f8a5a3c17b846503421dbc3cd8aeb189e0f441df836b023a1b3c201838b1112221494e888f1eae169469685430b163ccc9f64f5787ce0fac3e88427236a343c3188b83088a59bc60b87db1dea5a446a346cfad1e0bdc6278aeb23ca1b3c6a2819f23d24dbc7ab8cfea07b59cc3f648cd85be0d9a367c70305ee2bac3e889fb13f211940d0876f08b60b9439388cd19fe313c81e8d450cba510c37986cf0b8224aa81ec5f126523d5e8af8be2919b2fbc81e46cf88b64bbc39385c125290bde89d82f68d5b47a460b92df19fe4e1c6a344f3877e0474203909485ef330423281a11a9a1154adb86cf08062bac17b8d390a8a233217bc7cb034257b46a2865d0f061c2494991ff0b9a33fc39382f717c60b6c1ae95eb0d5a3d5c3a142f788160b4c05186ff1142231427982f6abdb1f2c1b7876f0e0657bc67f86f708f217c4aee8be3000a0b6c62795eb077e047468795ed071557762f8840b2cea2282367d5b70f921e343b78aeb0e0657743f295ef0b9a34e43678c4eabbb2bac67f85f123ca351423c9655265219e45f1954701463f82adbd3a91a990f962ed95b72bba0f92b51c2d52a2d5a66399932aad23197cafd55ef89be17ecae9d6a70fbd570e1df9567823a101c1c55387aace4e1c39753fd8ede4ff29fbc01b27ed565e0858152aa631c1c3a15517a52e0f7294dc40d25364a5e94b87d6952b1c843564a91952a1fdc548548f910e0e22a08c0a31f211a3e3b7868ea7ef018c09453d7858e485a980c49d08d94aee2d785808817102caa15277858654c49eb510d8bb61b3a344c027034908de2a68689236908d611a8053046d3d5e6ab85fe917f15342e588bf03293ca6a6b83189deb1e3413f84f10f4e0e7245fc4df0c111ca61a082bf24ed1ab638096908bff133429f43e58312523c1f2446583421e6c4fc89fb192e11943e585ff0d5a2bac62783d1077e047439487f11a9a10e421b8b83182e110ca2c85a51a5a1d6c3b2858b020e426a394c79b08ca17fc5758c4f023a068464b83bf07a21ca484b8419293a520c095812d227244340108071036647d47ec47298f3617fc57581a1192e313c1e883bf023a425ca41812b06f20fea356c6ad1a9a1fac69c8aeb0a8a1f1c0d08c970f1a1dbc3cd8c4f07a20efc1b5811d1e52425c456949d2906221489c910d036a0e2a356cd390a8a1f1c2ff84650342325c3b793010fde100c6a38aeb189e19641df836b023a4fb4442838a8bff33040d08c970fe23534216836f0f921e343b7879b0bfe169469685430b163d5c971889f0d5a2baa2ffc5ff1a7233040d08c970fe23534216836f0ede2bac33c8729236a060445f930a8e53119439485ff1a7233043f88d4d0342325c575867906de1dbc77a88bf913e221c45f4f758f920b4c7ba4ef5a4a61c0c5758679192e48ecaa18ef505aa2f8c3908c1722a20d7405f87430d6614fa929c4df0bf646ba7bac4d32b853bd63818aeb0cf2325c216836f07be48ecaa18181059e0b545f183d3182e5aa48a8835d0dca535c7ba8342919b1c0c0d08c9706de1f243c6876f119a351c356889f25c6195c6a28783252655349fb46ad8cf2068464b842d06de1f243c6876f2c5a1ab2466c6790342325c1b787c90f1a1dbc32c86ad915a221445f45ff8fe235343108d2d0c4a343c66087290a8a068464b836f0f921e343b785ff1a8e149499a8cff0d3a1ab46a286572b2e46b22ffc42d189e1f241b79317113e19643c683bf27d217fc5f1827d04fe305c16d95568e5333040d08c970fe23534216836f08ca2e0c3148d390c5e18c46968d0f0a9a46e48da85fb0d1233fc5758d470e52228444f8a1f110e1cbc6a291e50806068464b876f117f313c1df93588e5f1dbc9294729a5fa313a344c4a1281a52cc2c24679880e313a232cd4b0fe21fdc6a64443833e24aca0541a183421ca466084650882110c5c186291a9911963948cc103422bac2ed85450ede1194696858b189e04742b388cb24ea187c68786790c42353233cc72f282206145c144658e523304b47965317c606845758c4f117e11946a2915f08d733fc312951688cb22fc3c38aeb2d1e27e44fd87291982313c08e965306e206842ed85450b621f2c3b7879b0f061c247f6840108ca11ac78c827d286a0a54b4c86790cfe351c34e846f0d1223342b448bf8e525a8a3c4c68d03591ca60d085450f8e5a3c3e589fb15d6313c0c4811d0bb6101c36788bf0f0e1e243c595d32bce16ec6a68d471a5a343c67f84d10e5e197c39484a125761c3c77a86f28e5f574c3978d0eaa2f149468754e78112539a466c8cd11fd4cde13293331d1e0e3a720cfe90b01068699b8e411a7257bcb478cc10342594c002927108824b5e687863117050686b47870315d627ec4fc87cb17c6313c08e915f19fe4b5c26f85fb17065a942928d0f0b8e068c0d0948307d6) (ReplayFast.packedGroup 6 0x49e2901c7cf24054f760e295baa6ab1c2caf953338f9e57aa900c7cf24014cae06c94bea40f018c9ee51df8ef24d528d6c7cb2655461e375957c994f1de48d64bf586e655ca491c6f92665094e1298ca68d671ddca9043e58e0a1d0a17bd13b05ee2fd4207818707ca59143b78d070df61f5c49788870d663162446c6f72c410bde89d82f68f5b17e43d691df2ba51eb636b87ec85ef0f943b781870f1a2fd48c382f70b1e179c6af8d072b06316408e86b31116223446989230ad61eb423784790d3a48b46aa5187830e2fd490383e52b86357c2f885f9252655c4244918708f23552aeec40718b1570e1f281871a0d461e3cd83932b060f448c35207a276061c3c68d43240e31625adc42b16b556862148b52ab0b1b942e15583877e316294fc4cb0a7d0f9689d958307ca061c6af81872d52350a903c7c9221a2bd21f2c7c907ca1e348868bf5830e2bd21f2d583253e481c1f28c4d2d52315a1f2c78d06de4a7c56383e5085211445fa529f830e3162903c3d90726481a368c8e511d64b8c94f86d107c5560e3fe853503414a6e37e929aaa9b173c2f38ae8aa8735042ed8af2a91f15142a18ddca8ab179468253fda7fa17cc2f78ae0a887179c2f18ae0a7fb34142f88af2a77f1c24b24538780e214fa97bc07525ed4d96abd80b109d60f4a994c0c723ad476626991d8a64b4b8c985c6571aa948ee1df8bf488d71c1cab082db1cbe0d7479e874308d64efa893c0f726c935a6686860f1a1d316e230848496031a74565c7070e4e5152485c6092c1923d637d86f51601233e39293248f3b195c37b86788ed706049cd46798f921c7416a890a89e7523c44f43e583120f921c5c7cb2d31061e1c587f7030e3504216878d06de2bcc6b48d2707cb1f243b7854507c9061e1c587fb0fee352c29587f707161fec6a581871a2e193c21687f707162bcc33c879d03020654205c62b1a69061e3fb838b0ff6352c3f483d9072613cc22b8b890a6a0e2c3fb8af30306061c1c9840b0e0e449c60d867911e913ce21681870fee0e2c57987fb1a9614d42058d270cf21e740c087070f360e4c3b5923b059e0b5462b83d1183613cc1ae903b0636535c110476b8ed62bca40dc45504491e76985876b880e315a33cc7f70716349c44f88870cf1102e3fb838b15e62f9c693840b113e221c3fb838b0cf31acc62b466f809604fc523439f85b6560a1c5c187085a1e341b7838b0ff60e7c33c8aea873f420c38187e50bf20e7c624840715c90e7e38187e10ed61f942e691e507b20e7c2038bd915d22bb4570932910362b0a1cfcac7188a5614626438b8ff60e2c17b8d1e87171c0c1c581870fca1e6c1c983d123ca10b43f4836f07b2420c2fc839f18922f744678cf91a420efc1ef910b0dee19bc8be825b08aa0b6cacc439f830e1c0c3f285f921060e2c3f0876b0b9a1e6c1c983d123ca10b43f4836f0f920f641cf83bf22fa1154565879d157e2bb49948ae095972f8469d932919f90e7e5e88c51188a4ca41cf438b830e1f843b587e523ca1fec1b795430716313c5638c49210617e4565438b913e221c1df8c5b07162bb408e8d209597550c44f82ef1595247e2fc891e9e6f18bc6ed4eff85b61c9c1ae83429ad335040c48af2873b1c9c1a24187873a061c3fb8d26919f2b940c48d1c873b061c3fd839d0ed659b44678bd38bf2347a1cec7fb030e0e74467cd1f030e3474312852b1a11223e0c487538bbe56821cec7fb030e100c216878d06de1d4c3888c491a3e27a44f283bf0bf24a4c3ef95711a421d643ad91f91a1218c45be8c632ba6479c0c091d50de233e41ef86f7113e19bc77f825b073a09f412c4753911e15043a687fb030e2f7468f85f923f24a4c68487531891223e3fd818708061e341b787c917ba347caa185f9113e4a4c97186571a411d4e38d818708060dbcaa18c5b11423dd46b4862b2abe36d20c3c18707b2107a367c6f709a64fd20c3cbd308063cdc2958186873f31345638bf5188a062416a954a830f1b3c177879b07260f443b7842d0f1a0dbc3e488cf077e31e42b693870d662214446888f23a20e7c1ce930b247658b448b92fd008603fc13e8189030e0b3c16b8753170227c460a854710061c9c1ae8345100a21e41a18215107e4ff4a619130a7fb0a9c1a8538795d2489e3128ae298f331e47abcd0d0c42342a467cc4d0c4a311a367c7030bf21f7c3ad957125261e6c1c983d10ede10b43c6836f0d9e557c8d7819509121bc40c083df1142227c50f88871dfe233c1df86b307120e744aa895115c6096c13e863104b2475455848cf8ede2b1c6288c4518da17c48d687a7230d1b3e949842d0d9e4c2c0c08c628d9f1dbc3c6836f0f92227c4438eff1eae233c35986ce9eaf2b9c3598c4a9e6f0f6420d4ef58942161263cc62518bb18ac6954c5b84ca1be43374bd38ff60bda59dc5db2c2d2b2e3b7878d110e1acc216836f0f922b2c971854517a631e4aee8c5a9597195c3688c792bfe3172467c76f085a1e341b787c9113e2b2c1df839d04fa233c3b785430b16575c97187ad0cae1a744cd8b3a9597227c3678aca98c717142e38759244d1b3e2a192e30cae18ac63146b38ede0dbcae146ad85b60d1224dc6dd0dca1d0a235c2c5148d1196359872109361a52223c65708f2580a0d0c1a1192e0bde23284270ede0bdc2358447182e)) (q (ReplayFast.packedGroup 6 0x3c6415e889d0a5e14a403e4715829254fc2cc91c90eb2153c3db91fb0a5a5502114c7ef2a2a08a43e98e5f084913263fb8a0a84533c64220927b057a08a403583d6845325443f78451142e110493d8371113a3c6415e822903021fbc22889e5029213242cc91c90a824d0c00b806f2a7e1294291848d04fa28144ec87150f1e49743ff8752899301a49e48a11136a594c3bf84c913fe26541328e370fd6285a4f2c44106e2502c4f944c980d601a400a8709099124fe3fd81a114a51fbe2208f1924f60af403583d7088250dcab184032ca60b7c00a8f1924f60af414d87ef045206041b8940b0fa227cc4f28951142e26d450894772cfe1d6449f89ff0e1a592249fc93f005e02744ec8713241e27d2b3fc44102923c6493d82bd120a4ce43d9857ea86f11040a48f1924f650dc4f28951088226d408e899508220dc4a0589f30bb61094b6d967ea86f01a400a82bd053650dcb6c56db8882052403483712816180c30385230c9e598ab6cc6b12db150de3bf93c90b3250dca9f56d9a66a598a114c069002a3c64220927b057a0dc40a489390536088c9e4822300d2004411480cd094219442c154858d865212b6bc75904bd5b56325966caaef153412f522b8efe48aa7c0d2f526512636ab891d52aed1a5635886948a9300f44c64547823a17c4b69425f8096013c2c2409d823a5aec499885303ba027405081d9125e22cc4988a1f0eea1bec23c95f323be4b542b582b10972097c2a3854902ce3e02b69c7eb21595b464f289e900f95b3e05780b30e0e022a98dc101263553de02794f6ad9b1c443f34237a31e3fac0e890ac845b1534272822d046d5b2ea5693c8a32b4654852855f23352fd621696188ceb2fd433a8696ad930474858563b838a3f7a6abcd570a7d4bd625f84a6a47f0db43bb95168e8b1e5491f46cb8f9e58ec2e546c9880e062497a44fd8e9a1d143a5874f0d9113de27e86cb09ed5b1e32f865d0d8d5b1637b87730bba1f5a40ec6570dee134c40e530381e24f22279c36d260610243bb84f2ad870b1413a56c186ee0ba42005139a09245040f590e09fb33f6484b81c5227148fe38b923ead7f13a423656bd8efa04741c7536d8256520c9b656bb8bea1bec94c56b9811200b2afdc7cf2bf55ade111808f044d5ad66a1860d1a314b4e96e92d2a3270e3464f50a3a14615848c956178cae585a336ccc705ee327223bc4770d4a19b2b59c5ed162d5ac61fa941cad5f130c25253f18dee329c2f193f0a65f1c1c99756ad83060f8ab55c54524350bce1798be8ad4f1d0c079853e922b1d642cd8914ad4b039419a965caa270834a8951438c36368a116c72b09423bd410b852083b708b405081da9fc3450c7f0569982da15fab48c431086e321ab47c7f7171159d62c781a0ac43134c3ce53f1a7e25882b39c5ef267e59d44984c0b83524eb416f831a980b30142168c0aac5b03ac9d6561788f21bdc2f191d8abff178c2a195feac071d642c255ff8b12158a474c5f511d157ce2f78ca713a61f5aaf7c727240157b626f85caabb71cf437955c3893a1612addc70524f147062fb91c0aa87349c57285e11a3951deaa185f30bb22ba2354d4770d51560e0479222aae7130425352a3811e069233bc7010d72536c791867725461ee2a71c4cd29c54fb62729328a7170b8c99953758046009c0d652bf818e13948ea849d23ad49ce04080baa4931da49da85bf035947a61819434a1cb4f6c0a54f338e063c963bf87de9d1f0c1ca9d4e6786f21002091c837024537de7dd81d320e5222e01280232b21222623c8df6871b548466495731abe34a4444888b2b0631641b5838d23d2341a1c6caf50ede1c0c08e84ef0fc21d6c3c192731aaa457c5f482df2716096c1c68e8f23bd222e4458af51a52350c2ed88892a4233243cd839307a2560c62c917f023a1044aed909d17d206049ba488b95ea34a46a185db0f8e1e343cd8393111634dc2c583d12b0631641b5811d257e399c9b98f32911734a457a888b1cd7047462c488b9a86222c694854515ea176c3e388890ede55cc6af952119921e6c1c983d12b0631641b5841117d21c4416f8e6b27da2214465838d0ace096c2c790e5063a353407585fd275a4dba735ca1b142e195c7338d550256520c08287832645222e6948d430a8a1f1c444876f0f360e4c44588cb2b060f4462c8f2527d9222e694854515ea176c444876f2ae6357c2b385690b1e35342fe8d0708f2570a444cd290ede2bd4ab98d5f2a4233243e8878d0f360e4c20183d12b0631641b5811d26b222144448d430f8e176c2a288ad2b76195473387db020d22262018d292a423324ab98d5f18b21dbc57a958306d64d6444588d310a62224462811d08322fa47358d070be2028c0ee868f030234dc8da8d19249235342fc81949cd755cc6af85fb1cd647043ac91fe9cd755cc6af85fb080634a462c876f15ea560c1b59359110a04741c9879b07a20604a4195db1cce39ac2f393ed1a9a150caaf8d36abd700840388128abab09fc6ac55c3a3ca3552ab9d57315e956ee3c6879b07260f44ac195d518b155f603c824aaae755f4ab985f31a5155ce62c841506d6560c3b685351a0e1becab987d6aafb1ff46a65573925e221c9ac8d28aa430bdc0c38d28a6a3177c9a84f298e4e0b6c1ae8f29068952fe2048c58a4ef0d8c93b52798fa2) (q (ReplayFast.packedGroup 6 0x240c50c83cd12121ed462c8a4701da03c41328d4d28d619247784a1985e60e4448186c328f200145f48a151432285c50d865d1aaa198c3ab890104ea1e6c1c987bb239a05c49648c59290a099406985391dd63b947608d0708ea3b8c81a51cd85e61a740028be90cba35543b283b1273e109cb57843f19923164491969527d1240e1c886c30d3a19746aa82f3000a2fa437c8a1714361d5c36c87e108063164481948512125bb28c3d4c723e9396e2678e0887430e8472ac1c50366396a704c2c92d8d359e32e86632c3d34f69e4824b02da091403b946c87230e449d596f505e6001432e86631aba35541c893ab2d862fa437c8a170eca1b643ab94370fbe0b2c15f83af084e31641328ee52d3a1ea46648ef1230e192c5818af5171635341178ec08dc708bc5c543918722197c32e8d552dce0bcc0028be90db21d5c3f096352d690e46164943685e71b8c17982cb286e0e442018d5f0cba355437a8a1714360bcc3718e09079a52143da8c59120614f4a328539239a359c5f44903869a0d941b08be9183a099449182d11ca90e4650b8d5f143619746aa82f30dc6240ca4a83cd290a31641c883651a790e46371890318b20bcc3da8a1714360f34a4294951abe19746aa83b90dd61b6418b853d0a722fa41c88d679ace4c62481c2f329321b8a179cd5f05e61b8c704865d1aaa2fa4a4a96b485e7285c48191870dc62bd450b8e0905e639fca258edf289207140d88e3129de3afa481ccc91c1252fc20f8f4e85e70bcc3718e09292a3bdc32e8d5518b209945f490811d7e00ec8c38b8b289640ec76f81e31d410bce20f8e090dd61d947a782f312060ffc18ecd5f297e3322179ce090dc6525477b8f4f0dd61b64718831d05e557ce37a95f2adc31b64b7056eb9cbe2682a35ce171d8a0bc4760544d9d0238e40f58ea29cdb0afc14d46e3942e5bbc371946b2dd639b470486eb0db2316420f8425230e0c645c596f320765174b7b91f302125132b7bcaf5045e35340d881b7030a079473d8d431c6617dca6b56f38eca197c33183b1273e0fac21f829b057e3b7c75081e31d7d5bae32e8d552dd6357aa35d6db2dde382481d946b18b10e861d08e5ca8d71d04a35521f899e5b1a371c65f0cc65bccb6d80ef02da5bdc15d829b06ba1b8c21093531e93082c12046e3ade65bdc32f866305760a6c1ae96db243e05b40778e6d1c121baca008a1700fa357c3718f4f1e4e52142678f490f523572b7bd6f32db605b43b283af04263ceab7ac07500e65b1ab79ce6d0eca03c4b7a96f3294e0ecab79c6d90dc21d0c266865d0cbe1d5cb7982bf02f61eec36356f59cda1d941d883af02da5bce370865d0db2197c3a184cd01e20afc9f086c6ade33c8477982f11c593b8e15782b31dc539be7748f2b070a39bab77c6e10db2256ca468742addb3a2cb6d53478eae1eea704c7570d3a4d1c3dc8e08add71bac36c831718b234f669e8be88af3197c3308579094d1aa634286a8add33b843348f049c131974704865f2dcd5b8e0b68240a7571b8436c8742a68f1a7437086d9268e1d0a69ec4131a79473650d8a1718b2525437a83b90dd61b6449888c507222fa4a3283191212026c29485331a324eac8e68d06872324bc4438931143e1dcc37a841304ca3bc433883912c8b157c6944d679ace59145915347adc6197cb7396e30cba382632f93471c115b9e6ac869f1ab95b966e7869f1ba55b8e36c8a1b2dc3017cb6e56df845e2bd2b6ed2cb01e62422b6dc7650cbe198c1d88911273d521ea438ec0adb31b2c30356b5ad6a3162b69ce650abe3c5ab5ac2651ded5ace1328be8ad5f0afc482567f8cbe1984b57567d9b6e36fe6c7861f1b7d58d632e86630606587e1608274aa9b1b84375844b28da08441a3544ba89647f2aa1c241075e084c1d955419de619a47b2553f8a1e033a843c109210d51de3ab87b8a2d70e0c1c2916aa7534ea46a45471ac3e259aa1bc4cd2d8d502e57a8e6b1a514d1e6ac869f1aa949ee5a08b3d0d3e2cfa78cc5992691136e36f86e70e85127e22084db1e3249ec15e814907ae127c9a353a98342371a9d3c7fb1139281650295b71a914d1e0be8179268e089c28c8582940b28146ad87f91ab928169d493a6913b068468f449f84520dc4220889d24f63c640a4817d140a066c0cb849ea68f01e40be8e98a56f03bcae0523d8996291c2d74e4189964ada6dec4bf00f92816220927b02ea05f41148f19057a0dc444e814908022814b2182eb093d2c5eb598b21162e179c6de47538342352224fc295093e390238ad0ad2346157c8d044db888208a41b8813d24f63c6415e871506e21104a0584db2ca638dc09e812d0ea6180c907923d15d6313c08e96d2a6871fe4579523d86e21104a05875309b6594c91e925d8ff2350291ec60f0ea5483e69387f91a3d38dea3b954294a716a457287ffa8e2347a2d4d54d15d6176c69c44db9e320dc4220889d0452461c2d4877f1fda1f4409e927b057a1c543a9940b1e66180426d8d690fdf189430c8d388b53109411483710882227493d81490b5248f49a387ff0eb21ecc2c047538fde1d4a502c9392d820a6a4fad63507f52796015829509491ffe0cb819b04523c64220927b057a0fc4174849f2cf91fbe22087f08ea708a4220927b06e204f478c82bd28161c546a696b5088249ec1b8813d0452) (ReplayFast.packedGroup 6 0x9340778241207604a40f08e9301ea0e640ad8e4310da04c240ac8150f36382426787a91ec13afea528f5290f30e4c1cc83951d263d4c0b68213029520563d38f688d473b041dc827d025e4e7c1cc82a9008a0f041e38ebf1dd620bc126838105023d0c433886f10f21a8c06b80db01be392c7128f170d4b021c05646a38f36197432f8815095a3b447b486a30d4a32aa768ce0906aa3c5a760c399112a20f44338e43001607bc0984ebf87320aa4022865d0cc60f1c4ad8279291a3c5c1778f6901be0d3c43e886b1c860a1c00086a3102d3ab6040865f0cc2537428785112a363d7a741c4691ebd390e1548399050135467a98cbb8dc22a063fa89038fd6030247fc65f0cc60c8419482a11e09236606b80df1c8513c66a887fb1a890fe615f9436865b13c40f181e51c690bce74681011cc903061798e83065a109c75680c1183a236448186e10dd61d941a18b8b0856332454083f887771b8437588fe81833ab4196842705e630741dd80c091ff0124026834a87771b84375865f23de256c1a140c191b223fc481832d05e61bac32e86d90cbe198c06083951d7e3b9c77e8cbb07753afe75f88d9083d030646c88ff1d7e030420f8f269d7f3ab460e8a1715413ab6481832d084e1bac3b28429086a2e2c6648a1b142e27142004e838f2e39bc9d548d98cc6001432e832d04f21d5c48180c105e626bc1dd87b90d3a3b9477b83950f2e3b821dec7570f721eec0bb948487232464210432d85e6327c1c88c1d077a2364540832c9cdf197c33182bb05392a86550804d0dc21bac22292b9154138ee0428882877b0ef462c4aa18eca3b0245cc0e3069113c674181f71c750ef646c832d15420ef445c84f103021d8c3b2875717162bd40c286cb1a8522e61de818111b20cb437587650802107a1dec6eb0dc22a8479e88d9065a0304179865f077a13c41a183471d6647bc7488e6e89e3111420f43bd8dd61b845508f3d11b20cb406082f30cba197c33188b9207613c41a2829d0f2e01cc03b82a3024e3ab471c8eab1d7e0ef40208425048235646aa82ef1d461a8450a947a89e33a44759833d09e13a4601d86630cc2023c081802c91732a8446c832d05e61b84375865f1d2247bca468343083e0fac45c8ebe9d23236419680c11cde47cc723c3eb083d382eb1595d9157122e634e88b89bf70dbc169951695430e4460e492382f63b4246cc0050cba0cb420180c105e631641b58d55135e2fa43bd86f9238e1a74a0593368f2f197c33186b3857e0a72196c7570db20e4455089231e821f8419643bb98b25acc6aa432d81823c9c9bf8e0b0f2e1b8437486eb0eca195432e86d907760ffc62c832d252a357c6aa8d4315ea1bd42f086b30a8a34a21ddcc5901823c9c179865f0cc60eec1de88d91dfa0a74150833d23d647bc03b8e471e2a37ac6fd8e9127d2049c75753e9810a07dc4414dfb82024fa246cc0c11e4e0efc1de82f30cba198c1cc8e911bf64fa403b816b04ee23626fdc0c11e4e197432f86630cc21d5c080810911b23abca4682771e9e01ec3428f45094a129c2bc8145236a1ef45e68dfb031633ca9f4c14b03c20864109821d1d5e3b2472380d72732209c42b82310252207a9bfc04b009a4dfa67ad3e9082a101c67a53e99686102456f492391fe001462c8be908222bd247fcc591abe105457a48b985e626bc060947690173a2475086851d2d13c67548e8107323ab21c8c2f30cbe198c19082a109e211541c88f0089e30c84179865f0722197c179866306420a84780845b27d20fac17989af0cbe356432e8d5501821d5c3dc869d09e223fc45c880b28722fa44918c58a87319746aa86e90ec600146af8af518b21bd494c85cd0bc217246a153e98dd61d94331866107fe066c0cb8a1b142e00b29bfce9107323bf28f8c07900f60f52761ced31d861a1476f51cd896e12e47b050358cbe198ca1c4f29894a3d7a78fcf5f0cd23bba760c9c51271030606082f30dc21b643a182c7144d329666f8ca52a42374a513c757144e0f42742d47f1cb929eea438ede938b065c0cd924c935f464c6ae439187223072242c7792be50f36b698f1e81831d040604391abaa327a060c3910d860f343da865f05e6198c165829d0cba198429a852b0a7a1214b3f80c1135e485c4e28a7b154209fc64f4aa18cbe356253dc0c1183927167858f052c8a398a4d7c2f30cbe012c4e28aa1135e518413f8a7b1e163a242b98f0681830f3437082cb0dd63cf40608a17148d030633083910d860f3437085350ec60b2c29e86eb1e7a485c32f82f30cc60a741a183450a5659fc3b2875700d63a2c742948d1d823ca481a8457043603049bf50358dd61d94222922907fd3ca637586e106861b643ab841b084a11143ef85f92a313b0636c8f2893931494a6843cd9a9a0f3432f82f30cc60b2c14e86e10dd627243a0834293930e4436187b505961bac370865f05e6198c14e83cd0e820d140738f3d242e3b04a0589c89d8b05bca6595089d8308548f84a199d8a192478f4901999210a464f43cd87221ed432f82f30cc60b2c14e83cf02f235341e6890312023072481c2f3193d240632f95d4879b3c2c3248ec28723197c32e82cb05e61b1c03c83d485e70bcc37086d90722286c50b83cd0e865b748e343cd85e600145f48a17143619746aa866307221d5c48082750d86)))) (q (q (ReplayFast.packedGroup 6 0x29c06d80d51d9e3b5472540a781e6016400692cf0dc2029c05280811c961fb406087eb1ea60e9e19b94ba814f525477587411ed20ac440a803304ca029c0aa817d1ec247343d286aa814f525477580f3058e1d041328f6905622054019865d24ae1e6c7b38e271d9e057c35589630cd5016600692cf1d6a12cc71281b911323c5c053874100b23da2053c8791d9e00349678eb5096638940dc88991e2e05e407c88330dc21ba408f805302c6055c05389e71ec23a4c27782ef09961944a6285790a424adc06392a480b300349678eb5096638940dc88991e2e0b1c43c8ecf02f21bac02c83cf00a6058c0ab80a713ce3d8474984ef05de1944a6283a9074e4adcaab92a49133037412489e680b321e476794951dd61a7402c81791d6a12cc71281b9102a00349678033058e495c1e7879b11320354725804915060014b704a8382f25a9458d8f670ca24a9244cc2b113ce0994355405990f23b3c0bc8eb5096638940dc80f9001a20cc967865d00ae01644f38cb1023e09247a18f172c6a0b1c3a08eeb1ed209944ff866a90f33ad42598e25001a4b3c0af8a8319620bbc1248f431e2e0b1c0798741113112ce75a88151976525477584b310f20ab41588cac8967197c33084ad00ae36f458e8f691da212cc7498c391ebe210c252882d0a1e1464a5e8e4a9b7b03b401c8f61239a21ec2588f6902de3d7c16591fa902b011440a90351e0932ee076800d10664f24328864f1ec24e247b24cb181f2003441981bb023e0e1ca4a8eea944f06f4125864f1ec921e60768eb501f200344198ecf04c6057c08f94951dd60e1c7a188791e2e0b1c3a0830711330d9c5139353083521e60198ecf02be037c75a826303d24a2224cc1792bc50d3607191fc8493197433182ef05e24e5c77540b783c221e40f28e932b7a3ad2006c83f001a40d41d483a507263a4c1a68f52801b003478282491d26055c6588033008a20fc61c881301a603dc44c832101a620fc45b84cb097e13347b08f5f1ed251d42b9868503c202dc24c953f1c95003678282491d26055c6588033008a20fc61c881301a620fc1248c391d263c1443488b71132132c25f84cd1ec23d7c7b4857326f61a14006849691333c141248e9302ae32c40198045107e30e440980f70eca1d7432f875719763d84a3084691ebe4ee4a3a839b03c23d4c43c8f1701be226265dcf0504923a4c0ab8cb10066011441f8c39102623fc0be80f702ae244c09a81e107363d4c43c8f1701be4f7c7674c399d26197c33084ad10f62c747b484b31ebe129425385190ada392c1028912963b0b2c3da943690f712b43b2875d0cbe1d5c7b084b128c23a0a1a6c2071639092661c816f19763d4c1248f1701e60d34712887b1c96087419b80c90042052a1a6c82919763d4c70482491e2e0d3403780f302de30e4ac9804b1e0a21a432e8663060a3bac12682a5050652147b48685097e3d7a43dc82919763d4c70482491e2e0d34256816f1872564c78280450066035493981e102a216747b081631b790d3607982c702de012c762807d03c2084c10e80391d9e392c7128ee124e5092661c816f19763d4c37586e1069a390c1a2821d02a2052c010887b01a6037c0658ecf0a32092432891b29c8732ec7a9887b01a6037406f80d91c4a3b3c72580870426032243dcf05054e382443d83549c1332ec7a9816f18723c141908e091e2e0c94725821d0296008407380c89c1332ec7a982c7121932ee2138cba9b7b32c44094c398dc230e41d38a8195023d4a658c2a7055632b67608f1698730e4c41f8e9302ae03dc09a88ff8ada197c33085710aea3d84ab98f5e90f3078443c8e4b01ca0cdca5d8eb503c622668fe8ece90f307840f58ecf10cf05e479d4333858e197c331829d066624141d4833507263d4c7498e4b04062c7240ac04500863c141d48e928cd7473425980f329ee3d7a1e2c28101de0f141c983991d2605b43358240878b20541e2466b842608447a988ff1c950f1607783b904fa1d943ab895b0e820f143dc954319350f1677583b90eae05ec0b9816d0f7a39c49cf838518710a0615480450cba198c335803b195a21e440a8cb11c863b3c07781731c1236f41e28e93112a226441e88670502000412688191dd60b041828e2501aa392c0248e911c8201f475a8f61097e54d47af4e4390f232c440a8cad0552011432e8663078e225444c88670502000412688191dd6036c1828e249b7b19ac0b5804b10f232c440a803b055203bc70483c523c622547b4886705020a1c12686851dd63d7c1608dbc996305540b2815b1d9e3a4c07786e10fda03043f58ebe905f0114775882f049a49fa43cccad0cd600ec15480450dd21bac32e866307260e641ca8e931ea6012c080931b249a21e40f0821d043202647678e4b1d6a0c140b28ee1273220bc9884cad8cd60ee413e865d0cbe1d5c40a8e431d264e7c1cc87411ed21ee465686a11961390e01d804b02d63b448f18f688cd7256c72183991d2619ac7688ec18e823da2335c95b1c860e6474983951ea63b047678ee11ce23bac1c281610cd60aa4022881911323c5640a83c89dc3035c06d8e4b1c4a087419b808701a60322768c4ad239a12cc2bc8f5e9d83256c72183951ea60e6474980ef294d390e738816105523bac12683850502219c44a83c09c13256c77583851ce2) (ReplayFast.packedGroup 6 0x1ba42878521097e027ca3092c91d9e07cc75688ed0c65027e32f866125e901660418f61000639c43b1865d0cc640ec30181251d2621ec2bf80051c4a010c47f815d00b2298c5938ddf17e6237404f88190546098413a8eea8107000c73887630eca1d5c0bb942b0d96020ca998ece8107000c73881251c4a05dc26585a70ada50ac75a80fd01b616e404141258a12180207ec1b30c02142471240fb81fe23fc09940a782e603a412540a582b2020e81d8e9280b31644b3a8592801b000c738803b03de07cc7498e4b0096421a001c003010638940068ecf04c60724053400d8106389400180e9001a354402c820f047a289c75a4059801a193c6a880030dd21d8c7b281d5037a3d0c75a83eb0b8606a2006c0591e2e00347a980831c4a03a437086eb0cbe198c1258d3d00ee05b414e8e931e0a0d0c1cd8558801b020c71280e900b23c5c0068f2d02c2197c331824503c2083c10982151d6a3a4c72580f911fe04cc421824b1a7a20b403b829d26563c12041c0030372071475a8ecf010602941078244814b0034001805903723ad40e28ecf010602947828f171e5a1b8437587651ea60d0c1d78323072a2ff2052c6e10dd61d9432f8663014a4c14107820d04160d1c1d882a0814b197c331829d120a553412240838006074c7b281c500b7193c767405980060034796865f0cc6016471281c501fa3b3a02cc00d1e5a1b8432f866300b20f147828911150101660018ecf04c6071c7478f42803b198c33080392d71002e15d83351209000e0018eb501f2003479681610016047c4198859003a3b3c02c8f1701be07a41184059801a000c75a80f91e5a0584005811f1072226c02d8f14803b0034796865f0cc603f402c8eeb00063ad407c800d1e5a0584005811f106e208c78b80831c4a0bc400e40839e2e016477580f100063ad407c800d1e5a0584005811f1072226c41b883100b600cc370865d0cbe029455d894715a62b44aa38d7723ea020c12e85091c9601fc28588031eca036456684d9159220642db855d091e117c25d40a580b23bac0018eb501f2003479681610016047c41c889b106e218c02d865f05de09ac9be8f0515a6020c7b483f9063e1e5a041c00d1e5a058434f83c880b3000c75a80f9001a3cb40b0800b023e20e444d805b291a3da43d383c8803b020c06e80a48017000c75a800d1e5a016c0b0811500661d8c3b2875d0cba197c33186610eae0e141c18eeb1e8600f44ad8277291a007413c9225061a3c5c03d8f6905de3c1471280dd008a279c410881727863b447af948b1fe1000e0068f2d00060e14b778eea8007003402c800b00063b3c796865f0cc603ec07ec3c51e0a24446a840fb9dd6389437586d91e2e0c641788aba80b3000c767800b1c4a01640068f2d00b60584019865d0cbe198ca468279244a3da41778f050d0601144098ad30d422b4205bc0f12dc501660068f2d01ba035478b8e4b078a083478283352851002e0018ecf01e253bc7b28df1159200142ae8ad51ec217943288ace800700347968161022a000c06f80db01ae3c5c7128e4b12b600e47478049210e37ac74988ff03de449a001c00d1e5a016c0b0865d0cc6000c11881f51ea601641c283831dd63d0c01e8277003a09e4912830d00e60bbc7828e250016029403f8081249a392c08494bb1d260c84351400b90422094440800a80b70adc1598cac80b300347968161000608c40fa8f5303c208ec32f866300b2208443e80b700b624447828281064254e40f98e4a80b700347758f2d02c23c5c07d805b2b16389202dc03305e202943418991000e016c40940fb8dd61b64002831929de3d9456485e515a902de32e866312b63c5c13c922505de5194782834f06420c949488e4a80b300347968161250e20d41e083c9023e04941c9858f01ee3d84a598e92800700347968e0d0caa216c42e887f00063bac005c00d1e5a256c78b82b302c200cc32e865f0cc61984a468279244a09dc7b482ef1e0a01ec9e1834f1ebe0c9425285191c95000e42d928710b22184419816100660abc1c294b9023e0f241e08003001603f407d878d0ede205c1338269115a1be44798476801b1ba43b186d90eae00347b287df0b8638da006c00d1e2e052c76780b700b21bac36c94ef1c4a0924a4a8319157d0ac607680e71c4a392c12480810149052e02c80f102f21b840a5400d80b21b84079800d016e3b3c0bc814babc62a0205bc059038a072471280a7a9de3d92006c059001a20cc32e8663014e389401c8089060a3a3c7758f43070e02dc767815f023e03d407b924d00963a4a05bc6d91d1e1d5ca7787e7058e05e492b83cf12925b82053c7411ed203cc1638059001a4b3c3ab84b30296392c04080a505de0d9c0538ecf02f247f4713820f04963d843db83bb148e1e9450540a789660034967814b1c96020405282ef01e60b1c6b38eeb06ce0c843a08f690562029c40a883300661b84375815f023e03dc7498ed1102e2064415884324e60ccc05b834a829712cc05387411ed201640068833009252540478eeb056219ac767815f0d06047c17780f501ee4934749806b14ae085c768814b2d4a0c841c9882f1e0919ae0bc820d1e7512ce05380f300b20034419876300a6036c06a811f1d9e392c07a80f702f208340478e93254a032c0a686510a3215f2053c0f300b2)) (q (ReplayFast.packedGroup 6 0x3a0475b8495049a08d434288bb0fea10047598cc310de0304218937a8277198c041865d060a1d0404380130a1e14643b287570ec61b2c005805501a6000c23786e10dd6197c0c982350fea10040c780c101920c8409d96e90cd23c7c24a8ee90d0a22ec661886f085a0a1a09dc519009200e4043924d0ec619745dc86210c1e2ec45e0857d0276148c720835926b908d610e83370191064e001865d0cbe3a1c40593a30cd2527c6fa418f818e021c0248039249a143c28c87650eae1d8c365822b0dc21bac3fa8223080203040a1818f0fd63d520c7c0490072021c92680f50106002c331865d060a01440c787eb1e01063e001845d0cbe1a1424a8cc3116e06347748431085a300a0c6c003006e197432f824d0cd220140c68df4802707bc0418087009200e492686630cba0c1407a93a3078a002c029805701a6000c0c780cd0a1e14640098f0708ba15d4179813280271d8c3b2812f022603d4041805301a6064ca3e8131014a0e6400982c70aea3cba0c9c057108620f44558857032606dc31d82348327000ca6a8eb6831f198c041865d060a021c0248039249a03d43b18765025e044c9d183c5001601541908337032621140c7886f1d523a9c14194fa832703d4041800b0092014c069947d026215b404f819307360e647aa8f2b28ea0b1c0ba8e411eb1064e07a8f011e0e0e5ca3a8efb1e160b1c009418f836e020c19b8321010e02b40248039249a03d400586630cba0c1402b80550006211441f883d10de212c4578857079a0a0c7808efd07b608d40c9818f0ba2173c004847a8507198c32e830500720154069839b07323ba4795824d058e1d040ba828300fa3d7425f86851ea90f36453886f087a0f3477494fb1e0110f677e94fb1dcd0f361ed843c878b020c005805300aa034c7798f0d1d7609340f1814b019a0c8419b8f5b07365844098414b825e014c02b80030a1e14640a58f6d02661174179c8431156124a041c0df11b20f14043808327463c82041c0df078a236402483cd010607bc01c8087249a03d417943cd839206dc732944f1d550bce31d823510ae20f4a3e856d0aea027c78d4083809200e4043924d05e63a3402c8eab036207a43208083279e20cc42c823481073a3402c87650eae1d8c36580490072021c92682f3022a000c2378561079a3c84284864b01064d721d3c0e5074d11de75d81b11cf5117e7b981c91cf10f261e481b7036a3d2a080c04b02010f2675d81cf1d5d0f1606f80db1c390eee0b28f34875f018c12543a98596485a1cac42d01810d3e04088828667143c30c8b9c863f03c412042b1875240d2140c5430ad109d6074817b0481052e7b685751d39000ea28800281f74b1c54540a5814a15bc2b88e96814b3dac2ba8e9a80b705b49a040598096042400e400d9cba3b6c0e98e168007016c0068eb5000650ac738400d801a03ec725805b1eca016431a865f0cc2052c76781b70996029428785111e51029606b81ff271a209c052414b80b6194402c40fb801a1d8c3748049000639c474885c91d6a016c7b280590dc21b643ab86511d9e1fb43ef80c10b6607a43f58f5301f63a4c10e94d3177a16643fb8bba81f7016402d86511d9e01240018e711d223ad40f4800d1eca06dc31a80ff11fe530c41e80a590ae08d202dc00d0eae1d8c7b28059000639c437486d900b6040c75a85c9014a06dc76784871c6d02967b0800d0ec6000c738903b1d260294374805b0206172475a8f650afe5412052c56d0ae6052a02dc003025639c2006c05900b6000c73880fb1d6a50ac11d8e4b014a53bc712800d1d5a20ac96d903b050103ee0018e71207609d40f480a51d2603ec42388e105033a4c47f8f6100b218d432e865f10f6164c3cd87a90f4a3cb4a4b8f6884eb192c02c40a580060294738426b8ec6099e025804f0b01098e024932084c30c9c441425d8996241a124c5090c110406080924c848705cca99423382e6488207ec5092a8d029e36c944680b31ba43b180591eca170c07e8eb50b66029c71281c10c722cba053c0591eca03f475a85b30dd21d8c2e180031ce200ec32f86630cc2029c02480871aee00b400281011d2623fc1198585097e522a119cdd7164a17b46ed40a781fa3ad40018e710dc21ba43b18e4b0466143c29080ed013e15b481d8e93014e15fc75c817704863b3a119c0031ce240ec07e8eb51c9607fc02c8f650b661ba43b185c30cbe198474988ff014e2eb4118c57f0b0a132c25240a781fa000c73880a7044103f6374876300b2170c0018e710dc2040c11d80fd1c4a513c044804b009e21d412f81ad1d26148493688ff25ba298207ec0031ce208ec72580d500b23d9407e80f101e63b3c78b81f30c7607347568829104e4b3c42b82b10466059479640fd800639c407e817709961ba436c80590136143411d8e4b01aa02047b286e10a7e143c29085791d26081405e882710ae08c41258ece846318ec0e68159046503f602c8f65000639c43b18f61046218dcaac903b1d9e15fc0e68b2681070014302405980b2000c738808301fa190476740fd82ee54ca041c0590c7a3d8202cc0831ec208c40018e710ec61d943ab80590b621b2ca778e250476392c07e8077024d08ee0248e90846315b42b7814b813e3d7a07ec65f0cc203f4a8e8d93095614447af40fd816a000c738803b0dc2) (q (ReplayFast.packedGroup 6 0x14ac1cac44d072a0f34317861d14ca46e44de83db078a1494514443d88124a5c1ef43db89ca17ec1ac838b14522584544915f133d0f36226839509ca1ccc549861714f246d48dc83cd0bf60d641c58a2d12ce26fc54d915f13410f362e68181089a2a4c0608aa9078a28b490189a112ce4cfc20b822f1266214ca3881d8878b13bc3044395872a18c430e8a3a872b292430d8a9286b31e0c9df433585b61c4454642f38efa25aa158c24d00fa11344f9896f0c52285a126c44d049a286a131c04d00921bc4372834a849b093413189e10c5627ba142c7030bf23c92141c26912fe18ac4bc42698c5e18c451a4263809e013402585850ece15341db844b04c618a43188a3884c725e43128980849b013c02680490e66475c27295370696112c12689810c1e14ac4c2424d8c5218742958a7e847712f462d4235832e0de449c421f81ce12fc28c94b10949064e19a851d27a21a4c1984191983a063e2198c08831b1f2c95e416ba3720524b3b80c7245d052e3a98b1882771bdca0c41218c1257b430141018db21d5c3ef8100823f170c28f41018dd21d8c043c5c301072c5c03fcb211b7101563b186e90b85014ea4c93aa80a30c1c21240138dc21fb4060800308de1faca50400f8072198c3308262800f015c00180db01ae020c0038e0f0e82002c7188e1b002638a422e8685001e384c0288e1501fe078c0298497279a51f2029c0130aea38a2028c003002638a422e823b1c2207bc2ba94671225003e06d800701061d0471880d71c1e002c70d80131c521a140288049210e003a028c0030cba197c01e8053152d003e00380db0106035c707800b1c361d0471880131c521a1402480030ec61bac3b2865d0cbe3854007803b02d6014471083ff19860f6c711821d29a615f472081e905822f14029c6691c31014600380db0106035c707800b1c361d0471880131c521a14001865d0cbe58d470c86691a9d003e06d80071c2a020c06b8e0f0016386c3a08e31002638a4342804901a6000c37086eb0eca197432f80532c6a3864334800f152e08d49268e230802079c6618bc502861fd41ca8caa801f001c06d808301ae383c0058e1b1c32093400187411c62384407c81b1002638a4342845d00a2015c01b802100fe015471181e7001e201c45e884d092a125c30f819080ab000c3a08e311c3219a4708865d043a542470f81e9070a2d82029ce151c2206c40058e1b0e8238c437587651c420ffc029802100aa388c10e950912b637ac0f48aac80ab197c1ed81e719862abc34280c3015a38a2029c00b1c361d0471880490cbe08d471183db03ce25346618aaf249a1a140a2809f1c51001e33180830cba0c1406b80030cbe1d5c3a080071cae38f433480531c9a040402a8e51023e01347378911072639240908059056238e43de8e45010e079c3d58da9178e12440a48de6824339247288e4d0456000c3b1865d1c6a16042b9847d03da38cc5d8944f043d047e06b800700aa39440298e4d0006020c3a08e570cc619741828e3d0cd2197c3ab8e3f0d0a047c3db8e04823f1d043d28e56810f394472b865d0cbe1d5c3de8e450f56381202ac0d7000e014c726800301061d0472b86630cba0c1471e86690072034c32f84cb00aa38d40438e3f0d0a2a6495a96db1c8a0e6465540558996040400180d7000e014c726845d01061d0472b86630cba0c1471e86690072015c069865f009605c495a807d1c8a0aec71f86851b4e015489d88bb018218ac24b4055849a015c02a886f10ca23bc1429457077e1a9a080c00700a61b843748520810f013473792b52db5014e00180830e82035c0038e570cc619741828e3d0cd2034c027809f097e02b4043864100a5021e06b8083000e000c3a08e570cc619741828e3d0cd212fc05685791ca218fc7288003010e157c81d8e32810f19742958dc080a700e411587630cba38d42bf81ef256a5b6c7228e6f1c7e0e645b58ca90442148c9d64007800e004e28c80ac800f1b6404180071d1e1d5ca7787e700060124a2787630dd2170c02c8039010e493407a800b0e82198c32e830500a6197c2c280130a1e0404090811f1cb239847318e750cd21a142ba8de482433a740f7814a823f014c02b80030cba15840e48121106220dc45a88b1023e36ec6e585dd08fd047e001846f1e3e1254b7441019d423bdc73f8f4f251e3dc40f78575070e449a009c083010e034c066835d2a75001e0248039010e4934041800b0e82198c32e830500a2034c3b280130276456c0668321066e24640c780ad0202001c22889031dd1040607a80030dd21d8c32f8e811d0e3a2474b880b2746093422e937b198617240c68868815b197c330951a800f000c0c78669010e034c09d80cd0106456c0248039249a002c3b187650cba197c3ab8101028a1b2c228809f018202b40038e63023e39d2003c08722b6034c066845101821d943ab87630d96000c33481e1009200e492680f50016197432f8007070e1a9477e8f45023f36543428df4815b02b440f400780a6015432e811f106220dc424886328ae09a475480071b2a06420c7c083010e034c09d80cd066e456c3a08f5d08a2240a09dc013010e020c3a080d30dc204ec75082350fea240c7ae413b8cc6020c32e8305010e004c287851901a6063c0f4813a831f002c00186e10dd61d9432f8ea91d4e) (ReplayFast.packedGroup 6 0x1c743e587c50022005424b84792c2e000c4ef87250e861a74b0293f511f6134426a88d30de627ccaff82ed07e246d44f6403f86b227fc01d89950df2005c4d382d10cae1f14035806900da01bc29596d113be11e492788f3096500ee035806900da01bc4da839513b212f44fc96d10992282c1eb895106b227fc23c877b007600fc2f8811d216242642fc87a70f525aac4f944c9897a27e41ac89ff072a276437b86570e06005c4d3871d0f8a505c9a28f250806271c2fc895105aa1b544f944bd86b227fc1ca89d9136a1dec00b89a700d601a4036806f0ff6282ca0b93450806271c4a8843106da245c450889f143e22cc44396d12ace18f474f43958072149429a8394897711e4b6444a78efe1f820b5c5c10359017e02f816a849b1c8434a405f899226d401f87c10fa6017c4ff87050e0e27644ca84790bde093224bc7790eea27fc1ac8a10802f005c72f8994802f125c00b84a713b200e4a9189f313f2149430689de896746c44da44a782d6125c1ac89ff136a457c4a8449782d6005c01f8a111cbe1f0402f899513fe1c144ec967312a10f56216840d1bf5093698c89d3236100f637f91aa805f1ac43db4017849a1324505824d0f0e284401e80170f8a01ac034806d00de0f54b6889d9132a00e401789f312a244344e343d59cbe263a01eca11002e276401c89f3094e282c4da8265049a01ac034803b007a01b403796d112a204742ed83d5211100e63878039007e125a253c35913fd125e26f85fb0a190f562fe893e802f28441ac89ff1416397c4ca816b002e11e4036806b07aa26d401e803f04ca45941df89c0802f01b4035806900de005a24ac47904ca45ba247c043248911fe380867e88f7195c97243cd84ca3f221e2d07b1f8206e487e433583f64022158d123070e44da14bd0f726b64322126d21d142d091e83e962321fd08a67c89075036641820b5c06b00d201b403796d0805f106419a4017889a093403e824714b2093403e802f078a05ac34580c70896005c9f684a727820a5c158416b805e0f14063844b049a01f4a6394cb0292473c113822902d6092a1e2c247049a01f41e68a51049a01f400b802f089611fc0a4847b05e648dc25293c1078a533a23fc3cd048e093403e8a310c5629321e6c247049a01f42268a58848f00bc225824d00fa005c226824702920f34179847f0b5e0f142529237072a2924549860d15090e561ca8a7d0c3228da23fc0170896052423d82f30b320f5a23ec779243508a611481ac88f70ec41da8767052e0f6e2528584879b093403e802f048e08a422594c72996031c8e783cd02d606b21e6c247005e093403e80c708960524a348226878b4f0414b87b507690e56307862514750bce0a4857f1d321d9cb044247849a01f4226824705e60e5429283c51492184c29a8a92878b149430a862b0a6a28ea1caca2d0c2a18ac514852b14390bce2268a2314f2149451986190a6a2992123c02f049a01f400b82f3072a091c27296411f01091e1ac803f089a091c53c8a750f821fdc5384247802e128c123844d078a292454f849106b22aa401f8e5f2dd61c043e096490b562a944df875b0b16104ca2c8423232d0f161ac803f0c5629143e087f714810e562268395078a2a1452f862b146d0f161e286210c3e29221e2c47b14f10e56226839508fa29e21cac44d08fe2a14305839485e700bc126807d089a0bcc1e283db079a11f423fc6150c4214ac53e447d94be183c2958a64879b0f6c226824d00fa00bc17983c5079a297c23dc62514650f6e226824d00fa00bc17983c50f8a005c25393ed079a28cc5348a6d09a611e437b8e5f133a0f6cafc88f3236226ea1edc2cf05a658744e843cd889a093403e802f05e60f14225862b147e11e472f8999007a00fc4dc82650fd645b21e2c017094e00e401f8a79153e2a6c23c83c5150a4fb452484911fde5bac0518966878b187c3058a49072b14ac54942f38896005c9e08297048e031c158c741068100be126807d089a531ca6582b1072a262c1e2802f12fa18542958982805f25ec17984e50e6624f401791b5237206042e683cd13121c6429189751282069437d951508061f5c499885312d6047404e81dd130e028c9218968879b46e427285fb06b20e2c4ba898712d225048af896a878b25dc4bd862b12fa18644c183c5131217e40ca81a50c5625f430c89830bf225acaaf8975007610fc2a38940878b0bcc30c89830c5625f4aaf89750bde1bec1e293532a2a060420189410fae24cc429896b0bde04740ee80a31cbe25a21e2c619130618ac4be81a512da1f4caaf89750a9a00ec01c803d0b961b743788941081e25ac727811d12d2108ca0843958562093403e844d298e532cb688395078a032c1ed955f079a28743188a2c87b70f6c318862d14f10f6e524862f14650f361ed863112b211ec52283cd139a10cc0c1843d13710f361ed863108f6291437d877512b217c401d93532a2a100c3eb893310a60f3408e89b888f70f6c318839512b217c401f85f906b2065451f81a508f210fc8278209234110f61b6877d0bde1bec21e43db872a00ec01f844d12ce51c42f883db155217e41ac90b108f22a6a1edc44d12ce00ec4df94712d761054494893323a2214c1e6935313aa060cb4192fc879b06040d281d9087e07cc0fa9002878b093403e82b12da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ee07d86a31be524fe19d8fb70de524f645787be927745a48be8385213d24e62e081a6926b58ec84f492b84ae1bca44bc2b3112d0f8616a843107c1249e03883ce832f0de40cb83fa923341dc0e58f92921307447dd4905a7e6477a481c479242a477a47fc411023a028c33f48ef814604742f88f9891db1f046aa48d986da11ea46ac6150c1e376a17fc0ed05fe233e04594f889f7010ca9a84b1247103160ae859311ae0312116c54d236a13ec11648c9ad222ff42168c0885230b949a9843f04c60a42463c5e70ea5230e35787810f7122f625f85192a5922ee3bf86b111c658548e387b710a7132c0be806e8ed71fe469347498a4a1802385c8cb110a1df408e866b27d6159a11dc23b1346591c2be46ffabfa434235ac7cb0e421c0c37944e7ad6e21ba147c28f0d6a266a164c2c90576266a14ac72b2c2a496c2509335052a13ec3af882709ce148404893d289f74cd492d82bf052a128439596150afa3bd40a38171100e22ec29044f78e161f44379924705d64d5401641df8c6e1df42a1960083bb07744fb8a090ed61d240ef89f10c02183429289dc83bf1bfc507874913ee00dc01985fb13c6275c4a784f713fa13ec46188c91166215413f91e5006200cc201864903bd13de0188035006e477c47d88c709ed1bfe37f89f68e9327dc79987488ed71dac2e68f328ed7283c2f6894e8e93283c37fc7f92276285227dc031006e13da0eec6ff09f607723a3c5991e4513ee4a785e10a6a275c37d84fb118a24c494c89b289f71bec27d44ab811206920eec6ff03ba253c20a89b283bb1bfc018803313c627c44a787750be612ac4eb86fb0e8e1f5c4ee892f126622cc429960f03ba15043b544ab93c6253c2f98775140600c401b80330bee557c4f5828111aa21540ee81812c1a47044ee85550956124409590b28e8f1bec45e924b0fad0ef637a83bd0e311bfe5078a090efe548c37f89e313261c449a28f250fc217342fc89f1080600d40198747129623644a24747880600c401b8747139626c43be88cf11a2231427b4747806200cc0c487470e92077237fd5231e6617e44f189d7129e27c437f88ed0efa26ca476c5f1006200dc9a892af119d237611e823f00f90b9e03882e689f700c401b84d50bba13ea46cc36d0a8a1df4b07960b071d214601a80370ef619c23a4c8510a8a22ccb0747478e921d1c018803303120774a48884e919f1514b0743bd93a60ef245ec031006e571a1dec035006e1dcc338401180220ef245dc0111c8122de0088aa0916b00444e248b1802248f2457c011290922ae008957e914f00444c6489980225ac2441c011257d19de008867691030044467466f802219ba43dc011255121e600895a890df0044af8486980224752432c0112ae9110e008844290c70044b424861802258e242ec0111269216e008941e8a630044298485980222fba42bc011284521360088a46909700449644849802254a241fc011256920e6008941c906f00448f1483580224a3a419c011272520c6008892a905f00448e5482d80224c8a414c0112705209e0088fe8904b004494a482380223fb2410c011196d20660088fc6902f0044484481580224b0a376c0110dd9204e00892a6901700448d4480780224982402c01124a9138600884e08feb004492647f38022249a3c6c01124111dbe00891fa805b0044016407d802201f23b0c7d10f9e06a2399c7232c7d1c76602843708623222276c09709d91c663b991a68e1f00443b0837906ee0b7c46746fd8b3258a4a078219097e247236ac29f260e0afc3df44ab8aa6153425546aba72a1f82353c01109964a822c7c15b0261064e2c793e68017002c0c943d58dfa0f5201fc36d007d1a96204923e8aaf1d9c2ab46a38c6a4b4a31bc5e70c6d16ae04a85aa831f10ec0c743338fd20cca350c76f263919ae3be866a8d2b1bdc9fc455981ce156204cc4e701311a2e15294fa8d0b153c980437586ea590a341c20d2851111e3bc84468cff177c9a6466b86da559a32dc77d26b119563e3910c80bb00dc02e43578be64b5211cc2b304710026102815701ee15d40048356882f105c5c5861b1a31105e30e861916f502f605e8417082a2f4231bc77d26d50a4600881a30dca139414846338022596c81c45d18efe1f9a2e4c1e5202d16de3bf8063009e012c0338759257516ce8f384bf22b116ae00882e92a4d16461ae8d768b1f47bc3588acb2869160635a87f28af33edc06780cb0a7e0244393952a8ad7143c1998b9d0c1a2efa249c01129c502f632d8ac6801320b445580bd0012124a2b2c0f728e9156628c80ca8a8f00443db8ed905964ba2285c62b0c622eb226cc0112cb657ea264c08f12750d260788348826f0f1ca708136897b0c9c19291748967410481f83232099125e012802903590e5607393b681531c4c17080a906310d664a7928885cf0224acd93ac818b0574099409985ce031404c427f8ad61d1c2b2406d802201b2037c01101e601b68f192b50f7101ae38086b9204901a6008804b1385017e7ce81eb1ef900fe3bb84092d4500ee2a1847a80731f7c388841a802f081485b401584fe1d12008c0112276285a008c05f142200444ec80390a4a14d44f989df0c1a27e2008c06b00d201b403796d10e0600fc4fc87fb14163c942e6941706b227fc01d89950df2005c4d382d114ae) (ReplayFast.packedGroup 6 0x91c48d8ad31f4e074c82e4ad3838206f47c54acfa00a3e1c0dc9022951306f45444acd959a07a40f790c0959b43fc0fd90ce9593039c948405f839a017a557c4512cbd2ab65548d8d0bb63682554cb07162217645854a6da75a0882504ca6d206500e601c841e93fb2aa450440d793fa035a554c1ef20192a9655295b903de291a552caa503e607bc0e48ff6954b56b40e995ae954317d42f98b8e94b329640d981b11f1d2a7e6f58ac695372bac67f85f11a3d2a661bb802c952f00149da4a9380e60f3a546c1d514fe06f487a45d39a4e174c68e4a8b8e260c0437944cf899e1ee2196c32d2899246e48d8247036e07347c449fd81be27f2544c1d303aa3eb2542c1b9037a06ec7f24a838e260b7418c4a5f8efe1f8a524c33722e5264e5268a49228d21de05982288b9303ac03645ad80ce018c2d645b5858a4b6225ec0e500d9091e2da82468967297c4c985c910ed0ca625e84b3065245ea540c1ed03e2404253fc1c9039e06dc8304a7da76a5a7a53cc5e515c929d60d28111236d295686782032061173e2f285cf1a81072e53a8a551f1a072c8474a75a2663ee40e8907094e330f46248c3705ee3152536c1f303de406252ac1c5038e3f4a526ca4d14aa3f940d9911294d3070c0eb8fa6949b06d40e78a4c94af3d8c2e5430f94ae0c3a51cca39200929960f790ba93af1b64374850c832f50bc0cb89d686530ca48b8466d8cda349a531c2dd0fe5277e0dd90fe8bd3207c4ef45e38bc633fca2a8cf88bc7178c6a585ef1a3d178e2f185e91a4d29866f58c6c92a7019c03185a686b3254c1ac4463898e118a52fc9932181274e2df860291f30c2447c45b5923641ac0d98f98845316d411489d32ca2417252ccfab038a417a52bcf9b1fce071485349cb870a272a1d0c3a11c2e395470881b11c2929560e681b71f5929465788ac7077e2b62526c1cb1f6929267e181bf21fd291e7d281c520b52916867914f03f243fa520cedb1d92070c75144bd897a12ca51fc407082a331a185c2fb06161bca51dc6d72d11283e51f8a0f14763e2c0eb907c947f28fc0e581c7039e3e6251fd5c5039207347c84a3b83aa4f747e14a0f9f7a4f7483a430fa29241fc0e88fc482b3056450742fd85fa0c3a51cc1c503923e1a51bc6570cb2381a519c43319410c4618894fe94631b74b094a2d9a5e344430f8d3a85630ac48379073070241d2515c709285928a6019803700623e52507ca0f20a2056c83949d1a1d243bc33490d4852f274414b4a2783f243d21c1c043070528460f99006939b010c5084297852e273480d8203216d288e0f490b882b3057c0ac4a1d87ce1da250bc2ad0566448a50ad43f0056093ca604a11808e011486b4383808a010480542bb809a0aec03e42b185620e0c1c29124941f05840af8157218925be024896e93a327344e881f103da401a4acc959180d035e06b902701aa3ee20acc16502b2414a505cb71085a2e2a504d027040a430a06bc0db01ae3e0a501cb53182a189c60749f782be27da4ffc15721b927f606c80dd1efd27e607b813493ef058c0ab90cc93e705640b3905886470c8c1938ffc88a70cf422949f1919230724f6c70d0f02470a4bbc6150c162cca4bac97712e927ae1938e3a93cf1f443e587f90ff60df467849e38c22450a4f0c60d0c32350a4efcea31d8e3974764838303762b1a4eed12f055244fa4ecc383070e458a4ebd31500591d4e3a98a548aaf0de42ab49d593aa2da421b8b5493ab10ec21c8bfe8b6b08a40e585b483ef40ac87a81f7218d274e0dd81bf1f1508a6515822893a342f487b81eb204127364e681fd03ce07e480449cd852e07940f19012866b07a400bc01703fe0cd200bc0172035272e5ae8c4f045e2b1a4e3d1db1605002625880088a2308549b340098a2200224e2c60f1649270e56c8429158527060d696bf005919de3c08676937f1df49a749bd89c2491a4ddc653137305e40788492936b59ac414457382ba15cc2c9400981aa00224d9cb7f171618845c049b185f20c2428e49a7a7b6504a4d1c02700420bb223ec54308f926862f8847c933f17e4631499da0c643dc0e28fae93331a74b034995a29e42b40d8911486f7008c1bd4993825e21dc0f181eb204526467058b76931f2c9c3108b2e931b06e40d9907692df039403e496792ce25bc5e18de30c4637ca4c5c04b009a0ed21bdc02106f526262fc8652930f176c4be4983809a0afc03e497f845e060ca4096ac92fb0db42a2818929221c2a11cc16504710a062a1960105010cce31a833292f74ed43b492cd035914b68f686008a4f14b4293807c92ef25dc307861518e125de63b862118e525d663f8c7b0c1631d24b7c96f2cd22eda4b7c629175d25b616a8c5292d72acc3148631161524d631086251611246648c8fbf2282074483b4919926a071c48c4969886e2b0a062c5710189259e4b3861d0c2e18446ee496792ce2efc3058bb492cf18543078bac92c759843db496192a2322c21d8b6492b730345a8843917f525662168b5a92a310c4214842f16dd253ea51829886571be4195494d8c8218f48a6494b8c36185c6cd4949928e2e8c5e186131769251e6ce861d0c3218545cc40fba5ba03ea1eec77b06da1bdc653847911e64fd48e886d307b9251623c907886670ccc307861d17352506a6394cb03591a8e03d80770b4d)) (q (ReplayFast.packedGroup 6 0x200620b85e58f9e1c948da868d18090cce19982d304fe35345c188012d161792400c27f06662e0c6a685250bcb18c46874333866609fc30e832a86670b4c2018d5f0bca1dd44008d072d160cca400c27f0df3149420b43339a321bec3eb8931118a2234400952485a7167c13f82d310223ccc30085250df20ccc69c46f98a4a2e74308860d0df120462cf827f05a6204492e8d389023167c13f82d306a3183c1a845d981ce48a2195c7f917110b4e694840305a61c0c79986010a4a35342ec8bbf0c360caa2ecc6110c1a2e8a169cd430b0e15144088e0317861dd42ec86271b4a149416948118c222e2a400c46f11d91fbe3148b7c8df31c0c5bd89731811158e69c83518c522e0a195ca871812368a168c5251a0d09fe13f87d105a215340cf92692aee20c464442d184fe127c2cf83510ac6483c79986010a4a3424799860108321f14201871b0e06218c471877f192234744f48c4917ba348c69084d7069e0dac32c86f90656204439382d118211e4e3bb8c688ac70d4413f849f0806158c3818f330efe106430088630a4a1fbc3e28c47191e34346888bdb0efa0dac3c985450cae22b4195456386a2100c2c3880110fe21cc49b8d0f19fe352c69c87250df61dd42a287d7125e22cca6d856308f2351249bc3510ff2183c6a0487f8a4a343c3fc8d1690030d44554861906a334a440083511e66322c30043519002167c2ce8403084a1c1c68c85250e4a14bc1a88742900320046a648638d723cc2400c60d1a851b0611383eb044102fe39380bf265919e629788ae86a32a7455588ae85a735fc37d87d7125e22cc2b1846f08f21f046ff427f8b3e0b4c20f827f13d2347c65086191a1109fe20f870311c63ccc2e693730efe1f4c169859f0b3a1e6c2c3897d15d627ec6608d470cb2218c92995fb19fe32843608d0f2c8e351426986f708f2106c1778c4f023a09fc848880111a224dc50f867910fe477c156835090c72bac79985cd0efe100c431497d883e4dcc3bf859f0b3a25f42a692532bf6097c360964718da328467b8ae31a22311c23c811d0c8254bc83c4ca18e063022636c61905a5278608e8c6c92fb107c79985cd0efe100c300852513c234345718cb912fa311a169c59f0b3a34a457a8d4d143633242f3841f0e061dfc4718d591942494cafd86c11aaa0b4c68c8c098e4a14bc5b4c8af0e850b4e6948d0708f21bdc32c87c90e2e4fc48ec82d30d3a0b545658c1c8d8301ac3e08c0916d10b4e68387c91a522fa436082d32c2e3552650c77f1a9a34a457a85e70806350c4be8c589917149468c4c898f5e126a221d57708850d3e1f28539115d0c9e193834e98ef17cc99f871917c91b061be87810e0231dca2286c08d13008c3444a9d8d721b1434e88af153a12145174c7780d61e043e092d925cd218e4318c4e92f71cb4af04697844e0894ac0857702922d544bd44bd809212f21edc69707b50ce60bd92a4865f0cbc19c86f298e31f2c2cf877f276a01b400c81ac98b7167c5e24c39aa5e089a5ddcbbb2b7130de3bf85ae985f07fc8164c238096051410e881898434b443434c0d961a308a604c14502925322508c377083527c61e991b509d60332480c8c9120227c2431ccc11a7225f468f433589d6218a00bc335002e07bc5084c07917e180a602c761276a069c0d283ef2bf5300e04683d2956b2cbc55a4bff82124d8244ec89d1a912ce643783b0965f2ffc59c8629165d2ffe308861d166515ae2b58b9d06662e8a387c7650e1d00f62f8803c9107220c8da4bfbab6a56fa48dc22b12350cd60c083348aaf0dc42ab4bf3885656824a5c61d129515ce258857282d7025c0b548bb8e0622ea285c6250a1527e60ab89f893e71ed4a7946b582be27ca26ec65f0d69120626e848097df1664a074685858609ca1dec4e30d0902761de809c978b132c037446b8e4e11aa42ec43f10b92ade76e81e91d792ad655a8ab90c1e2ada5e0c43b0866256a5ddc1ef03e6405a5dccb6103512ede0db81b31c592ec60f481f32045278e5198c9e885f2e7419989e283234ce4872418f8322063c2178cc893973ce476d8e7b13963bca545c08b15152ebe97b93c8975b0d0c1bf4ba99a9a2e4e6878aa98c4a34e2360c7810d821ee22eac5d515512e3e162825896d742cc88c81b91fe52da697094e50b092a6e6a493a7275117562ea8a9a952f1f2c20c8a968bab17542f585e71ac92a5e54b81ac96c31f449934b5b9f3e074c8284b558fa20fbc45a876896a73dfc0e98ffa9637278458d4b0d961a18643078c20961b30bc3068c2496172c345a98b130c1e2c2a5a9c60d0c322cca590caf515c618645754b1b9ad23462586cb39161a18945974aad95d6510c5724aa98b522b92550d60d1ec6171a545ca8b23e92a3646a8dfc94ff2a845c985f11751285e5548aad0be617846c4471d942e4484157913088531c7453f8cf3085232d253fc71d186924d653f8935161618ac5924a7f965a2ccc30f8b12938b48d44e286250c42365a4e2cd9f0c5637624c7cae90c422b9a4bbc98f167225dc596498f931e25dc4e249df9636277c53f907d036a41aa53fca7f038641724efcb1b151a071c4ef4b1b963641d453f90a496372a348a381b122252c5e58b81b5039e3af258bcf4d036e3ac2588d53b141d2b56852909d07024222569c15f213920d641a8ede848f) (q (ReplayFast.packedGroup 6 0x3ccc38196a90996238c20185cd0b7e17042d3817116da1c94a6d87430de6595434e87af059e095c1b489c1091a22f4113842716de2dd42a183e319d6268466743e387c622848e8929d0e1631fc3438c7c96eb35c46718c7307ba377a5b7cdc719ba370c61083e296db476c94f4b699a5a33fc68f8b590a861c94a6d87431a8a1a744d04b4f938e476ca158b4f16c314945accd2d1a9a2d5e3158d0e96a3067c20f4b4f833e18249d6841f141d26b60448a971be10e8e1d18226906703044d68832966f1494a6b4ac59aee08a21bbc2e906ee0962169d58105a52aa632c92e32bae1e3c6f14a9d8eca20cc365409f8dc2027c2904a95998235342188c16951b444484f81b91fbd2a1e7eb90950372442a53cc7cf0dba1b9426f959e94c743d40fd90c694ab15c42b790ca948f0eac87b8207216d1af681581ff21e91aee35a89f720f51a9e3538b5884c31af435d807c83fb012c0b7881702a1021604281fd04c10c563588e6c849f28ec18a932f0e0e54c4a5a9225049e2a5488f4a458f761d6c1d94a3982ba058c0b4905292c310d44b04a1d865e1162508c559004a53d23b4c7b10ed10eae0fd82012191042e08583ab02a527a60f281e3202124de3e784e514c61ca2309c9371a6e184c68c458f872e163a4e5c36d262525664ac9194936b251c6f18bc30c5a36920f5c1eb14aa595a4c2cfbd038243d24add50f1afa2cdc6e24959a146156c2ae90a0906f569c8cf47e781da551c97593bc8ed720dc3df469781da4eb2209c95912b510363ba87730eee31aa14bc40d08262b1203fc6971795015602a829700fe1d5c3b286d90fce1bac0418f4b0ed60ffc45a8966852f01fc3ab86d90fce015414b8edb128719247b9405580aa01fa46cc7c911b120065ec937717a100ee1b68cf9007634023cfc8010f3d202e178912480ff5a5c03f89431016067c31c8d2d1a9a18bc5c149819a962bac4bec415189d0b8e17195ee928718e403f87cf1a5a35344a1876b233618ac2b88d0f21c61c94297852515d640ecb678a0e928718e46a58aeb0be6347a31cc639128502f605e8af317ce104462b4979915e1eda4bac5390a6601f24b7c079270d250e31e864122ad24de30c86151a15248e16e802c91db040cb4f48d591aa17b42f38d2691ab29e457948738f9e49f203fcf4700fe1e7c4398977082a25d23eac52501f501fe03f88010faa21ce46a8def0c162a32400c6430c8e45123cfd19b0c92451a3b5cd4b0f3e330217bcbcd16ee2dbc17b8baa8e531c1c93144e789ce2d02353cb57169e0bdc5a8469796ea061c5b646799dba06cc71745d3948e433a2e7ca39206116e64d78cbf192a061c69f4579a15a44540dc8fea86470c8c84683252005139e5918adf05ee2b6a26cc4d90ff61ff46ea44d99ba61fe46e8444381ce15e21a7c17d24ad0cb639387290e850a5e2e785d284ff09fc52241eb852e07b40f5904c852f439c0f8901684ff09fc0f681e3222909fe86081e721cd037e392852081b7036c89a80dd1f85036e06f80db1fa9064664783bf188d01be0c8876304be01ba069c01b0032012402581a707420cb44a1406f8322034c03780050dd21d8c3b28757083613642e541af8dd220cc1e9406f81a60644053859d03221b843ab859f0c0201bc1a740d3835e27ec0d7859d0322167c201829701a646e4370865d0db209fcb53869d1a3e352c6a2848519fd034e06981af0322158c89d80c081a7020c14b81af0b3a064437086eb0eca1d5c2cf856d0fda0304221941b09ce01b42e48edb116a10040698c231d763a745db85b888871b8436c87430cf22e4a164c24513950a5e30481910b3a167c13fc75700de1b8436c87430a724f820d7c19100061b8432e86d90eae167c3f680c10ff2284c6938d5308f2341429c8c5b16d106462cf859d04fe06440d787cf0a9a23b43bf95fb0e063ccc16484bd12461a5c508841b2d422d841f3837907da4a048da84430f72457439b82970de6261427589b48d2f55dc19943398e821ee20d7c1910d4e06bc79986010a4a44ec5ce41af84fe1a9c0d7941b0efe167c2ce84bd0d2d06be0c8827f0b3e16743b58339035e0ccc20d41af8096012400c801b130a06bc00b419184fe167c40087d111da1dfc38181912d4257ec940837706f20fb43dc87370de613ac27495770059064640088ed04fe167c2ce877f097a506c34b819110ea316a0c8c80111da1dfc13f941b0b3e167425e869703223ccc3008525002e21cc476877f18b609fa34bc7d10d821a5c2bb8a1c91db09fc2cf859d0d4e55dc43fc33308491a9e13f86a70106180c2cf859d067223b42128363066625bc43f48ed8b3e16742128973066521fe0258bba83231f442cf857703211a9e400827f0b3e1674a0d842506c60ccc4b7804b0d810b262cf82c90e42585435346978fa21a5a400d13b100121ce4bc860d13011bfe0c486fe900309fc2cf859d083e1dfc79984bd1246200420d836306ba0d941998459298e012c6028811852e25ca400c27f0b3e167420d83332aee1dae2ce859f04fe106c199804b083e3ccc3bf8365124612f463882208bcb0d7c1b0807c89cf1084199c36306ca01f2169c4e7076109fe89d83331a3e09fc16985e50e061dfc40045e58666347c199876b1a510cce408827f05a60ccc381877f0bca4b5c6a6881186661c0c169877f04fe) (ReplayFast.packedGroup 6 0x35843ce8da88edb34243158d1a8e9f100c48f44d389a634da3a6c2212076277a3a5c5490631007e00f87458a5600ba397c5f30bea33e238bc7910f2a356200fd13b003d1a866af8d410c4234d234dc6210c4a342a2a9c5531a6d1a3e3a6874b0e9e1b442dd45538c3e34621eac7f71a7d007e017801f07aa13e669b8d1909a7187c6a1440b86da31621eac01f18f10e7e31586211a19007e00f827d84fa357a1b7c479103a234c350427d8816345a0c3c7750df61f5c49888c51119007e00f8cbd199218ac65c403b8fee331200fc4f9003e34dc29a8187007614d40c3840f089633ec37d85f51a361dd43eb8931143e346c3938d0b1a661c6c13e8d310cb21cbc7ba8d2f17be1c041b7427da782590413e4187881e061c67d85f51a361dd43938c9307aa2f7c1ae8acb29b609f634e84851a5d061e20788f719f61bec2fa8d1b0eea1f5c49887271a1627bc698871b0cee19646978f75090a2c045ef403b9926061c699401f89f214d401d801f081e34a43ba85f31a0e1bec3eb892f116609f21b7c35d083e0e7a13ecd5d1cd61a3a01ec4851aa9007e20787c3003e341c37d85f51a521dd42a187d7126224bc68c803d04fa0dbcaeb8d5884fb4a7465986590e2e24847ba869d15962f5a01ec6fb0bea103c3ba87d7125e150c39387c30d6258545658677007a1e641b79324807b2f5cb398cae803f1c9c20788f70896154c37d85f50d361dd42a187d7126224bc3b684d3007a09f43e08f230cee007cad2427da53a28dc70387170e8a3dd413e8eff17c900f637d85f50eea1f5c49888c508f2121401e83570d3a2b2c5ea476d8a86292c6d686770f2a36ac46c8c648d371c9c6c78a5d1b9e19dc32c87171b9a1c64498929d1eea24845808bf08aa7103c6b78a2f1b0617cc2a186770f2a360438c892f11b2317a01dc4f9007618ac35744fd8fee340a01dc535007618ac2fa86fb081e34243ba8bf50fae24bc64788f71a2658c41b68c4680771e44393840f0f8633e42f989db0cee340438c8c45007624ba27cc4f9182614d427c8d371a1610c42078cfb0bea13f434d44f989f2154c60e475388f20d5a2a9c4f90c56303a27cc5530db618ac29a840f1a0e1bec2fa84d31aba1db469488e90fae1d3c498892f09f224a236dcd190d5f1fdc68a45b386da1aba27cc8c51166474434784f92cf5154e2d985530a6a18ac6838d290eea23a432c8d588b671c8412696150b6619dc2a9840d0c56341c98588e88aa7346420784311a12154c62346cf8fee3062336c66d1ab51a6e68d8cfb18261dd447442938e5a0a4c34d46b788f21b3a357c11d2d351a662a188d88cfb1e0434c86af0cfa230c35b86db058628522ffc5710ade43aa017d13b15d600bc6a644f9837213e2270c6011e6500be7a3802f0bfe13843a945ff8bfe14943a9cb571a5917fe017819f12162d62270c19f0e061f4439284e5273602fc3b186f307d220e4a0b875284c722dc11a84452b7650bc13184e0818f067c3e888b7046a1114ab096c1018d0ede0cf92710ec64e6a12bd58d076d031e27584e904c600b205fc19f284a216a017ccc11a9a34b401786211a7100be0178d4c807f1de409d402f807e00bc2fd8f330bfd00be69685ff007e00bc20d9416805f00fc3e58257000a031cab084e5113a1c9c381877f005e02fc45e8aca818f2a549d38d490efe505c0178403189e305c063889f122d17fe9d38d48818f1f2468f8c4f1a8e150c1b6877d155102fe225835d22a202fc06385ff15951dc61b687710da31f2436847938a96223a23ec03914bd00fe6a58cc108fa56dc6a4803f1a9a347c6968793192d154e1b685528f2717cc5fa45538be6478201fc7c304ae11f43c98f23083e4b0432b86f5007e599c47b85531bc6371c63f8e010a8631dc1b687952625154e3c987c30aa6347c6278d2d0a86272c63b403f952a347c6278c170be600fa45ec6c31aad1e4e3ba8792906704842e243e394b20f8a3eac329182d095e12b85a48f5f0b94466478f8e4e0dfa1b3c333115e0f92197c52f0e4a1c1c197836727c254c223bc4771db51c2e9b9841f13bd1a1e40f8ec88aa71e443c78de08a530d8c4a0447d9a96103c6604257a276095a1b3c32f06661494aca432f8a4a165212bc2571e8d0bee07582f98a4a4eb212bcaeb0d46476c4a987cf04ae271c17d832f05f21dfca0b848d08fa1c949cd84e5117623e42a98f8106cd11f64e3825712a6476c17d832f05f21a1c94f4369933a26347df81b11f250cbe9b9836885f31824090876326e61ce417c430b844a243411042f989be1f3c900883905f21084975822885f30be4185822885f71f3c12b89c710660beca0b8f330e065aa42e08b6d0e4a14a447c85a72b9205c4197968c85f750ac41991db0f9e095c4e3847d16a2283c58882fb14f2509a23ec19f0b9a34b46a68d4b1a3e33042078c4f06da1fac8f04257938e095c23e84cb0b4e05c41108aeb0996169c0bb870b0faa1802385c247166e03ea23ec257138e161c26585a702fa1c2c7998687238e173434e86b90f5e2c9c58c8aff08fa2cd23d7c9c704ae1c2c34387030b0e2da2385caeb0996169c0bb91db0e160da681c83688e172d8430446878bf655e2246c76315390f8e8398fbb037243ca1b4c24714f2171a12bcf4715d620cc0ce8199033e1f3c0c08953138e161c5a7877f282e)))) (q (q (ReplayFast.packedGroup 6 0x3b223e1c90920e51ef682a81c51f411e8e7de880b226506d682f81b520e50e064ec90850702425a3cec11d2b96196a3ccc3bf192d1e568bf9137039242520b5c65f0d1a4ed4924887b02d624aa3c9ccc5077e321a3c5cd03077e32323a2d13d213607147ed41918322345238bd10b212a06c489b46bfa00206c480f46a1825a04ac9b992068c6f107c0d68089141d16a62d487fe80eb01d4abe461383724292305c073124d16ce8478fd30372441a2c6c17d0b4d13e69e48179152510463939664818f067c063431b85b60d7418d43af80c20eba1b7c1b921690b46035830329b5077e27f8f32803f077c1b7801f24d60b421b7d13b06dd0ede62c838d8ff631521b7c1df0c250b460ef8613071a0dba063c2e5088a031cb1341dfa33a077c3a282d11a6e1fec69942d18e8a18543a281df1aba163427c8c5905a22fa42088a1b01821d140ef8635140a1c0c3e5872509ca5aa437983b71a0e169420d8fe287c32f644008c3c863b110405f42d183be1d1431a8a0505a21fec30a8d3285a30b4462c81df135e0c7466484071a6e35743c587450bd616cc1f08d428b67077c4d7831d19921f2469b87451aba163450d8c59018218d443982e10b4a34a449b85b3023a39da18ec4412ca5077e292874503be0c7431a84e10e8a077c18e860a881f28fc61e840f18ad182e3a287f90d410c7639287cf09ca037c30a86370efe1c0ca0b8f331896123437984030b9a182c68d811d0e4a13943e787030de6037c18e956105c232f4609893706da10c40c086598c82524a31bc6150ff234d2305c41b076f067c41c431d85be067ca0384190ece0ffa0efc1df0c161d120efc4e50f9e077c0608745143634dc18e87030e4a505c379841b07e220e218ecbe918b2357c2f693190c6e24ba0efc745076e0c746648c591a6e1f241b687251176356438b865903be34a218ec3b70639131e3c086bf13da131c3de4771836240120a1c497131606b40a18b3886371c4c284831a81bf012402780de863b1d1469b84f9199231641b68d3714360c7406087450f9e1394439956105c2307449b81812cf6227c31bc8b30c6e34a223dc47b1abd0ede3a283b70c1734dc27cc60b1a850a061408cfc86df1d140c3836f005e187c63c84f88edb312469283bf19210a065f08c4d050234723a7cbd1023a2f7237fc6ff0e9e07340db8fa88e9f44240d98fd48dff43c489a81c11f711a6ead1869b039a06dc7d5469b8d3643ca368c6d10dfe07240db905e8dff577c84e46d1a1e644fc0de90728d8f1b1c84e913f038a3f72363cdf7039207347c7469b83823eea347d6cd0eb6593233ecfd72aa244da335d483141d195612383eb11f9187e2fc819f18c5162e29295468aa71fac48c44d3989a32541df8d3e830f1d140c344bb8a860d5a23dc41518b10e36935836e830f0dbc93581870aa61a6c0c3427d882a312a0c3c27d06de00bc2698d432c6e02fc2228441097634dc68c847b17f2317c6378c3b0bea1bec1c68775030e1f5a23dc7770f86341c6948c9f135e5aec2a1879906d624bc23d93171aaa19f46ac41879262321494e8187190219f400a8c8289a70dbc01784bb09a6317468644d38fee58dc05f844109a618ac6258cfb1a36324c69985f52d760dac498892f118a221cb5e825b00d6223469744d38d5e311c6858d0919ee150c37d835708de11e43e08d108977100c20a89b7189a0e7e0cf883110ad0dbe3a2801e8527106c8414281a2be34ea00fc01f005e0a04149836f0f5a32fa1b7ccb90c3e32f2149c281003e00bc1498cd919ce0dbc30f8ce886df337c2fc95712d52318c949848919a2066467785f1025612ec6214293850232f4017801f050218841498cdb19c217e4ab896a918c64a4c2448ccd033233942f8812b09763102149c62b19a633542fc957118c65aa494984890332332c66b812b0be212ec61f4281a276007c017836f05260a041cf938509a6366c6db8ded1bba31d4a4786550bb62cec08e88e51166221c2b3847d8f4619aa1cfc36f05260a041cf847d1a3634ac0c485451676312c26b87871a65135e203836d0efa1b421cfc293073d0a063bf95230816173426b82811b6e37742c58c748503135c1408c6f18ca31ec393941711762cec20d8c8311ce2664565428189ae57743bf87c906da59f408e877d130e35ec39394171176106c6fc835d0cb21e54a6d88890501135e3b684d718961dfc695858b880e261a26bc62b1ead0a4e1b785f9081655c438187270a6a5a5cae98c632526106c378835d15963cf42668697114e128c18c829304da1b1a269d3851b7e1bfc62c87c9080e350c0c484d70bb61a3c2d98d5c88fb361c6308d970b163642205c77f08f90f860c4854b0ee21e4a1b7c36f07c2307460a8625181d0f861b783e11a52102ca9184d30dff366c37f8da2881734a416a95dd1a0e350c0c4840b2a951bfe6d78c650f16195234cc5db0dfd162e3c3865487c331e41b7d6a90bf21f241b783e11856307c6148f330a8617c49498c3518661e2c2c58bf906da111a1f0c36f181e18ac609436f87c20b542fc87c9050a4a4c6948d190e3e35746838d371aaa17c41b743e18e9e0a142fc8c63252606041f088a1113e1db43ce87870d3218ac697962119f51a666858c470d3234423cecc6303020f8445092930e06574c268879d0c5635ccb108de68f3b) (ReplayFast.packedGroup 6 0x7c070803b083e109435082df093e49ac383852b08fe15441f1831904e649a424d82c50cdd11fe00f819511ed118600f80e10076107c35086c10446111400f849f24d6272429583e304e614f44f8403b803e038417c803a86cf38dc2a9403b88c200ec1b3819f003e127c93580e11c6e11fc2a9c52b13b511fe070803b06ce11ae0cf83fa88c3520c1b3c01f138e1a84169403b803e038401d82f98b3229a412787be85a71544114424f8d8a19ba09bc70b0ca500ee070803b207604dc31b803b026e086400f913b029226bc81d8143a9de154a09bc01f227600ec0a4903b027e03844ef82290bd20be411284550a6a181c3e7846b12f500ee00f913b081e03842b681e10076088cb5b822729060be409b867d12321e9c3f5830f135e0b4c0a19241076a48dc230875b049e4a14a1a847e807703841b39483007618de29a8697141d00ee00f80e106ce0604a418427227653bc33e83fb0a9a557c01d864b239100ee4d7876d0cda29c401d843d0f150fee29a860686cf007c11082f90d4208a217cc53529ad077646286250b71038600f8ad301c20774037841f14ba1eec105821316010776070801f15a6077417c8eed0f76082c109875b07f50be607083af03ba0e7c9358b030a5e21ea0eec40f01c201d4a8083af003e1a840f081dd027e082c108821315fa301c04241dd95a6007c070952f1dd9038600f8ad3161a0384037841f14ba391c3df849f07e2067c10b92ad0c06020c35886d50c721f52070cb0d003e1a84070926b033e180c43d8a0f0a5e0be2070cb0d003e2b4c35080e10292051410c87f102b2283c31b96790d2d056610b82190c121c14471832d120253bc48c40e1881e007c56986a10f3615b40f08eed0b3e16740ac9581044e04dc6bb80e129ae0cbc4c29662826f072c33e8919056604da0acc01f15a63bb42ce859f0d42056450781dd065e162a0eeca0f227621ecb3c945e82b3103c586821b10b6109c00f8ad31dda16742cf86a102b206043cd85cd0c0618242a695770a4a1c142c288e32202077425287c100560d9c13c890f29de25d40e58fe101ae1b14320830f096e1c72487cd1f1982352c4878be286cf14e41b394ef14752c3600f8ad30d42301c45f89df151a01bc20f842514ba547c3df926b027e21ec261832e96031d6c4fa4aff8f3226bc307861909a646d40c8478fa9ae14943c793bc93932724a6b4ad3a2762812554c40f26e202f234cc40705aa1a6254ec88d152b547c3b787be95271fac7ec47458f4e1e943a24a91980e277a546cc07048d2a1eac096b7116d23368f687e10fc6180436e83d2838b3ec483381c521f50f1646683c490fb03f431c486b90d621f2541c1bd2035154628493a31806181a233c31301161544233802c94f31d643af8763020d22263a187250a7d05ae38187cb0e4222240b54a698b323bb252ec06f1dd90a8624b84a485330a8414c4a59952235220d8d057036242fa526c6410c7a0f12150c5810541292e0d98ff48d77249cb3b857f0ebe1d8c35d49d393a615fa198c2210b0626c4198423784422cdc11b45b386ba00141984591919226ba11bc59106fd021647c8a8d046e02142d94a3f87a2269447c466b8cd623a251bc12d025601c4a754a2f92b21db2193d0951fae074c8bf4237864e08da50ac40f017a27de16f968093b70f44139909d227e071c8bf42638c1637c416f93ad27960224a6682630ffe4f9c09f82f51d3127666068b0d185a18946184327a2fe45e48258fe505660c9a0b0c16102ca2b4a0b0d13f02c241f24e5c1cd03923dea467c0ed119d271e00f86a113bd20b62bf89270ece20b24c2c707130a0b6c9098974810b0acc0428a8920c127068a892eb255902160e080851f0926de32f87210d75220e0d7938b1105269626989af0c1e1e666a48799189d1f0e1e882730cfb19f4ace87c29343540403a80e92d8e5b3a4ced1ad242211520dac1b5038e56aa3e1c7c3226d266613983e2932709cc543498d92022a32191d1bb00660c8c4d243118fa20c44ab5498b87a606bc53c498586823bfc6bb471d8e3a3ef489282f123750c46a46831092f750249b249379f9e422c0e2912c925f1f44b2c46bb893e578235ac6b50d750a96905912b054a448209bc67d02b204dc3de492b8dd229e22a8c30106261bca089c55106f2044a0cbd425032e0ff424e9536904f00b441395c29053160c02788288187030c28e82dd105d1e262bf85510ece1a343c48a9710520fc413d8258924f1d642bf46139fca184c889492587a209cc8c24917804a1292485cbfd24763062484c27311f3563c47c81c1037a3e3a47ccfab03a6417a47bc6d104e709cc2694137872e04da1e7c149027e0f3a474c993149a29a44c248d9a1ee06f483b4273832218944d740aba6ea25040558272806b00cc01a906e85a7052416946bb93ee1aec0ae90508f571eaca8348cd919a3e5c0d99068919b07140d88fb28153181c0548a83104d1ef63de90c6918b32e468a9521191d22f69e5878c80170c0c0058258835b02240d6801b116d22ee15a9506916f4dd4414814503591e766008c2706d61e72450c44b2d1922362cf859d00f9222632f897a90f72c6c5d4485b808601048084857a28244440d8909e90370dfc40d481d82922004111480b82924e0492048018292112cb2f47ffa50223c449247c995de)) (q (ReplayFast.packedGroup 6 0x65e3818236824b44ec54d93a50c3226ba066c639153502fe01d801f019a04948ce91b5017e1c0c0758243032e28fa18dc52f1605065e8da8748824b00ec00f812506361dfc0cb431b803e033403a831b25be1fc4109964f1d310c6e066964f019a01d4a80884b003e4e4443d41258076007c092877f1199049601d80cd00ea540400f87030fc21d64b27884b0afd033601d801f019a46748da80bf0e0603ac35089a507c503ae39287cb0b16001429785252b3d033601d801f070640ec066824707c608a43ee823707d903361c1903b003e03ac066806f024a106c935837a824b007c0758383027e00ec09284cb186d049601d87030fbe44ec002808a819b0e0c00f80eb2076012c01d812512f602fc38187e10eb64bdc97583ff07c2033438b412593be1c449b7823725ee262c300913b0636206a075c383207600ec00f80eb024a106c4bd926b017e0dee07e847e824b03ac1c1903b0076007c3888237024a1f6c36886390f31049600f803b0e224dbc00283830f961f7c092857b06f64e8a092c01f281e0492075c383207600ec00f88cd0efe03ac43e8799036b06d438b40eb80760e0c8f280eb043a55941bf40eb80764dbc00f8383207623343ac857d13be012c3e583fd01d6262c09243fd8bd244ec40d87272ac22b2ca5b86ac81171c0c3e5936f10361c9c04593a2870700ec00f83830d420f8c1148a5d07db2bfc81e80cc8707088411187cb29a22abc40d8d7705b600143c7436785364b12189c1490b0615fc25f84a50ece1a4c96242fb8c3e0bb620d891e85a70fac20d42b98b324cc20c8ca7103221db448586990f2508de3bf84a7032f01bc3dd4145a0764dcc9c840cd89a61e643068190817f1dfc3dd806f0a5a297a028c2e5255900ee00f803b019a012c09f82370572007c0a2926b046e033481d8149009600ec169820b042602fc4fa96c1032e01441f682ed0c9e2422176cd6d0ca220ba0cbc145019a0b4c10980bf0422082c01d80ef003e49ac81d8149032e2aa41fe866d13250b4e00f8237019a04fc025803b05a614ec43f42d3803e05149358237019a40ec0a4803b05a6086417c80eb0a6a4eb2169c01f019a40ec16989c6828b08dc00f80cd027e012c01d814501de0bb42cc873115390bb600f80cd028a084c3f8820b081e107c11b903b0292193c230871c828b08dc00f80cd027e012c01d8145057316643b54145803e033481d841f028a1fc410c82290aa2277a0a2c01f007603340a2903b046e107c0a482b904320bb417cc46112310bb607595e92abe4eb215cc01f0076033481d8237083e103c0a4804b0e2e08a4075898b0a5609ca11bc0cd003e04fc025803b046e2b4c037841d0afa1efc261887e846f00ec00f80cd027e488481d804b05720e7c5698a910c0608dc50742b9819a40ec00f813f0292012c01d8ad3152208643f8823701c20d7c1b08a9c846f03aca9d83631539066e24f89af15fe183c0cf84d2819b0334a97803b019a03bc15c823d003e1d0429d852b0576266c74c41378f52164a066c2b9007604dc11b819b05da1094360835d06ca14ac06642ed826e08dc0cf801f093e0ae43508a6922760d9c09b8237033e0bb211bc01f026e127c15c803b0d4229a489d8221238a08dc07289f1048e0f8c303852504e504de00f82b90d42107c09b863700760ae409b841f003e1a84176854d2abe58b4325913b02fe160c8e4853b009e179407042ed87f60ae2166c3650a5104de20f801f0d420b4c09b42b9803e44ec01d8ad30d422974776941b0b3e167454882b9033e180c50782fb10f50ae654882b9141e2c4407593ad06c659e44a042b986fa180c304854d033a55dc2e081af0e0a161419985e528061494252802b05da509a070c455010b240448c403b803e038401d823d047e02142cc8a950d8a1efa14cc9f5083e103c32789010e39021601d801f010a063420f842524d6127c16f85532cde0a6415c804b028a40ec10582110426206447c96c104e6201c39442b98532021420f801f0aa659bc21282df093e49ac070803b0e0e14d418c949d0a3e54bc383852b0a6a08fc11e86350ada160c29d804f29ca152446e8a29124a2b2c2c082b90eda087c1c18fdd213a45dc8c5918d01ba0be43d288ba8533007c385855301c200ec1058085083e084c4fa96c10422012c21283132cde127c935818d03c214ac8a8829904e60b342cb94ed054638dc8c1910f22ee27ac82342cd8eca0514025830d243219bc233873505991c2e00f80e10076021421283132a5e14ac11f85830a7614d402788dd015e160448b4591992210dc60842f9947227fa042c0e1007608fc00f81e105f2052481d820b0422084c3f88aa90aa602144e0871d0e16164238ed09f222206f48c7470b87fa19b616f92ea8aa700ec32780e0864f0c9c107819b285e20a2193c583009e20b217cc2f9142a038401d801f0aa6083caac864f064e194429a858310165394517455385f2285401d801f01c2527432781951c6e184a17cc01f01c20be401d45378a6a539a17cc6510a7614d4295859526d21c1c74c858111b900ee00f80e10076107c21282df05f2067c2a9859914d2194ca8f87bf0c0e04fca7785370e261d2a2a9c01f01c200ec17c8e47083e1a8424f926b2ade154c01d841f05f211ac070455391fa11863f589ae85f3007c07082f908c2) (q (ReplayFast.packedGroup 6 0x4fc10c860b117a1fc41a0846b010b107c042416b8ca6249c2c181ab2c5215fc1139461132e181c2a785170a0e13fc78e95e082b3030c329801f00761a840078229044a0c2c20f842505860fa4518831907a6141c30340c3803e00ec04986a1001e0564024816b0efe1edc16583cf0b0615fc3b1854d0a9e02fc061821b011e038441488b70c160ba479993d50f961f74300851d241a0d0cb3140c3803e00ec049800f0d4205640b5877f0f6e0b2c1e785830afe153c9ea87ed0a9a02fc3b187670f96012412387dd0c02066420d80c310f506663bf87cb1046077c379416b951a086c10b87f113a618e446d88fc82b3007c04986a1001e00ec0b581590f961dfc3db82cb079e160c2bf82270ec615342a780bf07d60b4c38881978a2e57820acc093003e06440a4801f0126064409f86a1001e00ec30593cb28a605643048a0f084a1c1c44441598126007c01d8191027e05ac10c860b117a0d043f88159033e180c04183290a4a27620acc093003e08643f886a1001e107c0ac8a0e832305ac00f86a1001e274c1138e47141d05ae00f86a1001e00ec18582cb0f6e1dfc5464093801e00ec00f83d12956052424f85830afe29e40b5851905e63a641ca808f0122024c11484dd083d05ae0928653003e00ec1e881490b06249cb3b800f044214d430394e52296038404a9677093e4dd40a4857f0a9e160c493841b0fba0c6435d82c30a2e50fa092c01f00760f440a4857f2cee249c24f8a79001e113c50280bf00721804292887a81d7136cb43400f8076007c007808901c20f443058df1275a1c4c09280eb0a12194a092c089042e086c49385830afe20a43db875f0ec615342a7937505d250bc9ea851d1d1e48345d640eb803e003c01d808901c20f4430580eb275a060404d83b929de18e4b3c8981010606b40928e471d1e1b0409f88bd06820ca43ce8bf6824b003c01d801f0112038430593ad0a0237c41e894ef2cf206b416f87d101d6020c31c89811e96509c292826281d74eb46f8877f2676494c4d640e18292127cb3b80e0801f033401d801f001e0f4407581251aee0c2c16587b70efe109454840eb8ca61424a6b830b059603aa092c03b003e0334007860b07a2049402494d7131605ac91589df01060c040c684770f1d05ae28494d6824b007c01d80cd001e0f449e5860b04420c2c025813f0596262c3db877f180e1d3420f926b065e21ea007c149103a0dd411085830afe003c0248d7729ae1d7c38980c281d73c642a840e1a6ea20a2066d463007502fe2968a0e8117306c60e87f9182d00ee00f803b017e022c24f80cd08360384075820f10164904326963c81d7007c045849f007602fc066829301c255ec20d81490d42283c38187e10c96249a070c01f0116127c066841b02921a840708ac50441038600f803b017e022c0a4849f019a106c38180eb2d2d033605f852b0076022c05f801f01c21a8424f82b9019a05ac107812482d70524afb816a819b247c2fc80cc82d71c440b58597093e052424b853d2daa2504b01828f094905ae24f814913121aec24b8312824b202c920864d0eb659b2070c01f017e022c35081252a5e022c00f803b017e052435081250e220382092c14904460884400844b2bee091c32580490b062134147821e8117022c29580be8117007c01d80bf0572022c30f891f0bf20bec066c0392dae267c2fc957110d224548d780cd0416083c1068c39124d03364cf96a91312165c34b88b1066609b4518408b817e00ec00f808b019a082c3278651124e59b2075c7e10c9a249a066c01f007602fc045823d025a08fc15c80cd24d64dbc3278651121219b49b492ab0eb6249c1098400819b44ec06640e1924e121a066c01f007602fc15c81dd135d022e89d80bf003e033401d808b29060ae4ab7864b04e61b1a066c01f017e194c01d808b29060ae4a7787c3019a0fac4d782731525033605f853b0ca600ec00f808b29060ae4a7787c30fb617f4a8e87cb092e106c0b584ed0b06558410c89af0b7224040c88a928117007c01d80bf0572022c9b9864b08fd022e05f803b0ca617f400f951d057214f4066903b1332022c05940cd817e00ec32985fd003e0ae411094d70d42266205fc03b003e065c00f80bf029200ec3e58703019a1c9407580e12c9e249c3a487de81d705242a691b509ca48dc12f8199033a12740d7882710de1bcc12a92c481c3007c05f8149019a228401d844f0e0603ac39286a1093e1f2c54d80e1261e51b414a81252bc24dd43ad8366824b1d2412340e182921aec52640cd819a00ec07096a925ee4a7a070c0bf089e21ea066c01f017e113cb3b887a817f00ec00f8197019a049418d80bf019a049400f8525007601d4381820b06f60ebc3e589270b061f7c24e86010a9a501c27281af10d2106c16e8728819b007c01d8197024a467405f8181019a2a6c4d793a71a4a231c070819f28e5038662a811d19360dac8ce89af080633142168658819b02fc066942b0076049400f8703233a03ac3f0867d113a16dc4d2819b11060382066c125003e4674392803b0e0602fc06682a129062a6c4d78525274e18045068d2518aa1534a0384e5110606bc08e841b1192267431e90aa854300ec092801f0e06467407580bf0fc2249ca41821905f105ae0b582a086f71f943f094f1124d049601d801f024a) (ReplayFast.packedGroup 6 0x3b1a16ecee31e25002e178800b001a1944178800b001a000c23786e90db214343b185c30dc21d5c07884870fda1eec28f82dd018212643f58f5a8017192c00540138dd2198c33081a31091002e32782f1074206ac3ab87b70f764b2c3a082cb0a5614f4a8e80ad00d2029417980050bf2002c3ab87b70cc61974b6186e10fda030497d801306162fb46da826518cd0bce3ab87b70f760b2c410842485e30bc432882f705e2168c179812900421d943ab876328561b2c81d85990c6a1b849ce95230fda0bec0c38acd13650bf6002860685e70bdc178830905fa562c002859901121ba43b185c30b42168c31a80030dc21bac32e87570fda03040c380ed0d2e21d429185310b92032c17987b9106a205c16187ff1c8e0c2c3348a2c86171fac77442f38352562c00280590dc21ba437586d90f6a0bcc1a2831125f638dc1948a028613194417842fd88ee0bee37487630b86166431a86e10db21fb479280c1030e147c2858523142d0bde32582f185e214dc17b865285f3117c76b42f7a9de0bc2179c6e10f2e5abcb6d8f5085e318d43b187570f6e1eec16582f101d205e4179876f0afa061c8fe42f18eae1d943b186cb05e203b428482f30c0d06ee343881f1d4606ec72e42f3aa46001405942f18db23c9481c87570f6e1eec26682cb01da14d42ca851f242e11da174caef0f92385c0df8ea2839b073470b8edb03823a8a16ec6e90ec6172c28f8ebb1c5a06e473d42cd801e0902150c10909550a66a4d8d48852b1f8450241c3962e3b7475281c31d950a4e5008a0d0d3e281a139cffb03a23dfa136ca5904da1ff43fc8aa684db2aac3fd8aa284c701f4232829c84af019c03296c6839b2edc75d81cd1c2909563248a191de20bc4715423fa8820cb2113c185030632fa10fd3a7170d087639b95da84071b9c37786df11d907c60d98fd083db0acc1aa8f030781079e7fa836f2235078e5b38bf316e100ee81c803a83bf2d745c383bf16cd07768648fa3036642f20d7c7fb171506b63ee926483570d6c70b8ec903a239720cec25707610036a2d800c833705ac47e81f104062d6c0f5416b8b9e272c5a9415982b205ac51390c6833306245c041978e0e1c8c076959e832358943ef418d8d7e40aa0b5c1ed03ce42ea0acd14121c2078c888414981a257ac0674125a23603ae525915681c32a247c881c120c103362af8af88187197c3e784e526c502fe039807728dd02a60548fb3039a43f2054c1b703823f0201dc08308ed007e35382f7086e10c45b2400f803e00ec0078179010a02a405585991e3208fc049814928a502a600f80850d4200ec0078179015202ac2cc823f01260524109820b04224a04a2988bd0fe2265c1a0875b13ea103c20f898c815700ec981800e8153007c01d80850d42003c0bc80e92792166404981490426082c108928128a622f43f8899706821d6c14c40938b06249c2bf804f12c6151a042c01f001e00ecb658179299e52ac1e88149295a1e344cd86510a563a62007c01f0016003c05480850b3201bc52f40858152002c042803b13e605f400f834f07a20f5c24f93730586283c075841a810b003c01d800b003e024c2cc83d1295a052429a80848153002c325800b001e007c054803b2506002a054c06f282d024e941806f0f66233499d91ed2af50216a6b8a6c801f00ec005817d003e003c2cc86a100de1ecc3da859d15220214507808901264a042e49433093e55dc16640938112126c26d80ed2b161a5c8d787ff299a49dc24f80aa810b007c005800f0b3a00ec3d9859902fa180c3e7854d2aee06bc04282c7097a4a041e783a2810b44ec00f800b001e1664037803b0f6a1a845488603033e024cabb81af0c1205f426d89752bde0f2c22a80848127007c00786a10016166403794ef1521003e01d801f07a2127c227841f001e033450789df2ade2812007c03b07a2002c227864b1409002e01d801f01260b1c1e789270016003c3e582c7079e160c25f80f307a202a428c8e9905e61c0c39085b32b8102a616383cf0616030c113400b803e00ec04982c7079e249c005800f8e821eda005c03b003e002c32983d12cee0fea005c01f0076024c16383cf0b06013c49380a901ca002c3e5812512c61edc2bf88170e7a1d8c2a6854f094e4f54007808f152e218cb528788801f088c8e2833126f1002e054801f0076024c16383cf0b06013c00786a10afe2a343af87670a9a023c4e98829116e283c17484250612002a054c01f0076024c16383cf0b06249c007830b044e420405487cb01861edc2bf87630a9a153c05f82d306121b040cb40c3858e0f3c2c1804f124e0f44a5594ad24ae127cb3b80e10896481c2bf9375012a570438389b70ec6220474c40a98076024c163801f079e06441e8844f1409024e01d801f0126030c0ac804901ce02a478c82cb09260f3c4e7851913561cec47140a982b2030c329801f0126003c0b5821b011e085c41481ab2c525184543942f015210920b5c1590186194c00f803b01261a8400782290742063420f8425093e0b7c054813f043a514c200875b132d02a602489270b0658a42bf89970c0e153c05484ff27aa0bf20acc0c3003e00ec04981590efe262478c82cb079e0c2c2c1857f28c2153c28b816b0d82505a0b5c7cb0e0657820acc0c30ca6007c01d80930d42003c0ac816b0292))))) (q (q (q (ReplayFast.packedGroup 6 0x2c001846f0cba058427841138e82014e07d805302264eaa0b4c0fb0026002c3b185a5120e130481d8584822706ac005865d286e01dc07d801304ba05a489d80050cc65b0c0ba80fb00261d8c3b287570d42049c00786cb12cd03ee0d586d90eae1f840d58005002603ec0b486e10ec61d5c122841b0fda003c5aa81128377002ca80943682c3190453d41138ec61bac3b287570d9610045858ab512ee35b461181130fe903f600596f481f7004c37087ed01f61b643ab87e10016281207dc0130dc21fb406081ab000a03f40b083a105a603ea0d5c01300161b843f68a04833b03cc265883e82eb2afc575825528d505860058af10ff62baa04fc09f1df20acc77d40538486004e00987410c9603cc029853b27ae26a4295951d015a002c81d80a51a65057e3d289c480a7014c29a864f02be06ac0e3415f8db21d5c02987e10a6a1d8c3b294ef2db1014e295864b2a3a1b843f680c102c214d437487630c0e0ba42e540138c9614ac370951d0fda03040b080130a6a1d8c3b2875729065b62009c00b00061b84375865d0db214ec3a185350a56014c29e96c7058a057c18c8a610c96547437087ed0182004c0b0c5f918f1004e37487630c0e108c00985ca82bf1d8c3b2875729de1b2c17e80b281f71fac76640f58fee0302076c211048102ae3fb8af0801b0b1c9c7400b801a54bc0054087814a0672005c08704d6013c025800b01f5021e006952f001a1d5c3db89b90f75020e7908f0d064a394a008c011056e0aac77d40119e7e0aa4788400d80221d5c19c8011001a002c3ab817d037500460088083001a002c3ab87b9291a4dcc54f4083801a1ed49d5401180220034037875701061d043dc84cb0a6a1632041c011001a01bc3ab808312a6021c42987b8810f1d040084083801a00442d1800b0eae2f1400ec0030cba03b2008c6e10db21d0c006800b0f6a00740b0853912aa004200ec00d010e1b64792815f099602ac32f866100de55cc005800308de254c2d3815502c213bc4eb808320722bac00e80f50c8e397441d8ed282c302ac04386d91e4a178c0afc0871e4200340378edb0dc21b643a180030cbe1984ab98f6d095e011c003800b0f3600dc3da8f3902ca4774159839325121e5c0f08f0d26120e6474e40ab8eae0584055800d0dc21fb404386d91e4a0584a1590390c6a197c330806f2ae6002c3da815f000600dc76d8f391eda3c8475d8047095e07a411c4161801a18d4043865f0cc201bcab9800b000600dc37086e90ec61b6479285c30fda4eac3da815f1db63ce47b68f2102c2001c02384af112d057e28f85231269021e006808700df16640374087810e0034a3181770eae192c26785a6810f1d5c0ba83390dc21fb4060875702ea1ee4006864b0016197433180872d862bac0029342810f05d4006864b00de021c32f8661001a55cc325800b000619745758aed15ce2b1ca2e87f9000e057c5798005157e099477784af0c5e0d620afc15f02ca39a20bac175001906ee4aa8bc482eb192c03784cb0b1900360069346813f0aa41538f12801b00340ba8127001a40eca3081750252006c3ab87b7092614bc04f41679ef219147bb400d801a059c0e681ba801b059c005821b001a2baa10dc1670eae1edc96582cb00161b8430485390a4a1fb403480ad2a3a03040528b270ff22caa0e6c1cd1dae190c76d41cd8c8e250a006c00502ce073400586630eae1a143db8741143200343248ef1166238aa006c00d28d62b020e3c0030cba48c20ddc00b15d5059e3ab81670f750676001865d144a293c23c8a6a82cf002c001865d02ce05bc295853528c202b40528afb165211e458a416780161d5c3db92cb059614ac29e884d015a01a413580fb814a257a076c96512ba11e44ab409f80161b8437487630fda172c49a408785ba3b8c1568ee480b3059c1dd8ed6801b000c2378e8480170164a978059001a021c1248087001a016400581cd28560f24520408780b200340bb84cb001600ee03785a6801b002c37487630db200340d581bb29de17440438f4b1db6071c73d400d813e029c02c800b099601bc04f858d001a03b401d9065001e03ec04182c881f70164005806f013e254c319841e813f0164005806f09961b8417883a1013e1fb406080fb005e18543078d2b0eae254c24640fb8182001437086e90cbe198c3308967128e13244a982f6813f0bc41d0865f0cc20164005806f2ae61b8437487650cc61fb4060809f01f6259c29093290092085c10d819d116a2324766409f8dc21fb40608059001601bc374875705e600bc24686150c32012404f8a3485e71b843f680c10cbe198402c800b00de55cc37489470a420124174c013083d0926a1582e88157518c3dc40598eae1eeca3187570f760164078800b2791016600580030dd21d8c12480ab0b86003417c80592b1615fc00280831cf63b6c74e855f0c7e15c46d940ab85e206ac12486e10eae1fb43db87bb25960b2c17980ab28c2547429780688157001400580ab0cbe030400586e10dd2198c3308967128e132406f82f79092106a179c7570f6e1d0417882f303550bc600581cc8493002c1d081cd001640e42d48476839b09240b4c00501f9002e0b48651001605a4a1582f10c9607320b4c00b0eae1edc3dd92cb059605d4295853d109a54740568069014a27ba0b3c16902ce) (ReplayFast.packedGroup 6 0x2c4c59e8b050eea1ada101cb2d162618b455c413b96fa2de45c28775027505fe2e5829908da42bc2d5820302fd0ebe5e48b9508f22eaa1d5cfb7002d0e8e69b862d1a3100f6694803d1a0d0e861d9817f130503d607a8918872b16c41fd43838c5208763128ba08007000c10e437b8006233a0cbc003032d080e001820286eb000c497436f80061da21b5c00314390d9e001938a85c7000c171435b80061f9a1acc00310e50d560018728869f000cb4f434380062a2a19cc00317710cd600194d88663000cacf432f800629f2196c00313790c8e001893e8637000c4d34313800626c217fc00305fd0c4600184f68617000cadd43098006110a182c0032d9d0bf600195fa85f7000c44041078006041a17cc00324f10bde00196a085e7000c34642f180064cca174c00324010b7600195608597000c93842c98006145215ac00327690aae0019426854f000c9ed42a3800622a214cc00327a50a5e00193bc852b000c74a4293800624b2139c003242109b600186f284d748a407d425f851e213212ec96915b1095e0c28b6282a3108443b40fb80b2029c07d815302a2008403880ca844f2e545e78bb517562d8c37d84ba834306ac4d7402b804a00ac27487f28227044c4fe8a0909720ad419140f5840e1ef203cc0f5123100a6095812d005201e20a5c14b034101e603c84828333089c0cc8b70838f55ec0e3425595c609263158ae684871024242423995ba548456c423795e608ce0558af484370a5c55e84091575077638c87d70eee2b420e6c6311a2d071ea6b80b10166005c0108071029906ee5c581abad1e2e1a0d0cdef0c4637f20becbb30c422ef20bacd910c5e2e6a0acc457146605620b4c1691a5105660ac903b10ad05a62428de91242381a0b1c6fb1b1e366c6d58c650a861d4a082c003084a0df40b192ef020a0214114860b2d9d059e5cb8b9f1692457c5af41659ac618b46ba41638dce1cccb134161830a2642082d2ef020a49bc042415f8c6a061a0aec15d165a188c599415d8c5218bc592414b8c523cda08fd03b025a04aca418071004215549cd80cb002d044e81781f303de4052080cc11086a3242041c7e9178100460418b7916ba25c45be8011170903f653181e914c901160228a4703de42f207dca4703de07d40ee40f583ea0824069c273205503063188d96815b07d452340a7814e08040fa82092035029e0538c2f21ed029e0f481f320410166a6b8059002d0296558843915b1027e19a85ca813b18c43178b08810f0cfc22c40858eb61eea041c41516b90176207885680a72e540298baa80b30544986815280a72f242428bce808f0ae411b404583d20eaa01bc1e112c10076383870e802719449f240118bea0272006c15d09f5002e3ac8546800f155442e40058ef2240a001c013001a000c0088100800700140018011000e1b8436c87430996540440a40058022000c00380fd1605000e0088007000a0074121800d1ee6000c73d855f1ef211bc4eb800b0dc2197433183e5060a1e94aa08dc8803b06ec00340058022001c00e8243001a00dc7168f73000639ec2af8f79001600143d28b1e806f00347b980031cf6157c0039369000b0014005865f0cba00347bc82990dc21fb426c401d801a004400380fd003a237c73d401d801a0074716800b00063dcc25a81630e8250dc1fc8f2105460b1406e8036803b002c3ae80070dc22682008c535001a029c00680110dd21d8c08f4011801a00447bc801d001a3dcc00586e90ec614ac89d85c32a3a057a008c011003b194400340118016001c00686e90ec614ac4dc913b0b86547402389c4800f001c008801c800f00340088101000d00de0068f0d008a3c8400180372376496417796f126ba020a003c00d1db6001c02980110016169497b930f0ada0164265807c80b3000c00680591ef212dc01b865f0cc605540bb817d02e239ec79c8e9d01ee0adc247839307320a7478640598016487a029c00d0022002c32f865d00a6073414c405380a60034008800b106a3b7c0b3814a80a70034008800b0006197c330805309de14cc292874129320fe425281cd00b2027c6a481a11b86362c042845d00ba1244003943b1dad02167b587a91e5d014e00680110016526405381cd1a92256c023c00d1ee61ea479c40118022004e00580130cba197c14940138dc2013c37480490a421d8c12f800b04ae012c7508e5719463dc2008c00d014e14d400886e90ec6003408f40118dc2004c3f680c10c6a003400180370db2197c3318edb000e1fac2958f5b015a3db402384af00a63de43a1819d12223ce4786801102ca1e9c3544053800600340568f6d095e011c76d8007001600dc72d8b1d286e0fe47908f3905460b140b2823928f649640f096f12742020a009c653001b002c3b1800d00ce004c029864d04be4f1a029c05300260ebc006405380a60034135804f009617f4043405380a6002c00686e10fda09b2029c64f00270034009801d8016095c027804d00961d8c32e865f04be16b40528a7314ce29ac537869f24663b0a009c00d00c200640058013000a17f42fc93f723ea007404280d28027002c006804f00961b843b1825f0c9602943f68a7301ea29da006c00d0026002c37086d90eae1fb414a400d80a603ec00982330016014c07d800d2c6a044c0b480131352352437087ed0182)) (q (ReplayFast.packedGroup 6 0x7344cb8759039e1efc0bc8f190a6a003c8e489270afa4f2ca6f92810426082c10882f5068224743278ac30a3e0ca209cc599039a1efc0e78179132e1d64133853b0a5614f440b878d05ea04e20eec45b0e660d120ecc6fb081a1f5a0ebcbf1169618c45f541cd839a1b0c362859903ae249c425817483af07342cc87bb1372073e0e6859902e907362cc8168836305e494041ab802e25ca0cbca0b087210ac664417f854e45720bac0110ca505be74583348157106484180aa82d3012c784416582b6540c1e1416383ae073cad6416185c2248a0acd1010a4653920a8ce0b15be0584674414f815a26ca063c7f71a4902b605680c71a8500de2098951006e2dda0a2c64b002102b631486231a6d0116056804482874d2c19c40fb81f60e8a00ad519002a546428586210c522e6209fc70704e5007e041801e827b0b747db9150827346cc25f951b237e3a6203cc00f15d1004609c80110bf201e45744139a27604e209dc23915e104e603c8af500f2035e295922680f3003c03c40a1832e551a03cd13b002217e403c80a115d2004403c80a1156218a457a40a18142035c2fc8b8081af02842fc8d430c6204ea063c62f1a5502862fe85cd018e2e2c5be8b7116f218d4af388eb10aa239445981890a8a2d7408e877d080e135c4df867f0ace07643c3879108e602843aa40c78c5217f46838d290a8a06142e6958711ca22cc44380d7270a316408e85671992031c6ae40d79a521dfca0b84031992261c62c40c788fa135a03cc0110bf2031c03c8ae90c522ac203cc011018e17e42fe80d7027233f42fc8b810bf231342fc85fd01562f84051811d0e060a043c18078827714ac68641398022031c3148625020b14ac5bd40d7802217e43f78d1c818f17e42fe8af501562e2c6948d431a0e31645f4818511fd03061b6811d292502ae20c80aa80f317f42fc8079018e009caae812b0181031ea16959100524944060cf8b03d23e22055d5690e220b7c9b795990d5601cc1608c0a80f353bc9b7954680bb06140c48b7280a7014c1e24011a2760042029c5710ade06c452a401180222bcc007801115e6014c02e81ab0022014c29581cc80bb014c0088395015603046a085f717de58a425f853d007a017403c40c18156014c00883951a8217dc2a68bef2c5212fc81d853d00ba115c20f8143018d02ae00880530a563662029cd5f0023004402980c115ea02ac29a853b0c0e59dc5f796290cde093c09f87bf057a4a0417a849b123a1bf49348181042e2b8456e823f138604ea060c00f00a7014c2958af5156201663188ae280a7016402980110a6a14f43508607083e153406395d1028600f422b40598182014c2958058818314d400880530c0e14ec29e8bef2c520176060860700ba4a343df873b0e6a035a03cd5d10055014e00885350a7a014c303854d0a561a8420f80c72ba200f422b8078818f172c495822880f353bc2ec80791715014e00885350a7614f4303854d00a626bc17b803d028a4fec2bf8785004a050438093a3109a098433d82c304e2109418787451ab9014e29a853d0a560044303853b0e8e2fbcb14847b00a6030640b81411279014e350860700a60176455891d020a116c3588aca80a753bc94687bf0d3a1cec39a805d00a500f62a6852b0a76503c2bf84a50282097a008c635002200f40c38232807b00440dd801101821fdc295803c818314ac1d140698f5e0aaa02cc1ab0fee18c468a403d8c5e030200ac50b02e9004629a853b0a7a17341fd8011007a005440b88611e4602143df8add0d3a22bc09e8ae1158e2b94576842708120f7200ac03d00220fec1be85350a5614ec29e85cd0272016400a841f15ea0544063822300d205bc163814f093604342e540c788aa031c565829282a32b840c087eb02772b1c572843d15b9031e2138455265e086c56c8ae515ce586456e4015818e067c1cf8ac30056100c21284a3090627b412688f503ba24c494e8255165a2b6c5898015167d01662e6869d0d72016209cc5350a561efc34e86b9077609245708ac715ca2bb41218adc80b309541dd403d802214ac12a820280230fec1be85350a5614ec29e86350b9a061c00888171e4602143df8ed90d3a1cec39a88af060a00f420f80590452172c08f84d1027500f63df87350e761a7476c8f230b9a00f406b85cb09a204ec07dc62f0c62342a06bc5c129060dd44128142807b11ec01e405d8b8217641ba882500f10166a41834f02720e82008c635030e0fec29a852b0a7614f40ac87bf03fa518c06b8011083e115c0a1815101f6017420881e280230044455887908b62b2c21240119e461efca31818100220164317827c81af05643df946303fa11ec791816300b2107c22b826b17f501661be80d700b208a400b88ab035a044e8fb833f0645035e35a94ef0b8217645fd8e47084a06b41ba82ef15961c8439c86d50952035c4e6811282c70ebc113415986fa173434e873b0e6a1ae445786b1060a12a40b1815907521ec40b2841f065e08a20b2c7b102ca0a642e085bd10621b2a0b2c83907ee16fc1b741598e6a1ae439d96550e821a741be85cd1db205fc26886f10b823edc0b2840f083e056409d41659156041418c845a82c7103423d805302ca1bec0b187d712624a740b443198d5a064c18c4249873e100c1248b0715ee121458743bb9646) (q (ReplayFast.packedGroup 6 0x6e456781e106320cae10290c08633045404d80b7048d0b665b5856d20d901ce486807323f90b5e26284828487082c12142b986562e2a145d0e1040a4122130cd2d0c5e353212bc205208908fe11f81ff03f6404a11fd021040a42f20f1c0850761076e81d93730afd07664be8d4a831718c43168b2c831305b47a44185967a045c59941698c9e00420a8c35d05b65a1a08cc35d05b6112cb4392251dfd045e57a81170a6a045c292800f0b62080a08bcd291a0e175c23c8545022e095c2d8811915be003c4df81512bea232a08ccd070bae11e426a85450516095c3bd82df0232239c472880f143e22cc49991df031215a41c396c502d22d0a08cc28b1a0e175c26a85450316095cac38119039a0b7c23c86f7156226fc1ab88d1179e05a620c871122c1046634e86650b6207840c28b2f047e057499a813924f5045e0c58257022e19a408c88cb02d235bc58281898a8a176c4df4169823223040c581170cd2199c26a8d290bae13d208ccd2904ae062c1ec81170cce19a408c92752bce05a42eb84d519ea2d0c0f193ff126105a612b811924ea0db43bd86570f8e151445695e70bae062c12b877b04c21a742c387a126922d0208cd1d124ea35bc58286c90da6062208bc1690da6045c93a81191ade2c140c4c5450bb658ca08cc1690da61b3419c8d28822f05a416b82d90d9a095c1b6818b0ef623cc4278885068219c442891df08ea11c45918a5b001e177c0c4840717560e3c1c48119022e0adc40181db101105a612b836d03161dec33283430a8a152c67c8db709aa0cfc442892903b22c8c6ea800f0bbe062420386c917560e2445183b9101e0c6415c81692dc90d0e19f825711e60d048ef8343164507662ee840903b10d0e44788a50d910d06442836d1ade2c1420396bc867f095c8e886c9160a095c8e886c909aa1bdc591833988f2175c482428b95ea095c6838d2922be2fa20c5cd071a5211e42eb854504ae329c47d88d3137e2bd20b4c6270316363c2dd854102d2503212bcc5f18de0a2c473958715ae003c12b428b98de1bdc2eb847909aa4ffa12cc28b04b10cd619a8d1d0c1e18a43128d1f16fa003c2958b06866b44ec6944333ab923cea188c31112cd0cbe3278144865b19540b5c20902d50ca60ea8bfa858b265494588d884a74ecc12982c50d46586a18cc3191a3e37fc34a8d7e863318445d58b950d2a2f220c7c18f19322e2a146c28d0d590c460078976828312840b481410b0505a62508168854f1b9c36f80e70529059e55881671719006600c82a682eb00640ba41618032058201ec0190079004600c8010828b00640a2409f8032027a015c0190055067600c819c861f00644dc42638032098a182c01911190bee00c897880ab006402a42f580321792174c01906650b8600c832c85bb006433b42c3803226ea15fc0190621002e00c800a803b006400e406d803201b215ec01911610a0e00c88ae84d30064453424b803222620dac01905f506ae00c88788337006443240078032001a0c3c01910b1037e00c884c80fb006441c40678032205a032c0191029018e00c86ec80c30064409404f80322012026c0190fe500b600c802c8097006403e40498c72227200dc247141e0fac0cd401980c200644aa8063003618d402687d3036a04e40c382408037018c030824b003301343e982dd057e01840318065057a2554033804f1282006400d81a7009a1f4c024804b0a6a1b0405786070355013e0268955009e037c2f685f30bea347c29a8a20809f013c024872509ca148206fc0df0c6a0b7402687d312aa55dc0c3828281bf037c16e82c32aee00ba06fc2dd057a0134024804b1776170406f82690c3a18c451e4269809e18c41348bef0fee290a16ed13b14350b1e0f7902c85871fe402642bd8092012c11082c2836b44ec15e804c83574fdc507402f805e2e0a026ca130036013400c81ab034a0b1a0d5c00f12a904a6391826c809b2554007806300c20194033804d035621d40948595230e17ec20c868e825325540d58875009a018c00d812900c20904024804b00ce25cc0cd85c10bf217ec06f853e835701340318061048201240258810809b018c03082410092012c026941707d606aa026c063009a012c03283d7036a0dc41d942c780c2018c12082c38092012c0d541b580ca018c1eb801b12aa04a403082410e061f2c024804b0e660b0c00b81df07c606d436885950a060d0a161c7030f962554030801910ea0fd41f582e904da02bc2e0866a857f284c3fc89fa84c31bdc13042bd94361fdc506401f803e00da153c10f15320692149c4fd1a0d031e0638d28850318c43138dfc845b56c40f78a2282d305a41168ef502e24cd47879548845b4cd411686b12a9108b62bb89cf0eb24cd4395822d0a4a1cec3f69205140905a699a925b057e1cacb0a859b0a4d050699a925b057e05a40a0852684fb312c64983bf1a6509ce0f9900084e31df4b17426b881e2bcc207826b08122b72135c40f158d099e380886284c3151426a92b08107020c01b425f95d6095657a87fb15e1093e0478bfa84930dd41a7424382124be211fc96b15662ccc3138b1284734bdc03791da807700ec2d742338f7640dca8f4227899a260a091c0f727760e14091421b8ae24622101c42f0ad507f60078ac683c717bc98f41cd801e2bd209cc1390b32) (ReplayFast.packedGroup 6 0x8ac07b80ed001e4a4c3e59483025a518c014937300ee1a6c13d81070efe03e42f880a90f522e9a07cc00f024a1ea462a8ba7169a12545e340f78cd655ec51b89de81db13bcaa3841b007e08ac07681f5019503b601f822f01da3ccc44e40ed84564dcc329405f845612cc0db805e8137003c6c38631174900fe01f85f10bd6026c0768d1f0ca600fc2f885eb09de177c04d80ed1a3e3474007937301ee1d64b3891f9048e283c2ec841b065a2df207bc03f0be217ac2ef809b014603b468f8d1d0fbe1b748d787e308364dcc3d6800f01ee032c12392b31f3e1fac1038baa81ef13bc2ef85f11a3a55ec63140eda526003ca7e827b048a13bc9b480a30bbe17c468e87ad18c631246908d2904ca0f3416987eb1f95026e01f85f117b900fe277800f252603b404d80a317ca03dc01f8d79293a122c4498bdc807f03dc94980ed01462f94277800f2ab200fc5a58b4508f204748588d79091500fe07b80ed01f2028cb4b83f107de0fac2779293001e35e424594fd04f609145f287cb1e661fc407895cd03120ec42959513007e468423c81d6807f00fc10389d0807f1a7414c874109a24ab401f810081f303dc00781a905da091207bc0ed014603dca41874f20f903de00780ed0146026c0008247207612cc5a340ed89de551c7e1800f29fa4a4c79980f1293a3e64007827b1f9a09040bc817b1fba3fd43d4838518a903ae0678725052903860ad812281b704bc10d40a18f9a028206ac3d51a81032e32a8a0e813f1d841a7408380022b3a040c1e1010501fe37782a680e7085cac140578ece027a01bc2ff06b50096012803322fa46443d38c5480670e0449d402f81c2184a012c429006e020c3fb807e8047081c1049010801b008c75e40018002003400782a300471f443e78198801b000475e800f0545000600780231172008c000903b26e62b3487f911b0c7e194c5c140018046518c040800d0002008c81d8acd004a40ec2c184bf0a3219e40078308804b18e4017400da6e6008a000c0810d36003c29580810066292437f82b301b6008c81d807302b603fc07391f701960c8419e802500ae0e6407680eb00020354508951b0ada1a0409a886d050d0006006953500025842076c02301ce032c01094ae81ab45540d98ff2818b146c19182a705910206019802301c605cc10a82408067008c0198feb0366453c07181730599015e0f8912e806700cc011805728c61a6a02bc033004640ec03980ff00ae23a41dc839702b6163c422889b010203141e382a905661bfc8f481f113b9031601980c5004502060198023207601cc07f80570b1e211444d815b072e020415783c7018b1ea49b980ea810344a40d98fcc80e73e940d990ce80af40ec13f4033801e00ca021c599012500ce45c8023801e091c071824102f6079c122863523fa23e40aa80230176010c07f8033072607ec2b88133108e238409b84b1096a2dac4388a1129ca0564119892725564b7c0d04043a0b606e47d240338046091c07180330af20854a53824123fa09140bd88f90c6a079c3d4805703723e940218ff32a6a235c2b94043848e038c0198579294e008c02b81b91f4a38bc542821523fa23e4120817b03ce1ea40aa94fd0086424c15983c7112a20f42b889f880af091c07180330af208541208155294e008c82d80ff00ae07ec098405780463e640df8613048e038c0198579294e416c73e821523fa23e4120817b03ce1ea4122863502aa53f44228847113623842b98b6b0086424c15983c680874de41898a488067008c12380e300660b34213824702da05e40bd905b11f2079c0fc87a9001e2d9c0f18b868067008c12380f9037200cc0b6817902f63e9447c81e703f21ea40b2811d001e2df2019c24701c60b32011c24701c60b3412380230063003c122402382aa091c0b690c120d63ed401980f700ae04d442388e102f6079c0bc88f903a2184c01880430045015e123817b03ce05b42b890c0808701dc15982a9055e0adc884910522064474a5a8072806318d402b813680470554123816d218241ac7da803301ee04d4421823d0c6a010c0bd81e702f223e40e886130062123c3d593af096244744388b6b0ce63edc28c8559220250f4a72803923ee008c010872d057d01ce18192d92b9259b41c84033822a026c12381b907260c6401980e3010215e403981e701aa430407b8397073623e4882817927921e3431a84ad23e21e6c06240d5822a026c01982470177038c10896e280e7091c071817b00e603b48604073810215e4039839711f102061238215067101ce12380e3001e47f2019c1150136091c019952f03cd00ce0dc81150136091c019833f00e643042b881b9022a026c1238033067e01cc8608179072623c48818acf01aa0c64489884326ae0c3c88e4073842601ca019c00f0372026c08a88f9048e0cfc1a094a721820e648828acf0102035418c839329fa09040bd81e7006620ac05d8321053e4b7c22d403383720e6488280d500820c641c9809b022a00cc420953d1226159416c4341813604541a042d985b2447219fc33f013604541238179059a026c1a0c0f1048d0cfe04d81150af2091c07881150136091c0dc88f9072e43040b682cc86330c640f08115013606e419cc24701c60e4ca7e824123fa05b447c90c107320e5c8828579067a253a18cc1150136)))) (q (q (ReplayFast.packedGroup 6 0x314c29e82d50662046456140c7801e2b7204bc62f0c5234aa003c0070522170a026c0c71a4d009601282811b420e0c6d84025977a08745e74021804e008415a804c803f1d9c1b9810f0335004e009832f235e1b94134966f2a9e0654aaf8139003e082c03982190cde05d414484632856240400783d1037e2b9484b91810ac2460a00fc53b0a7a46bc37286dd2ae246e42a693910b36037c0f385810461004e197955f032a553c0e886972c524e44009942b003e109c22b92f30196247c11b401f832a07449c8942b0026166c2cb96292ae246bc04b80192abe1a5c7db954f2372153429e80df03d2013c00f8741033a0ba417a889107c2106cb4b8024803f1b943788347003e23f409d41e98dca1bc40f3849b044e2e3a0f3c74105760f6a0f1c0650afd075e071951314ad074612194b302e906fe0078a50837707cc87941b983fe07a481441b383f607fc80b41a1a15e40ec08491bd05ce032a0ccc2970d2d06461d28452813f027c1fa82f3127209b20c2d3ef23a61d0a0bec7590f0647e40c24179a93a047a04cc36701320132060c183018103ae3e88fb701ce0be407541698fa206d4175802c82cb03cca02416384ba2bd208bcd431a9a18440404105822e3552040d13b020a020415c41058102041489d81ba820b2e0c0828b8302722dfc89d862b1715056e197929282b305e4097408182b22e0c0ad8b79156200d40b481591706056c5bc8ab1010200d20acc15b16f22ac431a816302ca2dfc0ac919d0c2a2e2a0b2c16502b244ec5c586350092087a0b2c63502b62de455881638c0200d20add13b171614d45c187f90ff62e245c38f330bf60d445c0415996f644ec5c581591e6617e430c8b8282b344ec5c58b872d522de43fd8b830bf200d4558415580c61efa0a5c64f048902e605c8c188287050c05c8c1d0fee306a0a1cd190fee345a09bcd190d5e345a06ac0d51a8504d611f82070412080480341338412081c80b41318656408a097c00f063d04b603787b3028504a6102904c824b17e42054123a0023e140e9904a81d306a4a89808f14e901d68b59167070e45fa030c3ad280100dea97807505be0ffc3ad933b05be00dc0308213064e01d4007844907fe1d6c4fb80e9024608f417d82368247018401b844905be01d41ff8371140a55b41338252806f01d4a7e93d9006e09dcab6403785be01d41ff89f70fa20dc4030870d062e1ccc01b407593ee539c030820f0a6a0912030c9f701d20b7c3e8942f26e24bc4ab182430112539ca66837900c20b84016853506aa1c843b393c500ea540441484a909024eca054cd9901521cbc04e411ba1b208148214115a85605d2083cbbb02c62fea080d5af03e607bc7fb40ff8f9a04a207cc2f31272092207bc9a3013d03b60a5817d179d0386aaa8df081b70a4c68240af84ae436a031c52b02ea193c29e817502f2090489d8f330272057c141950d00c6170c49a409b8b9a3ccc04d80af1a4d036629d874105ea168c3df40af813614d43978ae480c714ec32982c300c6126a054ca7f15610286739855b2b4d026e29a85cd1e664ff2046c0a7044a2ac2040c64d0289017619e94a88093505c0378f231e661dfc38187cb0a4a1c94300965509ca46d41de826d06ea0ad40b0841a80831fe4575403f806a33e4b548334806b003c94987cb09de00fc38887e51e4a1064054804905460c1c18680350082539c0748d792b9a09d412080af091605b404681911a3a177c02e90232212440c88b906b221e446c86080d9096a0382020c035007e1c443f280490602028420c84ef001e1f2c34b837b0dca064468e85df00ba43fa01ac03f0e221f94024830d060e1f2c00782a30152028417784ef252617c4040907d206244d401a91290236047402080d9055a026cb2a9152813711e4239885e810317c401f87110fca0124054841909de003c94994e701d235e4057848b011a06440cc911713c241aa024c0a9007e1c443ef87590fca106479284ef001e4a4c07c81a92ba21a2424480490f5a026c2f880db29fa35e4ae6939501da3cec032816d06ba461422c951103be020438a40ed8e2203b206dc03f0e223c943ef87590142003c3f2841901f206a427792932ba21224024809b0be202a48a9907d08f20474628404989de003c12280490b86132c97b84e50a7d026e007803f0e221f9420c80f90d1206a405487df0f5a026c07f845901ed026e01f87110fbe1d6400787e5083203e40d491f90f5a57443448f25001e57346bc94fd0eb2004c425857f01fe128c22c9511194a1db42c8809b01b6436a07cd293007e1c4479287e5083202a40078247048a35e4ae688f90202045407c85df18c6347207cd293007e1c4479287e5083202a40078247048a35e4ae688f90202045408380f903cd0456277848b0be2224c438810703ce157c3d4906b030633b2083c651048d0406007824709de35e42458b8511262df2054c03f0e223c94a4e80a881f31ea469240a1807e1c44792822b014202a69b980a8814300fc38887df0fca106400787cb0142246c34480ff227608ac22c80f881ff2b2c9d8815081f304f407bc18f11f903b651895d28153194c02440a1807e1c443f283010f96003c20c84ef014208ac34b837b0e4e063c22c82c4807f13bcaa3803f045602a427780f701da003c5a38b5d11de2df2054c4ef007e) (ReplayFast.packedGroup 6 0x22e002808a825700146034125800a20ca090c00511a9047e00289f4823300147234117800a22fa089c0050a3d043e0028d04820b001464e40d7800a306a06ac00515e5031e0028602818b00146ea40c3800a331a060c0051a6902e60028d5e816700146c240b1800a3502055c0050849029e0028608814b001430240a3800a1e12050c005083d027604e80a12342157485440a18abe156c856409d906e468a04cc24f0349023604e818b162501f6002860680f314aca89407580ea2b52035d0310966408c81d8770801b1d840064059a03607047bf404d809a07245414053800a050c05c4051800a0352026cffb036e3fe2024c0051c6d00f6002804c807304bc2cd9698806b55c401e4027800a2812003c121000b00e40078081000a44ec01a4005800e1fa40138004808f03140894021aaba069c0848828800f00e4007913b0042105c002c007000a313a01fc94b136900e60028ac68057065c0154035800a3162015c9e3010100860238039006a00ac3ed87dd09ca1f2c0108050805700fc01a80470fb6001c01c82450f9646d40b78049008e00e489d84e500b200d4023939b007e01ac76c94632a1a00e43e591b50fb605bc01587dd000e09142fd800500fa106456380990186071ca7483c500a618f4639406b80721f2c01a80470fba001c89d84e504720234035845900fa01e204cc039010101ae01a80470fba17ec272838b016601aa046c035000e011c01f80390f9646d43ed816f048a012202cc059083501e6392826c80d7139404c405987161162028c725049101260228080808f505c01fc007227600141db889c807300140fe4035a33a001c0028c59189e3ccc1c640298ff244ec0e6913b00521fe431a82d506420f643e98a05031e316435286f51aaa1e0435c806b0f72096c1dc84f280531fe42f68015a2762bd2002c015000e44ec0028d491aba00e457840278c2218746a14005a276001c002800f010200d438491e52526100c0138029007e35346608bd30f8a0db40c1843307be227c443865b0772230c0238d4704e234b201fc035252600a48f28027083617342018709000a003c040913b045e00fc6648d290182063c16d82f1082d00fe01c80048053001c002800f010244ec08b861d000e003c2b14027800a001c0078081005200fc69c877f006a4d143148026807f1dfc0028035268a009c01cc00f0c3a0202014c0050efe00d49a291ff001e020489d802929ca001c040877f005a155c17e40298efe001c916964b0b6a0bf401640278e12001c0078245010244ec08b8d4d2dbe2fa48ff8d071a52222c051811d01623e2c014812b004e28aa01ac005001e1dfc89d8007282e100c01a93450072045c6aa8be923fe0994683880d1a5100e6002800f010218740038d1f000e351401a934517c644ec6a68005001e02043bf915f19fe47fc3148d38806b001c002800f010244ec01a8d4d0c6218bc68780491a5900d689d8005001e505c20d84031e66020401a861d199100d60078081045e44ec01a85cd0182020430e8d28806b1f2c213813d031d00b613086170c3a34da002c00722762c84003877f005a47fc5568ae515c244ec57a87c515d61f2c272803515ce150c3c885890e06505c392826d00722bb4223800506da099456e9345157d00e603594db05a209444484035800e0122016c00709c25224574913b0c4a2bd200ad13b002a003c3cd800704bd00563cd8007113a44ec01680150bce173401f4015806a06bc00387fb005a1b8c122879b002a464c6a18d29023e59d408e907d20f617ec2d28d0705ee1e0c11d89451aa900d63fd85b1006900b63cd8254802b1fec66487fb002a101c57a40158f3609541b681af002a1fec01a802d1a5204744bf8417059e0d6201ac007022d00b62f38d28802b1fec5c587fb000e33245f484051a5218446a18af5048a106c117811d023e41d2003d13b02b6001c08280d7001e18a40404007865e00e4003852b005a1944b36853b29fa212c4938014805b5a5cb3687590a6a001c01c802d00a2076caa38703083603ac5748035065a2e42028c653005a166c06f853b0a5614d4381800700721f2c05582e900a204f4393845702260a32028c1a908b247dc053808d006a2e42016c52b000e00e400a4007807201e44cf87030a5617e4ae985d902b60164372818529065aa4ab8966d018e001c329802d256601440878ab080a3551c01a8aa519f618ac0b3402d89d61bc43ad80130b36037c14785132c06051c12c802c800f267c29585f90bb214f429d957105ae59b43ac9697050a19448fe800700a200f40094051ad2e0b5cb36875b00b6128ca41841b05a601441d880a5006a00fc08e8cfb13aa02848564007a3fa1764a41833306be106c1698189000e078c08c80a59562029452880ae823300d401f8cfb230a18bc0ef410f8c5e2b9a063d6a90bf22b1c01a8c4480b317e4b5487110fbe1d648db808100b200d43188cf680f317e457a80352d52341a01cc15b0f96043c03c96a90c3e17e448f840b0806106c01c899f001e07f406384e70e2205f40c08b05167a0db4ae98b130dee195c26886e50a7a0cc408c8ac30e3e25b2087c10f0c3e01e2087c00f15d2003c0ad87cb2d5217e4092891f158e2b74570813b080600e420d899f06da2bb43ac87d90302195c37b91b70b862b8c26886e50e36)) (q (ReplayFast.packedGroup 6 0x1b42039c00f00720f440be87d10546014447c406ba08e3ffc0de81d5203a0464821405fa1be414c0de81d52172046486c4059a276050a022c045026d00e63a880390285014e21380cb20760622026c329177500e604c8039087e1d440398081026e014c0268511025e05b40b9803d0c62056c73590011fee04640fd8ff8809b025419780950a6a017c01c843f013201cc0408751026e014c04a8427009a50ac34b80ca809b020402c837f00d601340bb80bf01bd016604080cb030240ec0a4805880bf194c04a405980be016204ac751004d021e0b38aea80a30fac3e882a3018900e604a8321010e0b7c1b884010ea201cc0408099026e014431880a118b202e407d8321010204dc02986a1007a009c08e85f3200a00140fa85bf00723fea050c321010204dc029837100a2028435090031cd600f2050c081026e014c1b88051014240b4ae6805b28610286013822b0172051482685f30079025603987d1012a04f406b40998ea205e204ac751183a01cc3e8813c810f1d440a14073801e11040cb40458a1e014a017c70701d500a602282230101007e89c8a81010d00260d98073048a007c0d9800922761162004c02f00e60cbc0748029031a007caac8159036657440d48761014204ec6bc812f02da0024a738111095500260408009013246dc04a40998eb21d9c2a69159233a11a4af284568013002404c820520aa074c7d04099a002074c7c24009a3363f948cc90a52096002487140958afe128a015c1330251008e011828a803f01cc0d982450a5606cc0398245065e02840148073036604ec097816d005e05643f880812a260a2c01581a9003e0ec2043d415218d01ce04380a1036600bc014813b0ec2020404592a300e60a8c08180f4810f02840d9802f0ec200a4040813b010e0a841518bfa810f03fc0508029036600bc04c813b0d12020404a87bd17f607bc06e80870dbe1b9c19d80f681bb0e9c09d91331f7a037434281910f46449449b82a52276116422b832107260d4c435868a810f00bc014813b014206cc0d48099010202545fd83a70f7a07bc8998fbd01ba41d40ab80ff141e170434487610cfa44ec22c8457010e0c841c9826d0e0209e415881ec812b00bc0d9809900e6488c04a81612276116422b83ad0739058601480a1005e02540d981a9141e17043b082aa81ff00bc0d981a90052028404c8a0f0b8257443b0819d021205840e1870701fe0daa0e3c0a7141d070e0d9802f2ba205840509680833b00bc0d98029014204ec3b08081033a2fea04cc029027602840d9802f010240ec081809881a708bc30e861b01a60c94612419d8e0e011a0cccb5b0ba505ae0b588fc82bf0664a779584820b015c0fa8209201100be0ce802f020a0284063815e833b0284197815f805e057c01481b3010223a44ef81c320760a8c0ce41c583fe081485d41bf82da04ba0a5c52b01f500be0d9814b036609140df81c50a46535c0af8029036600ba0e2c1b302be00a49d0802f81420d2401741bf836609140d981c5037e07020e2c081016e04c20e0c535022506fe01481b301021f3cb0685c5032a171cabc87590dca1fb418d80a9026106360bd812e820b1f3c01481b301020414050813b04520a8c0c681f3005206cc04080fd0d7a40ec1518228836f02040dacd0f0c6235320d9c00f005344ec01481428307003c090417da27626bc01381bf03be18a426980130c5e09f20bcc52b004d030669989af0fee030206bc6cf01ad05be1b8959681d30834074412b8ca205f202bc2070305007e00f805680d303cc034410583c205e2061c5990072056476c408b81164504104902a811707d4b49403380662b1a016c08b005a1fc405c402d81161fc46a6808115ea0914b6f85ed005a1be4053402d8c72451c037802c81171fa40408433087610e40618cc10116325c3e8812a8187020421989e70ff210e421d87e90186022c082812b827a03360559514800f001c3af81e10546029c27780c70aaa04ac0d980451ad656241b483c5040207d482e816f0c36185c2828a1121f203340e2416f8ebe1d640b741b3800e1d7c0f081b3014d05be0b7889c8367141c02340c5874e27da059c2e5046a1f440da873f21a500fe01f894881531cbc05480b30be20312088c11123cd019e32880f109962ebc03384f8835f2e946db86311b0d06964ac803c806b1b9437885850afe165c7b789e50ce900460088034833b07dc4f48a64825304a4873409381c6024a090c12115cd04c60d9813083372ec487f81ff2061048689d8af501aa010489d8af50a5618ac571402995ba0484561819b15d600a406a412186fa1c9c090870705b60dec050932e8243035439382dd03362bac56e87f915ea2bb455f844d08a21dcc56c8ab102424a6a0cdc52b15c604e4573913b0c562bd20cbc7f10285063e0318142831745040f09049227207948de91108313005c1f58106830b061429d84a880a3014492f840082a31c9c38382db06f605420c0c0010302091a0c2c1850bfe43b20c2c5ff0aea46920c1c205058d014617292ec800b01440f080050c4e1b6a0c0d03b096505f63dd830f0f6d009622b830b08b500160028024826f001409b40ed800a03b206dc00501b502a600280a882cf00140ec415f800a09aa0adc00508f5051e002815e8287001411b40bd800a02f209dc005081d) (q (ReplayFast.packedGroup 6 0xccab1824500760204028803d007e313c68f811d04e641d201fc033003e003c004956300a20204122803b007a2fec084870700d6186c30e82cb1a3100f6007805f010100ee00f95530011007e00f8039001100d601c80128067003c000401f8066007c00487510622003c00f803300121d4416f8359007d00ce019801f001e000400983eb00b60564a184033803e003c010800100160fac0ba92b3025a50c2010c00f0025007e00482df00de100c00781390ea2091400086a107d600b44a6801f00420d640db4023805a0272009c0130001007e00a81a30112031c47e401983ea081c0cc401581aa0054020800b0032263c00a4019802a1fa40a181390081000e00187d10022009c00c83a7003e0204399845b06c20d741af953b00462fec029802902121c1404f40298102029c029402381020e9c0088aeb0046061c5fd94b3014e1e7a011caeb0022031c011879e803f009c3e88011001e07f4222819f15d6007c1b2836300461e7c05284ff00d1007e57580112b92031c093816500ea18ec1584019802250bc93392f1112257240938019001e058c0194019810254e48de801e80071f4400883f307ee00a40408035010a52cc00f808f01ca54e4914801909c6000c1af8a8e806b1fc40134029833e1d6c9358027005203cc011807b00ee01b2011c305062100460088009006a0dc40d88023048a506c935802880470044004803506e2090c1bc803b0102008c005935e80770024008803506e20fdca17955901de08340cf823d00760b0444893b30096131c01c403b847a003c3f88009285e03bc01981630e4e02cc1af834b04c624d201ac009285e5564077926725e2597495b8333112244ec007820b00660ed40b14029810a009a009c00b03510046004820f010203bca538499074e046c008803902fa54541994011841e09140778499002203641994011841e0914005955d1e7605ec07794a70932003689d835d02aa0c54522845a80170cbc89d80110016003c00685c50eb204ac0a1400baae244ec008852b01020004a7e8d792a26556407886510a6a1a5c42582d72722128c009809b02aa0934005818500561d042e186f102325a0405e8959035d004e89d80090072004a00bc02b0286036c2f8803c802702ac05e81a48023005c0e780170a9a004419785c28023005c004801305ee028c008859b063a000401c854d0a561bc4027803500520ddc13782bc805300240558060802f005c0a38120802f005c29585d90001005e014803b0102005c02b403b80520034110401780520cbc5dd80170a6a1a5c89d8043020e00ea021c119002d00a60c18001256605d2006c19f0011001e38382db02a20d7409e8047073a115c0c98038800b17842fa8cfc800300040038029010200140fd81ff001a0c7c0b6817302623fdc0de8058800f020400381392276052a01dc09b0285001689d8029000e0204002803b029603c4021403b816e00a2002c03b000e020403980c1002614ac0024001800e0cbc024913b0001012601480e3154209040bd80bb010244ec2c180930a320012000c02901c62a84040804900ba000201dc0291af253f4425803a80e70204316852b026d017604080ed012e17846a1404982ba5834046403b800e0204004933d0076017401c8049284258a4197960d026202a404640498012020401d805d007200a499e8007009204c432680ad1dda030c0c7405d815602f40e2901e807700241b89353267a01cc01494fd000e038c1a6936701920904048817b07fe02ac01c83b300ba05040a78ed9007501ce0148081026a0d34a18800880774e6c0eb40298102001c01485350f9e044c03e8ab68053001c0ba8007010200a4006819b007606540e0403b810200a400b8007001a066c0b8809b2a8900a6014937300fd00a6004800700760cbc0398029008e1b5c3f682a3048e194c2cc814280e7001c01d807f0b3200e4039407f82ea001a039c099015601cc1ff403b80120a8c7db80730076011c36b807f07fe04fc055407f801201cc01d808106e2042c1f380fd00fe0cdc4fb80bc80ff039c067919d08b500ee014816f080100361978007801201fc006903b012a02d40038a530546031c0418aeb048a18e403f800d012a026401d811e81331d6c1b8817e807705c402384cb0dbe00ec1ff4095800e031c00382450102294c0cd400d8f9a001c10187cd000e02045978525014a1754006407f800e020412280c714a62b32003c07f0b9615542a68007029a00242e58759035602ac7458038800f01fc1228081002e172c2a685c7000e048203fc24500fe0eac040407f80fe0024275809909ca4d4c06880948133045c0a9409589be02044b793e3002e045c0a6807f821a0492039c2e500fd015e0828057202607cc864406ba4a255a40b4820280bf021c30e815b15e900e603582df007205f41e8805f005e020403980950132573c8224099841207d481440958486399c97c4073815e0824103900e80bf00e41e8817d00be40ec035808100e622e4028822c80e701ac040805f207600e41e8817d2b6605cc097805880d7003c035405f80be0162035d26b0285017e01c83d102fa0b7c3e8800f0102017c122806b0232014433e95b317fe42bc2a6815e80d702041f182a3037206ec80e405f865e003c040842700720f440be807300d6081402f81bf0342) (ReplayFast.packedGroup 5 0x150002003c89d80028003002c0048033000a083c000913b08b61f44003400b817a002c009800c801700cc002820f00160912006c033000a083c0048081048a44ec00883f50002077400694fd07d6090cab4829d023605f4358955a802700cc002820f00f20912008c0090066001410780012276116c1f5801106ba02f2002c0010066090c018832f0a6a14ac0059513001e0204002802a801b019c000824529fa018c97f4003801200cc3b08001002e007c00680270066005c1f580bd0002116c00983f50102003400c800303ba2feca5991bd0f7e01c435886b31be255741718028803300cc00b83eb017a004c0408001251a2fea009c00d0066005c1f58fb7000200943b082a30026071a00bc0332906005c0068081004e00cc3b0800100320fc405581ad005e015ca598109251a03e43df86e5053100660068081004e00cc3b080010032001c978801d24be015c3ad803300023a2c8de401980661d840408001017a00b448c8089054647d4038818a802f0034040802700661d8400b80570546520c00c88fc802f00cc000931b29664a3485782330c72347c0438022801b0cbc01981150066000400487d1002e003c29a809b02720204857800d003607acabd801f800e116a006c033001e000409c90af01021f44151800c802f002401c800107a205f405580bd0f29001600280b10bbe043a006c01901950006019801700260024a8a87d1001a02f40078001048a02043a8801f014e562c564852509fe022c5fd82030496018415589370396034c0da401f8026005c00487510066003405e800f00020914040801f141e55ec6bb967917f64acc02a4017801a02aa009d48300650006005800d015600cc007955d002e53f4000801306e254540c68159037e0ecc14d824d07661a440aa4017828a00cc0078021002e14ac92f4021801e004c00680cc802f003c0198013001a020400b802101c200d2010c00f0066004c005801e802f40ec007803300260034040958b004100060078017000100d60c48056803f003c040801f00422ffc02b810107d60132010c32d141d007e006800f0102023c6bb81a70196042400c4017865e008400b843f001a003c040801f2b162b24029401f8042005c21f8683001a542c1f58751001e02041a4852b008a007a00bc00f00421d44040832f006a06fc29585352a26005a01ac00f001a0204295958b0bb205ac81d8056803f02f4091400d801e00ec01a803b003e003c0099563007a53f46bc800b006e55a44338065037e003201ec00f006600ec00982df003e558c005805126da0514040805317fe0134080403b80120b7c00f936d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35694 : (runProg 6 (evenMask 217) (s35694,get4 s35694 0) p35694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h90 h96 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35694 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6891,(R u1 Z6 1)⟩,⟨(R u47 Z721 47),(R (R Z4448 u32 32) u96 96),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1499,Z5215,Z1499,Z1499⟩,⟨(R (R Z2396 u78 78) u106 106),Z5846,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3550,Z7082,(R u1 Z176 1)⟩,⟨Z938,Z4642,Z938,Z938⟩,⟨Z1744,(R Z5407 u90 90),Z1744,Z1744⟩,⟨Z2613,Z6170,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),Z3789,Z7307,(R u65 Z415 65)⟩,⟨Z1110,(R Z4843 u78 78),Z1110,Z1110⟩,⟨(R u104 Z1954 104),(R (R Z5592 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6414,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z599,Z4092,Z7697,Z599⟩,⟨Z1299,(R (R Z4983 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2239 u123 123),Z5697,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2974 121),Z6717,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z6923,(R u65 Z28 65)⟩,⟨(R Z753 u111 111),(R Z4476 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5260,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2413 47),Z5990,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨Z243,Z3594,Z7129,Z243⟩,⟨Z969,Z4708,Z969,Z969⟩,⟨Z1808,Z5447,Z1808,Z1808⟩,⟨Z2669,Z6226,Z2669,Z2669⟩⟩,⟨⟨Z462,Z3861,Z7399,Z462⟩,⟨Z1129,(R (R Z4866 u78 78) u106 106),Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6478,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z644,Z4186,Z7772,Z644⟩,⟨Z1367,Z5010,Z1367,Z1367⟩,⟨Z2285,Z5730,Z2285,Z2285⟩,⟨Z3060,Z6754,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3425,Z6978,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),Z4542,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1591,(R Z5331 u90 90),Z1591,Z1591⟩,⟨(R u64 (R u47 Z2464 47) 64),Z6052,(R u64 (R u47 Z2464 47) 64),(R u64 (R u47 Z2464 47) 64)⟩⟩,⟨⟨Z321,Z3671,Z7184,Z321⟩,⟨(R u68 Z1008 68),(R (R Z4758 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,Z6294,Z2707,Z2707⟩⟩,⟨⟨Z529,(R Z3974 u78 78),Z7444,Z529⟩,⟨Z1176,(R Z4902 u78 78),Z1176,Z1176⟩,⟨Z2083,(R (R Z5630 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6534,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z661,(R (R Z4318 u32 32) u96 96),Z661,Z661⟩,⟨(R Z1415 u32 32),Z5036,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2330,(R Z5768 u106 106),Z2330,Z2330⟩,⟨Z3105,Z6788,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,Z7058,(R u68 Z160 68)⟩,⟨Z877,Z4592,Z877,Z877⟩,⟨(R u65 Z1689 65),(R Z5364 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3732,Z7248,(R u68 Z361 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),Z5551,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6350,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4022 u78 78),Z7512,(R u4 Z560 4)⟩,⟨(R u120 Z1218 120),(R Z4946 u90 90),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2154,Z5660,Z2154,Z2154⟩,⟨(R u121 Z2941 121),Z6610,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,(R (R Z4428 u32 32) u96 96),Z705,Z705⟩,⟨Z1471,(R (R Z5119 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2358,Z5797,Z2358,Z2358⟩,⟨(R Z3206 u128 128),Z6840,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3327,Z6902,(R u1 Z14 1)⟩,⟨(R u47 Z725 47),(R (R Z4457 u32 32) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1507,(R (R Z5222 u32 32) u96 96),Z1507,Z1507⟩,⟨(R (R Z2400 u78 78) u106 106),Z5861,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z206 65),Z3568,Z7091,(R u65 Z206 65)⟩,⟨Z944,Z4650,Z944,Z944⟩,⟨(R Z1763 u106 106),Z5428,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z6182,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z424 65),Z3806,Z7339,(R u65 Z424 65)⟩,⟨Z1117,(R Z4850 u78 78),Z1117,Z1117⟩,⟨(R u104 Z1965 104),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2784 117),Z6424,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z609,Z4114,Z7713,Z609⟩,⟨Z1310,(R (R Z4989 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2243,(R Z5709 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3001 57),Z6732,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z6935,(R u65 Z32 65)⟩,⟨(R Z757 u111 111),Z4486,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1564,(R Z5276 u106 106),Z1564,Z1564⟩,⟨(R u47 Z2417 47),Z6002,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨Z264,Z3613,Z7137,Z264⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z5488,Z1816,Z1816⟩,⟨(R Z2691 u56 56),Z6242,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3873,Z7407,(R (R Z490 u90 90) u106 106)⟩,⟨Z1146,(R Z4870 u78 78),Z1146,Z1146⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u117 Z2843 117),Z6497,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4204 u32 32) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1375,(R Z5019 u106 106),Z1375,Z1375⟩,⟨(R Z2291 u106 106),Z5740,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3071 64),Z6767,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3441,Z6992,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z809 u96 96),Z4550,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1595,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1595,Z1595⟩,⟨(R u64 Z2473 64),Z6066,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z328,Z3679,Z7193,Z328⟩,⟨(R u68 Z1015 68),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z6310,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z538,(R (R Z3988 u78 78) u90 90),Z7451,Z538⟩,⟨Z1180,Z4910,Z1180,Z1180⟩,⟨(R u57 Z2093 57),(R (R Z5635 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2918 57),Z6550,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z665,(R (R Z4372 u32 32) u96 96),Z665,Z665⟩,⟨(R Z1420 u32 32),Z5046,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2346,(R Z5776 u106 106),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6796,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3500,Z7063,(R u68 Z164 68)⟩,⟨Z888,Z4598,Z888,Z888⟩,⟨(R u65 Z1700 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6126,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z371 68),Z3739,Z7268,(R u68 Z371 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z5565,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6366,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4050,Z7522,(R u4 Z566 4)⟩,⟨Z1235,Z4954,Z1235,Z1235⟩,⟨Z2161,(R Z5666 u106 106),Z2161,Z2161⟩,⟨(R (R u121 Z2945 121) u123 123),Z6622,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u47 Z709 47),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1475,(R (R Z5126 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2362,Z5806,Z2362,Z2362⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,Z6907,(R u65 Z20 65)⟩,⟨Z736,(R (R Z4462 u32 32) u96 96),Z736,Z736⟩,⟨Z1517,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1517,Z1517⟩,⟨(R u47 Z2405 47),Z5958,(R u47 Z2405 47),(R u47 Z2405 47)⟩⟩,⟨⟨(R u65 Z213 65),Z3574,Z7110,(R u65 Z213 65)⟩,⟨Z954,Z4668,Z954,Z954⟩,⟨Z1782,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1782,Z1782⟩,⟨Z2649,Z6194,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z431 65),Z3830,Z7353,(R u65 Z431 65)⟩,⟨Z1121,(R Z4857 u78 78),Z1121,Z1121⟩,⟨(R u47 Z1995 47),(R (R Z5602 u32 32) u96 96),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2788 117),Z6442,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z621,(R Z4127 u90 90),Z7739,Z621⟩,⟨Z1314,Z4994,Z1314,Z1314⟩,⟨Z2264,Z5717,Z2264,Z2264⟩,⟨(R u57 Z3011 57),Z6738,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3412,Z6942,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z779 u32 32),(R Z4514 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1568,Z5297,Z1568,Z1568⟩,⟨(R u47 Z2421 47),Z6022,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R Z279 u78 78),Z3637,Z7148,(R Z279 u78 78)⟩,⟨(R u4 Z986 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5500,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2697 120),Z6256,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z514,Z3877,Z7423,Z514⟩,⟨Z1158,(R Z4881 u78 78),Z1158,Z1158⟩,⟨(R u104 Z2067 104),(R (R Z5620 u32 32) u96 96),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2847 117),Z6508,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z653,(R Z4257 u90 90),Z653,Z653⟩,⟨(R Z1390 u123 123),Z5023,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2295,Z5752,Z2295,Z2295⟩,⟨Z3093,Z6772,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3454,Z7038,(R u4 Z144 4)⟩,⟨(R u65 Z843 65),(R Z4558 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1599,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1599,Z1599⟩,⟨(R u104 Z2498 104),Z6082,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z333,Z3712,Z7200,Z333⟩,⟨(R u53 Z1027 53),(R (R Z4793 u78 78) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6320,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z544,(R (R (R Z3998 u32 32) u78 78) u96 96),Z7459,Z544⟩,⟨(R (R Z1204 u32 32) u56 56),Z4923,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u121 Z2125 121),(R (R Z5640 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z6564,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z669,Z4386,Z669,Z669⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5075 u32 32) u90 90) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2350,(R Z5786 u106 106),Z2350,Z2350⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6814,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3527,Z7070,(R u68 Z168 68)⟩,⟨Z903,Z4610,Z903,Z903⟩,⟨Z1718,(R Z5382 u90 90),Z1718,Z1718⟩,⟨Z2585,Z6138,Z2585,Z2585⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3763,Z7295,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1088,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨Z1929,Z5584,Z1929,Z1929⟩,⟨(R u117 Z2751 117),Z6382,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4071 u32 32) u96 96),Z7574,(R u68 Z581 68)⟩,⟨(R u121 Z1274 121),(R (R Z4966 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2196 47),Z5673,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2950 57),Z6646,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z713,(R (R Z4437 u32 32) u96 96),Z713,Z713⟩,⟨Z1481,(R Z5156 u106 106),Z1481,Z1481⟩,⟨Z2366,Z5821,Z2366,Z2366⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z6859,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,Z6915,(R u65 Z24 65)⟩,⟨Z743,(R (R Z4467 u32 32) u96 96),Z743,Z743⟩,⟨Z1535,(R (R Z5244 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u47 Z2409 47),Z5974,(R u47 Z2409 47),(R u47 Z2409 47)⟩⟩,⟨⟨Z225,Z3585,Z7120,Z225⟩,⟨Z964,Z4676,Z964,Z964⟩,⟨Z1790,(R (R Z5438 u32 32) u96 96),Z1790,Z1790⟩,⟨(R Z2663 u123 123),Z6208,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z452,Z3840,Z7379,Z452⟩,⟨Z1125,(R (R Z4861 u78 78) u106 106),Z1125,Z1125⟩,⟨(R u104 Z2010 104),(R (R Z5607 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2819 53),Z6464,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z638,Z4146,Z7750,Z638⟩,⟨Z1349,Z5003,Z1349,Z1349⟩,⟨Z2274,Z5723,Z2274,Z2274⟩,⟨(R u57 Z3015 57),Z6744,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3418,Z6950,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z783 u32 32),Z4524,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1572,(R Z5324 u90 90),Z1572,Z1572⟩,⟨(R u64 (R u47 Z2457 47) 64),Z6038,(R u64 (R u47 Z2457 47) 64),(R u64 (R u47 Z2457 47) 64)⟩⟩,⟨⟨Z301,Z3647,Z7177,Z301⟩,⟨(R u68 Z999 68),(R Z4750 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2703 120),Z6274,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z522,Z3891,Z7435,Z522⟩,⟨Z1164,(R Z4888 u78 78),Z1164,Z1164⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5625 u32 32) u96 96),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6518,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z657,(R Z4270 u90 90),Z657,Z657⟩,⟨Z1394,Z5030,Z1394,Z1394⟩,⟨(R u47 Z2306 47),(R Z5761 u106 106),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R (R Z3100 u123 123) u128 128),Z6781,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3470,Z7048,(R u4 Z156 4)⟩,⟨Z859,(R Z4586 u106 106),Z859,Z859⟩,⟨(R Z1603 u96 96),(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6102,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3726,Z7238,(R u4 Z340 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),Z5541,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),Z6332,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4006 u78 78),Z7489,(R u4 Z551 4)⟩,⟨Z1209,Z4934,Z1209,Z1209⟩,⟨Z2140,(R (R Z5646 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 Z2933 121),Z6582,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z675,(R (R Z4422 u32 32) u96 96),Z675,Z675⟩,⟨Z1447,(R (R Z5102 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2354,Z5793,Z2354,Z2354⟩,⟨Z3202,Z6830,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3545,Z7074,(R u68 Z172 68)⟩,⟨(R Z915 u90 90),Z4618,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1729,(R Z5391 u90 90),Z1729,Z1729⟩,⟨Z2608,Z6150,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z392 1),Z3780,Z7299,(R u1 Z392 1)⟩,⟨Z1104,(R (R Z4839 u78 78) u106 106),Z1104,Z1104⟩,⟨(R Z1948 u40 40),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2760 53),Z6402,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4080,Z7648,(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),(R (R Z4979 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5685,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z6694,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z717,(R (R Z4442 u32 32) u96 96),Z717,Z717⟩,⟨Z1495,(R Z5207 u90 90),Z1495,Z1495⟩,⟨Z2377,Z5831,Z2377,Z2377⟩,⟨(R u64 Z3267 64),Z6885,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z6892,(R u1 Z9 1)⟩,⟨Z722,(R (R Z4449 u32 32) u96 96),Z722,Z722⟩,⟨Z1500,Z5217,Z1500,Z1500⟩,⟨(R (R Z2397 u78 78) u106 106),Z5852,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u1 Z180 1),Z3551,Z7085,(R u1 Z180 1)⟩,⟨Z940,Z4644,Z940,Z940⟩,⟨(R Z1760 u106 106),(R Z5411 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2622,Z6174,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z418 65),Z3799,Z7316,(R u65 Z418 65)⟩,⟨Z1113,(R Z4847 u78 78),Z1113,Z1113⟩,⟨Z1959,(R (R Z5595 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6416,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z602,Z4094,Z7701,Z602⟩,⟨Z1300,(R (R Z4984 u32 32) u96 96),Z1300,Z1300⟩,⟨(R (R Z2240 u111 111) u123 123),Z5701,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 Z2977 121),Z6719,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,Z6928,(R u65 Z29 65)⟩,⟨(R Z754 u111 111),Z4478,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5261,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u47 Z2414 47),Z5994,(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨Z248,Z3595,Z7132,Z248⟩,⟨Z970,Z4724,Z970,Z970⟩,⟨Z1813,(R Z5466 u106 106),Z1813,Z1813⟩,⟨Z2674,Z6234,Z2674,Z2674⟩⟩,⟨⟨Z464,Z3864,Z7400,Z464⟩,⟨Z1134,(R (R Z4867 u78 78) u106 106),Z1134,Z1134⟩,⟨(R u104 Z2058 104),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6480,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z645,Z4196,Z7787,Z645⟩,⟨Z1368,Z5011,Z1368,Z1368⟩,⟨Z2287,Z5731,Z2287,Z2287⟩,⟨Z3062,Z6755,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3427,Z6982,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z806 u78 78),Z4544,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1592,(R Z5339 u90 90),Z1592,Z1592⟩,⟨(R u64 Z2466 64),Z6054,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z322,Z3674,Z7190,Z322⟩,⟨(R u68 Z1010 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2709 120),Z6298,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z531,(R Z3976 u78 78),Z7445,Z531⟩,⟨Z1177,(R Z4903 u78 78),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R Z5631 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6538,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z662,Z4364,Z662,Z662⟩,⟨(R Z1417 u32 32),Z5041,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2342 u111 111),(R Z5769 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6789,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3493,Z7059,(R u68 Z161 68)⟩,⟨Z879,Z4593,Z879,Z879⟩,⟨(R u65 Z1692 65),(R Z5367 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6118,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3733,Z7253,(R u68 Z365 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),Z5552,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6354,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4026 u78 78),Z7513,(R u4 Z561 4)⟩,⟨(R u120 Z1221 120),(R Z4951 u90 90),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2157,Z5662,Z2157,Z2157⟩,⟨(R u121 Z2942 121),Z6612,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,(R (R (R Z4429 u32 32) u96 96) u106 106),Z706,Z706⟩,⟨Z1472,(R (R Z5120 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2359,Z5801,Z2359,Z2359⟩,⟨(R Z3207 u128 128),Z6843,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,Z6904,(R u1 Z15 1)⟩,⟨Z732,(R (R Z4458 u32 32) u96 96),Z732,Z732⟩,⟨Z1508,Z5232,Z1508,Z1508⟩,⟨(R u47 Z2402 47),Z5915,(R u47 Z2402 47),(R u47 Z2402 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3569,Z7097,(R u65 Z207 65)⟩,⟨Z945,Z4652,Z945,Z945⟩,⟨(R Z1764 u106 106),Z5430,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z6184,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z427 65),Z3808,Z7343,(R u65 Z427 65)⟩,⟨Z1118,(R Z4851 u78 78),Z1118,Z1118⟩,⟨(R u104 Z1966 104),(R (R Z5599 u32 32) u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2785 117),Z6430,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z615,Z4118,Z7723,Z615⟩,⟨Z1311,(R (R Z4990 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2245,(R Z5710 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3002 57),Z6733,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,Z6936,(R u65 Z33 65)⟩,⟨Z758,Z4506,Z758,Z758⟩,⟨Z1565,Z5284,Z1565,Z1565⟩,⟨(R u47 Z2418 47),Z6010,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z270,Z3620,Z7140,Z270⟩,⟨(R u4 Z980 4),Z4732,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z5494,Z1817,Z1817⟩,⟨(R Z2692 u56 56),Z6246,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3874,Z7411,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1151,(R Z4874 u78 78),Z1151,Z1151⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5617 u32 32) u96 96),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u117 Z2844 117),Z6498,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z649 u78 78),Z4212,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1379,(R Z5020 u106 106),Z1379,Z1379⟩,⟨(R Z2292 u106 106),Z5742,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,Z6768,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3443,Z6997,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z810 u78 78) u96 96),Z4552,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1596,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1596,Z1596⟩,⟨(R u104 Z2491 104),Z6070,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z329,Z3707,Z7195,Z329⟩,⟨(R u68 Z1016 68),(R (R Z4790 u78 78) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5521,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2724 53),Z6312,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z540,(R Z3993 u78 78),Z7453,Z540⟩,⟨Z1181,(R Z4911 u106 106),Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R (R Z5636 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z6554,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z666,Z4373,Z666,Z666⟩,⟨Z1429,Z5054,Z1429,Z1429⟩,⟨(R Z2347 u111 111),(R Z5777 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6797,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3501,Z7064,(R u68 Z165 68)⟩,⟨Z890,Z4600,Z890,Z890⟩,⟨(R u65 Z1703 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,Z6127,Z2579,Z2579⟩⟩,⟨⟨(R u68 Z372 68),Z3741,Z7274,(R u68 Z372 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),Z5566,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6370,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4058 u90 90),Z7527,(R u68 Z574 68)⟩,⟨(R u57 Z1239 57),Z4960,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2162,(R Z5669 u106 106),Z2162,Z2162⟩,⟨Z2946,Z6634,Z2946,Z2946⟩⟩,⟨⟨Z710,(R (R Z4433 u32 32) u96 96),Z710,Z710⟩,⟨Z1476,(R Z5138 u106 106),Z1476,Z1476⟩,⟨Z2363,Z5808,Z2363,Z2363⟩,⟨(R u64 (R u47 Z3221 47) 64),Z6852,(R u64 (R u47 Z3221 47) 64),(R u64 (R u47 Z3221 47) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z6908,(R u65 Z21 65)⟩,⟨Z737,(R (R Z4464 u32 32) u96 96),Z737,Z737⟩,⟨Z1518,(R (R Z5238 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u47 Z2406 47),Z5962,(R u47 Z2406 47),(R u47 Z2406 47)⟩⟩,⟨⟨(R u65 Z214 65),Z3575,Z7114,(R u65 Z214 65)⟩,⟨Z956,Z4670,Z956,Z956⟩,⟨Z1787,(R (R Z5434 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2658,Z6202,Z2658,Z2658⟩⟩,⟨⟨Z436,Z3833,Z7358,Z436⟩,⟨Z1122,(R Z4858 u78 78),Z1122,Z1122⟩,⟨(R u104 Z2004 104),(R (R Z5603 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2789 117),Z6450,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z622,(R (R Z4137 u32 32) u96 96),Z7743,Z622⟩,⟨Z1341,Z5000,Z1341,Z1341⟩,⟨Z2267,Z5718,Z2267,Z2267⟩,⟨(R u57 Z3012 57),Z6739,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3413,Z6944,(R u4 (R u1 Z37 1) 4)⟩,⟨Z780,Z4518,Z780,Z780⟩,⟨Z1569,Z5302,Z1569,Z1569⟩,⟨(R u47 Z2423 47),Z6030,(R u47 Z2423 47),(R u47 Z2423 47)⟩⟩,⟨⟨(R Z280 u78 78),Z3641,Z7154,(R Z280 u78 78)⟩,⟨(R u4 Z987 4),(R Z4740 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5502,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2698 120),Z6258,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z515,Z3878,Z7424,Z515⟩,⟨Z1160,(R Z4882 u78 78),Z1160,Z1160⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5622 u32 32) u96 96),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u117 Z2848 117),Z6513,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z654,(R (R (R Z4261 u32 32) u90 90) u96 96),Z654,Z654⟩,⟨(R Z1391 u123 123),Z5027,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u47 Z2299 47),(R Z5754 u106 106),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3094,Z6774,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3456,Z7042,(R u4 Z152 4)⟩,⟨(R u65 Z845 65),(R Z4562 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1600 u96 96),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6086,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z334,Z3713,Z7205,Z334⟩,⟨(R u53 Z1032 53),(R (R Z4794 u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5532 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z6322,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z545,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7464,Z545⟩,⟨(R Z1205 u56 56),(R (R Z4924 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),(R (R Z5641 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z6570,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z670,Z4416,Z670,Z670⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5080 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2351,(R Z5787 u106 106),Z2351,Z2351⟩,⟨Z3158,Z6819,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3530,Z7071,(R u68 Z169 68)⟩,⟨(R Z911 u90 90),Z4612,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1723,(R Z5383 u90 90),Z1723,Z1723⟩,⟨Z2600,Z6140,Z2600,Z2600⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3775,Z7296,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1093,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1933,Z5585,Z1933,Z1933⟩,⟨(R u117 Z2752 117),Z6386,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4072 u32 32) u96 96),Z7579,(R u68 Z583 68)⟩,⟨(R u121 Z1276 121),(R Z4969 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z5677,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6674,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4438 u32 32) u96 96),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1485,Z5158,Z1485,Z1485⟩,⟨Z2367,Z5822,Z2367,Z2367⟩,⟨(R (R Z3261 u111 111) u128 128),Z6865,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z6917,(R u65 Z25 65)⟩,⟨Z745,(R (R Z4468 u32 32) u96 96),Z745,Z745⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5245 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2410 47),Z5978,(R u47 Z2410 47),(R u47 Z2410 47)⟩⟩,⟨⟨Z228,Z3586,Z7123,Z228⟩,⟨Z966,Z4690,Z966,Z966⟩,⟨Z1799,(R (R Z5440 u32 32) u96 96),Z1799,Z1799⟩,⟨(R Z2665 u123 123),Z6214,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z453,Z3841,Z7388,Z453⟩,⟨Z1126,(R (R Z4862 u78 78) u106 106),Z1126,Z1126⟩,⟨(R u104 Z2013 104),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2820 53),Z6466,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z639,(R Z4150 u106 106),Z7759,Z639⟩,⟨Z1358,Z5004,Z1358,Z1358⟩,⟨Z2275,Z5724,Z2275,Z2275⟩,⟨Z3052,Z6746,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3420,Z6952,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z784 u32 32),Z4526,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1573,(R Z5326 u90 90),Z1573,Z1573⟩,⟨(R u47 Z2458 47),Z6042,(R u47 Z2458 47),(R u47 Z2458 47)⟩⟩,⟨⟨Z302,Z3649,Z7178,Z302⟩,⟨(R u68 Z1002 68),(R (R Z4752 u78 78) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1839 u40 40),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u120 Z2704 120),Z6278,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z523,Z3892,Z7436,Z523⟩,⟨Z1169,(R Z4889 u78 78),Z1169,Z1169⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5626 u32 32) u96 96),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6519,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z658,(R Z4278 u90 90),Z658,Z658⟩,⟨Z1396,Z5033,Z1396,Z1396⟩,⟨Z2320,(R Z5762 u106 106),Z2320,Z2320⟩,⟨(R (R Z3101 u123 123) u128 128),Z6782,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3471,Z7049,(R u4 Z157 4)⟩,⟨Z864,(R Z4587 u106 106),Z864,Z864⟩,⟨(R Z1604 u96 96),(R Z5355 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6106,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3727,Z7239,(R u4 Z345 4)⟩,⟨(R u117 Z1053 117),(R Z4812 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R Z5542 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),Z6334,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4011 u78 78) u106 106),Z7491,(R u4 Z554 4)⟩,⟨Z1211,Z4936,Z1211,Z1211⟩,⟨Z2147,(R (R Z5650 u32 32) u96 96),Z2147,Z2147⟩,⟨(R u121 Z2934 121),Z6586,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z676,(R (R Z4424 u32 32) u96 96),Z676,Z676⟩,⟨Z1450,(R (R Z5116 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2355,Z5794,Z2355,Z2355⟩,⟨Z3203,Z6834,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3546,Z7077,(R u68 Z173 68)⟩,⟨(R Z916 u90 90),Z4620,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1734,(R Z5396 u90 90),Z1734,Z1734⟩,⟨Z2609,Z6154,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z395 1),Z3782,Z7300,(R u1 Z395 1)⟩,⟨Z1105,(R Z4840 u78 78),Z1105,Z1105⟩,⟨Z1949,(R (R Z5589 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2761 53),Z6406,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4082 u106 106),Z7656,(R u68 Z590 68)⟩,⟨(R Z1282 u90 90),(R (R Z4980 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2230,Z5686,Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z6713,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4444 u32 32) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1496,Z5208,Z1496,Z1496⟩,⟨Z2382,Z5836,Z2382,Z2382⟩,⟨(R u64 Z3270 64),Z6886,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z6897,(R u1 Z12 1)⟩,⟨(R u47 Z723 47),(R (R Z4450 u32 32) u96 96),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1505,Z5219,Z1505,Z1505⟩,⟨(R Z2398 u78 78),Z5854,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u1 Z186 1),Z3563,Z7086,(R u1 Z186 1)⟩,⟨Z941,Z4646,Z941,Z941⟩,⟨Z1761,(R Z5416 u90 90),Z1761,Z1761⟩,⟨Z2623,Z6176,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z421 65),Z3801,Z7328,(R u65 Z421 65)⟩,⟨Z1114,(R Z4848 u78 78),Z1114,Z1114⟩,⟨(R u104 Z1961 104),(R (R Z5596 u32 32) u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6418,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z603,Z4096,Z7707,Z603⟩,⟨Z1302,(R (R Z4985 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R Z2241 u111 111) u123 123),Z5707,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z2998 u90 90) u106 106),Z6721,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,Z6932,(R u65 Z30 65)⟩,⟨(R Z755 u111 111),Z4480,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5267,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2415 47),Z5998,(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨Z249,Z3596,Z7133,Z249⟩,⟨(R u4 Z973 4),Z4726,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z5472 u106 106),Z1814,Z1814⟩,⟨Z2680,Z6236,Z2680,Z2680⟩⟩,⟨⟨Z466,Z3866,Z7401,Z466⟩,⟨Z1135,(R Z4868 u78 78),Z1135,Z1135⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6493,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4201 u32 32) u96 96),Z7823,(R Z646 u78 78)⟩,⟨Z1372,(R Z5012 u106 106),Z1372,Z1372⟩,⟨(R Z2289 u106 106),Z5737,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3069 64),Z6760,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3428,Z6983,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z807 u78 78) u96 96),Z4546,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1593,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1593,Z1593⟩,⟨Z2467,Z6058,Z2467,Z2467⟩⟩,⟨⟨Z323,Z3675,Z7191,Z323⟩,⟨(R u68 Z1012 68),(R (R Z4785 u78 78) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5518 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u120 Z2710 120),Z6302,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z532,(R (R Z3985 u78 78) u90 90),Z7448,Z532⟩,⟨Z1178,(R Z4905 u90 90),Z1178,Z1178⟩,⟨(R u57 Z2089 57),(R (R Z5632 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z6542,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z663,Z4368,Z663,Z663⟩,⟨Z1418,Z5042,Z1418,Z1418⟩,⟨(R Z2344 u111 111),(R Z5772 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6791,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3495,Z7060,(R u68 Z162 68)⟩,⟨Z882,Z4594,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5372 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6122,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z366 68),Z3737,Z7257,(R u68 Z366 68)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z5553,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6358,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4028 u78 78),Z7514,(R u4 Z563 4)⟩,⟨(R u120 Z1224 120),Z4952,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2158,(R Z5664 u106 106),Z2158,Z2158⟩,⟨(R u121 Z2943 121),Z6614,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,(R (R (R Z4430 u32 32) u96 96) u106 106),Z707,Z707⟩,⟨Z1473,(R (R Z5121 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2360,Z5802,Z2360,Z2360⟩,⟨(R Z3208 u128 128),Z6844,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3333,Z6905,(R u1 Z17 1)⟩,⟨Z733,(R (R Z4460 u32 32) u96 96),Z733,Z733⟩,⟨Z1509,Z5234,Z1509,Z1509⟩,⟨(R u47 Z2403 47),Z5923,(R u47 Z2403 47),(R u47 Z2403 47)⟩⟩,⟨⟨(R u65 Z208 65),Z3570,Z7098,(R u65 Z208 65)⟩,⟨Z948,Z4656,Z948,Z948⟩,⟨Z1765,(R (R Z5431 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2645,Z6186,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z428 65),Z3809,Z7344,(R u65 Z428 65)⟩,⟨Z1119,(R Z4852 u78 78),Z1119,Z1119⟩,⟨Z1975,(R (R Z5600 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6434,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z619,Z4120,Z7728,Z619⟩,⟨Z1312,Z4991,Z1312,Z1312⟩,⟨Z2248,(R Z5715 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3003 57),Z6736,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,Z6937,(R u65 Z34 65)⟩,⟨Z760,Z4510,Z760,Z760⟩,⟨Z1566,Z5285,Z1566,Z1566⟩,⟨(R u47 Z2419 47),Z6014,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R Z275 u78 78),Z3621,Z7141,(R Z275 u78 78)⟩,⟨(R u4 Z982 4),(R (R Z4735 u78 78) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R u120 Z2693 120),Z6250,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3875,Z7413,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1154,(R Z4875 u78 78),Z1154,Z1154⟩,⟨(R u104 Z2065 104),(R (R Z5618 u32 32) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2845 117),Z6502,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4226,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1384,Z5021,Z1384,Z1384⟩,⟨Z2293,Z5746,Z2293,Z2293⟩,⟨Z3076,Z6769,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3446,Z7005,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u1 Z814 1),(R Z4554 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1597,Z1597⟩,⟨Z2493,Z6074,Z2493,Z2493⟩⟩,⟨⟨Z330,Z3708,Z7197,Z330⟩,⟨Z1018,(R (R Z4791 u78 78) u90 90),Z1018,Z1018⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5523,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2725 53),Z6314,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z541,(R Z3994 u78 78),Z7456,Z541⟩,⟨Z1182,Z4918,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R (R Z5637 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z6556,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z667,Z4378,Z667,Z667⟩,⟨Z1430,Z5055,Z1430,Z1430⟩,⟨Z2348,(R Z5778 u106 106),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6802,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3503,Z7066,(R u68 Z166 68)⟩,⟨Z891,Z4602,Z891,Z891⟩,⟨Z1706,(R (R Z5379 u90 90) u106 106),Z1706,Z1706⟩,⟨Z2581,Z6130,Z2581,Z2581⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3754,Z7283,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1070,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨Z1919,Z5574,Z1919,Z1919⟩,⟨(R u117 Z2749 117),Z6372,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4066,Z7531,(R u68 Z577 68)⟩,⟨(R u57 Z1242 57),Z4964,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z5670 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6638,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R (R Z4434 u32 32) u96 96),Z711,Z711⟩,⟨Z1478,(R Z5148 u106 106),Z1478,Z1478⟩,⟨Z2364,Z5815,Z2364,Z2364⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z6854,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z6912,(R u65 Z22 65)⟩,⟨Z739,(R (R Z4465 u32 32) u96 96),Z739,Z739⟩,⟨Z1519,(R (R Z5239 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u47 Z2407 47),Z5966,(R u47 Z2407 47),(R u47 Z2407 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3581,Z7118,(R u65 Z218 65)⟩,⟨Z958,Z4672,Z958,Z958⟩,⟨Z1788,(R (R Z5435 u32 32) u96 96),Z1788,Z1788⟩,⟨(R Z2660 u123 123),Z6204,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z440,Z3835,Z7366,Z440⟩,⟨Z1123,(R (R Z4859 u78 78) u106 106),Z1123,Z1123⟩,⟨(R u104 Z2007 104),(R (R Z5605 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2817 53),Z6454,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z623,(R (R Z4138 u32 32) u96 96),Z7744,Z623⟩,⟨Z1346,Z5001,Z1346,Z1346⟩,⟨Z2268,Z5719,Z2268,Z2268⟩,⟨(R u57 Z3013 57),Z6740,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3415,Z6946,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z781 u32 32),Z4520,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1570,Z5311,Z1570,Z1570⟩,⟨Z2454,Z6034,Z2454,Z2454⟩⟩,⟨⟨Z281,Z3642,Z7163,Z281⟩,⟨(R u4 Z989 4),(R Z4743 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z5507,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2699 120),Z6262,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z517,Z3881,Z7430,Z517⟩,⟨Z1161,(R Z4883 u78 78),Z1161,Z1161⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5623 u32 32) u96 96),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6514,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z655,(R (R (R Z4262 u32 32) u90 90) u96 96),Z655,Z655⟩,⟨(R Z1392 u123 123),Z5028,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2300,(R Z5755 u106 106),Z2300,Z2300⟩,⟨Z3098,Z6775,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3458,Z7043,(R u4 Z153 4)⟩,⟨(R u65 Z849 65),(R Z4564 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1601 u96 96),(R (R (R Z5349 u32 32) u90 90) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2507,Z6088,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z335 4),Z3715,Z7211,(R u4 Z335 4)⟩,⟨(R u53 Z1038 53),(R (R Z4797 u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5534,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z6324,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z546,(R (R (R Z4000 u32 32) u78 78) u96 96),Z7470,Z546⟩,⟨(R (R Z1207 u32 32) u56 56),Z4925,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2128 121),(R (R Z5642 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z6574,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z4418,Z671,Z671⟩,⟨(R Z1445 u96 96),(R Z5087 u90 90),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2352,(R Z5788 u106 106),Z2352,Z2352⟩,⟨(R u64 Z3174 64),Z6825,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3531,Z7072,(R u68 Z170 68)⟩,⟨Z913,Z4614,Z913,Z913⟩,⟨Z1724,(R Z5389 u90 90),Z1724,Z1724⟩,⟨Z2601,Z6142,Z2601,Z2601⟩⟩,⟨⟨Z387,Z3776,Z7297,Z387⟩,⟨Z1098,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨(R Z1945 u40 40),Z5586,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2758 53),Z6388,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4074,Z7601,(R u68 Z586 68)⟩,⟨(R u121 Z1277 121),Z4977,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2207 47),Z5679,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2952 57),Z6676,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4440 u32 32) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1487,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1487,Z1487⟩,⟨Z2368,Z5823,Z2368,Z2368⟩,⟨(R (R Z3263 u111 111) u123 123),Z6874,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,Z6921,(R u65 Z26 65)⟩,⟨Z748,Z4470,Z748,Z748⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u47 Z2411 47),Z5982,(R u47 Z2411 47),(R u47 Z2411 47)⟩⟩,⟨⟨Z237,Z3589,Z7124,Z237⟩,⟨Z967,Z4692,Z967,Z967⟩,⟨Z1802,(R (R Z5441 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2666,Z6218,Z2666,Z2666⟩⟩,⟨⟨Z459,Z3854,Z7393,Z459⟩,⟨Z1127,(R (R Z4863 u78 78) u106 106),Z1127,Z1127⟩,⟨Z2016,(R (R (R Z5609 u32 32) u96 96) u106 106),Z2016,Z2016⟩,⟨(R u53 Z2821 53),Z6468,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z640,Z4154,Z7769,Z640⟩,⟨Z1363,Z5005,Z1363,Z1363⟩,⟨Z2276,Z5725,Z2276,Z2276⟩,⟨(R u64 Z3058 64),Z6748,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3422,Z6957,(R u68 (R u65 Z64 65) 68)⟩,⟨Z791,Z4528,Z791,Z791⟩,⟨(R Z1574 u32 32),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u64 (R u47 Z2460 47) 64),Z6046,(R u64 (R u47 Z2460 47) 64),(R u64 (R u47 Z2460 47) 64)⟩⟩,⟨⟨Z303,Z3651,Z7179,Z303⟩,⟨(R u68 Z1004 68),(R Z4754 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2705 120),Z6280,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z525,Z3899,Z7439,Z525⟩,⟨Z1172,(R Z4893 u78 78),Z1172,Z1172⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5627 u32 32) u96 96),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 Z2898 120),Z6520,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z659,(R Z4286 u90 90),Z659,Z659⟩,⟨Z1397,Z5034,Z1397,Z1397⟩,⟨Z2326,(R Z5766 u106 106),Z2326,Z2326⟩,⟨(R Z3102 u123 123),Z6783,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3472,Z7053,(R u4 Z158 4)⟩,⟨Z871,(R Z4588 u106 106),Z871,Z871⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6110,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3729,Z7243,(R u4 Z346 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R Z5544 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6336,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4012 u78 78) u106 106),Z7492,(R u4 Z555 4)⟩,⟨(R u120 Z1212 120),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2149,(R (R Z5651 u32 32) u96 96),Z2149,Z2149⟩,⟨(R u121 Z2939 121),Z6594,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z677,(R (R Z4425 u32 32) u96 96),Z677,Z677⟩,⟨Z1469,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨Z2356,Z5795,Z2356,Z2356⟩,⟨Z3204,Z6835,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3547,Z7078,(R u68 Z174 68)⟩,⟨Z917,Z4622,Z917,Z917⟩,⟨Z1736,(R Z5398 u90 90),Z1736,Z1736⟩,⟨Z2610,Z6156,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z396 1),Z3784,Z7302,(R u1 Z396 1)⟩,⟨Z1107,(R Z4841 u78 78),Z1107,Z1107⟩,⟨(R Z1950 u40 40),(R (R Z5590 u32 32) u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2762 53),Z6410,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4086,Z7688,(R u68 Z592 68)⟩,⟨Z1294,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1294,Z1294⟩,⟨(R (R Z2236 u111 111) u123 123),Z5691,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2956 57),Z6715,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z719,(R (R Z4445 u32 32) u96 96),Z719,Z719⟩,⟨Z1497,(R (R Z5209 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2388,Z5837,Z2388,Z2388⟩,⟨(R u64 Z3276 64),Z6888,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3323,Z6901,(R u1 Z13 1)⟩,⟨(R u47 Z724 47),(R (R Z4452 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨(R (R Z2399 u78 78) u106 106),Z5856,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z202 65),Z3566,Z7087,(R u65 Z202 65)⟩,⟨Z942,Z4648,Z942,Z942⟩,⟨(R Z1762 u106 106),(R (R Z5418 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,Z6178,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z422 65),Z3805,Z7333,(R u65 Z422 65)⟩,⟨Z1116,(R (R Z4849 u78 78) u106 106),Z1116,Z1116⟩,⟨(R u104 Z1964 104),(R (R Z5597 u32 32) u96 96),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6422,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z607,Z4098,Z7708,Z607⟩,⟨Z1305,(R (R Z4988 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2242,(R Z5708 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z6727,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,Z6934,(R u65 Z31 65)⟩,⟨(R Z756 u111 111),Z4482,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1553,(R Z5270 u106 106),Z1553,Z1553⟩,⟨(R u47 Z2416 47),Z6000,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨Z250,Z3611,Z7135,Z250⟩,⟨(R u4 Z976 4),Z4728,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z5487,Z1815,Z1815⟩,⟨Z2690,Z6238,Z2690,Z2690⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3868,Z7402,(R (R Z487 u78 78) u90 90)⟩,⟨Z1137,(R Z4869 u78 78),Z1137,Z1137⟩,⟨(R u104 Z2061 104),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6494,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4202 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1373,(R Z5018 u106 106),Z1373,Z1373⟩,⟨(R Z2290 u106 106),Z5738,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3070 64),Z6764,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3430,Z6988,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z808 u78 78) u96 96),Z4548,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1594,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1594,Z1594⟩,⟨(R u64 Z2470 64),Z6062,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z327,Z3677,Z7192,Z327⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z6306,Z2716,Z2716⟩⟩,⟨⟨Z535,(R (R Z3987 u78 78) u90 90),Z7449,Z535⟩,⟨Z1179,(R (R Z4908 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2091 57),(R (R Z5633 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2917 57),Z6544,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z664,(R (R Z4370 u32 32) u96 96),Z664,Z664⟩,⟨(R Z1419 u32 32),Z5044,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2345 u111 111),(R Z5773 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6793,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3498,Z7061,(R u68 Z163 68)⟩,⟨Z885,Z4596,Z885,Z885⟩,⟨(R u65 Z1698 65),(R (R Z5373 u90 90) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z6125,Z2573,Z2573⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3738,Z7261,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u117 Z1065 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),Z5558,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6362,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4046 u78 78),Z7518,(R u4 Z564 4)⟩,⟨(R Z1229 u96 96),(R (R Z4953 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2159,(R Z5665 u106 106),Z2159,Z2159⟩,⟨(R u121 Z2944 121),Z6616,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z708,(R (R (R Z4431 u32 32) u96 96) u106 106),Z708,Z708⟩,⟨Z1474,(R (R Z5125 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2361,Z5804,Z2361,Z2361⟩,⟨Z3209,Z6846,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z6906,(R u1 Z18 1)⟩,⟨Z734,(R (R Z4461 u32 32) u96 96),Z734,Z734⟩,⟨Z1510,(R (R Z5236 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u47 Z2404 47),Z5954,(R u47 Z2404 47),(R u47 Z2404 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3572,Z7108,(R u65 Z212 65)⟩,⟨Z952,Z4666,Z952,Z952⟩,⟨Z1768,(R (R Z5432 u32 32) u96 96),Z1768,Z1768⟩,⟨Z2646,Z6188,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z430 65),Z3823,Z7349,(R u65 Z430 65)⟩,⟨Z1120,(R Z4853 u78 78),Z1120,Z1120⟩,⟨Z1977,(R (R Z5601 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6436,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z620,(R Z4126 u90 90),Z7737,Z620⟩,⟨Z1313,(R Z4992 u106 106),Z1313,Z1313⟩,⟨Z2254,(R Z5716 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3010 57),Z6737,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨Z35,Z3388,Z6941,Z35⟩,⟨Z762,Z4512,Z762,Z762⟩,⟨Z1567,Z5291,Z1567,Z1567⟩,⟨(R u47 Z2420 47),Z6016,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R Z276 u78 78),Z3633,Z7143,(R Z276 u78 78)⟩,⟨(R u4 Z984 4),(R Z4737 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5498,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z6254,Z2694,Z2694⟩⟩,⟨⟨Z493,Z3876,Z7419,Z493⟩,⟨Z1157,(R Z4876 u78 78),Z1157,Z1157⟩,⟨(R u120 (R u104 Z2066 104) 120),(R (R Z5619 u32 32) u96 96),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u117 Z2846 117),Z6506,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z651,Z4252,Z651,Z651⟩,⟨(R Z1389 u123 123),Z5022,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2294 u106 106),Z5751,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,Z6770,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3451,Z7012,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z840 65),(R Z4556 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1598,Z1598⟩,⟨(R u104 Z2495 104),Z6076,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z332,Z3710,Z7198,Z332⟩,⟨Z1023,(R (R Z4792 u78 78) u90 90),Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z5525,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z6318,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z543,(R (R (R Z3997 u32 32) u78 78) u96 96),Z7457,Z543⟩,⟨(R Z1203 u32 32),Z4922,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R (R Z5638 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6562,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z668,(R Z4382 u106 106),Z668,Z668⟩,⟨(R (R Z1441 u90 90) u96 96),Z5056,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2349,(R Z5782 u106 106),Z2349,Z2349⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6808,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3505,Z7068,(R u68 Z167 68)⟩,⟨Z894,Z4604,Z894,Z894⟩,⟨Z1712,(R (R Z5381 u90 90) u106 106),Z1712,Z1712⟩,⟨Z2582,Z6134,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z377 68),Z3756,Z7288,(R u68 Z377 68)⟩,⟨Z1076,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1924,Z5576,Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z6374,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4070 u32 32) u96 96),Z7542,(R u68 Z580 68)⟩,⟨(R u57 Z1248 57),Z4965,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2194 47),(R Z5671 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2949 57),Z6640,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4436 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1479,(R Z5154 u106 106),Z1479,Z1479⟩,⟨Z2365,Z5816,Z2365,Z2365⟩,⟨(R (R Z3259 u123 123) u128 128),Z6856,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z6913,(R u65 Z23 65)⟩,⟨Z742,(R (R Z4466 u32 32) u96 96),Z742,Z742⟩,⟨Z1520,(R (R Z5240 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u47 Z2408 47),Z5970,(R u47 Z2408 47),(R u47 Z2408 47)⟩⟩,⟨⟨(R u65 Z219 65),Z3583,Z7119,(R u65 Z219 65)⟩,⟨Z961,Z4674,Z961,Z961⟩,⟨Z1789,(R (R Z5436 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2661 u123 123),Z6206,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z446,Z3837,Z7373,Z446⟩,⟨Z1124,(R (R Z4860 u78 78) u106 106),Z1124,Z1124⟩,⟨(R u104 Z2009 104),(R (R Z5606 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2818 53),Z6462,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z637,(R (R Z4140 u32 32) u96 96),Z7749,Z637⟩,⟨Z1347,(R Z5002 u106 106),Z1347,Z1347⟩,⟨Z2273,Z5722,Z2273,Z2273⟩,⟨(R u57 Z3014 57),Z6743,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3417,Z6949,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z782 u32 32),Z4522,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1571,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1571,Z1571⟩,⟨(R u47 Z2455 47),Z6036,(R u47 Z2455 47),(R u47 Z2455 47)⟩⟩,⟨⟨Z289,Z3644,Z7173,Z289⟩,⟨(R u4 Z990 4),(R Z4744 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,Z6266,Z2700,Z2700⟩⟩,⟨⟨Z518,Z3890,Z7434,Z518⟩,⟨Z1163,(R Z4887 u78 78),Z1163,Z1163⟩,⟨(R u104 Z2071 104),(R (R Z5624 u32 32) u96 96),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u120 Z2892 120),Z6517,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z656,(R (R (R Z4264 u32 32) u90 90) u96 96),Z656,Z656⟩,⟨(R Z1393 u123 123),Z5029,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2302,(R Z5760 u106 106),Z2302,Z2302⟩,⟨(R (R Z3099 u123 123) u128 128),Z6779,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3469,Z7046,(R u4 Z154 4)⟩,⟨(R u65 Z854 65),(R Z4570 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1602 u96 96),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6094,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3725,Z7220,(R u4 Z339 4)⟩,⟨(R u53 Z1041 53),(R (R Z4798 u78 78) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z5536,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z6330,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4004 u78 78),Z7479,(R u4 Z548 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4927 u106 106),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2131 u106 106),(R (R Z5645 u32 32) u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z6581,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z672,(R (R Z4421 u32 32) u96 96),Z672,Z672⟩,⟨(R (R Z1446 u90 90) u96 96),Z5101,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2353,Z5789,Z2353,Z2353⟩,⟨Z3183,Z6829,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3540,Z7073,(R u68 Z171 68)⟩,⟨(R Z914 u90 90),Z4616,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1726,(R Z5390 u90 90),Z1726,Z1726⟩,⟨Z2607,Z6149,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z389 1),Z3778,Z7298,(R u1 Z389 1)⟩,⟨Z1101,(R Z4838 u78 78),Z1101,Z1101⟩,⟨(R Z1946 u40 40),(R (R Z5587 u32 32) u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u53 Z2759 53),Z6394,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4078,Z7639,(R u68 Z587 68)⟩,⟨(R u121 Z1279 121),Z4978,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z5680,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6682,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z716,(R (R Z4441 u32 32) u96 96),Z716,Z716⟩,⟨Z1490,(R Z5201 u90 90),Z1490,Z1490⟩,⟨Z2376,Z5827,Z2376,Z2376⟩,⟨(R u64 Z3265 64),Z6884,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z6922,(R u65 Z27 65)⟩,⟨Z752,(R Z4474 u106 106),Z752,Z752⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5257,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2412 47),Z5986,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨Z242,Z3593,Z7128,Z242⟩,⟨Z968,Z4706,Z968,Z968⟩,⟨Z1805,(R (R Z5442 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2668,Z6220,Z2668,Z2668⟩⟩,⟨⟨Z461,Z3860,Z7398,Z461⟩,⟨Z1128,(R (R Z4865 u78 78) u106 106),Z1128,Z1128⟩,⟨Z2022,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2022,Z2022⟩,⟨(R u53 Z2822 53),Z6474,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z641,Z4162,Z7771,Z641⟩,⟨Z1364,Z5006,Z1364,Z1364⟩,⟨Z2278,Z5729,Z2278,Z2278⟩,⟨(R u64 Z3059 64),Z6749,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3424,Z6967,(R u68 (R u65 Z65 65) 68)⟩,⟨Z793,Z4530,Z793,Z793⟩,⟨Z1590,(R Z5329 u90 90),Z1590,Z1590⟩,⟨(R u47 Z2461 47),Z6050,(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨Z315,Z3652,Z7181,Z315⟩,⟨(R u68 Z1006 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5513 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2706,Z6286,Z2706,Z2706⟩⟩,⟨⟨Z526,(R (R Z3923 u32 32) u96 96),Z7440,Z526⟩,⟨Z1175,(R Z4897 u78 78),Z1175,Z1175⟩,⟨(R u104 Z2078 104),(R (R Z5629 u32 32) u96 96),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6526,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z660,(R Z4310 u90 90),Z660,Z660⟩,⟨Z1398,Z5035,Z1398,Z1398⟩,⟨Z2328,(R Z5767 u106 106),Z2328,Z2328⟩,⟨(R (R Z3103 u123 123) u128 128),Z6784,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3473,Z7057,(R u68 Z159 68)⟩,⟨Z873,Z4590,Z873,Z873⟩,⟨Z1680,(R Z5362 u90 90),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6112,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3730,Z7244,(R u4 Z351 4)⟩,⟨(R u117 Z1058 117),(R Z4825 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),(R Z5550 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z6342,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4016 u78 78),Z7503,(R u4 Z557 4)⟩,⟨(R u120 Z1215 120),(R Z4941 u90 90),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2151,(R (R Z5652 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6602,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z678,(R (R Z4426 u32 32) u96 96),Z678,Z678⟩,⟨Z1470,(R (R Z5118 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2357,Z5796,Z2357,Z2357⟩,⟨(R Z3205 u128 128),Z6839,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3548,Z7080,Z175⟩,⟨Z935,Z4624,Z935,Z935⟩,⟨Z1738,(R Z5402 u90 90),Z1738,Z1738⟩,⟨Z2611,Z6162,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3786,Z7303,(R u1 Z398 1)⟩,⟨Z1108,(R Z4842 u78 78),Z1108,Z1108⟩,⟨(R u104 Z1952 104),(R (R Z5591 u32 32) u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2763 53),Z6412,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z595,Z4088,Z7693,Z595⟩,⟨Z1296,(R (R Z4982 u32 32) u96 96),Z1296,Z1296⟩,⟨(R (R Z2238 u111 111) u123 123),Z5692,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 Z2973 121),Z6716,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4446 u32 32) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1498,Z5210,Z1498,Z1498⟩,⟨(R Z2395 u106 106),Z5842,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6890,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35694 ok35694)
