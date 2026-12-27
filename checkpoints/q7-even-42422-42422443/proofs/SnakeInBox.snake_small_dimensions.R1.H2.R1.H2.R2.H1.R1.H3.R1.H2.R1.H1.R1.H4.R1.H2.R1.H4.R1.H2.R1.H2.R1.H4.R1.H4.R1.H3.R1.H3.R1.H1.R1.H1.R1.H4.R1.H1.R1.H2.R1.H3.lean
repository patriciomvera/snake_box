import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s38661 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153061708850118846) (lf 1153029266142167052) (lf 90117)) (node (lf 88521290481808) (lf 95661135872007) (lf 792724800190939174) (lf 88521290481808)) (node (lf 69823216705583) (lf 7600977379558972555294) (lf 69823216705583) (lf 69823216705583)) (node (lf 1576329145188270110) (lf 927853681478058060) (lf 1576329145188270110) (lf 1576329145188270110))) (node (node (lf 1646761) (lf 3244331) (lf 1153025967741452302) (lf 1646761)) (node (lf 15637749925) (lf 1135019265209892940) (lf 7969930289725995352120) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 9298077842039919706156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 1135024762164019286) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 3342681) (lf 8559982887014198624278) (lf 11879456909)) (node (lf 105015105904783) (lf 98967589650476) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 8855473078959908634670) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1022408384944848918) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393365) (lf 10603446279) (lf 8117396139432208695322) (lf 12416393365)) (node (lf 65424767508519) (lf 131955086458956) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974708232082422267924) (lf 113257751363638) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 1022438074846249028) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204359) (lf 3178761) (lf 1153002877996924942) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1144009971319816199) (lf 7231952435987167510576) (lf 88255274378863047984037892)) (node (lf 516129) (lf 8486466131094915432478) (lf 516129) (lf 516129)) (node (lf 140752254009504) (lf 9298194953222417596492) (lf 140752254009504) (lf 140752254009504))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 6124994653782087483412) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8926462036) (lf 1153035866567475262) (lf 11745452171)) (node (lf 14027399365) (lf 9372026947921477763116) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 124807724097604) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161191059) (lf 3424615) (lf 6789194535126662774806) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 112161863598126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 113813078204559) (lf 1135006070465806388) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 1022418281220735008) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550627475) (lf 13825064967) (lf 140747823890458) (lf 12550627475)) (node (lf 8120639513) (lf 983124) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1135032458745249846) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 140751984681048) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1351813) (lf 3326223) (lf 693632414249074702) (lf 1351813)) (node (lf 1368103) (lf 112159112134710) (lf 8117450194722365145136) (lf 1368103)) (node (lf 13624729795) (lf 6862972516317008347180) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1080977168320561230) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 25840603750411) (lf 3342661) (lf 6789149498030877360148) (lf 25840603750411)) (node (lf 97318390243469) (lf 1080989262411497479) (lf 8560280149878373056580) (lf 97318390243469)) (node (lf 1663171) (lf 1144009971319881774) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 1044959917515800588) (lf 614443) (lf 614443))) (node (node (lf 98966046916740) (lf 3391859) (lf 882787996645490710) (lf 98966046916740)) (node (lf 3959873587) (lf 125356405981236) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595533) (lf 98964100251700) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363505) (lf 1022421580158320678) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 52228882915351) (lf 16107233392) (lf 828750298675085344) (lf 52228882915351)) (node (lf 105015911211163) (lf 138553901154406) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 9298077849736501100602) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 7231799293808627335180) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598033) (lf 3277083) (lf 6789194530728616263694) (lf 598033)) (node (lf 1384489) (lf 1026922978548154426) (lf 7231979461982978293816) (lf 1384489)) (node (lf 1630279) (lf 1035922479140749356) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1144040757645852756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3244369) (lf 1153029266679037972) (lf 1187857)) (node (lf 61026184060943) (lf 94568603549726) (lf 1153042464845299792) (lf 61026184060943)) (node (lf 112713566560397) (lf 7896134300734210031662) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1044959917650018318) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 3441021) (lf 6789122479731647971354) (lf 1253401)) (node (lf 101716973740197) (lf 17046683702) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761491) (lf 1026922976333217846) (lf 1761491) (lf 1761491)) (node (lf 9445818464106941382832) (lf 140749300326448) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 105014166282383) (lf 918828890909671468) (lf 1153035864554209312) (lf 105014166282383)) (node (lf 1423205655862738988) (lf 9371729702649489375262) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 120960373571738) (lf 963872582892437562) (lf 120960373571738) (lf 120960373571738)) (node (lf 140754468897004) (lf 7010555458514021908492) (lf 140754468897004) (lf 140754468897004))))) (node (node (node (node (lf 548871) (lf 141304359002353) (lf 972854491634925580) (lf 548871)) (node (lf 3422855203) (lf 918829990421299246) (lf 7674674288259443916838) (lf 3422855203)) (node (lf 69823216672799) (lf 918821193455861790) (lf 69823216672799) (lf 69823216672799)) (node (lf 17248788697) (lf 1135019264605585484) (lf 17248788697) (lf 17248788697))) (node (node (lf 2885787659) (lf 3522863) (lf 1153030365788028942) (lf 2885787659)) (node (lf 1400875) (lf 963883579015348302) (lf 8117540271112959230008) (lf 1400875)) (node (lf 5973286983) (lf 9371873825534146887724) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 9371981942711529554020) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027202705) (lf 3244383) (lf 7010483406417541988374) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 113261241024556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 9298239972726016966702) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 1022435872735952918) (lf 7584211047) (lf 7584211047))) (node (node (lf 14564139161) (lf 11677319173) (lf 8117423161029972967450) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 13825114190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587207) (lf 131948912214070) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 1022435875957178438) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 3293449) (lf 6789077437138304417806) (lf 1335435)) (node (lf 99517413499043) (lf 918833288956182580) (lf 828759094768107568) (lf 99517413499043)) (node (lf 466993) (lf 8486529181489698734110) (lf 466993) (lf 466993)) (node (lf 827491) (lf 9372081008709192351820) (lf 827491) (lf 827491))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 1153003977911222292) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1026938371710943318) (lf 990896377935134782) (lf 1417261)) (node (lf 15638077641) (lf 810743594062610478) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461608) (lf 1022401787203895308) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013756563) (lf 3359083) (lf 1153018271696814102) (lf 12013756563)) (node (lf 132503030849681) (lf 125356003328046) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781587041621250719886) (lf 837768492375031860) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911023) (lf 1022431475360464928) (lf 16040911023) (lf 16040911023))) (node (node (lf 18144022454295) (lf 1106004) (lf 1153012774809681952) (lf 18144022454295)) (node (lf 12416614552) (lf 126458199326806) (lf 12416614552) (lf 12416614552)) (node (lf 135804250415255) (lf 1135033558256894006) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 5534662810227242549260) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 188423) (lf 3277077) (lf 7010483402019495477262) (lf 188423)) (node (lf 88858040197222780681601030) (lf 131950321729590) (lf 7674737344151785357360) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 1035945568885194836) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81605370723245044590043142) (lf 3260743) (lf 792714904586289172) (lf 81605370723245044590043142)) (node (lf 792728653582860428) (lf 1080990361923141639) (lf 8560226107782356140102) (lf 792728653582860428)) (node (lf 51132727140421) (lf 8412553062806469427246) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 1022401787338113038) (lf 1941707) (lf 1941707))) (node (node (lf 47832447049751) (lf 3375481) (lf 8560181045397803286550) (lf 47832447049751)) (node (lf 12550840499) (lf 138550545711156) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 8855401024664405458996) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856689) (lf 1044959919260631078) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636696838159) (lf 16912449543) (lf 7969849211738563002400) (lf 34636696838159)) (node (lf 102816283967642) (lf 139654083887216) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691760790363645214744) (lf 8855364999165921312826) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13872496543863466164280) (lf 8117243009348296425484) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1253511) (lf 3211553) (lf 792711606051405838) (lf 1253511)) (node (lf 7046766631) (lf 1135009369605242938) (lf 855785090578890808) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 1144008871808253996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 138546787582036) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957263) (lf 3391829) (lf 1153042460818767892) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 102265185058846) (lf 8560280160873489334360) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 927837188803641390) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1022405086275698708) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 3359103) (lf 720660609083113498) (lf 5972893719)) (node (lf 134702591025301) (lf 117660227125306) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 1135009369000722486) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 1022424879901212728) (lf 974931) (lf 974931))) (node (node (lf 105014031999119) (lf 1026915281966759980) (lf 140748226543648) (lf 105014031999119)) (node (lf 4228341791) (lf 86867056181278) (lf 4228341791) (lf 4228341791)) (node (lf 191321265045580) (lf 8855464078357723643962) (lf 191321265045580) (lf 191321265045580)) (node (lf 2089087) (lf 792710506539778060) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 141304291885296) (lf 140746884366348) (lf 286739)) (node (lf 11476967587) (lf 1026916381612605486) (lf 7674701309857208188966) (lf 11476967587)) (node (lf 140200551866527) (lf 8855364983772758523934) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248788641) (lf 8855401037858544992332) (lf 17248788641) (lf 17248788641))) (node (node (lf 10403029131) (lf 3424567) (lf 1153040261392826382) (lf 10403029131)) (node (lf 3154468875) (lf 113257751363591) (lf 1153042463234687032) (lf 3154468875)) (node (lf 7047028805) (lf 963864886311043116) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 1144039658134372452) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 3514795) (lf 720658410059857942) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 126455380754476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 9372080992216517935150) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735143) (lf 1022405086678351898) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270031589404983306) (lf 12080685108) (lf 891797394923503642) (lf 1270031589404983306)) (node (lf 3825655861) (lf 131955220676686) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1035945568885194806) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 1022435876628267088) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597603) (lf 3244301) (lf 8117243010447808053262) (lf 1597603)) (node (lf 125905692598437) (lf 1080962874132037637) (lf 7305766433879904206896) (lf 125905692598437)) (node (lf 1441185969377509408) (lf 1080950780041494558) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892579) (lf 8486466157483194499150) (lf 1892579) (lf 1892579))) (node (node (lf 774698310208405636) (lf 3522881) (lf 1153006176934510612) (lf 774698310208405636)) (node (lf 3288703013) (lf 1080981567239487574) (lf 8560181070686570725444) (lf 3288703013)) (node (lf 5167996939) (lf 918829986595913774) (lf 5167996939) (lf 5167996939)) (node (lf 1080992018976014504) (lf 1022413881831981068) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46732801122323) (lf 3506539) (lf 7969822184643240591382) (lf 46732801122323)) (node (lf 1080961229026328744) (lf 138550143057966) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1712209) (lf 9371783757939645825076) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1044959918857977888) (lf 1974385) (lf 1974385))) (node (node (lf 18144022421519) (lf 15301640197) (lf 7969786161343779700768) (lf 18144022421519)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 1144046255204073526) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1237127) (lf 3211543) (lf 8117288046444081840142) (lf 1237127)) (node (lf 96218610196643) (lf 138546787041285) (lf 936845485825196080) (lf 96218610196643)) (node (lf 97926681115941660810297348) (lf 810742498980167724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 1144031961552699476) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 113810124955787) (lf 3440973) (lf 7674674278363839266836) (lf 113810124955787)) (node (lf 1062944631225090188) (lf 1135039056553410672) (lf 8560262136579375169606) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 9371783754641110941742) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958059) (lf 1022413881966198798) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546408279848181766) (lf 3473785) (lf 8117540252421261557782) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 13825065014) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579089) (lf 8855473082258443518004) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 1022418282294476848) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86441664369572614550798358) (lf 774706000279355397) (lf 882793494203629600) (lf 86441664369572614550798358)) (node (lf 1024059) (lf 774706000950558750) (lf 1024059) (lf 1024059)) (node (lf 14564384921) (lf 963872580610719802) (lf 14564384921) (lf 14564384921)) (node (lf 1024123) (lf 693631314737446924) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253509) (lf 3178789) (lf 7305739393590442262542) (lf 1253509)) (node (lf 7046832169) (lf 963882479369502796) (lf 7969876246530466807864) (lf 7046832169)) (node (lf 118211393151171) (lf 8486340038001930223660) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 1026938370838528086) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3359063) (lf 6493947550754970746902) (lf 3288604689)) (node (lf 105015240155307) (lf 117658348077086) (lf 1153049062452035672) (lf 105015240155307)) (node (lf 130305886822541) (lf 8412679163596036030510) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 1022424877485293588) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825475609) (lf 3473791) (lf 747682206847385626) (lf 3825475609)) (node (lf 1098979476296319124) (lf 12483231802) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995624981) (lf 1026932871938015286) (lf 51132995624981) (lf 51132995624981)) (node (lf 111830139851395718072385586) (lf 140752723574840) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 855771900802154638) (lf 1080958477495304236) (lf 8560081973902582349860) (lf 855771900802154638)) (node (lf 8523341879) (lf 86869472100382) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1080966173204283450) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 7674674273965792755724) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 5903624714399380570126) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1080959577141149742) (lf 1153030367398641702) (lf 8338730055520019054755)) (node (lf 139650796044446) (lf 1080950779504394270) (lf 139650796044446) (lf 139650796044446)) (node (lf 17248690337) (lf 8855464088253328293964) (lf 17248690337) (lf 17248690337))) (node (node (lf 11476787339) (lf 3277113) (lf 140747018584078) (lf 11476787339)) (node (lf 12550774955) (lf 125353251864660) (lf 882809986878046270) (lf 12550774955)) (node (lf 13490512069) (lf 9371972904725949218860) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 1135033558257041510) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422740499) (lf 3457381) (lf 7305658333195195957270) (lf 3422740499)) (node (lf 7583703087) (lf 139649520484396) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 963869282075590708) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 1022431474957811738) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671579283) (lf 1105974) (lf 972862188216320026) (lf 10671579283)) (node (lf 8120639543) (lf 14362001492) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 1144031961552699446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 1022438076188426328) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 303109) (lf 3162383) (lf 5903651735997144842254) (lf 303109)) (node (lf 8412490009117514285188) (lf 98964099989511) (lf 855780692532379696) (lf 8412490009117514285188)) (node (lf 97322144410151951708749891) (lf 1144001175227400222) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 64328477483045) (lf 8486529207877977800782) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 918828891648401540) (lf 3195205) (lf 7969714097152671875092) (lf 918828891648401540)) (node (lf 7315234829) (lf 117656804851798) (lf 972885277960503364) (lf 7315234829)) (node (lf 13758980235) (lf 1035923578652377134) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 1022431474018287628) (lf 909411) (lf 909411))) (node (node (lf 99516071190675) (lf 3441009) (lf 7674701301061115166742) (lf 99516071190675)) (node (lf 1080961228892078224) (lf 112162266251316) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12396716465226540220432) (lf 7896134304032744914996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577312605488510795824) (lf 1022431475628900388) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 52229017165839) (lf 15436144742) (lf 7010591498306157215776) (lf 52229017165839)) (node (lf 34638576115755) (lf 138553766936676) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108003719927611542) (lf 918836584202731578) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798647) (lf 6124994649384040972300) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 204807) (lf 3326231) (lf 1153011674090078222) (lf 204807)) (node (lf 8486285992611741450374) (lf 139646432886791) (lf 990888681353740336) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 927836086473244716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 1144039658134208596) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 8560117993903508357140) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 138547391594616) (lf 1153049061244076102) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 8855355985369596788782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986468854513834) (lf 1022431474152505358) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 1153042460952985622) (lf 7895918115861830975622)) (node (lf 3825639461) (lf 15435874358) (lf 3825639461) (lf 3825639461)) (node (lf 1728595) (lf 918836583665713206) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 1022435874480783408) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88521357615247) (lf 783720902088310828) (lf 8560181050895361425440) (lf 88521357615247)) (node (lf 434221) (lf 7527055295275178770462) (lf 434221) (lf 434221)) (node (lf 14161633435) (lf 1135009369000935482) (lf 14161633435) (lf 14161633435)) (node (lf 14020088513050675347548) (lf 7010483400919983849484) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1384593) (lf 3309861) (lf 828740403070435342) (lf 1384593)) (node (lf 12416524455) (lf 1080976069681348684) (lf 7674737348549831868472) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 9371783753541599313964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 9298194958719975735382) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715087) (lf 3178841) (lf 7305604289999667413014) (lf 10805715087)) (node (lf 105015240155279) (lf 10604183582) (lf 140753058463838) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 9298122879135705120814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 140747421278228) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780631) (lf 131950321729543) (lf 1153018271965249562) (lf 10805780631)) (node (lf 31339772796967) (lf 13690896460) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 1135019264605519926) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007219) (lf 140752723623998) (lf 2007219) (lf 2007219))) (node (node (lf 2214846481) (lf 1135001673158066220) (lf 1153022670682914852) (lf 2214846481)) (node (lf 34638576148527) (lf 8412553054010376405022) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418591) (lf 7896134317226884448332) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358953151) (lf 855760901323079692) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 90119) (lf 140754603131070) (lf 1153030365653811212) (lf 90119)) (node (lf 1335331) (lf 837765197128482862) (lf 8560081975002093977638) (lf 1335331)) (node (lf 69823216705567) (lf 7896125284738862252062) (lf 69823216705567) (lf 69823216705567)) (node (lf 1576329145188204574) (lf 9298086866831360507980) (lf 1576329145188204574) (lf 1576329145188204574))) (node (node (lf 7379454317793767374980) (lf 3359023) (lf 882783598598979598) (lf 7379454317793767374980)) (node (lf 12416589993) (lf 1135019265344110668) (lf 8117504242315940200504) (lf 12416589993)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 8855473108646722584676) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940557) (lf 3195229) (lf 1153006177068728342) (lf 14026940557)) (node (lf 105015105872015) (lf 11543167020) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 1035923579860729902) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906480301) (lf 1022424877619511318) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877013) (lf 10604306462) (lf 828747000140202010) (lf 14563877013)) (node (lf 34638307680279) (lf 13691191372) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974726246480931749908) (lf 1135020364117164086) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 124807723860036) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335431) (lf 3211529) (lf 5682272792713718054926) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 1144009971924451374) (lf 7674674293757002055728) (lf 88255274414891845003001860)) (node (lf 4228325425) (lf 8855401012569777553438) (lf 4228325425) (lf 4228325425)) (node (lf 140751985574048) (lf 1080976068808933452) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 1155085) (lf 3473723) (lf 6789077440436839301140) (lf 1155085)) (node (lf 12550758563) (lf 8053751815) (lf 972881979425620030) (lf 12550758563)) (node (lf 14564270277) (lf 1135001672419835948) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 1022395190134030348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403111059) (lf 3457383) (lf 7010555464011580047382) (lf 10403111059)) (node (lf 97318524526761) (lf 113261375242286) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405532684431) (lf 1144013269854765108) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 1022421579755667488) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627467) (lf 13825531982) (lf 1153049058291286042) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 16912449620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748119) (lf 1144039658134208566) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 140752723837016) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1613957) (lf 3178773) (lf 1153006176531857422) (lf 1613957)) (node (lf 30239724216359) (lf 113254932594695) (lf 882802290296651824) (lf 30239724216359)) (node (lf 14161600707) (lf 7600842279266732589100) (lf 14161600707) (lf 14161600707)) (node (lf 134706081112293) (lf 9298239990318203011150) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 43433863667727) (lf 3162439) (lf 7010510426915794632724) (lf 43433863667727)) (node (lf 130304007577765) (lf 125352379449351) (lf 1153042464039993412) (lf 130304007577765)) (node (lf 1663115) (lf 7600896323561772761134) (lf 1663115) (lf 1663115)) (node (lf 109412288176133264657432618) (lf 140752723214348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 98966248267908) (lf 3424627) (lf 1153029266813255702) (lf 98966248267908)) (node (lf 3691405347) (lf 126455917625396) (lf 3691405347) (lf 3691405347)) (node (lf 14027448521) (lf 1144013269855010868) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 1022424878693253158) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 34636696870927) (lf 983045) (lf 8560118000500578123808) (lf 34636696870927)) (node (lf 104466155454634) (lf 139653412798566) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882073) (lf 9371864826031473524794) (lf 66526426882073) (lf 66526426882073)) (node (lf 139654554501334) (lf 7305586270103599759372) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 598041) (lf 3359007) (lf 7010555459613533536270) (lf 598041)) (node (lf 2751782949) (lf 1080966172666970119) (lf 7674701319752812838968) (lf 2751782949)) (node (lf 56630687948871) (lf 1080958476085542956) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 131949449314388) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3260753) (lf 1153035863748902932) (lf 1140973581)) (node (lf 25841409253391) (lf 95668115193886) (lf 140751447769168) (lf 25841409253391)) (node (lf 121509793849485) (lf 8412643134799017001006) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 140747018625038) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 3473789) (lf 7010483408616565243930) (lf 1677910037)) (node (lf 101716973740181) (lf 112162668904506) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 1035930175722176566) (lf 14430134467) (lf 14430134467)) (node (lf 9445818463007429755056) (lf 140752723509296) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 87421577519247) (lf 918828887084204039) (lf 972865486751203360) (lf 87421577519247)) (node (lf 1564735) (lf 837756396002263070) (lf 1564735) (lf 1564735)) (node (lf 14094516378) (lf 9298122885732774887482) (lf 14094516378) (lf 14094516378)) (node (lf 140754468896988) (lf 7231916387398939181068) (lf 140754468896988) (lf 140754468896988))))) (node (node (node (node (lf 155659) (lf 17249067261) (lf 1153040261258608652) (lf 155659)) (node (lf 3422871587) (lf 95666437783598) (lf 828753597209968678) (lf 3422871587)) (node (lf 69823216607263) (lf 9298077834343338311710) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832836769) (lf 1144026463994544204) (lf 14832836769) (lf 14832836769))) (node (node (lf 1812062219) (lf 3309873) (lf 936826794127523854) (lf 1812062219)) (node (lf 3154485291) (lf 1080977169192976462) (lf 972878680890736696) (lf 3154485291)) (node (lf 7047028807) (lf 94566053740588) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 9298240002412830916708) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674638256168252850316) (lf 3277151) (lf 7231844335302459260950) (lf 7674638256168252850316)) (node (lf 8781442908838841073806) (lf 11543412780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784527) (lf 9372026949020989390894) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 1022438071759241238) (lf 8523751535) (lf 8523751535))) (node (node (lf 7969822190145161576596) (lf 11678031918) (lf 855768597904474138) (lf 7969822190145161576596)) (node (lf 93696104730989123407855638) (lf 117661569302606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 8053751862) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 124807858077766) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597579) (lf 3326217) (lf 7010438366023221690382) (lf 1597579)) (node (lf 125905692565667) (lf 98964972666932) (lf 8560118009296671146032) (lf 125905692565667)) (node (lf 466977) (lf 8855464062964560855070) (lf 466977) (lf 466977)) (node (lf 843875) (lf 1080977167783460942) (lf 843875) (lf 843875))) (node (node (lf 9887797121270329483268) (lf 3375425) (lf 5903651739295679725588) (lf 9887797121270329483268)) (node (lf 3020251173) (lf 1026938369496236039) (lf 140750239809598) (lf 3020251173)) (node (lf 15638143177) (lf 6862999539014284247086) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 1022405085738827788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161240211) (lf 3391851) (lf 7010591492808599076886) (lf 14161240211)) (node (lf 132503030833321) (lf 126455514972206) (lf 132503030833321) (lf 132503030833321)) (node (lf 1071971074416656526) (lf 7896044232040197341236) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718415) (lf 1022435873407041568) (lf 17114718415) (lf 17114718415))) (node (node (lf 18144022454287) (lf 14362386518) (lf 6789194540624220913696) (lf 18144022454287)) (node (lf 101716906541208) (lf 131955757547606) (lf 101716906541208) (lf 101716906541208)) (node (lf 118211661586583) (lf 1144040757645852726) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 5903597691702104670220) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 319495) (lf 3293461) (lf 7231844330904412749838) (lf 319495)) (node (lf 88859811084653856798556166) (lf 131948911968263) (lf 891809489551409200) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 9371729710346070769708) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644005) (lf 1080981565829988436) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 96217938927759) (lf 3293511) (lf 1153018271562596372) (lf 96217938927759)) (node (lf 1062946280693907620) (lf 1135033558861054054) (lf 1153035867104346182) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 8486340039101441851438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 1022405085873045518) (lf 1941675) (lf 1941675))) (node (node (lf 84022336846697872777953286) (lf 3408249) (lf 1153030366324899862) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 139650057355316) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 963869284357554228) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 140748629237798) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 52228882882575) (lf 16912539772) (lf 855771896439357472) (lf 52228882882575)) (node (lf 855786745484361882) (lf 16912449656) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900403601495359512) (lf 927843785873408058) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466033208) (lf 675616916227932172) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384583) (lf 3244321) (lf 8560081961807954444302) (lf 1384583)) (node (lf 3825541157) (lf 1144016568860000314) (lf 8560145035292481929272) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 7527109346167288709164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 139646433427540) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731789) (lf 3424597) (lf 140747421237268) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 112160789856286) (lf 1153042465382170712) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 9298086850338686091310) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 1022407285298987028) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 3383707) (lf 8560009910810986151962) (lf 2214797333)) (node (lf 134702322458773) (lf 125356808634426) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076883) (lf 1144016568389681206) (lf 51133264076883) (lf 51133264076883)) (node (lf 811091) (lf 1022431476971077688) (lf 811091) (lf 811091))) (node (node (lf 720663361889681550) (lf 1026915279751708679) (lf 1153049058693939232) (lf 720663361889681550)) (node (lf 8523341883) (lf 963857187447685150) (lf 8523341883) (lf 8523341883)) (node (lf 191323345494092) (lf 9298185936127558189114) (lf 191323345494092) (lf 191323345494092)) (node (lf 69826975096895) (lf 8560081960708442816524) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 1153049057351761932) (lf 548883)) (node (lf 12013838499) (lf 1035923580733145134) (lf 855775194974240806) (lf 12013838499)) (node (lf 140200551768223) (lf 927828392710619166) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248755921) (lf 963882478497087564) (lf 17248755921) (lf 17248755921))) (node (node (lf 11476770955) (lf 3473719) (lf 990869989656068110) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 1135020364721520718) (lf 140749837156408) (lf 90067113590792198824411146)) (node (lf 5973352521) (lf 9298122878036193493036) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 1080990362460094566) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3422724115) (lf 3375461) (lf 8560009908611962896406) (lf 3422724115)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 837768490630168628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 828747000475746330) (lf 7449927759) (lf 7449927759))) (node (node (lf 1270046982769172498) (lf 12080021511) (lf 1153030366593335322) (lf 1270046982769172498)) (node (lf 31339772813353) (lf 13825409102) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641470487) (lf 1080981565829988406) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566565) (lf 124808529166416) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 675618015739559950) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 1080962875541815348) (lf 7674701315354766327856) (lf 125906229469349)) (node (lf 1597507) (lf 9298239963929923944478) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8855401038958056620110) (lf 1859779) (lf 1859779))) (node (node (lf 918813498284261508) (lf 3547567) (lf 6493974571253223391252) (lf 918813498284261508)) (node (lf 26941055082509) (lf 1080981565829988359) (lf 7969930296323065118788) (lf 26941055082509)) (node (lf 13893214411) (lf 927837185984872494) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 1022421578413490188) (lf 909421) (lf 909421))) (node (node (lf 10182836929063844724740) (lf 3285391) (lf 828744801116946454) (lf 10182836929063844724740)) (node (lf 8855234388183685070992) (lf 139649654702126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843434573) (lf 7600977391653600460852) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 140752723378208) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636831121431) (lf 15301910628) (lf 792721501656055840) (lf 34636831121431)) (node (lf 4228341787) (lf 126459138850916) (lf 4228341787) (lf 4228341787)) (node (lf 1108004270019068054) (lf 138546787582006) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800663) (lf 7231790286609372577804) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1368199) (lf 3227927) (lf 720654012013346830) (lf 1368199)) (node (lf 127005338443943) (lf 138547391594550) (lf 1153035865627951152) (lf 127005338443943)) (node (lf 125907840311491) (lf 9297969755648862617644) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705543946405) (lf 1035953265466703956) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113811198697611) (lf 3457357) (lf 7969822183543728963604) (lf 113811198697611)) (node (lf 1062946280693858444) (lf 1144046255673950320) (lf 1153040265150922822) (lf 1062946280693858444)) (node (lf 51132458639373) (lf 918829987132964910) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 1022418280012775438) (lf 1859787) (lf 1859787))) (node (node (lf 118208171548823) (lf 3506553) (lf 972859989193064470) (lf 118208171548823)) (node (lf 1482805) (lf 688182) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1135006070466347060) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314353) (lf 1022421580829409328) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 86441664369572614550798350) (lf 918821190502694917) (lf 8560172043696106668064) (lf 86441664369572614550798350)) (node (lf 3959857197) (lf 7895981169550786134046) (lf 3959857197) (lf 3959857197)) (node (lf 119311374549144) (lf 1026922976333430842) (lf 119311374549144) (lf 119311374549144)) (node (lf 1040507) (lf 1153006176397639692) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384581) (lf 3195173) (lf 7674674275065304383502) (lf 1384581)) (node (lf 7046897705) (lf 1026932874152804428) (lf 8117450199120411656248) (lf 7046897705)) (node (lf 127007486173379) (lf 8855274919476792344620) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 9298185951520720978006) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3424599) (lf 6789095455934860443670) (lf 5436088337)) (node (lf 97318524510351) (lf 125354929586206) (lf 1044956066809102428) (lf 97318524510351)) (node (lf 130306960629901) (lf 8486466139891008454702) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 1022431474555158548) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972959257) (lf 3506559) (lf 1153012774407028762) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 138550948364346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076869) (lf 1035940071326974006) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 1022424880303865918) (lf 2023669) (lf 2023669))) (node (node (lf 855771350710796430) (lf 1080958476085460999) (lf 1153018272636338212) (lf 855771350710796430)) (node (lf 4228243487) (lf 1134993975837900830) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 9298239979323086733370) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 8117396131735627300876) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 6493920524759159963662) (lf 1204357)) (node (lf 1351717) (lf 95666438078510) (lf 140748629196838) (lf 1351717)) (node (lf 139650795946142) (lf 1134993975838146590) (lf 139650795946142) (lf 139650795946142)) (node (lf 140752254075088) (lf 1026932873280389196) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 13624270987) (lf 3309881) (lf 1153049057485979662) (lf 13624270987)) (node (lf 11611234443) (lf 125351037140999) (lf 1153029269497610302) (lf 11611234443)) (node (lf 14027399367) (lf 8855473077860397006892) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 1144040757646000230) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10134659219) (lf 3506533) (lf 7674593214670058078230) (lf 10134659219)) (node (lf 3288702993) (lf 98967723868206) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 1035926877187260468) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 1022407286104293408) (lf 7449731119) (lf 7449731119))) (node (node (lf 102815008776331) (lf 12483338298) (lf 1153040262198132762) (lf 102815008776331)) (node (lf 66524279136297) (lf 15301640276) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151126) (lf 1035953265466703926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 118753900347480) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 565253) (lf 3211535) (lf 7010456380421731205134) (lf 565253)) (node (lf 8412526037914533249156) (lf 1135006071070359604) (lf 8560145030894435418160) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 9372080983420424912926) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 9298185947122674466894) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3227973) (lf 720657310548230164) (lf 1171471)) (node (lf 97318390292645) (lf 1035953267547095140) (lf 8560262135479863541828) (lf 97318390292645)) (node (lf 13893198019) (lf 1080959575597170734) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 1022435872064864268) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 3457393) (lf 8117423158830949711894) (lf 810731505810817156)) (node (lf 1466419) (lf 113261777895476) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 8412643138097551884340) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419363561) (lf 1044959919126413348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 52231030448159) (lf 16107044869) (lf 7231952427191074488352) (lf 52231030448159)) (node (lf 94905178124557991190806554) (lf 139653278580836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 8412634134196832010298) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 598023) (lf 3162395) (lf 7010510423617259749390) (lf 598023)) (node (lf 1035920284480454790) (lf 139647037456438) (lf 1153042462697816112) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 94563637575724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 1080990361923141716) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600842263877932630150) (lf 3490127) (lf 1153022669609173012) (lf 7600842263877932630150)) (node (lf 34637904994343) (lf 139646903238776) (lf 972891875030270032) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 918829989548884014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1022435872199081998) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 3375485) (lf 1044917583902130198) (lf 963853893275631750)) (node (lf 3825639445) (lf 16107044918) (lf 3825639445) (lf 3825639445)) (node (lf 5839167571) (lf 927843783054671926) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 1022438073504071728) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 105014166282395) (lf 810742499852582956) (lf 1153030366995988512) (lf 105014166282395)) (node (lf 1024053) (lf 7895990176750040891422) (lf 1024053) (lf 1024053)) (node (lf 14765670602) (lf 8412679170193105797178) (lf 14765670602) (lf 14765670602)) (node (lf 141304224719085) (lf 7674566187574735667212) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1646737) (lf 3162407) (lf 1153022669206519822) (lf 1646737)) (node (lf 15637749927) (lf 1080976068271767559) (lf 7969885253729721565240) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 918828887621337132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 1080981566367072342) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456911) (lf 3211609) (lf 7674539171474529533974) (lf 11879456911)) (node (lf 131404458762415) (lf 138549069316126) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 8486529190285791756334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 140752723279892) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 8926461959) (lf 7010591495007622332442) (lf 12416393367)) (node (lf 34638441930791) (lf 117661435084876) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995510293) (lf 1144026463994478646) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023651) (lf 1022425980218163268) (lf 2023651) (lf 2023651))) (node (node (lf 1297054836638023696) (lf 1144008872278605868) (lf 855774095462613028) (lf 1297054836638023696)) (node (lf 34638576148511) (lf 8855274911780210950174) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364353055) (lf 8412643151291691417676) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304358887615) (lf 1153025967607234572) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 155655) (lf 140754603065534) (lf 936825694615896076) (lf 155655)) (node (lf 2617548835) (lf 837765192095219719) (lf 1153018272770555942) (lf 2617548835)) (node (lf 34638307647519) (lf 8486421095098641645598) (lf 34638307647519) (lf 34638307647519)) (node (lf 12913288357382309134366) (lf 963882476215369804) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1006739467) (lf 3440943) (lf 1153029266276384782) (lf 1006739467)) (node (lf 15637815465) (lf 113258623828046) (lf 936849883871707192) (lf 15637815465)) (node (lf 4899528773) (lf 7896134299634698403884) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 1035953266674679908) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3342685) (lf 6493974572352735019030) (lf 11879587985)) (node (lf 131403384938639) (lf 102266124582956) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 9298194936729743179822) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007367613317292) (lf 1022425977131155478) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416458905) (lf 11543814188) (lf 8560117997202043240474) (lf 12416458905)) (node (lf 30239992635415) (lf 138552156323916) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 1144027563506122806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 1044959921273897028) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 3227913) (lf 5903633721598635327502) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 98964972421172) (lf 7969822198936891752496) (lf 88255274414894044227608580)) (node (lf 4228325409) (lf 963857189729648670) (lf 4228325409) (lf 4228325409)) (node (lf 1153042465383121056) (lf 9298239989218691383372) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 9887652990688889487364) (lf 3244349) (lf 7010438369321756573716) (lf 9887652990688889487364)) (node (lf 12550758539) (lf 138547391594580) (lf 8560262132181328658494) (lf 12550758539)) (node (lf 15638012101) (lf 1144008871808794668) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 1022398488668962828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013723795) (lf 3539303) (lf 7674638250666331865110) (lf 12013723795)) (node (lf 132503030849709) (lf 11677630510) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071971074416656582) (lf 7527109350565335220276) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718439) (lf 1022424878290599968) (lf 17114718439) (lf 17114718439))) (node (node (lf 837756402512576650) (lf 1089620) (lf 6494001599448057430048) (lf 837756402512576650)) (node (lf 101716906541208) (lf 17046683732) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415303) (lf 1080990361923141686) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908639412) (lf 140752723869788) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1105927) (lf 3195157) (lf 6493974567954688507918) (lf 1105927)) (node (lf 30239724199971) (lf 8926167094) (lf 8560172052492199690288) (lf 30239724199971)) (node (lf 14161633475) (lf 7895990184446622285868) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 9372026966613175435342) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 6789194534027151147028) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 1135032459349426276) (lf 140750642462788) (lf 130304007577741)) (node (lf 1679437) (lf 837765193840148526) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 1022398488803180558) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3473779) (lf 8117459187627968741398) (lf 1237015)) (node (lf 3691405331) (lf 131953475846196) (lf 3691405331) (lf 3691405331)) (node (lf 16174948559) (lf 8412679166894570913844) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347177) (lf 1022431475763118118) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 52228882915343) (lf 1106040) (lf 1153022670414479392) (lf 52228882915343)) (node (lf 104466155454618) (lf 16107110512) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426865737) (lf 927843783457488954) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 7674521151578461880332) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 79791760605869320014184452) (lf 3490079) (lf 7305703364793423233038) (lf 79791760605869320014184452)) (node (lf 3288670247) (lf 102263507845178) (lf 7969849224932702535736) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 94566053494828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1135039055815114836) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731791) (lf 3342673) (lf 1153040261795479572) (lf 2214731791)) (node (lf 34637770711055) (lf 98966650126366) (lf 1153049061915164752) (lf 34637770711055)) (node (lf 121510062301381) (lf 8486430111093989425198) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 140752723230734) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 3506557) (lf 7231844337501482516506) (lf 2214797335)) (node (lf 101716973625493) (lf 113262180548666) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1080966172666970166) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 140749300523056) (lf 974965) (lf 974965))) (node (node (lf 105014032031895) (lf 94566926155820) (lf 1153040262600785952) (lf 105014032031895)) (node (lf 4228341815) (lf 918821190502891550) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 9371909862027747311674) (lf 1810525) (lf 1810525)) (node (lf 140754468831452) (lf 7674638245168773726220) (lf 140754468831452) (lf 140754468831452))))) (node (node (node (node (lf 286731) (lf 17249067249) (lf 990868890144440332) (lf 286731)) (node (lf 3422904355) (lf 963865986695086126) (lf 8560118003799113007142) (lf 3422904355)) (node (lf 105015911243935) (lf 7896134291938117009438) (lf 105015911243935) (lf 105015911243935)) (node (lf 17248788689) (lf 8412679180088710447180) (lf 17248788689) (lf 17248788689))) (node (node (lf 2885804043) (lf 3309875) (lf 1153035863346249742) (lf 2885804043)) (node (lf 3959791659) (lf 1080977167783411719) (lf 1153040264211398712) (lf 3959791659)) (node (lf 5436416069) (lf 1135001672419541036) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 9372026978707803340900) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 3318163) (lf 7674566193072293806102) (lf 1204243)) (node (lf 8781505959783715651726) (lf 117659287601196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104501263) (lf 1135002771931463726) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 124804636852246) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269787) (lf 11677319175) (lf 1153025968546758682) (lf 1269787)) (node (lf 93696104730989123407757334) (lf 125358150811726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 138546787287094) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 1044959921408114758) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335443) (lf 3178765) (lf 7231799294908138962958) (lf 1335443)) (node (lf 125906229436579) (lf 98961684070407) (lf 1153022671488221232) (lf 125906229436579)) (node (lf 401441) (lf 8855473070163815612446) (lf 401441) (lf 401441)) (node (lf 811075) (lf 1135020364117213262) (lf 811075) (lf 811075))) (node (node (lf 112711552835723) (lf 3440961) (lf 6789095454835348815892) (lf 112711552835723)) (node (lf 24741897609229) (lf 1026938371845161046) (lf 1153049060707205182) (lf 24741897609229)) (node (lf 1663051) (lf 8855247898978539700270) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1022407284762116108) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 3441003) (lf 7305739397988488773654) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 131953073193006) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071971074416623758) (lf 8486340042399976734772) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114718383) (lf 1022438072430329888) (lf 17114718383) (lf 17114718383))) (node (node (lf 34636831121435) (lf 14362001415) (lf 7010555469509138186272) (lf 34636831121435)) (node (lf 12416516248) (lf 14362280022) (lf 12416516248) (lf 12416516248)) (node (lf 135804116066455) (lf 131949449314358) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 6493893502061884063756) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 581639) (lf 3326229) (lf 7305631307199385174030) (lf 581639)) (node (lf 88859811120682653817520134) (lf 8926462006) (lf 1153030368069730352) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 810742494550982700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 117655797940308) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198713999) (lf 3342663) (lf 7010591491709087449108) (lf 113811198713999)) (node (lf 8707655931444491223180) (lf 1144040758250029158) (lf 8117540278809540624454) (lf 8707655931444491223180)) (node (lf 59929625501773) (lf 837765196256067630) (lf 59929625501773) (lf 59929625501773)) (node (lf 1958115) (lf 1022407284896333838) (lf 1958115) (lf 1958115))) (node (node (lf 84023517438318590189256710) (lf 3424633) (lf 936831192174034966) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 12482723894) (lf 12148170899) (lf 12148170899)) (node (lf 16174948557) (lf 9371909858729212428340) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347121) (lf 140752723427366) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 52231030431767) (lf 17046683655) (lf 1153025968949411872) (lf 52231030431767)) (node (lf 483381) (lf 17046683768) (lf 483381) (lf 483381)) (node (lf 12691900403601361141784) (lf 9298086856935755857978) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 13872496543862660726840) (lf 8559964867118130970636) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1646727) (lf 3277089) (lf 1153018271159943182) (lf 1646727)) (node (lf 7046766629) (lf 1144016568389681159) (lf 1153025970560024632) (lf 7046766629)) (node (lf 118211393167559) (lf 837764094328520748) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805324288167) (lf 8486529212276024311894) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473613) (lf 3473749) (lf 1153049057888632852) (lf 3288473613)) (node (lf 91277957943850287122137102) (lf 113260301500446) (lf 1044953867785846872) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 95665565368366) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 1022418280415428628) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 3408255) (lf 1153009475872096282) (lf 3825410069)) (node (lf 828761849185206420) (lf 126456320278586) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48933972369477) (lf 112155823800374) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 101161714303032) (lf 811059) (lf 811059))) (node (node (lf 855771900802187414) (lf 1035922481221517356) (lf 6789194542823244169252) (lf 855771900802187414)) (node (lf 4228309039) (lf 1026907583170396190) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 9371972912422530613306) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 1153018271025725452) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 5534689832924518449166) (lf 548899)) (node (lf 11476983971) (lf 1080959577006932014) (lf 1153025969352065062) (lf 11476983971)) (node (lf 105015844126878) (lf 9298086841542593069086) (lf 105015844126878) (lf 105015844126878)) (node (lf 14564335777) (lf 9298122895628379537484) (lf 14564335777) (lf 14564335777))) (node (node (lf 13624254603) (lf 3522871) (lf 1153042460416114702) (lf 13624254603)) (node (lf 11745468587) (lf 1135020364855738446) (lf 1153049060304551992) (lf 11745468587)) (node (lf 7047094345) (lf 9371909854331165917228) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 9298240003512342544486) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570207763) (lf 3391845) (lf 1153009475603660822) (lf 5570207763)) (node (lf 3288719405) (lf 11543707692) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 927840484519755828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 828747002086359066) (lf 7449927727) (lf 7449927727))) (node (node (lf 1270046982769172490) (lf 12080701492) (lf 936833391197290522) (lf 1270046982769172490)) (node (lf 66524279136309) (lf 138552290541646) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641372183) (lf 117655797940278) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 1044959922079203408) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 106501) (lf 3293453) (lf 8559964868217642598414) (lf 106501)) (node (lf 125906229502117) (lf 1080962874132037639) (lf 7969849220534656024624) (lf 125906229502117)) (node (lf 4765294659) (lf 9372026940224896368670) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 963883578008715342) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 3359043) (lf 6789122476433113088020) (lf 7527046280383705464964)) (node (lf 3288702989) (lf 1080981567373705302) (lf 8560226106682844512324) (lf 3288702989)) (node (lf 13758980291) (lf 963865983540707374) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 1022424876948422668) (lf 893027) (lf 893027))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 8560117995003019984918) (lf 10182981044251920580612)) (node (lf 1080961229026328720) (lf 12080037940) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396716465226540220488) (lf 7896125296833490157620) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488510992464) (lf 1022418281489170468) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 52229017165847) (lf 15301927012) (lf 8560081971703559094304) (lf 52229017165847)) (node (lf 3959840795) (lf 131956697071716) (lf 3959840795) (lf 3959840795)) (node (lf 9076770979996205891734) (lf 139646433427510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 666609716973174796) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1630343) (lf 3277079) (lf 8560009904213916385294) (lf 1630343)) (node (lf 127005338427555) (lf 138546787041287) (lf 972874282844225584) (lf 127005338427555)) (node (lf 125907840344261) (lf 9371756731943835041836) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1080989262411497556) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113811198828687) (lf 3490125) (lf 8117396136133673811988) (lf 113811198828687)) (node (lf 1433647) (lf 1144046255204073479) (lf 990900775981645894) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 7896125293534955274286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 1022424877082640398) (lf 1859755) (lf 1859755))) (node (node (lf 118208171532435) (lf 3539321) (lf 1153040261929697302) (lf 118208171532435)) (node (lf 31339638579237) (lf 14362001462) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1144013269855305780) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 1022424879364341808) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 86441664369572064459407374) (lf 86870344761374) (lf 7674737335355692335136) (lf 86441664369572064459407374)) (node (lf 8389091381) (lf 8855211861385427648542) (lf 8389091381) (lf 8389091381)) (node (lf 14832787611) (lf 1080966172667183162) (lf 14832787611) (lf 14832787611)) (node (lf 1007675) (lf 6493974566855176880140) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646725) (lf 3227941) (lf 7969822180245194080270) (lf 1646725)) (node (lf 11342766245) (lf 1026932871938015239) (lf 882806688343162936) (lf 11342766245)) (node (lf 127008023044291) (lf 837764096744439852) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 8855473100950141190230) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 3473751) (lf 7010456384819777716246) (lf 5436219409)) (node (lf 105015240155303) (lf 126454441230366) (lf 140752253075548) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 8855401021365870575662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1022435872601735188) (lf 16175177933) (lf 16175177933))) (node (node (lf 5973155865) (lf 3539327) (lf 7674638252865355120666) (lf 5973155865)) (node (lf 1098977826827436180) (lf 139650460008506) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51133264076821) (lf 1080976068271767606) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007267) (lf 1022431477373730878) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 94566926450732) (lf 7010591500505180471332) (lf 1318945)) (node (lf 8523341871) (lf 1144001175226859550) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418639) (lf 1135009369001230394) (lf 69825364418639) (lf 69825364418639)) (node (lf 115457101795695841518534718) (lf 828739303558807564) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 6789068429939049660430) (lf 1335429)) (node (lf 55528894341157) (lf 1135002772535476270) (lf 1153049059096592422) (lf 55528894341157)) (node (lf 516153) (lf 1144001175227105310) (lf 516153) (lf 516153)) (node (lf 120960776274080) (lf 8855473095452583051340) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 11476885643) (lf 3359035) (lf 5682272796012252938260) (lf 11476885643)) (node (lf 11745452195) (lf 131950321729620) (lf 891817186132803646) (lf 11745452195)) (node (lf 14564270279) (lf 1035922480349102124) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659625) (lf 1135039055815180400) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403094675) (lf 3359079) (lf 747680007824130070) (lf 10403094675)) (node (lf 7583703085) (lf 11677384750) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1080962874132054068) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 1022408385615937568) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671579275) (lf 12483354682) (lf 990876586725834778) (lf 10671579275)) (node (lf 8120639541) (lf 15435874388) (lf 8120639541) (lf 8120639541)) (node (lf 103367511405016791359471638) (lf 1080989262411497526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 124809066037336) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1155205) (lf 3244303) (lf 7231817309306648477710) (lf 1155205)) (node (lf 8412526040113556504708) (lf 1144013270325116980) (lf 1153025970023153712) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 6641611587432091074604) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 8855473096552094679118) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 25840603766799) (lf 3260741) (lf 8560009907512451268628) (lf 25840603766799)) (node (lf 97318390292621) (lf 1035953267681312868) (lf 1153040265016705092) (lf 97318390292621)) (node (lf 1695947) (lf 95665565122606) (lf 1695947) (lf 1695947)) (node (lf 909355) (lf 1022438071088152588) (lf 909355) (lf 909355))) (node (node (lf 83572884127876) (lf 3482023) (lf 855766398881218582) (lf 83572884127876)) (node (lf 3691421747) (lf 12080283700) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 8855364995867386429492) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074449) (lf 140752723410980) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 17044242358287) (lf 16107217008) (lf 7674674284960909033504) (lf 17044242358287)) (node (lf 105015911276715) (lf 131956831289446) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 8855355991966666555450) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 6789077436038792790028) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204817) (lf 3195163) (lf 7305658328797149446158) (lf 204817)) (node (lf 1035923583082487942) (lf 927843783054671879) (lf 140749300285488) (lf 1035923583082487942)) (node (lf 1026932878448541828) (lf 963864884029079596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 126451891093588) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574581174406) (lf 3178833) (lf 855765299369590804) (lf 7600842271574581174406)) (node (lf 26941189316623) (lf 1144052852743716988) (lf 8560262142076933308496) (lf 26941189316623)) (node (lf 114912724082885) (lf 9298077843139431333934) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 78071970119694) (lf 7584194661) (lf 7584194661))) (node (node (lf 963857191877664902) (lf 3391869) (lf 140747555454998) (lf 963857191877664902)) (node (lf 31339638464533) (lf 983094) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933443) (lf 102260219002934) (lf 5704933443) (lf 5704933443)) (node (lf 8892402629997261095088) (lf 96763667791920) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88521357582479) (lf 94566925910060) (lf 936836689732173856) (lf 88521357582479)) (node (lf 1024045) (lf 8412499010814847860766) (lf 1024045) (lf 1024045)) (node (lf 14765670554) (lf 8486466146488078221370) (lf 14765670554) (lf 14765670554)) (node (lf 141304224719069) (lf 720652912501719052) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1384601) (lf 3211559) (lf 8117423154432903200782) (lf 1384601)) (node (lf 11879653541) (lf 112159112495180) (lf 891813887597920312) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 9298239994716249522262) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3227993) (lf 8117261029244364079126) (lf 14026940559)) (node (lf 131403519221903) (lf 139648580960286) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 8855464071760653877294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1022401787874983958) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877015) (lf 139646903238663) (lf 7674674281662374150170) (lf 14563877015)) (node (lf 34638441930775) (lf 125358016593996) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632900) (lf 963883575726948406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 1022431477776384068) (lf 2023635) (lf 2023635))) (node (node (lf 10805829785) (lf 810743599364210734) (lf 990882084283973668) (lf 10805829785)) (node (lf 69823216705591) (lf 837756400163045406) (lf 69823216705591) (lf 69823216705591)) (node (lf 1576329145188270158) (lf 8486430127586663841868) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 140204310388927) (lf 7674728317161321299980) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 286727) (lf 140204243271870) (lf 1153035863212032012) (lf 286727)) (node (lf 2885984291) (lf 837765197262700590) (lf 7010591501604692099110) (lf 2885984291)) (node (lf 69823216672815) (lf 8855355976573503766558) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832836817) (lf 1080976068271833164) (lf 14832836817) (lf 14832836817))) (node (node (lf 1812045835) (lf 3457327) (lf 891790797853736974) (lf 1812045835)) (node (lf 15637881001) (lf 963883575726948357) (lf 1153035866164822072) (lf 15637881001)) (node (lf 5436416071) (lf 8855364991469339918380) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755017) (lf 9298194966416557129828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 3162463) (lf 6789122477532624715798) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 112161729380396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784583) (lf 9371981913024715604014) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 1022431474689376278) (lf 1957999) (lf 1957999))) (node (node (lf 14563942553) (lf 11543830572) (lf 1153022670011826202) (lf 14563942553)) (node (lf 34638307581975) (lf 139651667968076) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 117653516222518) (lf 1761367) (lf 1761367)) (node (lf 1108019663920054450) (lf 140752723673156) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1204363) (lf 3260681) (lf 6493929531958414721038) (lf 1204363)) (node (lf 99517145063587) (lf 837768495663366196) (lf 8117396151526836600880) (lf 99517145063587)) (node (lf 4228259873) (lf 9298122870339612098590) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 9372026965513663807564) (lf 1859683) (lf 1859683))) (node (node (lf 9887797105876965343236) (lf 3309885) (lf 675621314274443284) (lf 9887797105876965343236)) (node (lf 6862972516324592599178) (lf 139646903238740) (lf 1153040264614051902) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 9372080991117006307372) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110461640) (lf 1022399588180606988) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 3309929) (lf 792716004097916950) (lf 14161207443)) (node (lf 132503030849705) (lf 117659421818926) (lf 132503030849705) (lf 132503030849705)) (node (lf 936862535504150670) (lf 7600896326860307644468) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911055) (lf 1022425977802244128) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302559) (lf 688135) (lf 747685505382268960) (lf 1302559)) (node (lf 12416614568) (lf 125358687682646) (lf 12416614568) (lf 12416614568)) (node (lf 119311441649815) (lf 126451891093558) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 140753059471464) (lf 2023543) (lf 2023543)))) (node (node (node (lf 122887) (lf 3227925) (lf 6789122473134578204686) (lf 122887)) (node (lf 56628540203047) (lf 125353251864630) (lf 1153029268558086192) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 8855220876281263800364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 1026938369496236116) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81605370651179753903570950) (lf 3227975) (lf 7010555462912068419604) (lf 81605370651179753903570950)) (node (lf 130303739076749) (lf 1144039658604183652) (lf 1153049061109858372) (lf 130303739076749)) (node (lf 44535388921869) (lf 7896044228741662457902) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 1022399588314824718) (lf 1941731) (lf 1941731))) (node (node (lf 47830836387863) (lf 3252619) (lf 891795195900248086) (lf 47830836387863)) (node (lf 92484965266054652776169490) (lf 12080578612) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14027448465) (lf 8486466143189543338036) (lf 14027448465) (lf 14027448465)) (node (lf 132507057856721) (lf 1022435873809694758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52231030431771) (lf 16912523388) (lf 7674701306558673305632) (lf 52231030431771)) (node (lf 104466155389082) (lf 138554572243056) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865689) (lf 8412643141396086767674) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 7969669056758351577100) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1187975) (lf 3178785) (lf 7674638246268285353998) (lf 1187975)) (node (lf 3825541159) (lf 102263642062906) (lf 8117423177522647384120) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 1135001672419295276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 1144046255204073556) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473615) (lf 3375445) (lf 8560280123490093989908) (lf 3288473615)) (node (lf 91276186993368266130636814) (lf 10603642910) (lf 990910671586295896) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 8855364992568851546158) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 140747018821646) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 3539325) (lf 8117288053041151606810) (lf 3825410071)) (node (lf 134702591025317) (lf 12482936890) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728707) (lf 102262634922038) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 1022421581366280248) (lf 958515) (lf 958515))) (node (node (lf 105014032031887) (lf 94567060373548) (lf 1044923081460269088) (lf 105014032031887)) (node (lf 4228341807) (lf 927828389891850270) (lf 4228341807) (lf 4228341807)) (node (lf 68725718556749) (lf 8486529196882861523002) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104597410012) (lf 8117360102938608271372) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 548875) (lf 17249050865) (lf 1153042460281896972) (lf 548875)) (node (lf 11208532131) (lf 1026916381478387758) (lf 1153022670817132582) (lf 11208532131)) (node (lf 140200551866543) (lf 8486430102297896402974) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832771233) (lf 8486466156383682871372) (lf 14832771233) (lf 14832771233))) (node (node (lf 9597722763) (lf 3359031) (lf 972855591146553358) (lf 9597722763)) (node (lf 3959808043) (lf 1080977169327194190) (lf 8560280143281303289912) (lf 3959808043)) (node (lf 5973286981) (lf 8855401020266358947884) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 1135032458745413732) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1543675923) (lf 3342687) (lf 8117288050842128351254) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 125355869110316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 1144009971320422446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 140752723296278) (lf 7584210991) (lf 7584210991))) (node (node (lf 10404224882845061103626) (lf 11678048302) (lf 882790195668746266) (lf 10404224882845061103626)) (node (lf 1515577) (lf 126457662455886) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 1026938369496236086) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131093) (lf 140752723689542) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597587) (lf 3195149) (lf 7305586271203111387150) (lf 1597587)) (node (lf 99517413531813) (lf 1026919680013271092) (lf 7231979457584931782704) (lf 99517413531813)) (node (lf 3825606689) (lf 9298194927933650157598) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 8412679181188222074958) (lf 1876195) (lf 1876195))) (node (node (lf 112711552868493) (lf 3473729) (lf 693635712783958036) (lf 112711552868493)) (node (lf 3020251149) (lf 1035945571099918422) (lf 7674737355146901635140) (lf 3020251149)) (node (lf 5302231115) (lf 837765192095285294) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110232232) (lf 1022408384273760268) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1220629) (lf 3457387) (lf 7674674279463350894614) (lf 1220629)) (node (lf 797232803100295312) (lf 11677925422) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071970524325265550) (lf 9297996781644673400884) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 124805307940896) (lf 16040714415) (lf 16040714415))) (node (node (lf 52229017165851) (lf 14362402902) (lf 7674638256163890004000) (lf 52229017165851)) (node (lf 101716906541208) (lf 138552827412566) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068102) (lf 1135039055815114806) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147447) (lf 639588119208902668) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1171591) (lf 3162391) (lf 7674566188674247294990) (lf 1171591)) (node (lf 88859811120685952419553286) (lf 8053506055) (lf 8117504237917893689392) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 8855247897879028072492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134706081079461) (lf 1135024762163740756) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 96217938911371) (lf 3375437) (lf 7231952420594004721684) (lf 96217938911371)) (node (lf 1062946280693907596) (lf 1135039056419192944) (lf 972886377472131142) (lf 1062946280693907596)) (node (lf 51132727140365) (lf 9297996778346138517550) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958091) (lf 1022408384407977998) (lf 1958091) (lf 1958091))) (node (node (lf 84023517546404981246148614) (lf 3449251) (lf 1153035863883120662) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 13690830902) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 8855464075059188760628) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 140748629434406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52231030431759) (lf 17046757502) (lf 7674728328156437577760) (lf 52231030431759)) (node (lf 483373) (lf 139654889193596) (lf 483373) (lf 483373)) (node (lf 14564384969) (lf 9371873833230728282170) (lf 14564384969) (lf 14564384969)) (node (lf 13872496542763149099064) (lf 1153003977374351372) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1187973) (lf 3326241) (lf 7010591488410552565774) (lf 1187973)) (node (lf 3825606697) (lf 112159112200268) (lf 7674728341350577111096) (lf 3825606697)) (node (lf 127008023060679) (lf 7896044227642150830124) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 8855464093750886432854) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3490133) (lf 5903651740395191353366) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 10603888670) (lf 140751984640088) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 1135002771931168814) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1022421578950361108) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 3441023) (lf 6494001596149522546714) (lf 5972893717)) (node (lf 1098979476296319140) (lf 131953878499386) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369429) (lf 963882476215304246) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 1044959920468590648) (lf 679987) (lf 679987))) (node (node (lf 855771900802187406) (lf 1080958476085460997) (lf 7010555471708161441828) (lf 855771900802187406)) (node (lf 4228309023) (lf 1035914782559354910) (lf 4228309023) (lf 4228309023)) (node (lf 2072797) (lf 9298194943326812946490) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529086) (lf 7231952416195958210572) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 5682263785514463297550) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1080959575597105159) (lf 891803991993270310) (lf 12013854883)) (node (lf 139650796044462) (lf 963857187447930910) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248755873) (lf 8486529206778466173004) (lf 17248755873) (lf 17248755873))) (node (node (lf 10403045515) (lf 3178809) (lf 1044913185855619086) (lf 10403045515)) (node (lf 11611234467) (lf 117656670355540) (lf 7969876249829001691198) (lf 11611234467)) (node (lf 7047159881) (lf 8855464070661142249516) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 9372026979807314968678) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812127763) (lf 3424613) (lf 738672808569372694) (lf 1812127763)) (node (lf 62125695688749) (lf 138550008840236) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300615) (lf 98961684086836) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 1022424877887946778) (lf 8523735119) (lf 8523735119))) (node (node (lf 102815008776339) (lf 1089590) (lf 1153035864151556122) (lf 102815008776339)) (node (lf 3825655833) (lf 139651802185806) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 1135024762163740726) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389566517) (lf 140752723771472) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 172037) (lf 3326221) (lf 1153003977508569102) (lf 172037)) (node (lf 6641602578041397330052) (lf 98964972961844) (lf 8117423173124600873008) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 1134993975838441502) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 9298122896727891165262) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3539267) (lf 7674566191972782178324) (lf 918828891447050372)) (node (lf 3020201997) (lf 117656670634070) (lf 1153035866970128452) (lf 3020201997)) (node (lf 1679563) (lf 1026916379263418414) (lf 1679563) (lf 1679563)) (node (lf 893003) (lf 1022425976460066828) (lf 893003) (lf 893003))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 1153022669743390742) (lf 83418980840614172431630340)) (node (lf 1080961229026295952) (lf 102266661453876) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12396576851988690042896) (lf 8855355988668131672116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577312605488510992432) (lf 1022424878559035428) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 34636831121423) (lf 15435874311) (lf 1153018272367902752) (lf 34636831121423)) (node (lf 3959775259) (lf 15301804132) (lf 3959775259) (lf 3959775259)) (node (lf 1108004270018969750) (lf 1144052852273938486) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986798679) (lf 5903633720499123699724) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 139271) (lf 3293463) (lf 1153009475066789902) (lf 139271)) (node (lf 783718705347707014) (lf 139646903238710) (lf 1153040263674527792) (lf 783718705347707014)) (node (lf 918844288368394372) (lf 837764092583657516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229092) (lf 125352379449428) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6420178585566483398790) (lf 3440975) (lf 828743701605318676) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 1144046255808168048) (lf 140750776680518) (lf 26941189349415)) (node (lf 100344827885064449117683724) (lf 8412634127599762243630) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1663147) (lf 1022425976594284558) (lf 1663147) (lf 1663147))) (node (node (lf 711652314142883974) (lf 3187075) (lf 990874387702579222) (lf 711652314142883974)) (node (lf 31339638579221) (lf 15301640246) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 9372080995515052818484) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419117745) (lf 1022431476434206768) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88521357615255) (lf 1080950779503951879) (lf 891800693458386976) (lf 88521357615255)) (node (lf 8389091373) (lf 9297933719155262193694) (lf 8389091373) (lf 8389091373)) (node (lf 14832722075) (lf 102262635135034) (lf 14832722075) (lf 14832722075)) (node (lf 2072701) (lf 6789122472035066576908) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253521) (lf 3260709) (lf 8117396132835138928654) (lf 1253521)) (node (lf 11879653543) (lf 1035940071326973957) (lf 1153029269094957112) (lf 11879653543)) (node (lf 127008023109831) (lf 9297996777246626889772) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 1035945570093285462) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731956877) (lf 3490135) (lf 7231817313704694988822) (lf 9731956877)) (node (lf 97318524477583) (lf 131951999451166) (lf 1153049062720471132) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 963865985822670894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1044959918052671508) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268893333) (lf 113258623778823) (lf 792718203121172506) (lf 10268893333)) (node (lf 1098979476296204436) (lf 113263388508236) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48933972254741) (lf 112158239719478) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 1022435875420307518) (lf 2007251) (lf 2007251))) (node (node (lf 2214846489) (lf 1135001673023848492) (lf 7231952429390097743908) (lf 2214846489)) (node (lf 8523341855) (lf 837756397747126302) (lf 8523341855) (lf 8523341855)) (node (lf 52232641437727) (lf 9372080998813587701818) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304358953199) (lf 1153022669072302092) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 666610816484802574) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1144009971790233646) (lf 7010591507102250238000) (lf 88253503491431971867082756)) (node (lf 516145) (lf 8412679154799943008286) (lf 516145) (lf 516145)) (node (lf 140752254075040) (lf 1035940072535146572) (lf 140752254075040) (lf 140752254075040))) (node (node (lf 13624369291) (lf 3391803) (lf 5903633724897170210836) (lf 13624369291)) (node (lf 12550791339) (lf 131950455947348) (lf 936853182406590526) (lf 12550791339)) (node (lf 15638012103) (lf 9298239971626505338924) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 9372081028500401651824) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013707411) (lf 3408231) (lf 1153012774138593302) (lf 12013707411)) (node (lf 7583703057) (lf 102266258800686) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967695) (lf 98964100005940) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 1022413883174158368) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550660251) (lf 13691297868) (lf 1044919782925385754) (lf 12550660251)) (node (lf 66524279119913) (lf 16107044948) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038389123694614) (lf 125352379449398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 1044959922616074328) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1220741) (lf 3260687) (lf 8117261024846317568014) (lf 1220741)) (node (lf 8412526040113757855876) (lf 102258474139655) (lf 7674728336952530599984) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 783720896786710572) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 1035941172046774350) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863553039) (lf 3293509) (lf 7010501419716539875348) (lf 43433863553039)) (node (lf 95119232770189) (lf 1080989263820882020) (lf 990899676470018116) (lf 95119232770189)) (node (lf 13893197963) (lf 1135002771930923054) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 124803965763596) (lf 811051) (lf 811051))) (node (node (lf 810731505810817156) (lf 3359091) (lf 1153025968278323222) (lf 810731505810817156)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 927840487338524724) (lf 14027448525) (lf 14027448525)) (node (lf 141303419363537) (lf 1022418281623388198) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 34636696870935) (lf 16107044871) (lf 7969822190140798730272) (lf 34636696870935)) (node (lf 105015911276699) (lf 15436021862) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603545) (lf 918836586618650682) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 7010438364923710062604) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335889) (lf 3244315) (lf 1153012773601722382) (lf 335889)) (node (lf 1035923583015338118) (lf 102263507550266) (lf 1153049059767681072) (lf 1035923583015338118)) (node (lf 1026932878649892996) (lf 1026915279751790636) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 1135033558256894036) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3211601) (lf 1153025968144105492) (lf 7600842271574514024582)) (node (lf 61026184060967) (lf 1144052852877934716) (lf 1153040265822011472) (lf 61026184060967)) (node (lf 114912724082829) (lf 927837186387722286) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 124804099981326) (lf 8389533805) (lf 8389533805))) (node (node (lf 963857191810515078) (lf 3416479) (lf 1153049058022850582) (lf 963857191810515078)) (node (lf 3557072917) (lf 16912449590) (lf 3557072917) (lf 3557072917)) (node (lf 5704933395) (lf 963872580610506806) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107209818288) (lf 1044959919931719728) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 105014166282391) (lf 837764097616855084) (lf 8560226086891635212320) (lf 105014166282391)) (node (lf 8389042221) (lf 9297942726354516951070) (lf 8389042221) (lf 8389042221)) (node (lf 14765605018) (lf 8855401027962940342330) (lf 14765605018) (lf 14765605018)) (node (lf 1153060609204256988) (lf 7010501415318493364236) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1646745) (lf 3309863) (lf 855762000834707470) (lf 1646745)) (node (lf 12416524453) (lf 112159246712908) (lf 1153030368606601272) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 8855355984270085161004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 9372026971011221946454) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 3277145) (lf 693636812295585814) (lf 10805715085)) (node (lf 96218744414351) (lf 95669054717996) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 1026916380605972526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 1022405086409916438) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780629) (lf 10603446277) (lf 7969822186842263846938) (lf 10805780629)) (node (lf 31339772698647) (lf 126457528238156) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1026933971449659446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 1022435875822960708) (lf 2023603) (lf 2023603))) (node (node (lf 10805829777) (lf 95666437537838) (lf 6789194543922755797030) (lf 10805829777)) (node (lf 34638576082975) (lf 9297996769550045495326) (lf 34638576082975) (lf 34638576082975)) (node (lf 1576312102153994270) (lf 8855365009061525962828) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 140754603131118) (lf 8560172032700990390284) (lf 140754603131118) (lf 140754603131118)))))))
set_option maxRecDepth 524288 in
private def p38661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb32490c3151241522e19e83910711250e368875e8ab3253c2ac8942a72f1c543dc8247272e0bb2441c96b1105522639085450eb1521e38e867692430a2c17448d79242253c46b4919927a2462a42c7110cc520964a3882500c921be47281fb115221baa2ac53b28aa0192a2dc06528b6087aa41c917129e2582a40c2f504b151fe2d381f0a8fb23e4427c957109d51ee0c294609283257c4a08770a8d707eca358852908b25644225479821e05329b9c17d02ad20be9b9882ea8ef11f429754758aaa020aa39c38b12de22464a78890a8e31e6ca37c94f1287250c3b848fd928e23f2a36c8671073255c41c546b928e21aaa34c3eb07e235a29c5c7b70b324e2c331546791be51964ac882ea8c7061ca30c1050105517e0838082a8bb11242be545b90e6208aa2cc5cd104f019441388fea8ab5154412545791fa51564a388e0a8a70d4c1d24875928e21d2a28c0fd0105513e0c48082a89b0c94a25c723061951262b0844308f1511e39584bd288b201ca21c77d0bb54f4e39693d2a74b1ef4392880091e7253c47949298d861cd49d28928a8830424041543f9126248e49e8922a87b0c54175543b8d92176aa1cc73706260c22a1bc5e30efa201aa1ac7e10ef20f0aa19d3b70db150c6371939ca71b18ac9c6542f8f621c443f6542d81f60362a15c6d30f021782a14c4630cc5509e33f8736a84b067c1e3542385060eba294c5410a51508625984f4a797129404152ffa5fe0f24982834f2795507e433885b92ae216aa0ec82700c94bfe36b82a3054a4bfa44dc90d1135506e2078804a83319bc35654178dea1d62a0ac70b0fd924be49786c2a8271c7c3ff54118dee12f49f2540f8bde1f8ca06c7770bb5502e3df87fea8131f443d987f0a78b1e141a78351278a178aa03c3cb280b1e141a7835127934f242f153038ace00ca4aec5df0bba1b5c981481990322572a01c7770fcd50062998738a7ff0a7c36c53fd853e103c39688070efe0f2a9fdc0d50a554fe614f840f0e5a0f0c9fbc77f100d4cbe0d184c3265e4fd23f9c7d30fe54fd615281a307914fce38b87f2a7e31c7c40253ef8e424d7a9f6c7b50fe14fae091815ea7d30f2c3c285dca7cf067c1e443358822201a198c33500f20cc22dbc251062116c62db877d0b611fbe38c87d30f6a101c3f753e58e421b629f1c4bf097600ca9f0c7d30fb222249ee53df88ee1f0433d852f0a4a0c0c07e80d6a7bb1f4c3d887110fdd199e3158666a7b718c439384770f8219ea9ecc4b327454f5e3ca8d40a7ab0d441e453d3881e20029e8c27b04ea195a9e7c6310c6a096240fc81f12521b0a9e6c6f723a60b2c1928258a7970d449e4c4c327894f1e04f81a1278b130401953c3897212d401953c18f0e111604f8445025600ca9dfc70105954ef618e8736a77719fc33253b9a72625ba9dbc6330c6a00ca9dac7b30bea1fb29d9c96311a724f446953b18be61bfc3f253af832e066c01953ad8e6e4eae4ae895f126d0e5e1cb838d02ca10c29d4d30912694e9e44193a592d624d29d1c70326bd4e86385939f8fa61fba9cec31d0e714e6e14f830ca6ff18bc37e935e92d3067c9874889a6fe25a240ec81d11114e1e3e9828b270d4e662148388a72f19949cac8852727253c4905391851e0ba29c7c28b062e0ba21d4c3a90d854e362318666a717248c49e88f4a713040419b538787ea0c543fa937d05d14e16147834107754e0e2ad85988fdb1f4c3f653818a621cd29bfc96b12b5221e49e8886a6fb221c49e8970a6f7014c12b87292681209e4998826a6f310ec23d4377808209d4107823a86db0db43bc8376a6ef014c13b82f504ad4dd6422937392b221a20cac5610bb9064e0ca800b0325047e090811f0f0d4dc61a483c2a6df1dfc3c285aea6db4db48d5827323694db6137827123854dae01f818101054da6337849f26a54d9e31886710db14d961078238a6c7015422084b308f1474e13b82750595473e8e791d3091a477a8e7c4950922473a9b0c499093613d29afc2990db14d7639384b30db14d3e14a934e8003003c000857b08994d4e0299352a6b7014c13c80828277047409d5359882a1cb420c5357852a1c0c9aac4b70db14d4e12d803108f94d460c28200a69f1ca4185534d80aa127c041534ba3d61ccc8f05349816202cc38182caa68f03fc10053458ea60eb403f86aea68712a43a886ae816300f4058492b8d861994495895f123d21ce4ac8872a68309d4029820f04b54cfe17a933d80a609dc12e48c392ae230a2a4c54901054cee37c879f0fc14ce625480829263046c0a0481b91aa1b0c40d8930a66f1cbc29753358332067401953338ac24c442f19331898211ea44ec96b11394c5e3e983410f6a0eec98b87eea65f1e142f1532d85460a9497ed2fd0bc54c56314879b0dd24c52995c34906e919563178654a6530f141e38779264f1b2c3f3532590a6251c41e5323896e1782458c81d11614c860a481d0a63f114c019531d8ac24c6e25e85daa63312f42f1531792da227e4af889ea62b087432053139072255c46e5311897a4c3e2b085e2a61b1f4c38c828b0fde1b0c4b683a992be24aa1d3c3a900fa0e9a985c791073a1f2a984c96b12d14c1e40d8972a60b1784981c78507914c062b085daa5ff178497ec5670ad200ca97dc44109011aa603b807d06711a9e35380810d51) (ReplayFast.packedGroup 6 0x1ef439287feaa4322243f6551f87ee1fc2a8ec9190c79546e33e84610ce9543e06190808cf319d433c86c50e524f44a878256aa3319f4a8bc5bb0f8d54563948674aa2723bc4b255118e0a1b62a87c20f0cad543621d8478a9a317cca68550b8e4a1ef424e84ab0ce9542639287bd0cf619d413d86b0aa0f09ec12b446d80fe4c4423685cf27be16c2a82c57721d5540e22688c100c954062de8598a9ff251c3e394fd91e22522a7dc6fb08aa1952a7cc923128d53de1c7836ea9eb025c06b54f39032252aa78c27f075953be09194ed82f6055aa75c2870d5553a63c686810f91539e14386aea9cb208c43f8248a9c70c34187829d04b5538614f83c2a9bf025c06f52f3a5e64972a6ec68129b71b9c9e654d9846a0dba9c3d38725f1535e139826711b553560a7884f102d534e1fb93e0a9a31bfc3ef54cf812e50b2a66c09701b1532e36487dea993048c0d254c78a7e12cc29254c58e5a502aa61c72d1009530631e857d11de246aa5dc6eb0fb1521625e85ef0bb5520607e80dca8f71caca0554798c0e176aa14c6cf0ffd4fb614286aaa7bf048c0ab45658b6216bc2b28156a79b112c31e5397850a1aba9c7c0fb01b94e2e145890c8a4f1b3c2935387a5261f149775385887611f29a4c72b0ffd4d164098816a66716f43e353178bde1f7a8b2c72727bd25ae02794ba92bf007c8b249598c564e2a4abc0532799253e01e9348929b18ac9cb49478f6e50a24a2c719270d24fe1419344927b0154999493b87fa4c5a46dc62b11b524ce0249478925f18aca42492d80a65202493c28328f524760bd83a4922f1c3c9c745b7853a16da48ac3f9270924463e993ec8c7b18a431e4133806e04ca331c62b0cc5088601c8220844700e4111421f8072087a227c03b089d113601d844c88a300ec22840a9806a02a2052c0350149029e01a80a6815700d4055414f8092053a0a6c049029905460248150829701240a54137806e04da062c0470189031e02380c68193011c064424b8096092a126c04b049909260258248844b00e4112424f8096093a09ac0370269119e026846688d301342344465809a1192235c04d08d51fc63e987f08ccb18ac33248e992be23a2487c95f122920ae4b5882a905325ac41448f192d62472471c96b11e1223e4b5888e90c725ac43148bd926622f243bc93310ed20ce4998832907f24cc41f48c99266238a463c933119122ee4a388ba90a7251c4294847928e211a459c947118d2256459889491ef244447b48ef922223ba46ac91111a921964888864921b24f44974907927a24ea482c94f129923ae4a788ea9207253c48b48a99152243a480c8a91209230645488c091cb22a448048cd9152239245cc8a911990d1e4868346916f243449348a7921a229a445c90d111521fe486887e90f3243443c481592b2205245ac959120522364ac88b890bb256442e481392ae204a440c957120d21ee4ab887a8ee325143b8482b927e1dc2361c92d0d8510e645b8438905322d421c4347911a0d1a149c881052501964158064904720a403248219046019240bc82100c9005e40b8016902b205400b54bf88961b9c3cc84db01460b4410d8640a7771c2431593baa7e71f4c9f943bb8faa0eea3ecc7d10fb11fd63e987f48c7f18a431f46418c521902998c0552661145e02a8516a94f013ca53537380a24dcaa16c04f2859521e3189486a217150488554a38dea528aa4ec6f52939512602a9448a89b0a54a26541b8e5a506a9bdc27526f54f4631793d0a6f301549bc53bf85324efa9f5c05127d54ed638b93b4a6cb09d49b2536984f64da209dc03f02754d0e143934284af014c12b425980a6096212dc05304b5097e029825e88fb015423e448180aa120223dc05508f511e602a847888ff015423f52fb80aa4bea12ec05304b908e60208238816f00f405b40b3807a02ca10cc6350431111e3198446828300fc0a0413d807e04f206dc04f01b5037e02780de8cf718c433d4931807e24c20acc05102b1056e028815a82bf01440af415d80a2057206ec04f01b9035e02780d681b3013c06c40b5807a02d205cc03d017104fe01f813e82af01440ab4143807e050a32bc62f0cad196e317865a8cf318c433c46778c6219da33ac6310ce908de0208236847f010411f423b808208ea11ec04104791166021845888af010c22b445d8086117222dc04308b5117e021845e8cb318bc32c465d8c5e1972a54c04f2951523637b948ca79f014c9e754bd8bda176a409c813002d52ee06b80992973026c36c54b7a2e646a40d5905ea96b457c978858f25f152ce92f92570f8a48b2a58d4b106320c7462454b19a120c5464f54af9a1a0c6474e54ad88fa18cc2218786a9571b5415282a30f0e4c1e2b185650065236e38886648a271f4c38b85130fea4c1c46d54a981fa1464a5345178a2e4cc2a53c09b01b1529602a85b0a8ef18a43158e86a5e74a4c21791e8a3fb07843115167a5e647f431d92bea2cb00ac25f9476a21f06241d2510b8e4212cc295504ba096442c0de9164a0a3459c88781bd20a1528e39085410ebd52869848912a93f18ac38a87b9048e19929cad39505d1527601e80430a9a13faa4dc7210a8a14b2a4cc247240d525e39085450ebd525638e875a91b324f446c54938b421e1aa48c1d926a1523ea1f948aa91b00f40208325052a)) (q (ReplayFast.packedGroup 6 0x1c0437c8aff16520c743458737127224d448193090c7e4e7c10e83e326e22c6ab73c1fd0ba2188ab72c71f28151f8e2f787e2adc71f142be56e1921a1dc2b6fd5e3273d5b76a928457087616ba46ac63d09aa235448d56db850208fab6cc33d10554c5e40793168a1f118c9da85f512e2236428756d7965e1e3c59256d58cfa0c4c39b56d387e22c72b68c39916395b3e14383acad9b1ebc58e56a58e161ea434596a5273d508629f9420ad97102499054f792e225bc48c89050c7e1f2410d94f6ad9306342ef56c7ad6a25c2b62c34926560dbc0c0813cad8708d437e82caad83243c49b560fac1e25bab5fc4b70bb55af6345863f2d721f22b5dc68b0c795ae6487894aaa3b54744a855ab923256aab5bd309273d5ad64838736ad671ed458e56b1a94218fab57d3090fd95ab69d487ecad572b8c2048b1cad530d24b53c5610f0d55ae37e956aad4b4ea439a56a38f2a1f62b50c11f2d055a7e1ae821eab9311f423c93632b915a760ad969b824e04943c35699811e03dc05880b32c3a035cb4bc4b30e5e599ab4ac72906115a4e01681dd2a8d5a4607c81d904015a3eb3c8816ad1b05f42d38158ad17043c09b56898d8a1b3c27c44ff89fe1b2427b568789e6138c36c486f81e621bc29b5685869e0a8c1e448c1890a10d409a88c108995a0e0bf813cad031984125567f8dfa195ab3ec003014d59ee0bd8279075559e6427887b029609240d382d501ad59de01a80ef102d59d632284e708b159ce36586d709f51cf63a3873d0db159c637886acacdf1e8c32e452d91722162293c5270a5928860268049228d222e39288068643208c4458320940b0fd41f383ed1ad528065108a0507fa2802adfc07d2b7d59b624f847eacd71cb42098804acd31b1436784faaccf1c0cac948c191822132b0fc1112c3d599639992f8acc706241d656618ac216bab2fc12326e5597608d813ca75b1b7c9d6565b89162092b2cc081066d595e36486d70595595638096538f421f9a26fc4df09da1b62b28c16f021e16440a7564f896e13eab26d1cb03964422b25c1290f0d59260878134ac8f04d4ae589328427084c11d564584ea095ab21c64d0d615906099800b014958fe2d3815aac7b047409e563b8cde1abab1cd5c3026958de0888134ac6b17fc0639633907e242ab18c091016558be23d962d8f8216cab15c085018e029cb14d4651075589e37e86d9057e195ab12c1332b960532b11c43b08ad588608b8191029a214c42f561f810e0294416c19110b620b2b0ec08f01ee0362b0dc27d04754eb69d687d8ac3309fc11c561783620594b018117107a214c0a653cb80864f2ab0ac49301e65152b09c3cf18a5584620b80d5083123a62be88e9129557feaff83acac1f24143e4560d8f1a1ea43e4895112922464984863d2c171acc9cf56098f5e1eb46cb560790562522b02c0e701ca46bab01c08b018d14e607980e9208914d629a80610a715806390852aabff06041ba4f479f123d1c3308f9eabfb15d409a55fb80fe02041d655eb80f257aaafcc5610b6557de0bd83ac98eb57dc65183d118e957de1ee83cf1be957d6afa8d550f3a39aaafac78f0f22350aaf9c8a910b157c698385b2abdf1ec49ee93b9125d57b63bf87850b6557ae03b83acabd301fc1d6538589324e12af3c2970db157963d893dd29d2578e482896eabc3081410f55df858208e279dcef706be3ceaaeec3cd07b22c12aedc2f901f60cbaa9cc3c92a720f12aecc1830285575e14c83c6abab1de41e455d387b62d12ae8c17902b9573e07c80dcab9b04ccae5c84510a1572639386d8ab8f06f482455bb87de56eaab9c55b2ae55716373958eab8720cc42455c187de2d6aadfc077066d56f63d487f0ab7705243dd95b4ab73090417640a981de14f4a3380a8ab6f048c0ac55b5872256ce19e838a92cb25cc4b287f30fe21acc3b287d8ab631b441e555af8e021f82ad6c7a92b0d56ae10d863eab531c9c3e084770ce9569e25586b0ab4b08743cd863eab47102448855a1867a51baacfc6e50fb1567638c87f2ab371e843f055998f5651baacbc295059d565614a830cab270a5436c4c7f8dd631faac8c72d081e201aac7c44b0c81563611a8374ab170e643e55589a7c61b62a6cc7a329b1561e3ec88890fe15616a5583c8ab07200caa8c8050efe5542ac0c6312aff1f043c3557d8a7e12cca94c7272a5155ee3d18654aaf3023c01955778dda1f62abac23506d955ce0a4859b8b7a166aab8c5bd0af955be0bb8156aadb0d241e4556b846a195aab4c24705d131fe3768c7eaacf1f0433b55658f72091ca4f943fa87e0e229c5c71b2715558e15283c6aac319f433b555f920a1f2aaaec78b0f2a398aaadc82b12b55566412883caaaf1b5c167555582fa0572aa9c27904b9554636883c2a867068c0d083c128654f063fd87f927824d7aaa7c18507594b562c892d4aa9b11cc019554b86920dc2aa4c7bf100d4fce2fd93f2aa8f05e40ab55018ab65402aa2c2350dfa1972aa1c6fb08b5550639786d8aa7f156c2be553d85320f0aa9dc3490f0d54e614f841a86af23ac482946f0afe0d5c3e5553792da20643ec55358dca1e4c3ec55338132037aa98c29926e154be04980b0aa3f1ea4a8f552d84520b2aa5ec4b7297954ae2f68620aa5311dc2925527a65e00ca9f9c3f727e5549621f8456aa47) (q (ReplayFast.packedGroup 6 0x41b4217907aadaf21a44228132824f05ecb3d815b069a049c3c34aaba122012c82f804d21124e14842934126d2416432d909b0c762a6c55585bd15855b4613c825aad77046c0bb815aad6704040585527869e0a8c1e1550782fe04faa7fc67b2a0e19d29e2c65d050219528b2c70305a1263e0c1813a931b1e34b5d49898202042427c47dd81f253d23a1c74f0e861b620f9c051009e07ca35bc19f280a5aca359c6d705464c0c2ed450fadea53fc59987dd15c60fdc9e28b270f6617e43f883dd15fe25d4458896f11e625c449188d922ca2cb44c689892a4e1acc35b86e50dd62ca4590862f096e4e8c38e872116562c8cb68850f08c6251c3338515092a09a40748b250ab616642cf85bf03620c8421847dda9fe2ccc3ee8b31163a0fc44c796ff1641263e4c5898f0dd65b5c2f2819f25fd5b5e9e28b270f665b5c4c5898f0fb2561c4ad93092e2a067c3c2970fa65a0f22b7fc19f2d7f12dc2f685dead67067c1e5932d8dae4cb2acfc3f112220e64aaf896ea9ff4594596871f278a2c9c3ee880d1662504ca9194ff27e21dec5958b1d07c61044597839907ba2b8c57f86f726be5bfc0a496d70f96252444788e307161dbc2ce8463097a2c8a46ac44b11a94f168b28b2d278a2c8c2a2972f16661f7459885612d6652f425e8b212a521bac59587112e3d4f162b097110fba2cc4b978b332b3e2cac2b096d7297a2c8437587d927c2256c1f19309285e17ecb9993c4ab3f15843e086310fba2cc459296bf2b3e5c743c3559f8fba2cc4acf970eae631ed49cf559f8ef25cbc59987170fba2cc4b6b87a316522cbcacf87a912b64c243f6939f0bf60f8cb9857338ef25cc6b898ae2ad5f5abc4a4572fa2ca2cb4b91c80d2dc9548638b9520adf320fc43047638de6566a3b0c7630d8a1d82a93c96d10325b5cb7c49478c56251a8b2d1650ad2159c3bb898b131e1f7459897232a4d5c963ec96fba9e61f1ab66c42124715aae33187c708c216ec2d75165a2ca5b3459754ffaa462cac3dc8b1ca38f46bc8e3842323794f36386862b0d0a53fa8b2d165164e5aac59987dd297a2cc459086df2df6104458e8ae302922cbc1cc972516461c3429984af0bee4f343fc915d25265c9e0bd815ca79b5aac5998b1d164e52f45908411165e2b8c0a487dd16624f34b9385db0bc618349f5914cae4b1f7459896d7097a176c59285e50b7a1f64a7987caa79b1ffc9a48707279a2c8ab7dd6ab16665c94b7d8b2eae4b1c1c38488070f7a2caab7dd165164e5aac59987dd16625c94591872b100e1dfcb7d5725adae4f3440387bd163a2cac1cc862b0d0a1f24a7e8946a79b1f7459886df2dae1b3c39285db165617943158685279a1f62a7cc8f112b54f36a7c8962a2cb4f34b558b330f7e263c38387090e1a201c19a8b2b164618c425e9311034645929e6d725279a5cae2f197178dae0f229e6d7252d562ccc3df898b131e06840d193b70f0e1f74a5e8b3116425cacb8b8b23095e4f342ed97278d921b5cb889726ae5b258c4838734ae4f1b7cb6b87d912c6234c48384d90e72028c189831d059e2bfa9e6d6ab16661f7459886df0f7e5b5c2f287d9164a258c4b08919120e22449e68735163619f4597868516561c94445867707c60904a458b1cae2f1b7cb6b931d2e2e1794b93572bad562ccca5e8b210342067c3df85310a662c8c3959349097a4c74295860929ea16ccb94c07702ad5c9e39a93ab0fb15c963ee8b312e3b0d24b87c3db16355aae38587dd16621b7cb55970f097a2c94b5997250f0a5c74b8f8b26ae4b2c9425e87dd1662262c4c793f52e3e2c9cb8e85670ad200ccb91c3db07ba2c6c57f972184525b12b8fcb25097a1f7459896d70ac225a4b5f8ae30fb2256c9848b1d08124e7ab8ec7dd16625b5cb5f85e30fb2067c4ad8ae3261217e43f6571988ee1f042d7570f8fba2cc436f8b232e321f7459896d70ac22c9cb8793b4ae371bf416757198fba2cc436f96ab16464f1438587dd16625b5c58e87b50fda25b440c87d92e235afc59253c58fba2cc4b6b898b131e17d42fd8b2715c61584a5e8969033e2c8436b86d309864f1459285e707961e1c1f187c127c22caab55d6b3164a1f74598870b2dae1b7c3bb97112d7e1f644ad9309273e0f8c3bc9715164e5c4cb5557178cfa56a45958685165d5c569da85f916465c14571571392d2067c36b83caa79b5b5c3d18b2f16521a2c9e657118fba2cc436f870b2dae5acc3f6970f92da2064b7cd6f90fb15c3634587c6ad7f17943ee8b310bce5afc59056f987b65be458d570b8dfe17c43f3535d8c624d72a82d2c52a0a4bbab84c4490c795c1e25b930eada35b445975705833e4c62b81c4bd0a495c061f8939eadff16f459256fd84fa0cbab7dc3c305320f7457f56f98692263c4c585e525fe067c3f483dd15fe0a64b7bc41b07855bd63ee8b30ade75ae43e356f18f8e5ba6a7e86628fc70d3408f83748fbb5b5c3f1879f0f422ca45928b1b165e5ba4405880f0fba1f6c5998b2d0f521c2c1ce868b0dba1f244a88919120e18f431f87370e6a4ef4224844b04360c4c2988aff1642595c27a56e98bde1f8c3d08b1b0fca1c041ec8afe8fc72cbc3f1880b101e2ccc59685ef2dd21f9ab77c7c92ddb241449c56e98e025ba457f83cf163d5bae3e08674a77b1b8c9de56e98e161ea4b6b86cb0db6) (ReplayFast.packedGroup 6 0x48c0ad57ed811e03dc05957eb83c65f1abf4c59508c95f9e08d81e902b15f96b0e840d2eb55f8e3958804929f02444a757af823a5ebab2dc04d2cb55f8600d80210105047e08f813c86cf0d9c1b08786afbf121c2838536ac835194b2057dd89a6029abedc4ef08ad0da614386ac86c704fc1b183690f0d5f660da973cafaf1c9c33b40938126025436c57d58c9a1162be9c50b0372031abe8c509018d5f3e0de9602af0b00dcbc257cd806e05bc2499784af970774b4c4467886a198423357c983ce53d2b8fc6f72e3d5f1e0be95b6af8b03dc05857c3807a03fc041451f8a32147c36c57c18e56201abdfc6f129110bf629085230db10bce17982fd0db15ef62c8814caf7704441ae8132ac7701f403f963aaf73127c3379330ac871294b2157b7806208eabdac165022e06a4a35814aaf6704440b78575147328e409a57b18056036abd7c18302795eb6131820504455eae143827f0cad591e0b1810f0382591abd4d5cb02695e9e37a84fcaf4b026417980daa6eb07ec9ba8134a673042499c57a385ee096401480daaf4300ec247941caf3f022c062579d86d24da2bcdcafd15d2100457157998f421e7c11d579785960b4408080b2921f243c48f4f67885610847b35791812e4edab0bc0e52c2d3bb636a97909dd73bac79a835f1dd95e560728ed8af274c243f8579185a2586c167578f9dd205bc7954e538d0a394a055c4cb01de02aabc6c35b02da04ca72ec163021e052a70ec6311c3a39742258e232f1719fc70f4e1d8d161a0470e844b1cb55dbebb78f85091a3e52bc4c35f2bc15e1e3a986a69deb05cc0b58ef4af0b50744248134af0703dc04780d6af03010401e82d0aef71b543c1862f0c6a1dd416782cb15465deabbfc08701493d46215842d1ea1586e31786352c355df609e8370aef70dc411d565d82ee5972bbcc413100d3bae1ad83591dd55dde79084291e3d5dd6318862f050e57a4356577389d602caaffd5ff074d5dc601d80391e6d5dbe24a84911ef9516e102945a914b211c452576d830258f2bb5c0eb01e63ae2b20c8452c8139362bb8e479c8e3932bb4c03700763bc2bb3c0fb2ecb0be419b5763803e019c059576186ca3e72bafc28307595d76ba0813caeb7023c06d51d3a3a6096abacc7010eea5d5e2f787e6ae2b1cccb8a575590aa0532a75c75529d520be0758087105d5d4e03c8077075d5a9636e96a4a8c318bc3189460aea305e4ba7c1df04013bbe77785771ee55d360bf81429cbb18bc3188e631caf395c33f8e5cae9705a42c79749829a51f42e45737823a0502a30d4612e6e5d1e342868b17655d160758087035220be052882f03f55d0e24388209f3b18bc31a8f9cae83009c059573f8c763c92b9ec165029939262178f549c8f18bc3188e490d02391ab9dc77b0f0216cab9ccfa71f461f147b857378c5e18c4b9acbbd0d022ed2b99c62f0c6a0a0411d54c18dce112ca60572f9f0e15dc7d1571f865a1d7ab8ec62f0c66116ab8ac2dd0641523e3dc83ed293e091ca475711816602442f1499193222654041563f86560a1c3ad556b86fe3bfa551c03f15455186317863128332edc5e2867f177d4da60c08142a12318bc3188b45168619fc5a050858c5e18c472c8e670cfe398282cc25b0611408643d88169f1706747c54f9d84fe08ea7c5c199276d3b967c58f9d0b223c32561c18d15571b4c3c085e29547047404893b695371b4c3c085da945b2024a0948bd8f3e1f9a413c70b0f524e7a2d6c7a32ad5016e024805b206d139641385c888a31bf432a436b82fa58fa093c17d0b4e110a02dc127009a422427285a7212222f41b5902100b6421421d897b0f4619242d6909a80b70dac810804d211213942d390910b0e012c82f857700b628b4228863706ee41641ae967b20f5016e2bb8587000a016402d8353026e28e642688e50b910dae45e804d211213942d39091024e012c82f893106d60da43d1905920f625ec8428a39213609eca0c4a398f8a18ec561497b8876116a45ec04d211213942d390910b0e012c82f808108de127c24d84992682096c84d908520b200b431d84510aee4084b41862288a3002402c805b0b9211442d5c8bd11fd1396025905f009a42249b4909b0b564244272807f010212640ad9085023640842bb8aa30f8a0eb483d44e58b56424402690890096417c9b4909b12f6056c0bc817702f6408483d87c5154615dc2ba9085212a10ec22b84e50c4525ee093802f023640842d687a308b642142bb8aa315361f1431d907b06ce41622d6c1270096417cb3d907b0f8a2a8c51c857706ba421482c865308b516ae026908902fa110e24e85d2824f012c82f804d21123b94093817d0b4e12740ad802f2d3619cc23e4217897a14aa093c12720ae05e4848804b20be013484480511dca085c337867321365a6c0ad815708de077c84084432a9e41ec21187c520da25eca3042178096417c02690891dca085c017802d024a096c2d5808108f9085e0bc804b20be01348448ee502b6055c2d581df042e420412d844384ee09e4836842320f5049e02690891dca5c442d58aab009a422477297110096417c339878708865a6c2d581f5024e056c83d807f085e5c5423c862320da09542a295be8b5716ac2d68786ae23012c82f9711042e5c54afb907aae2b10bc212906d26ee4202b88c27704f2)))) (q (q (ReplayFast.packedGroup 6 0x5df408e932b2c320dc2bbec3492d8a08e403e827f2ef9645637b875eb2270a3c1a0824732230e241748893910e224aa96c2972a59643e39483092daa19dac86c67d0e6d642e14f9370b2130c64b63570f833e5c3ac83c11b02b16416b93815d02ee0dc2c81c79332025bb4c7c59018d166182c7fc4b70dea50cac7ec7a90f6a362ac7dc6e50f2618fac7cc68b31694f263c2834d279163de25e9432b0c31c3cc3058f58bba177c2b498f3898600cac78c5670982176ac5ac7af316963be25b93a2b1db0104039803f00e20eb41b658ebabfe0dbac27c03300aa613ac74c2290431639e37a98e5896e52f42a7c7810db115262a78548b1c71b743458919120e26342648734b1c35b1c3d4842931b5637e37b98dd85320b2ac6dc68b31b3583c41358d78f1a1e4c7345395848e4e54c6156c78e161b74413868b2d8d63561ec8b0aa87f091ca1f98d38d02527ac68c2950dee1b62c67c49f08f1509e18c9426b19b1e6c34598baa7df1bdc25e93ee83a71c642fd80c303a61fd2c65c5612979503e2f787e50d92503ab77d6ef0e6d632601482972f2d5696374879b0d1662ecb5c95a4a86b1c0414c9434b18f101cc5d98c5abc6209aa3ac55328e9630e33f949e9ca71a2c72958bb872a1ebc3e455378dbe54da2d5c48f0b550d8e0c083628d670a94359577b8d8e5deaacfc7a92b3d4dd60b59374a79b1edc9e656278c5e589ab0ac1732c2952b602a94acb12701dcb1e588f8926624ac46c489311d54fe3ca953eb0c31b7cc30546b822e51aab19c08b2c65606e0b2981aaadf046cab755738f7655cac27c72531755cc63859730af77125cc46545f80a2517aa15c16d2f7513ae275942aafa303a4be857d381d25f4a233c49108cd5ef60b497bcaf471304c27578984c65e22ba2c1652e895a7e07d97a2ac7f1bdcb1f562b81c658aab40c2692d0153a6135969e90531eaca74462d8c5a20a221cc62d087162b608098acb15305f4c5458138502604ab3ac4a92ce919a624f8668afcb03dcbf257e782ee5f9ab21c2812c855f5625297d4afb7128cbed58c18f7e5642af0c2632bc1263636e898c9ddb1b1c77649478e26251aaefc27d2bbd581607496048a7303d429c54d78f62535a63fc6df18fd236e3d888da9267058c499492f8f6224ba496c277125924563ea8914963f143c58f58a181ee6282be2c08f2f8962fe0bf963caf4b03ecbd2405b808e016a4bdc49912f55d6e07b975a91171ef444555458f465512a86c4992a19145e24d8516a6f7083c9bd537989324de29b2c04126c962f639780d5062162ee3de94feb1732254458838b086262de0d881b520f154dea9b9730b0eb0d34c3a58b587321f22c59d66709c20b3251cc16f147162c61929596945b1dcc51658af896e4c02a27c283289d02d622c802b016962b613e82c1067162ae2548755050a1ac2c54c5a902b55e760c0979cb06b115cc1a845ab14f124c07a8816b14b040c05c58a3894e174ac09c4a530255e76bce811eb143023cb0e872f01ad627e39794f4b13b00b40ad589b809205a44124237846e55ec11c58998e420cdaa5cc0fb01b65e94a5c42a185420c14a5c58978d9214aac4ac2832b7e0eb2afec11102de57f2c49c50b0a6d624637b875cb11f16342e5588d82ea1f142e6588b807622ec412800908996226080984ab10f03eca7a588581c6021428597d326274c4c29b58838da21b5c2975881820613acb18587faa121a9ac3ec1ab2f3d61ee36286d1059561e607e80daa6730a1499c5877813e027436c46698cd2146c23d5875869600cac39c031047159161079644b0e31c8425986f50db161be97e986d834200caa2fc17928bd61ae2468573099216ae2d5844cb0d31cb42098800b0cf0d2c1a693e285e70bccc32c0fb12d554fe2f3953eb0c712bc26a47698f961da42be586186321cdac2fc6330c621e043bd85af30bb126c23d585b8e5a1ffc3bd86d8b0b305fc100430f9072213c063800b02950c1e18786d1060d615e38782ea917b1be445e5855a6e21e84993542b89da0244a158092b08f611c27a56cb8bf25b2ac28c22b043113de27b84fb0df625ea0e9d85103a5614e07c94ccad97568cb65985190ca25cac27c02b005e159c0d285e0b09b03fcc25c091016161263db85bd2799611e38180b109fd611638e8674b0874c249da495988c61a044ac58418322216c42157e9891a10d428397e8ac93058cb24583fa83a23fc2e5583d8a4e4e14c0093630e4e14aac1dc457300210f429257d788f25f5c23e564b8256592ac1cc4cf306f021407180a6b06b1bec32b5833857e1b62c18c01504415fe621a97f8b05f141cbfc582d80fa01e4100582b89be02cac14c03b091a5072c13c49d01055f4604597d0b04b126c28e8478b04760540995821898a14dac0fd41d303b21b40fd577382065dcac0dc1a903f50b4e0de819085930b2436582d2b03314b42345817830e5f0ac0ac353074d604e32686acb0230764b4c45ab8b561722b6bd6d703f5603e252845ab01b127c23e580b81fe13bc05958098312601e25585d2b00b03fc059580381fe02c2c00c43b0932115ab19c0e90a16031cb198602afff03bc26580a6affb021c05357fb8f7e5f02bfcc48708c951ae0b281a928d60532bfbc28701055fd607184cb0a1658aaadbc1d72b6d5fce04280e3018d5fc624e8478afdf) (q (ReplayFast.packedGroup 6 0x522cc5d82412ac2659aab6c2992ad95eae8d586170c22489a903c94d2a62202cbd583a71a42222c99e920732cf2cc45af8247178165965e38bcb0d0a2f02cb1c9cb138e5012bd5c3a71a42487aa58d4ed2bd653d482252558856418692a94ed02ae48a403b81b929ea418292ad6cd296257acbe45243a4b249542b99242ad53055c03b97c8a8031c34a005045a36644140e59044a9635eac0da81b9204d436612399389aa71a1439b4d219a42354c1c88db29a430e64690494d901625349fc94b0929b202c4a687f90ff6103c58b8bc716622f2c5af995d0f1e1ebc1cc90d912a21f2cc7c98b50b7a2ee4a308baf0f465aa286cc70f110e241c48b90d92779657e29f852aaf5748a483494ed0362449ab66d229036a4482995d35100f2553a4a6d3f932be202c1988ca726562f1c5988bcb15f6222cb668b5f178206e4342894ca65710ac90f95272d9a0e9c9b886cb0da20cd43b987bf26565eac1d6818902f648d489199618b1e2ebacafc80b1396271cb5ed32d2d7965761ec8b48b2b73a74cacce8b0d023a52cabc68b1d3165561cc8d96a86f0f2c36886d7286d64de3be85e2a1b30904123867d0cee2f02644cc8921b22042b5ed405079145262319148abeb56fc8d850d9979243649a7c5ef2ca94a3e36e96bca44f489c912857521894366c9b99550bde5cdc4fd83a72bea5d643808299117a1f9c5dd87790dba0f0c5e6868b21b20c4c17d935f013e4a3cbcb84b3172e1c3439b8939120a63e45b0528f8d161b743bb821b0c7e240c48c94851272254439b98f90e1a361286cc2990e021f9c3bc83c3081a22f4bac93bf059e086c1bb9699269e1a9c947863f21b224642ba89510f9d655614c870107921de4bab5953812602cac9bc5ef326d654690f842d2371653e3d7960731f164de14c87010fce1de41e19937083564febcb809105a164de14c87010fce1de49f359218dba1a2c4c69305ad821cda644cc891021491625993fa887b10f436c4d55820202e2652c6c50d9e13d2644c5ef1911328621e845c9913648465092450d5232241a487a103425b1409e827d075a0dc2644c3131aaa3222650d921248a0cc414f83c90ef21f9c3649304991332646508ca518d21e6436e868b31f2254448c8907131a1cdc224844b0e1a320c64486ff284149162f7993f26521e84995970b0fce00c4014802d0db6117405b96c5044e64dc5e4831d17762f345c3868b089649049228fe30d62133c254923eb26f32646508ca519061e64345844b0c7a24644a89936b29b128cc78845ab2971294358593f8bde4ca4993c3490f424c9c1e459379932328465298f918d164be3878736b24364a4408531f8df6195498f8656b23b08b40195619887a115aa1dc40d32154ca65a583d9163135561ec8b4a994f46b430898bf194d348e03288cd0a6d344632b865b093210ec37d84569a1f01ec685c07f0401329e91b90c7235a15d430b923498a72f345d88c4b8f5a16f43e54c499a16312c65049fb9a4635541c88db48427084c405993718920a64ca5421398a60f8c4fd829907861de4109991d15bb1c04bab421387c60a641e383c32a62066c56e87790e025c2cbcb821300f209f405982ce93f70f8c62989fb194e343cc8583d91aad343e68883ed1b6d27ee1f189fb29c21de43c285ef28761f9a683c05508ea00ca563c0810ba527ee19883e32c32343c1d38d2313f664bc68786a71a0e1a1420f922a93f764840cf83e32c32343c1d39921325e27eca9383c726520f140f9993f054a18243088351006611d4563594b87c6067c1e596e98efe1e1440386cf0bc539ce9b28309062209f4c924c3b9d1e61247394adfadd21f2256ecadf15ba0f8c6db83ef0d6e30eaca4c53109fd23c64788934b28f0c24183872f29994a2e0be8158a4f71aa48d8c1050401353614283389a170c7418a8d0a958f0cc456385bd192b651c211842523612b1e6a683d9192927ee56389fa8a9f153c2ed5131a51644c42ca927a9d131a1474456db8e52095410c96db0ced2b1e5638a3d2b4a295a944c09f012213ea86ad28921aa15dc9395947a44a109c8df4c53b252314aca2c2cf2fda0c1a691c39d0732348aacac2cf2fda5652ca1c051009e07c2ca0d8010caa127c9e24d079b560fb4683593faa4e0f1c1e286d10efe53fac9ec10906714fa60cf93e90dae177ac97cd0b07da36c2687cd0f07da36d2625c319189564a62f788bca85b0c24a168310b24364841f983ef198164865f083ed17e9509622b93c5a78a1abc32a4d05816203fc30e4c5387c664dc62982992849314ec9b8c4987c6204444593f9325264bc682878f0f561a14c9e992118a63124a478c66b27b0f8cc9dc349033e0f12c9bc81127f264dc1f683ef17bd64e63d587090d0a1994a7e87c8b26f2fcc1f98cbeb26b4ef4c99d6ed316964863848685324264c6c5a87c91a430e74690592f9a1a0fb46d9592d894a4e5ac95d6ed0f8d64a668483ed1b5d341668283ed1b51649e188992581f60ce2c91cdaf1b6636a46cb98498f1e6122c90d6ed2779501e9969406a63f08b498f591f9246199ac8ecc3b07de36daa04c3f70bf250229fdc72f27f5646e1f89730b2330a7c20683cab22f12cc37a910b2f8a13eabbec091016d56ae345878d0dba5b1c413831312e256ac165532b86924caab0cc7a12a4e0d24a9883c52657) (ReplayFast.packedGroup 6 0xcc114836ea6071ba431e4131804a04c49819333901e2f22981c025179d320e3c78c82a54b64ac9de4c4b8f1e312a80cc55b2ae13fc63868c549d171cbc25e86d89bd7112c4c64da1804e04f2697c1db0401327e3978524993312dc27e84f50206612cb5f4c838f5a4cca63bcff109923fba634d6bf31e24cd262ac5330e692f7e386868b0dba112c299898d04075b0439a4131804a04c41018bdf1ad60f3c6344bdf98ee080c0128731102204c45ef879f19060f3c1e68c54990731e469895a51bd931de10180250e62204409887a117bd30ee354975e97bf5c2c5ba83cf3252320cca78c98824304842ee420384062f7c01283cd16952f7e0128731269e204248bc235316e00acbcb43b7852a6514aca937b0595080e0988b75004b04c4405880d004a080c1db8917079a584a48bcc7707b234ba1dbcbdf076e37cc1e78c9e876f1e3c83183b685d31c3c4438907122e0ba49de43b798ee35a41db8413111637bc21cc7090d0a64d21dbcd690732333c38790d91bde1c943de99350cfa1a2c33b86751bd659143d18d108407202c098802504062dcc1dac3cd1691080e40598cd04062f2a174c2412ac1080e3ea880d10161e3c174872d052a104c44588070f4e1efc1019477076a3a2c6d78e951cfa1a041a0855b2c0e62d21dac78f076e0f946d499231b421c241da8d8308460354caf94b11af1080eaa285ad325a080a1dbc78f0d4e0edc6d08e8718760e64c9c824131790ede3c7868b076e0e64bd583b50ab639e21dbcd97324616f46c192a501aa184c30b81f1024e149a1dac7090d161b74414993912a20904483943885d3202c5af880d10162f1c4058b310f5e0e6417483b7076a202c21c83190e1e6444120889d1396271ccb387250f7a19ec45598012a8a64c2174c80b08720ba248ac67d0b5922aeb5f94bd033a0664981489d869663a221cc3e507ce32fa174c80b08721e3c406880b05d234246d7891506821ebcc5c42e99016203480c878f16be2cc448a82e9113a07d4455843085d31ebc1a0828f0e1e2454c8988a31142221c448890530ae0ba41c587c931f202ec12081450cfa07c42d687f90ff619dc74358b99142224448283890f920904123867d1d2a45ee39287bd0ced15fe2de857ea1ab0a24486501b8e56657a012c131004a406c1e698cca037202c5a44ca38946115a012c131004a65a25efcdf5079e328a012c80b179604c4405880d004a2f7cc5c82950e5a65ba71dc4b70a9d30ee7438c3b1c753eae80d8fab21a92f7e4058afb32e22034adf880b23622f7c20a975f22f610e493481af237145ee21c917ab2e3202c57d880d2b7e202cc4391b117be1054baf843932e165de8f390550396444ac74c29731d165d636486d705a165c68dc906f037249a2cafc4b332bd62ce21f98b684070a54c599972804b202c098820310162f2c0129971052a1cb4406880b32df5afccb9996eb1671c0c14a862f2a8a08d4c5959738c5e1bf4aa2843d316d65c6012880d101604c410198b9994e1cb4c5c98b7179665be5e38b5f170a653c5dc596d853a65ae12a8218b2c7010401e82c8b29f1e3c22598f92d722632bd5c6290faa0d04ca7402582620094cb44203a0c66332012c203004a202c598402590162f2c405880d178e202cb5f99632a8a62dc0218025005600c426092fcacdf090433b4657acde5eac32b42038262202ccb48203179565a64058b7320c70f3c58b4203901620345e3813110162cc4653880b17be0c6410198b732c5329e015802f0349080e406880b319662e4392872b0ff6080ca6f8ca7247206e483159638e1e0c64c98cb8529622ee2c66c80b16e562e638185ed096e52f42a7812b053606922cdc7ad0b3562deaa285ad2f57129422b56cd8a7e568625984fa97bf56845ff83e717bd56861f483f3199d56363d1958ca963112cc90537784aa489a7f9d28309963fca098c131101a203c5e753558dea4d52938c7af2b41489e3e09486a40f5d4c9a850cf80fa01dc19750bbb27e08a49e3943299131bbc486421385060cba098c21302623222823c4cf0a79406e86a85750af649c2098d3f9101604c480ccbc706322cc27dbd849178104c69fc8130986f272461b4faba19e15cc8694c37a382441c0e59046939362dc89981b9205125368b091c10382441a101cc33186e309c60a9849185d04c690387fb129a658c1df813131da080cc4a95bf2c7a0db41b8822f04520b0c3ba833726be019c9e348ada13e42ec0e59018914b3f747d581cb1f6d080e405820308732f2c1cc8b5e84070d4c1df84110552202c21c95eb2f924d44bb6820315f6411409194b084075f2445290c90406406a452c3b102d62bec830810d026622941f04439887246ac30b8611317e489a21cc439218a5974b668afa887304bc1b68371178e2f2c5af821b046a1e243d7928f177104c6903996308221fec3fc894d10163484b9b97ab310e04c42189969115904c669083a70262435c80e820383722bea098cd21074e00dc0b589c9178e2f2c5988b4915f62d7ccb4878f0f5e1c3c09881f9067a2214c5c8955319a64c43e58bb90cfa659434b86950ade15dc9bf86750cee205c256846104824ddc21c82e904060a4440957abae6e202c69083a72f5634841d38afb20c2048cb665963929a202c14c9963079165a6482889117962d245af878f0f5e))) (q (ReplayFast.packedGroup 6 0x317c62696452ae115761ee8c60848b0e641ce838f0dbe15744b189611232221c4918907120a09142af95311116346a2afc6df0ff21fec207876b06321c3cc8098610e72157c33e85310cee19d4adc9645300202ec10b86950c011dae207876b195237ac1a494d9196d18066b885331afd157e68d8d9b06925362122c7950e121a143d5866330c21f1c64184610b760914a988d1909631efcb3042458ff2103cb308cb48183009406082450962153e1ee8b048963091425894bd0ad21e043bb96bf0bda1e54300854f2dda312a2a7c6df07b663c425b87030abe1db46b187250a9e599c14d8297140e280c019476d8dbe0f6c38183190e1e6404c3087390cfa14c469684fb0e4a589c5b544b18f2a12c46258601b1962da2258c6df12a2252c48388190fb20f6c2f294bd2d7e63c43be85690abe12c4300888b100e1cb46654601a97a1e0425b87030ff6153cb338297140e280c45584148963640c25888828abf1c0c384868532721cdc39a8241062614c4cb19289133a2cdc44e8032848b091421ec601066b17b421b4245848a1e5419a990311060f6c33e83dd297a4cbc3bb8569130e2c3c5808985263d091621e83ed048910f63ca82450f5e1b7c18c870f087a258c4b08967120e241445887390f9610c429885bb03ea17b430e443d8fb2179421bc2990e0612dca5e854f0f0a1fec1e140c1804a03042af98571ab21e5421b86df0bce1f644b189191bd610f41ed8d12886f35641ed870f06320b543ca84372c26312c36f85e729621f649d689630cfa241caca8caa8abf157c300c3dd16050a463ca82910fb1157e36f87950aba258c4b08907120a584c300855f0ed735ccbd58cb08abf64042af46018dbe15744b189191bd61e544b089052c26241c30087a72b22157c14c8cb9196e1c94cb983db1951157ec30867d0abd1806b0987c90cfa157c30087250f7a19dc33a95912c8a600465b86958dfa1962300d3f91971157e14c82d516b21c943de86772c8a4cbcbcb86fd16ad15763ca87d90bce2d3a060c0c10f5e009436f87950aba157c4b08891120a312cb0998b50f9619f42dd860107c60fb44458c411bba1cb4aa4460187ba31bc63887bf0ac21c9433b85fd8b6609040a2838c8abf1e543ec83dd0bce31aa2aec025086e00943ca98b531f20094258c67d2b4910de36f8795129620641cbc7d9070b179c5b1434587ba2c4219ac3dd06690d0e1c5838d0686012c810824a866b4fe457f40c1818209169fc850e83ab242c48481d52839030601282d501820cc43ca88830d2e1a543d786df05221f644b0890518961f2c1ee85c7160e0c641f687950dbe1f644b388b108621c3c4b189070e7203cc1ee8961112223ac44388d312b60f6c2998245072e0a2491c8411078227448bb42918bce0f7458340c1804a0a643ca88830d2e1a5433e83ed07b6436438783190f5e1b7c19a87d912c625844ad896711a6221c48388eb11222414458873918961f2c21880f30b8e09145bf87250f7a56e433b824107120e343b781b10182142c437424581e61c3c36f87950fa214cc1cb80c10ed61dbc2af855d0ada0e2c1c48049048a0a4440f82eb096206c406382e3a8da07ea148c6c10522136c01a934481831e54b6080c103f621ac41281d5b136012c1c640c190c61e543e880c105da0bac35f882b06760e141e4818d03a903063ca96c10fa2011c06081b1283a205c1c5838d10921db41a1834505c604cc409881f086e160a1cbc5fd1212220443381fb036a0e2c1c6876f00965b0441243358f2a220c33e90d90e1e0c642f38601072e179416a87af16fe1c943de867530020cd43e585bb0ae6490cc4a9274866b1ef4392833512a2221cadc80c315d50e5e2f385e50f2a220c34a867d07da0f6c86c870f06321ebc36f8d3312a225244aa8887120e223c458873908622dfc39287bd0cee56e4120838d072e06c443746018bce17943ca88830cfa436438783190dbe221430088af110e241c39c850b2b722dfa300c3ed21b20c642188b7f0e4a1ef419a8600910b179c2f2879511061a541f683db0e1e0c643d786df1a6629dc4a8894912aa1dbc483888f11620e2c39c843102ca06d44374883b2666182300c7bd0e4a07d438787af0cfa1a5434b86770482221439c8939126a22444828883071a312c3e595b9036a180407289d331362422442c5310a161874adc85bb2abe221253bc5e70bca0fb41ed879521b21c3c18c87af0dbe34cc4a88955120e22c4c30873908621a5434b8a769a67312c6fd8d33263a34d253bc5310cfa07d4079861d0a6e16ec47088dd0f9622044a889490c0617f444388e3036a06e40fb859d2b7229dcb2d585787ba315abd5c7bd2b21573637d86549bcf0444099414bab9a052a696cde70b5a34b2b6bc11102d65b5ab60c0370076160aadcc7250f7a222c33b83e32b71584e34287ab0f9131061ee8c40ab4b0f6c59b95958b5a2daaab8d8010f46196a706cdeb087b3584657862f316e551437e872d052a10f26fdc39931f262d4625867d0d0a16b47068dfb2b52385a695c68530c127464b388b112c6241c44383190e1e0bac39c8431008e022c0d580e9018e2744aac4cab995634ac69683190e1e56a439c8d278a66349a22dc22b08b555863868736826312f42ef4025826200945e654778a66618aa1cc4bd27f54dee26184c130ea) (q (ReplayFast.packedGroup 6 0xb40d2597b8d0a1ebc9c9890505220dec3e455738bf255cac8fd69b02bd23d6c8f88f4b2f352ec44493b493a30a744e85973afda0b32c8ec6f1323965c638b9436b2df1c2ca9b5969a6820c22b79c68b2de62632cb3c7d5051a32262578c88b28b06340ca54dd8f1e5372c9cc27b04b964d60cf94052e2551be3e8894128de25b44b0960ab2671a1433154158f525052699c78f0ab634cac98c6310d4e3e9a62fc55b18bd64b60489804a1ab12bc86a48af8b7a156c3c788eb120a16044578c82b25761dc0d243558d161b743d4878f12e225bc3328919120a18fc1aa87c88ccb1a2c31487a90fa61e3c4b8896f12322414332946eadc31f4c31587112dc1648eaa486cf2601647634d875ab22f1b4416759138de21952c88c6f70599582eb0587d8b21f5d6c0f758f3b1e263cc2ed59078e2e17ec3f648db8d02236ac74c6f7059d546e38886668b331eb42de855b11e624142cc951b190515ae482878f0f561a14630856b0f8d5a7e13b969eb1cb03e406c58d184ee0ccac66c7750c5e4d941b758b9852a3a2abd5c5e729755e5e3df98692ccd5e4ec0085b0876f0c941db577992de2442b8bd3010d9e502a8f2c42b23ca1f148f556ed8dce563ab71c6d70982130cbc08032adb31b3c98756c1833e0652af9d5f30bfd5ade3df8786accf49149ac940aacb716f42fc92eea4cb32549324657922e195aab4c28b062a55a2b2cc19f2e2e25a2b03d8a5042d574e020803f06e9563e1c7844b0f1e240c475958f29b6086c3e2836d025e1612adcc177320d56961fa957aa97f2064a5d50d591a6246431486e721aa52fa975c5bd25d5568687492eb0aee4b0aaccc19f3231564e39085410eb9562ebc98948aaf71c649cf557192b64c24413549d8d1626342b987c6a86f5adc4ad53ff8e464d5a9e4c1f103da025c06d53458e464ffa98fc72331a14a962d985b10ac611ea92ac277065d49163df8802a48701ecb2c51bb8e5a4d5a830c411033e50da810c541322d3dde34d875c9ddf1bd42a095a091d31e3c47480c09c1b150425984f88297043c0b1814a9bf7104cbe04c97992e1a0464d4ddd8182358c4a44d73881e53826b1c7af2db1354e3ea83410f5e581c0604d358e4a19d2699c7ad2c0e320a696c7012eb2564a68dc319325d344e251845e9037206cc314ccb8f7e220a65cc7090d0a1eac9524cab86321c3c39c49178086010432e4657b23a195a441c72d2ef103063d7958a804b0094060880d1799009601283d1110515fe2ad857e8b37156c2cd4883818220345ba80250182203448b888298a70e645b049178182314c39186f7064a245c2a685ed096e4d5cc4884f526fe18ccc074c53818220346298b7498e3153437a85ed2c9d314e060880d004a220c060880d004a2c4448b84b7018215342f686f709f602b4b7f80af01ae5804a4e98cb101a00943ca95312ada0d244e78b1f17622bf45cb8c5331fe156c2de85f70e360e3c38e94d9178625645dd4c53939e314c5d88afd172e63fc4a4855b0b7a1eb42fb871d11c616642318bc2922f030440680250dee245c5884c6f8bce2e1a48bc2992ada64fc48b821b0f2a2e1c5dd85e70dd654d4a41958e8c7b1f1c2b9863c98d7536c22596e298c318acacc4c5f8b7a320c457857c98bb0c4c1674c418e46106a588c3db16952bfe2e285c7303d29de378957a940f1b4c3c34a0386964f224e9d8750f0d274612a990e930b18ec22749678896618a4aac72f0a5522be33e84490ca922ae7778f76910b14fc922488387ba2c62060c02501821f5c4084863895e24323b6c1bd2125030601283d101811dae28386628ccb1f1c2b6898c8a07140c486455f80a6015433d42e98e12354a060c0c1178a03041748b6e84b3020412c42e981820094174855e8c030e64625455f87ba2c4a19accad062a313a174c0c1004a0ba4a9895d285d3030401287950ff21fec207841116b60e643d783350bce1bac3ec896112ce24144588c4b0f9616ec17483e308620f6c5a28af7175655b42b081a10b664184adf8156872f2e04c658baa866b0cd45c042e9898a104414c83db085a2eac5a28561096255b4cb985b3300206845da94ed02ae112c0bc91ba818300940608b71072e0ba42af8b5d2a6215761c88b4685d30ba42af44378f4654ea174cb5d081e1fec1cb838f0f2a0e4421b8b1f0dbe1f644b189071246221c18c870f275a1ce42ae8319077e14c433e870f168e5184a6c98ef176e2e0cc618533177e0ba45c944378bca179c21b8b82872f0e5c2afc3dd16290e5e1cb9531087b0f6c5a3439785321fec2078411072e1c0cc7243978dbe0e5c4b18967120e22c459783e30dbe0c6438783db08621ce421e855daada2d1a21ec53103422be45c192550a66621c10b8b92872f1e543ec82458bce2e0a060c02501820e645a68399087a0912148c7090d0a1eac332424587320e74122829130ad0ba610b80bb2b710a4636f87950522258c1cb429192320a446ac8e0d1a250a4648388870dbe0c64387990130c21ce433e86850a6234b439295b90176085c6ac85331ab509161cc86df0f2a0914148896312c2248c483890505d2157c2ae87090d0a1eac33193bd0f8e320c23085bb096231722afc40f07ba30fa174c90707320e74c8098610d0a0ba42aec88b0ab90ba648398610cfa0b541f187f90ff6157417486770cea) (ReplayFast.packedGroup 6 0x5322d04c70b0bf21ecc3f65a07893a11f2d02c319113d680e04b81a4b403041419c59ffa75632aabfbc4a92fed67f684c81b122b967ee1ce87910f9167e6a09877d297967de3d487ecb3eb0a7474559f3867a1e744a059f191125eaab80c7b52e0167be22592c6a9a3202ca6859ed81aa12f499a8471266d357e6ad95a91abd67ae29584bb301967a61fb8b74a8b7098ca2d5899810a0312c32c0fb30ca626406e59e792f64a62cf2d257219615dc923551d90521a04a8e413b82fe04eacf1c35107956786213926cb3bf1bd42a6875c9aaf15646ab83db179d355e2ac8b111aad1d063a08092b3bb106c9b8457188e61f0a08ac1150ae24dd2cedc5410e42505aaa0c29f2a816766c7f819f18815c2627d98892e1165ce3918295064a65cacd0c723052a0c94cd082ceb3af0f3c58c59d5871619545d25973b2e60c2ace5c6f53395674e0879784b26318bcc9858cd8f0663324c2c491130958062a29600b2130fd4c84588f81d2623ab19c1c52c653dde3788f76b3531ecccd444378c5e10daae2c7992b89546e3d8951aaf571e54bd54e0d8dea3832a6dc79929b5635e3cc98d6b39f202cce7568f80965a3aa7bc78d29ed0d5e3c88356b3a301e43584d458d02351441459cf8bde50a6ce687df281a1dcca1459cd8d8a1b24a21d4430ffd34d63de8d34b39715343af59c58946174ace0c5410a4966d65d785e716f54d663ff9359100566060a4913ea80301fca005965ac8a3442c9bc21504bd62e602680490b395e5e37c8916ad931a6c32c50e18ae64382b5cc561097a4c74b8c86072a51589606a9336903712bc40d540180ee155a6a9c08b33811afea9a94f931a5195635f96b907160094b7286550f1e0f44a918baf1782156c6a94d3b90121bcc516ca2d0fc134ce08796248d7f5ae41c580252a460f4432a86bf07321e3c1d88bc7172a2f0486c984916625e5c5d7489f8dc2500235fc65507ca0e2c1a087d5004a5ae4a3d9523323a06341e88d3b1296227c1dd86bf32ca34cc5d756b98caa0e2c831c3d1179d354e2de862b1aa534ee1cc878f189662d473e86851cf119561c58559804a503a1dbc32506150e2e1db838b07fa1ebc9cf86bd0caa1e3c69d84bd0bde156269dc655079a1e3c1db838b07fa1ebc9cf87170d7a0d042f7940f117a15644078d3b0d92594a32ac3b707160ff43d7939f0d7a209c32a84bd0bde503c45e8559101e1e3472a465587160ff43d7939f0e2e2e221dbc3d120c61954b5c84bd0bda0e2c3d799810fd20ec4b6485450dee5804b0883b716615b261c583fd104e2f1ab5cc3fd0f5e0e2c9cf87171729195632a878f07160ff43d7939f0e2e1af42ac84bd17291566b6485588cab1954716c3d120c519561e8838b07fa1ebc9cf998127ba209c38b86549a8b5ae4cda46559cbe39946778e2d0dee62e21c5c3fd0f5e0d044b78891120a67146a28399079e0e2c0a299cd0f1e0f3462598b5018219f42dd8b01161a64dc3d086f90caa5c2cbc959378f1e03042dd83991896672c58686f3326d67361e78d451615672e58798f916255d5e40787e49a8b67143808d450f125d5a6a2d9c5269e0d043d783fd12de22441cc838b028a672c4828c4b079a67143809929018216ec2f799370fca351440798f91a9164de2f78561326e1f9ace5d9c5269e0f3459e59c98482667ace2c3d120c625bc482889107fa0d043d7839907120904ce2839917722e8c3c698f91052312cc5a8bc717822ebcce3c67d244d67161da896f120a16b433e98b50f1e2e8a22cc43b08b1670e192875c9c9f393c0a48c1ab38306f4b1059bf8e161cd2644c717191166f634099b49eef1c747bb57498dd61b945be57098eba13d433e9708ac17252c4a488192612582aac4c7212b115b560b49748ad8716b4b6a96c2b3775fb429548638dd6218acdcc6290dce6322c5cc631317163263ea8719051e2432c5dc5bb0c3d24ee3c898ba914308a4c6446b98482667c647455987fa0d043ea83bb1276176c45086b90ab15c363c6970c9a7b11cc99a4d3b9a7a65fc69d59b780a2054ca3a44bf897e14aacdac78d0dce18facd9c7012b3566ae39799aab3630e6493659af87320e2acd6c7230615251e3428946b357035418553178de64c5aa65c5dd0bbe1ddca6559a98e2e17d43fa4ceb8e3233aacd3c29506156696cce81890c3d668e36486cf0eb56686bf6830ab33f1f043948676985f39e4ab98c2eb33b187cc518620b337324cab98bd685870aec16186d899d71c5c67559998bf64b12c53c7370e6a629c3e359978bce2e02ab9c4092ae55466b7595190b5d114e37d93c308a600cab8dc2992e3566562fa8b6488eb15843e0957f08ea16ba229c45309e9317e3c78c5eab670e54ad956d9adb2502acc9c299065d195e3d186569027204cb3b59918efa1ffaabfc6312afd5bae39496ea8cf31f0433c59378ee616caa06d40d0fbd243ec69890f29b952763c7949cb23b12f4c9b9348aef304940af546f8dee1d6aa1bc71d32391ad6a3786b50d7250dc3ec56f38f1e112cb795573aae617e44799778acdf1c943de966eb31f17e4ac3598d8e3a1662cc5cd070cf515fe3c7857eb3131b7c3ec598785064daacc2c34906ea0474b62555b8c52556ca9a598388e2111acc0c4072af519e632a98010cf111d61a58a0308ea4cd2abfc5612afd65fe3328826b2fb))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc33a85e308e6082467b82551b2a4cd4cb78409184908263f78d9482273274bd5895b2612091461585f902261fbc66b8bf0822730ac1228c9d2f56256c98485f90226646c5f841138ad618a412287d3193a1b9440d870b0bce112cbd5896312b62464a6d868f0d1a571401c855b12c223aca9f85bf185616343d987892ab608242c181130c5a4c249cf83e30cfe241c66b83fd14cd18b646984ad097a243426a84db0c5a2a44044881294cf1ddc3b985e3033206740cf8dcb16da29945338ccd2c4a2744aa64cd7848a1c2c40d877719ae4c646c04cd7993a5eac12287b312b64c249cf819f1a19302640d8c9d185609143e9856b0f121ddc7098e010f6617e42ad84bd263630242f185e5033e556c6df83411aed29fe3c48a7d14fe3674604481b8eee206c66b4d9d9aee65bc1f183fd0d6e35c240dc56b193a206c5e24d0d87d6359a615c245178a32742b58c2b103634345d68d8fb1962e0a40dc6dd0bce112c40d97aa9ae33784c658dbe9a1b1ddc61593b512da2064bd58cd7a97a2e0a64ec7a1179530ae385856b0f421ddc615896d10322e4c98d85e52a6a2f2a615c7ed0f6a1ecc6c08c2b2d723652615d42f1b4d09165ee87a1179609145d04bf9b3fe52ea468c1090aad206e9d99476848b00941228bcd0ee64d245e2856b17f21e8c3bb87ff2a461b1436886cf0e0e1cb435385e329be335c40d8c091c3e336c33f8c2a90371b943e88629089614cca3b881b11a2240cae294db043619fc155993f1939335e3b995230ad6335c71f8ce9120633b633f893930c1335e9a4952319ae38fc33f94da99af4d247004bf9979a1e8c3d087890ee62fe444180251cd2398c676870f06320f446eb8411342a222c72993ac97f315ac3d0877330d2648440195230ffe0f8c3838bf919ae3434a578df51d3236cc147939499af335c1e88ccc8ed71dac39a4cd799ae34f61e88b6c99af1b74a1389392726630c1e88d6697f33a741e88df08ad71e8c5db87a30ad62e6a594c19f2ad915ae5fc895b261215ac6e387a316521fbc5ab4bf9b4325eac3d18b7d17bb1ddca5e456bb43215ac3d1872917ba2fe4bd5877519ae63bc5be4cd787ba2c3a5fcc7a30ad6371c5ee8961120a2fe439487732d72335c5d385f90b31335e3c4877919ae16f4acc8d9c99af566460f4bf99b8e2f744ad9309053e1ea43bc8bf90e2e4e7c1f183c297f31e8c5c64bdd9b8e1ea43d18bf919ae1c5c69e895b26122f749cf4d3db4321e8c3bb97ab297a35c25fcda191b8e15ac3d190bb1b1e34f44b0896f2f5650246b8888517f134f62de87730e52157c3d487890eee24142cc80c10f8e17e4523867d17f219dc33a931904aa34f285dcdc70f5268642b587a30f121ddcabe97192b5235c42dd867d2df65eaa6e3c56b1b8e37a601295229bb7127c14086b09aff53b46bf4d8f9bb619546c74d9d81822fb22e2c3c1217515ae2e29a190f461ddc2b587a92b4a25b440c97ab1b39371e3d18bba8ad71e8c2b58bba9b470f445b54d9da97a2df26bfd65d06d9358636888068ad71fa4012856a999353ccbd54c2b8186426a2b5c7a3176615ac3b993490b8a1e8c3ff94130d9e1a9c0d382d50f461e243bb8c2b1b3a35fc34280c30bc632dea6f909a98570e6486c8bb48ad71dcc2e287a30f1232dc2b58bed07324364a098c2a8ad717143b987a3343232dc38a82d50fa21e24c9094130d4e37a418c86df0d0a497c9d6933d0bce15ac90e4cb79b3630a432a992116d917163d185c5196e195458f4a1189521ab2400c6f5268917166648a110f461de42e294e11b45171650887730e5a009440043218f56629c19086870b8a1f1a664c7a3142233243b98da30e5a338e01287fe9993103c5dd4a119422338c6644cf18bda4c8a671c3e334321e8c3c48bb316ae4f741cc83dd12de25b45878905103262d4b0997ab0cfa2ed45be8723064a677a664ca110f461de46648ce329c22daa671da190f46338c4b6881907ae5eac3ba8cf116fa2c3cc6593ff2d2e2e9c5da9849171933c63d18bb299c74f745d94cc994221de4a708cc899af371c32a8d7e97f32fe432a8bec99931e8c5eec3eb07e23582508c7a319f61ddc3d19a19343a284450787890ee652f466b86eb0bce5eac9f0896307c6248c66485bb0b7a33c42d985af08c224bc3428cfd343e2f746715a1f8a8a1c8410b931108e2025c09181e3034a549c0194cc98eee6874a5e8cd72f56258448289631246179c3c486eb27c20f8c3d497250f9633f46648ce30a8a12f4390852508c2546c1bd8cb6999328445078bdd8bf62f7435b8cc90caa32dad0ed42f12da2064bd594bd19ad686e1e88d60ae4b1eac36f86852e4937a66f486551b3953e636f829129f21f62cd8c3f13361629e1488685049221ecc535a198f421e8c5dc5a0d8c224042c90c4111005396e4b8896f12322414d064dbb8dba1a2c72d49f998ce27e464089f7319631a4ccd4d719b7619546b8560f8f52583ca0a4da39b4619546f64e5b8e6e648449c8573120a5c3272bce551cc61a0472d4e539ca6395ad0bc90730c168562f29a0eb4272414c5a8d8cb4232c94c818b52b41f1ddc3b985db0d9e201ac57c7e9004915ae2f286850f561c2439b96ef1272240c482856b293a320c1bc8d71315e363a747c6850cfe3a3a156c2ad09b568363d4949cb4171cac29254c9812e) (q (ReplayFast.packedGroup 6 0x2a0e089856b0f421e245418e2117af1a04c5a4a83a9ba2f0233ac971123225bc541863d1356044c0e987d30ad618a43d087730e3a6634649867517fe302c61386e708965714b5c821b182a1fac1568bd68ceb044c0e989ab150625c448c871d0ee625bccc68c930eee18f42b587a31932112ca6d867d290e19d44bd8ceb257e4b1430492b90b661f1493a8cf184f257da675c7730226074c4b7998d13561e846cb4c938eee15ac3d087890eea1bd42a685ed319612dc67898ef2e121ba46494c99935632063d08d7897ff1dcc08981d312de663438e890511221ddc4d587a90f461e843c4877508122ffcacf8399316a16ec33e94870cea09044bd838d028a32042d98e1499031bd42f698ef19312ffe3b9811303a625bc38e889112e2246431e856b0f46112ca6d95c50cfa086ca43867512f6090433e84090f521fa494c9167258a106c30886090606474495c908303621f141c64a839356333408981d30f521fa42b587a30f421dcc5ff8a8307ee37043f8844b12e22464a6e94db1bde19f438e867512f6106494c4a838bda2a0a618c9ab0226074c2b587a119d61c644b7890512e2236448c863d1356044c0e987a90ad61e843c48773186237ac6d996ed1866390c62587cb095e030c73e85bb0a2a11846864c318e32241c48c8d770dba1a2cb078737062e18fc1c783131902086c1b682c92ada0a646184db392e224644b78deb29ba3a54b5c87270b3239f2675c96f120a25c448c8d090d1637ac6418cdd319633e2617c5c52a612a0e4d58ccd0f422ffc08981d30f5215ac3bb87732636632c6e68de30e2e641c2de855b12b225bccc68dee8c7b26ac66687a116e61e8408981d3135615ac4fc863d178e112c26285e50fd21e8c4e38afb16be272c20495a32ae625c4cda891926020654a6e94db19424f1c5e0867d25324ddc20d463d8ad6044c0e989f9135633343d08d770c7a2ffc6b48dc1319655cc6f149f99cb6505231ec5e51356044c0e987a90ad618a43d0878913f21ba46178c0b1af22a0c54084092b4655cc4b8896f1c2a24644829301032a18f425693c70cfa1a049868e2126ee3372617c5e50226074c2a686f50ad61ba415489ab0f521e843c487770eea4c6cc6584b719e24d1427a8ceb08921fb44b889192e124c0c38e8681185e36a26bbcc3316b63894ab998cb1cf927e62f289ab13f2074a640cc8118ce632cccd49f98fd2044c3d087790eea63b4a9c89f908360f043919355150635dc64049f9aa62549c4fc49ab999a044c0e987a90fd215ac3c487790eea1b946d98df10bce37d44b8896f1cb62464482863d07ba19f47008e132b3e16f42b986410436387ca9c8e23072e632c25b8ba913564c7c5864e23872e1fac5834e1f8f461dcc5b684191ae21c74cf386749c272d6c5a6877931da54e44cc8b4f16066764a984e0187ee0fc420e8dad18962faa6facdbf0fe137c63c4856b02261ea43728dc7ab0e36fe1fb83f115cd36ce37287a90d0250bc4b8896f12da246448288190c7a54d26d6d8cb15d5367623885249aef1bdc2e249ab963e26ac4d7990907ba2eac586871d31fe54c26b8cdbd3196377a686c7770ee616ba66dc4bd2c01335e1c58b5e999b0f44089838b193b1e845af41d38226074c1c58b5283a7074c5b34c31b126253a0e9c7a103a6306c64e896f112224146c687a118360fdc08987a90ad61e243bb877331f2567c1cc98b51cca16ec414867d1cbe521c120838d028a16cc72741d382261ea42b587890dca074c6189587197b0fc45f441d395de15ac0898c9d07ee25c448c85e50f12074c26289a513520f74c7092ff16162e7ca9886f70fd6171438e821b337a2e7264ed51f0225074e1fb8b790bca044c3d487f112de24143bb9323031a12dc2b581130f521e243ba931b07ba63845c48b0b173e4c7c9d1850f0e3a074c5ce842b105130c608987a90ad61e243728c2b87ee561a604c7a9282a578cb864ab787a22d9a548c3f1122129fe1e88b7094cf32f41fe8ccc855b234c25782ad19111b0636082ac91eb0404b18481387e24f745b6411390262dc408988f5193a2e842f38c9d0ad654d44ad93090dca1e243bc8a6715f20fdc9f9940927c22e4c5d696b9177d299eacc8b2f0fde2d7247acbdd1705044e0898bcc8fd70a643f5481b81de5152186c3130619204e1e88c9c8fd71bdcc9f956c8227044c346c7730c5b2034a0945bf8d5a1d822cfc0f3303d160e25e931903c65802122c8771131082647a859e82272e843bb94bd1036327412287890ef2044c10485831c0216fc1f183f718265c4c6e583fd1b0116fe2f3870b2a6e36022c1c245022615ac64e86e50f121ddc98d96b90bca160c9f08bbe8b0715ac64e877726361794a9a89631232044cb5c84bd0412161c615824507c61fac2c1872f0b7e18b433f94db14fe100c6b8462d96da0ff46d345bf8f461e843ba829f2a6254422c1c56b2a6a256c984870b0f12160c68187ef1b4d160ea9a89631246246433f93bb275a536c16d8cda8413206c2b58c9d0dca09143c48e411c465ae42f38e9327c20fc46d64113903615ac64e8c2b048a1f4c3c48777022639ec7208e230f6617e42ad84bd0bce30c4aad85e3033e37c41a08dac8227206c64e82450ad61e243bb87731812179cbd5896312b6246498494db0cfa19fc0898ab9156e38d473b84bd0e4e) (ReplayFast.packedGroup 6 0x1ddc08985fd297a17d438b87a90ad618a43d087890332178c2ee86c9095a1b3c2f2819d07160fac9cf89711232234c6bc83210dce112ccdc996729b6618c6d78cbf18ce19f429899c2833b1ddc0cc85e30dae1e843bc83c916e506663d0819f16e6044c0e985f50f420e2c6cb81130f521c5c1f5939f12de24144b889190716067c3bb85fd297a1f4c2b586290f42251464086e7095e5714c64890d04360a2418f819d0332044c3d487a114a62a0c65f420b8f421ddc10582930b0616640cf8bdd1c2a380c6e096b907d625147104599a632178c25b8e028b070f443bb94bd0d810a4e10581130bfa074c3d4856b0f121b9c22583a105265eac4b1895b12324c24a6e94db2b8a569433e86910d2600e42cc81d507a2160a2ccc7792b32143a2c1cd5f16d90e8622587a90e161a2c4c694b1122624649848951273e108c3e4429384161e843bb859905260f8c1d09319033e51a21d0ca93152a1adc6e642938ad617f408987a10ef2081c14983a115262a54b878dcc874317f42b5844b0f461e843bb87732632160c1d0819f0b7616cc6f145998bfa15ac225820b02261e8c3d087770ee60e2c1f58207052616642c183a10b7616cc6cb459982260e2c2cc43a1897a4c6498d87212c0215140f3852512f64a6c3049296852739f472196b91d29082e08985fd0ad616f41d083eb10c6082c5f98292841715ac08985fd0b7a0e841f5886304161ddca5e87a110363892431c7a917d1206e1e883a184161ddc08985fd297a1ea42b587a10f120e8440d819f2632380c52a8dfe9037370452a8dbc874316f45f996f31c865c146f9420b8eee044c2fe94bd0ab616f42b587a107421b042258bf3041623a46c187a10eee4c640cf8d688d832ddc3bb9319033e2d8a1d0c3d107d6044c1c587310eee52f43d08d7905271ddc08985fd0ab616f43d4856b0f421e24373844b041653042be86910d2623b447388ef1232234c98488e312a657149cf98b9189600e435d83a109b6206c26a420b8bca4c6c5ca420784164f72044c8d312321b94314844b095e218ca6d95c509b6081c36086930112087c43a8292984f5eaca5e8b62863f0c7c5b6492f8d0224ba604d38127f52516089856b0d021ea43c487770ee625125ffc5bd17e7112cbd595132a7d2fa6c62970c97af1a04b784a838f121de43bb877332d6341ca8c4a558dca1ea4385868b14aa54d46dd841f31c1295638587a912c625844ad8907120a4c2439b87c90846209a528cdeb13cf520cbd541d5af56256c9848961120a22444b188d30bce1ea41f8839901824e7c62585c70d761c5c26a84db0bfe03bc0ea49aba6121fba3b7c68b18a917f63b785fd0ad619d408987a90eee4c6c2f2953512b64c24ad28b248edf2e2433a81d30bf617d43bc83d115de2d9cb2c8b988bfb1dbc57785fd03a617ec5c445fd8cea0f442fe4945abde4f74230896f0b5e2414a8b45fd8e5e19d43b785fd0ad61b9408987a90f121ddc98d9319097a1794a9a960b27c2258444889450a56025c2fe8b9d03a612f4397852b009e1494a94847313562fdc2fc8dd09357044c0e987a90f121dcc4d58399316a030433e8677048209541c6986f0b1e2a5a4d5c1d317d217e46c34945822619d43b785fd0ad61ddc98d85e52a6a256c98488270a8a2e7a46dc39916a51dbe33a87792b322ada33ac7a11745199639085248bfb0fdc65e41d397ba074a2ccc7a11b050c7e1c58da884175284a6e41d383a6082c64e41d38ad60f4418f81d32a6a0e145b341d384160c7c08983d103a61ea43b9896112b64c24a0a942f0fda56945b687070bfa5ae43328cc50b32331a332d4390a8a35922fec7171ab50c7e08981d30f521de43bb87732b32067c98c831f12c2256c984942f0fda1fc4ad287070e2e0f8c6728cdf2e261664670431f833e15ac3bb863d2a69082e089831f0ad6082c1c581d316ce067c2fe956d07ba279a2fec19f0bfa256c9848a908bfb54d42f298ed25fd0c7e10581130716074c3d4856b0f421e243bc87731bb20fc41cc95bd31b625bc7328905316a20a433e8e5f290e0904acc819f19de55b44a28c8c8417082c089838b0f5215ac3d087890eee1dcc18f8dc128d20e64acf95bd0dce112cca7951d0b7616f44b7960d1be62db46f188910cfa17f4a43431f83a61de43bb819f2e55082e08981d30f5215ac3c487770dca0c7c0cf820b0c7b17942ee431f87161ea43c483f1070a561a105c3f12b0d074e31e89ab199a044c0e9856b0f421e243b98675063e082c541896f18621ca42cc8bc7064325c448c8deb12de2414c7c8d97319635e218fcdf3282a1a2c60486652c1e25c44b785bd0ede24644758de318d6632c6e0420b8f4619d435389ab199a044c3f4856b0f4220441058df30d164be2105c6751356044c2b587a10f122a0c4b78c31120a082c5eb98f91d29082e16a8a8312de24144b88907124626ac0e981130ad61e843c48b5b14aa29446d486dd0e161a2c60486652c1e4ef446d94d70e6e171c105831f064119d633a8a839356044c3d487f10f420fdc1f88bf28ceb18f44d5811303a615ac3d0878912e225bc48c88eb120a19d45418bff184e1a044148c8332a9309e7108e790dea15342f684b70b7a156ca2e84f497ff112ca6e90191cf12a0e33a896f120a25c448c811303a626ac2b587a131962a0c64c94dd1b51))) (q (ReplayFast.packedGroup 6 0x1dcc2fe820b0f461fac6718707128a1a2c9d68dbb07a21eac5b647eb8f4626b40ce9723041617f44a985c7022615ac3d087890eee2634537870f0fd652c41cc94bd1af11e8e2fe89ad033a5c8c4a985c702261e843d1831913191e8e10585fd135a06744a985c7022615ac18c89448417067410585c68bfb279c2fe856b2a6a25844828963120e1f440ce89ad2e46254c2e3808902261e8c3c48773004a338cc80952328f61b143838b5b316a1afc1ee8e3d192e43541cb45fd833a26b4b918953022615ac3d187a10f121dcc4d49523324217f45ad8e9532b262d4a7e98d28bfb1e84089819d135a548c3d197230d4e1dcc3ff86cf28f6254c16a85c70ad61ddc34585fd17be52f44744a7187321faa537c7ab0f5e36a24f3c5c7011200942f2819d2e2e26b63b9819d0c5a2eac2b581130b8e26b452889530eee640ca5e8d6e935b171c04480250f42044cb048d9712a615ac3c483990fd626b473e49b7a0f644dc0d891c4935b1dcca09819c8fd71b7434587ea92a706744d48773282626a44a985c7033a044c3b989ad19ea364c9e986551bbd26b60ce85c7022615ac3d08777298a3424a918d010d020c7ca5e8cd89353171c0448024931b36bc32a8df292a71e8404485c7004a254c0ce81130ad61ddc3b9898d13431cb43ff498d997e653ca5e8cdc92a7171c0ce8089022615ac3bb877314a20094a5e87ff0e5a2c824a2d72307a235c45b68681063d24be025945a91db1c9467148e9981633740618cb7261d17f60ce87732692171c2b587a30f421ddc71b9723297a17f435399ef1c0521d638f941690370f7463646758bca4c6a2e3c5c707a219d22e3c5c716cd1fae18c870f2ddd1da63d684630e262f5a2e3c7a10ed21dcc0ce85c70c5a39923b7c3c126591da62e3819d0eea0f744d489a516162e7c37b82990e3e4d542e245c78ee61e840ce9591022615ac34586dd0f121da42e38cee8ed3044c3b9819d2b2268442b545c79a36684c49c419d833a171a360c70d0edd1aee38e94fe8c7b1bdcc5845fd8f4625ec6898d0c854f084415345858f565aaa26ac6f50a9a0a4e25b85ed09e9067604487a1052636dc3bb94bd01122e1c0ce856b063f279ca6d4293833a02242b587a10eee0c7c4a8894b12322064a6d94bd05250c7e089819d0f1262d2149c2931c510676089856b0d1602240ce84d517ba389c3408e971cce19f45ff8e7f2b520c7c722419d8ad6044c34080891786171c0ce84d517ba06642b5867d0112044c18f8bff0bfa56a42c245fd9b9e19546c2419d89aa2f740cc819d0eee4c64044831f172d06763bb84d517ba06642f3856b08961e8c3b9867d290e1b9404481130f1206840cf819d26ca35fcbd58bff12c223ac482958f0ed216ec2d98bb0833b1dcc38e855f0eea1bdc9af819d2dc5171e0448ba48b8b30bcab645998f5a54022c2cde50caa36622c1c0fb05ee495226ac0890f422f3a190c1d930a50c7e2f3856b098a0224089953517be258c48c95c504360f441ee8b1916ea1fac5e441998112075470581130332370c32a8d7a852731bca9a420b8e4a02243b98ce283ab1dcc392808919c606646dc83d10332044c3d08e091b8219546bc41998f4206647048773011238a43928ce31c51066604487730332082c392855f0112082c2f281130ad61dcc67181d5341d082e6378e0a833306640448b868333082c3b987250abe044c2b5888b081e0a4c0cc81130f5a16f4044856b0f121dcca9a8961120a0304b868d75004a504a0ccca7119aa35bcc8183dd1c22066463e429384161c9404480252815082e3b987250abe044c2b5888b03ab29bc2078cd31ada640c1ee8e0718f6066637b85c52ad9022604483f70331074e2f2931b16ed06660ea81990ad61b943bb94bd0f12082c0e9931b0bca4f845bf41d3841607540e98777011252f42fd85f91bf225146fe420b83aa074c3bb8089297a17ec5bb81d503a61ddc04494bd0bf25ae45bd41d5822606642b586e50bfa074c04485fb0bf21ea43c4844b0bce5eac528896312c2256c48c88d311d6241498494db2b8a537434886930072082c0ea8293273e1aec26d84d501de51544db96b913590a4e1fb808883ab1e2408987a90bfa06642b5844b0bce5eac4b088eb120a082c4b189192b8a536c349869112b64c244698a510dca074c04485fb03aa00e426d84d501de2684a2a420b8b8e1f2c0b6858483ab1aec1fb939e833b08a43f541998f42074c04485fb0ad6044c2fe819907ee081c2fc8b9517825ae45d7419983a61ddc04494bd0bf617e43d08e031c2a5ae47108945081235e2044c0890f42066457d408987a21ddca5e81130f5215ac3bb81d30bfa0664044819d2a6a256c98495a512c224144b1892312321e2452a86e50416112ca6e94db2b8a1a44349803903aa2ffc5f7819917d65ae45f3420b8332044c2fe856b17b23004603872f097a15142928461125e3014a948c030c022f920cec5e50bce176c25b84bd180102260cc85fd03a61ddc2fa94bd0112179c6d68c0281131ddc08985fd297a1c5c0cc87a90fa615ac1a9953512c6256c98495a5273e02241f88be48333044c2fe81d30f521f4c2b587a106a61de43bb820b0e2e17d4a5e819907a206744b1895b261256949cf83f1052602246ac959919610a4e2f283852d8266d20ced535184e067c31e419983a6) (q (ReplayFast.packedGroup 6 0x1b1c36a97810d9a020c19698911ab20b2a52dca5b0d9a1b4c36a87830d8e2b3401f85c707860f244e79432959b5dd431a862f04723e7c6a18f8494b71e0c31786350eea5d6411c95fe9447296c5668247144533366698bc8993336cc666827f1f3a0d948428c992cc635c26d9c6350c5e333413f82392eb25dd44088fa69a871e0c3ba83751e763bdc2bb8d429b5f0a0cc9e4ccd999a36b60128ba499d733ac7984ccdaeea18bc7d38f871e7a18ec6668e8c9b53065c0cd93b69b330c2c20d4d878c5e18c425494ea97c333041f78be0943f1b543c186350c66287c6608a2307ca33449d783ca9aff12ac6bc4c93850e324a6bcc285152535de3178635197135d675a84cf1ef935c6b978efa9adb3bf476481b11e2135a678d83591e41357e039806f065d356e36686c70eb618643ae4d5980821b5436382cf045e040c0414d138c6218cc2d3847c9a1b05e41004d099cc21a047354cebae7e3c6a673c0d10a55338e79e8f7106ba3bea66ec62f0c6201ec03c86aa99ab1c243c993ac99a718c4666868b0cfe3a6a666c62f0c623a247484cc78e663d8a65ecf512eed32e613e8238996f140406e4cb182465e4264ec5a70a4932660129084992f0cf41c44c9389522a4a640c6cb0da21d6a63fc105042531f6253945098f71b14c4b4c6b8f1e32e250ac315063a2852252c4a53075319e375878b0d0a5cb4a5d4c5580d201b42e94c318a7e149a617d08d0a1a4b2a613c78b2e49302e33e9912980f4b8c96b850921312fee39584b30a5d14a63908055009e12cc2944b1b8e2e67da2afc7250f7a157a56bc49d094e1492568c78b0dbe1c2c3d48ad1083a107cb774ad18f161b7c38587a9104e63644b884292d692ac6c78933531e90dae24e836b0b4e00bc23c4a9f84f2095a2acc28b287910163da83f129150e5e2028b6f072e2ac42ac8ad71cfa2b3c56885f9153e30ca56bcb1b033e2b5a58dc5ef12b92b5e57b85f91755156674f85591ccd2ac65e48ab10bf62f1c2b0948517212ac655885ef2d822bda558cc33159e2b4454fc19f2d790e5e2028bc9153e2ac41cb4ad380a201542dc4ab196b61024aae85fb31962e445cf8b812d72665c37593e117790e5e1cb8af6953f0e5c2028bab179217e457b4a1987e22d6a35ac27d34010e5e5b78405072e2b5c0cf8ad32d790e5e5b78397033e07cc4de86b6872f2dbc0cf83e3081a5bfc4ae85e5153e1e541cb87b30ab61ad419d83c9053231fc3ec895b261255ec50a8a190edd0e5e558896d10325eac1cb4ab1833e2c6c9cf957b0e2e2ac258dc7a917892ac667a931119cd2a7e54f8a9d2d79243e3819420880b1014487841116dd243e5b78405121e673c5ad87e915622c6c098991d2d7e179455a8bc52aba00945fd86eb1c0d2c6e55884bd0e560f0458d877d0ef64c6c36c85e50db62f1c5e28b5b2aba2fee1cc87d912c224145d58c4b173d2c6e3f48c0526912ad60128e6495631cac207856128f61efc98e93110c1218340d085b32d52085a487c90f339e2f1a487c90f15ed2a2e9db80890f0e159cb908032921f10145c885f70fd2243c54587bf261e1b3c60287fe95172e442fb8ab1156a5af2487cbab081e537c1df8b5b0fd22f141cc8c050f7e502c36696a701120e9c83d83db01862c6a202cc0b17f6101492298af173d10164458a8b0a02301c2fb8ab1156a39d4a038c272986200c40294df19ea2d6c3b9877d0d8a2f141238405018652f482d8e111c96097448793d11cdd309e3f480251c95301e60c98af2b052a3e9fc94f49517301c5478a8b280e38cc6088c272986339c5ad93eb07e66602613c7e9004a38aa603c7e90e562014602c025173d2fee60587e917f6301c6ef85f71b921cac6028804980f1efc6034c0b98022dba603c7e9100630160128dd49803067cb74906097df02cc05c86f701252496285962a912b05a4b10481d80aa609a35ec71b06820f943dd824712a6249440e88950d792fa638087e697cf4c3c367954897cb0794b2f46bda7324e42176d3790b610b9e17686bd05cd2f6638082992baa1f9a5ebc1ab20fd2c8624d847c92a71edc4a949d381121b4c26189d2940f281c2f141d58ace15a436481d4952b03ec19b4a938c6218bc35649ab9356256a541d7ab29065712537c3fd2e61279e1408238935b0d3c15183ca93530224b62495981120dd41b8827f2a9d254e389938c928b0504b9b93d491db1014a4c48e9a6124e8246bd56d06925634bb694d88f47241cb6147a1812200ca346c21b2b89195ea8d88d70a29171e8318b748b8b0224020803f06e515ae04495d2841702241b7979d06e9075626184b70cad074e9b2819d8cf6376c33b419981120d24ae985c482271ef43928d3532ca19da044c089033a1dcc08989a92691044e5ee81d30226171c10585bd0f5a06742b587a10ee60754b798bf30331074e08985c7041616f43d6819d0ad61e843c487730c5a074cb798bf30f45074e0ce87730c5a044c2e3820b0b7a1e843c487771bfa380c6ff81d32e4906663168e42811315ac08985c7041616f4044878917e61da40ce8777297a07545bf4089833a1a343c4856b0226171c10585bd0ed214040ce80890f421ddc3b988e917be52f40cc48e98b7a23b43d141998f42066471047eb8e2625623d1ce950ed2390a2fec4b33381082e0ce89ad0b8e0224089856b0f12) (ReplayFast.packedGroup 6 0x1ba67c38f43049e3d54132804b006e18c49a18f851bda205c41080f10dd1205e0b586e98c323c92127c3e30ef61b341278807076d093e7c3828307c605ec7a1804b10fa00dc318893f1bde3e141d2966304d23dfc0b7882101c21ba47be87571b5e0cdc40b95311ef6198412783fd16d9205e36a86310c66126cbf0847b317a055a374c0f301de03a47928eb51daa07749a3469181de208231cc0f303f5189e7c18f730ef61b347c38f430da61e0436a862f0c624d0c1b497871efa127c2558f5506123dec29285af1efe0b6c2c6850719c10c6e13282691eaa350c7c242ad8b0e18c4319858f0b2a3dfcd038f7a848b069c1228ed501f60be4be48f17035209269a88f24848b072c7c1400d9de236ec7a187830c621dd41c7800d112e091c79b837306ba2d0a050c00d020a02841bf8f0302f2092410040a1848a350c7c28f870f8a0282124c1df03ba3dcc63c8ed4848b09241568f85048a3cdc1c787830c5e18c43ba8da71b3e287c1958c65043a0dbc68f42458492189c79b8205020a003416a8267065e0aa4122835302860c6a122c3a3048a087a18dcf37071e1e0c3ba831a8c4f3cdc1c787830eea05fc18dcef106e60d7468f42ad820a003416a82851f0e1d4c19b4249801a0b54133804b0c5e18d413e95df2c363ad41a983a311323e1c01a8105066e1d4c3ab8f7d2ede03bca0e400d9f0e00340b881751e4a028630b8f7e801b0c6c050863904ce012c3178635055a35dcaef82a91d6a00d4410881728ca21ec124800d01490ab60258f372ee20814a7240a18c720ab401f826700961b4c36a862f0c6a0dfc1bd8f031ee6014408d956f276e37940d381e903ca02847928ed51e2e577c0b886272f3e5dc4aac46398c5e18c42418f871b6e3e14bb7861319a5189e07280eb1daa3ad40f482f9011e038406b43818d023e12156cdcd1e4a0e3c44b869106fe3c0c1c083791de23cdc1ae820502da5da4133824100963a84313831b07323e1c6f78821104a205c032945b10e6238443d88e5055232641258ccd0dd23e14330867f0c723dec6f8849b093a3df47bf85cd2c2a60fc29e855b004a15d415687709be318c4319847d1a26161cc1f8f7e9bdf18bc31884831bda36dc7c24ded8906334c2458de39a263dea6e6c38f112e1a441bd8f7306fe3c0c0829750912f1e0c3ba83712c351a46778816d2ed2099c120804b1e6e08141ae824910fa21ec439889719320e8c18d8d43102e1a447c24d438c5e18c4bc38f868637099c0708dcd1e6e08146e18f5508560c6c792887b1a860924781837b02f25d3c7b94dc381e203d46e14ddb8c323e1a18dc8710636225c6e68f3700ba099c2158f251bb63b540718eb51bc65acc0138de507460d4c1ae95071de137961bf837b1e063dcc0bc81df02ad378e15483592bc1376e2158f2501c2376c20e8f729bb71e040f082f9271e53d498c431b863637366e68dcf88523d526e6c62f0c6a577c75a842b01de370e7928f870c323df218dc24107320e7479b8c992bc20aa418d8f551b863df40778eb51b9203a476a4dc9811e5aca6e1c62f0c6262ac7c286810d163e1c3ab8da49b6f0a143a986aa9b5335dc6a6c2a90149350e133837f049134c61f88cae98f318c431a82d505ca097c7a14be181ca03c47684a1f8d0219fc5e245c59a9a06a40d58ec6876f17145b08a1f076e31e41f28d3107b637da50fc5c507c61b543c183c2876f2d842e283ed076e17141f18a1f17c10ede63c85c507c61b3436a8631076e4d041848d77064a20446a143b7876e1e0c3ba836e98f35d646d48b610b8a0f8c1db86d50f0618bc31a83c31bda31e41f68cd11b8608f46db8d309b871b3436a87830eea63341b78d77061117162e28b609b832a8c5554ccd8ea633326a1c62f0c621a9c6a14dbb8c6218d413b825a9b7336ec7904db381f261626a6ceff037a3b2a66ec03f0c6a18cc04b811d0065333666e8d4c962318c431a827b04b517162e28b112eb24ca2588cb11179d17164e787831b7236cc36a85c5079233346dec7d70b8d33363c186d51b6636e42e283c90c621dd41db836f26821b346d48cd11bee5d646bb8cbd06160c240f084188b8b33342e28da9b3ae5d6483145c5876e1e0c2e286d51b7a33441e18da9083536f61db87830b8a1dd41b8811d276e025c318836f26821b3436a830b1aee5d645e74dbbaad63c72666c3b70f0617143ba8371023a4edc04b8aa30c620dbc9a0821b0d9a1b5431783dd16662eec58c830b0dca18f41898bc9199a1c2498298fa9b7318c45e14db78722087479a4db3955618c431a82d504be0edc6d98f3f1e82106c0ed842b1e3936ce31882471785356e5e68d5996c267545ba4d099a123c9a6a1cccd1f4d0ede1db95fb2e39342678e86611e61296e52d8fa699a7124424b8f7e99333cdcbd68f42959b18c431a96d094473ad475d85771d490ede1db8a23004a2b32511ca23076e3264bba86cd0d8e1d6cbaf81811ae22b3631786311a123962511cc992eea1b3436987810d8e288ca3c87589447062436686c71445296e7a686611f1d0ede64c97750d9a1b1c7d383b70312288ebaf86130eb90ede51195e9076d288e64c977505063d7c2168d5b1e610edebba8f851f3e326452d86310c6a096cbba8f49076e288c0c08ef70aee2e92511cacd07490ede36686d50c62013c1db8a22959b)))) (q (q (ReplayFast.packedGroup 6 0x2f478b8111002a3da40b686e90266212443b812f112e3cdc18d82251da90c6e3188635084a3e1c7b98757125a0be41988f4305525782112c0071e4a02f478b86e901ca06acb6b4007802a3da40b68007014236ec7a14007918a3cdc05e8f17022200547b4816d0dd204cc42488331eaa001c75a82b3102d001e08386cd000e629427580b0800f3d544628f37017a3c5c08880151ed205b43748133109221dc422831b0c620aa411295e129d23d0c0038b430d062c447c24683802a3da40b680370d06370c41048c5802a3da409788971b9d205e04380ed01491ba600a835b1ed102f600a8f69025e1ba4792881706a60d7479b88972e66186405e4817802a04bc3c18775118a0dcc40b8f69123a003459a491d9e6e3ad436a86c71eaa0b341598b00918b1ba479288171d6a231400a8f69063605b401b862f0c6218d448e9733047a0ddc7c282a91e865904025882116861a0c5a0491d802a1e0c097877506e1205e00a812f0f061dd41b88816918b00547b4816d01da038c7aa8ed5014207647a182f70fb9205e3748f2531023e0459e857511891ba600a842b1ed10c6e317863104c209cc1378f851eaa1d5425486aa817b1b343638f850eb6518200ac0151eaa02f418d46278a02119205ecddb0179098e6ed8f24802b189c00a8845025e1e0c31786350eea098c75a803d0122577c79b837506be205c792816b0266043408793b700a23c0a131c0bd002a519448e82631daa021437480a484c7098c3138015108a013c04b8c651e4a05ac099810d021e4edc7818c7980e2078c0ab4c65830a07648d8491d84c602f40848627002a21143bd878100ba03ac07181331e4a3b54086810f030a076404b8f0301b2056430a851d0b5d098e05e81090c4e098c07580e31e4a524476a426386a63e7479b80bd1b0e3e14136801528ca2474052800b1f06098ca114aff85f25f22131c263002a211401b8161031205ec0c281351efe334c7818f25055a06d457f983e923b02f4374c2a90dd1231630a8f7e902f0614a1146e98506042419c87571f0d189e78b86e90c4d098e02582628dd302f400a88450c2a183c7bf95fd1f01189e78b8111002a2114792816b3045098e5668f42817b02f47aa8263063710b479242638da61e042ed824f8c223e1a122c0ff030a34ba067c0f926a102f600a8873159a3d0c12480bd28ca00dc0678ed5049e3ad404282451e4a0c6cc1b80a51aea0aa47c08d7718fe3cdc16a82630612069c0ef860b31323c0c7bf989b10790c6e1228f25019e3b541278eb5010a00544398acd1e860924a3286cd0daa0c446a68c7e848b033c76a824f1d6a021400a8873159a3d0c124804b017a519401b816b1b523cdc131882510d607ec0db8f73034e09140d58f0329de3c5a127c6350c5e577c79b8283159a3d0c00a8873108a04bc3c1877506ea0d7cbc482a92d66024478b81110266058c48e8f02819f00544398acd1e860924422804f049e3cdc0678f2502d60c6c01e808f276e04342b2c35f02650c6e5668f43002a21cc124824f1e6e0c6c75a424f809e0a0c00a94650c5e18d40208f9d0472577c1a982a91d6a5904bbf81631e2e32c478140cf81f60a0c00a8873159a3d0c12480bd1e6e0814131824f065e576c7b980cf06110c6e15b9788819f00dc0ec81dd019e3c5c781811102c60e1cb474309830a46c2127cf431e6e098c102818505060aa4a29821e84933df4317863501ea03a40778f551daa3ad4aef8dc91e6e0aa4bc440bd89060c2200acacd10a200dc7a1804b049e3c0c0b1831b0c4e208400a85651ef9005600a8f43049e3c0c0b1831b006e012c428862710420384087824905aa038442888c5094e126c2548f7f1ef63e14bde85910cc2069c05e846b196e3b5200acf43049e3c0c0b1831b006e012c4288627104203842b280151ef9159607a80f31eaa3c94141954e802b214412786271e063d0c43e88c50492129c24d84a91efe3dec7c285912d02198400a846884933d0c1278f0302c60c6c01b804b10a2189c410810f0ef61e0c31887750aca3dfcb9d94ad1ef65944bde8387034e3dcc1228f5501e209222b2cf43049e3c0c0b1831b006e012c42886271042159408781631266053c1c38f73048a3d5407886151e49189e78186310c66120c1848c931f0a122c7bd847b08fa14742c38f831daa072c49943098c5e18c41844565855a3e0a127c24f05b63d52127c24f1ee605ec7a1804b006e1b3436a86310c660c4c1328627061607a40ae8157004e1ba42b2807b019a03e407e847b1e4a3df47bd816b2e8515960bd824f1ee61b5436683130c4e0c2c0f4815d02ae009c3748f4304ca012c01b862f0c621594792816b102d15960bd824f1ee61b5436683130c4e0c2c0f48157004e03640ae86e91e86099402580370ef631947bf856502de147441084931ef9319636686d30c2a3272374c77b01c203d407880d91efa3c9428e86150ac9189e1278f730c4e038407680f101ce3ad47928ed5011e077c06b46279e860994313824f1ee63d0c02580370c5e18c437488179042120c6f683691f091ba60bd816b2e9e3c92313c17b00f20eb2184c3692edd0b6e14195f6849f05ec7a1824f05b65d7c7aa424f87c61dec36686d50d8e093c7aa83090dd23df440b88070c4e0edc3ae887b87e232ea40bc62f0c621cc439986a71f09) (q (ReplayFast.packedGroup 6 0x3843c086d50f063c641e4812d076e08f47ba43b7850a00f43bd87810c6218cc17c8b11301a4d340c185b2849f03cc12680050c6a2f8431795df1e72088431d8f951642098c7a28205009e00f404793b7021a017402f80e10ef61b543c1863110e221dc424824f1e0e59e443f837f1eea3dac17c893f2f92036c9a483c92c21093e01e824e844303cc31a8be10c5e577c1268f391642098c7a28205009e00f404793b7021a01741db8f75044221c443b884910fe3c1c127c24f0aca3bca43fc05d00be03841c396788443081402f822105525aca1dbcbe1076e0a0c07986350c5e577c1268f391642098c7a28205009e00f404793b7021a017402f80e10f021e0c17c8cbb2bb65f2406b8b111e0e04b415481a726d608847c9849d10e23e44427858f02990ede12680f3193909365f08dbb01ca33341268cdd1dae00145f085b51dc218d431795df1d9a18ec7678661076e1a6614186350c5e577c3c187752bfd0ede76d8ee10c5e18c476987c51d0909360728ccd19ba3b5c0028be10b6a3b8431a862f2bbe3b3431d803d01c218c4253824d1d8e36ec7678661157a513c769837f1b3509362538ce7000a03946668cdd1dae10d45f085b51dc218d431795df1d9a18ec01e806101c21dec318805102fa513c0418ed304ee3b3c3308e39049a22fc4c284c50aae18b44658edf076e17d4234424d840a018402f887f10f222dc12697ad072a1a62673cccd19ba1b34369852e98cb01740308c6499bb1dec3c0821f198e4c7466e86070b6533760728be1199a00142da8ee10c6a18bcaef8ecd0c76126c6638d131db63b840028cdd0aee59747624cdd8c5e18c42a28e531ca9334e28e8cc6999b333454dd8811535333604786d30f021786bb985e0998f18c4319985c997707a417c80d68b6b12a42da4c65829a2154463846497c303c40798be118ca3d5c0478cbb2ee63d6a65dc5e501e22f84632878119764c6cb0e4cbb8bca1b4c3c084211ea6079c2f040118022281a65bc487283932762158f6a993303ec57f4005800a2a6c31786330bda1172649c731067131fe5cc8b9d08c62e22127c051049d31e6249853728ae1722632c0f101d63ac2171c1ab05c661f2590c0f32f292c4636686d30a4a5d6a561cf231e36098c78e8205021a023c07b8ee91dfe0e1cb3c88430ac92a1e143936a94b714749bc49e78d9a18bc36386310d4e35e43af49939f2a14247c6491d966a0e2c59b48ff933a27141c58998918b058c69948999d6e143475f487394b62aba410c6cd0da614aa3d0c10704011ba60b199d28d071654b1045b58c5e18c43aa93ec89d703fcc2c431b9f4e331c7cb40c58d0238d2050cee5014216342c78f0481433e242ca8f08802b05e4adb401180a2048c18d40058da61e0400285da801b58a40524007adf20642002c007000a3bc431786310c662b0c78b97af1efe00342418493092e12247be8f851ef611ec2a286a6801b00342758f7c801b00147788ac31e2e5ebc0508f87002a001477882231daa3e0c285800d0d9a14c4369852b1efe047400880e503ea1dec3c0862f0c6218cc0a285b3090230345438e2f151238c47bd81f1018a2a8cc4683e30b923ad401282073109031602386310c6a23e447f8839109e50740a8814d04c2002c12d80c504863d0a275c60d1f0d028600280a11de10e063bd878100a201542da42ad809e55e2135cb6d1bc2118c6e5424f82364eda124cda1016108f61d98387169908960b281fa8447013c66e421f8c6218cc59040bd8ef61e043c187752f5e281a050c165002b597478140119f060014778803f0d9a1b4c31886330b0e0ab42c68f031ef60144adc848119ce4eda006c0051de200fc0da81b91e063b540288cb0800f093c7924005800a00547b4812f04de09ac7aa88971e6d00160038f7d002a3da40b680051e06043c37481331092003443b8248801b043c0248f7d002a3da40b680370c6218cc4218849109e5074241976f090e3dec23e8587029e0dfc5888f42800b001c7be80151ed205b409780370f0618c43ba8051017a089444c88490142001476a8047104221cc11e8f3706e60d74a1581331e2e0434008821f04460c6c75a82b31eaa2d0c00683a31a860e0218dc6350c6600f43d0423d800e3df40508037017a00547b4816d000a3b54023882128ca08944248051025e1b3436a862f0d8e18d43198041112e3d5411e835302660434005811100663c5c0488eb5014a0aa44f393651f0a1d747a1830b0e660b74596423d802a04bc44b8f55008e3da40b680370c5e18d41bb9733047a3d0c7c282a92e290016112884900a200547b4816d000a3cdc0208cb11e2e04441ad8132800b0894424831b1eaa001c7be80a1017a014400a8f6902da00dc1ae942b02663c5c00280111962208401e88731d6a0acc10f431b80a200547b4816d025e225c79b835d285604cc78b810d18f232c2050c0151ed205b407080f501d203bc0798f551daa3ad479280a1011e07747a182f701ad08960038f7d10ee0894124c0f501d209247aa8ed51e86098e13b82f7279d089601b80071efa02f400a8f6902da50740258f43002a3da4317822506ee3cdc1ae8992844b04bc3c186310eea4d041b940bd8906124c2438de31efd001e00a812f0f061dd40038373112e3d547b4842f04c5001e00a8f69000e3c9472480071e4a) (ReplayFast.packedGroup 6 0x19cc12a888b08ce25f430995f088cf28842338a4312ee0ff4683846914b9119e023804d0a221c5c46c89710fda2c6c3da8a4e8527288422084ad008a25e4546829308ce4bec12a888b149600cc56a83fd14c611a60cb83513231119e023804b009a11bc6658ac915aa1c4c32b429392f21104022933108f219cc12982551116020caf88d0714962b540c383fd03da065c5314009808e40cc025911d1442002402c8f0d0e621ccc8a6915d093614742ab84c50c1a184c8ab915305260bfc18286d926c613742c391410ae616aa149c51d0526036c33884b901321b621dbc73100964474023903305ee09dc54a43b389360ab628e8556852703f424d851d2f6211ea127c2f705fa5a7c33894b8849b0fdc1f48cd0823f5764044811e8497335c5e54221857a54ba10fd5a916d908160448b37044208145b48b71043e1ea40448b37073a1e243bb87730f3e17bc5b38b6b04961f2c41487c90b762db433e868b0b5e16cc5b7897b1262489cb3d8faa84971ea44ce899b12a2252448c89072612569458f94853196176c5b28b630d924fcc373844b2b8a53743608ae9262a086c5b68b6f15622c1412a9972840b2dc410f87d301122cdc3c4824b16e61e7c5b38b6b0ab616f431482048497022411ec3db166d088ec8d8b4c843f022459b821f16d61e7c110c3db16e5087e044863716ea673c3d242059bba2d32062c6e711a902fea098b6e802f034400b8eff018a001422486d30d8e02fc78380e91d8e5fb427a86111e1d02fe36987810409005e3698781002e02fc102c60f0bb502fe06280e10da61e04b88800508921b1c149405fad06047455540578f521e54b0587c8802f031406887810f0618bc31a8223002e3ca407480f51d963c7c13181552bbe04b411093691ad236e459a401781a2088c7888117018a1b4c3c0823d01a23c44062803d01c20014224862f0c6a055476585c501ce022c78f95df0b6a3c6c6758dbb002e015410f849b2e7607aca278db917d9005e00280d11e4e10d4798805700be00ec78e8d09040a005c40a88b910fa119c05f824a84470344062822315363ca2111c0c501a2017402f80e10c5e18d407480f51d963c7c0aa82232bbe2bfc561423d804e1782110c7830eea0dbc09c975e82ab00f431a86330559031606280ed01c603bc068800508921b4c363863102aa08f41108615043e181c77f8ecb1e3e3c9c7968f2f0b6a098c2ca84d31a1213f4707422181de0344110423d84421dec3c086151d96334c2dc42219e52185c7cb41558ef61e042d980c501da038c0688005047a055412783b304423bfc30780a1049a3c2a1d9c0050c623cac76d8f590c1e16d413180a11f323d1c2698e0e849f001422486d30d8e13f4307860d1e65088607680e301a2017403080050c5e18c41108ecb1e3e3c9c2da8263086a164468484691c1e39b4461844b11f21722110c0050c32183c050824d1f49055611e80c501c603bc068800508921b3436986c709f23ca47838ed91f2205547c985250441093626985731c09088603080e10442533478c423d818a038c07780d100c2001422486d30d8e18c4319821f301a13e47948f071db23e447ca8f930b1e05541108f190446393477941558da61e040ec85e2818b034400284490ef61b4c3c086c71d563a9c0628eb71d7e055427c8eb901d203d47518eb1047a098c0f08eaf1d660e1c76186170c223aec2d98ebd0b1e13246b741558c2a055211ec0c51d6e03447558061047a185c761423d800a112436986c719a613e475f8ea70ef61e0431886331d7616cc2c7980d1d82088475482231446391a110c58f000a18bc08b81c12daa307c2258c0282ab5cec10f40c59d4e1dec3c08461018a3afc2dc85951d4a043c002843508c20344755844902aa069c632850711323ae4751861503b2288cb238ea882ab034475586d30f02055430585da82ab1654002843500ba0184070844914463aec60b85c90382072c47c8ea91d46230c31394cc818b3a9c11e8005086a3a9c0628eb901d23a8c1118ea9022e3afc28381c118c903160aa8ea301ce3ac475f85b51d823a8c230877b0d9a1b4c3c0862f0c6214342dc852f1c5e031471841558ef61e043c187750446281a068c061000a03ac0728be104425dac75185b504c63b047578cd31d6e10d433080d11d4e0554754811703520934234852d2e7909366698eb7047b165475f4155800a334c75b843504463a9475f81b50b2a606449940d181d608845f0976b0b6a3b040728ea304c63abc6698eb70cc205540278cb101a10556002862f0c6201040aa8aba81a308840758be101ca3a8c1318eaf2ed616d47608cd31d6e198402780050ef61e0436a87830c5e18c475480d1007e05dc1e48b6d07663acc0f497e70b5e3afc63e81af04fa30a40aac63b1d590346075822117c20394751976b01c23aa41318eaf0b6a3b0436a87830eea0f240aa802701a23acc0f494ed1d7e225c1b78eeb035e2b92068c631076606b45b68ae90cc203446638eb682ab098c75785b51d82013c3188cbb1d660ecc0d6899b16da2ba49db866102aa087c75b422197c203cc070824d1642013c04782631e8a093c11e8221197610847ba423d8c6a18bcaef8f3915463bccbc482a931110886079824d1e0e2f8400286350c5e577c79c82210c763e5459082631e8a013c01e808f276e))) (q (ReplayFast.packedGroup 6 0x1e243ca879309fa2a622b2c3df003a1b7c385803d00861fbc203897132de241c2f299490e710f7e1ef83f5003a26942b28a41149a55c4bd545658aca007438595370bce267a2b2c78b0f2a2a821efc01d0032282450597ab12b64c24c8d89fe803b1aac00e86e90aca28ac1ef89e48acb1ba42b2873707a2277a39bc3d713351ba6c7683d10dee5e0414c83db144d1aae00e8a9c8ce71e2c3cb8a3680af1bc439b401d932e26f40398019003a095c3da87950082010c3398a1b0d560fc41cc84d51412179c375805727c2582c33e8a131896196491386e915511cde02080432d911ba600c8bff063e671c50646ab80321bd43788a09141e2ffc18f8a0d0cfa1a049138a128ce70f6c3f7896d10325eac33998ed145119ce02184d489eb0cf427a46718e161024a9b465793ee0a4c4f444fd8082010c37d865c89cf1c2c39b43a180921ba212cc7c908464eb200cc25907ba096400c84fd0742277432a89df0aca0f6c4ed401989fa006412c83a10fae1fa4038804300e6523440886570ce21c0c37e8a7909ce112c1d68a49073249da338c2952f01195e14a978109fa006412c83a10f161c0c37e8a5509fa006412c8a732f56256c984991b148d13f61d082590032010402189e5291a2a74568867d0d161a5454c44e789ce27a21d0c25907420f744fa43a184b22a8401e8041052a0e84bd5916514f90e86a468bc50032256c984991b149909661d086570ce209644f084fd0ce3195c1d0803d00822a044fb829522c9195e1ec864689fb1bfc01e804309f9191e038806f00e601d4c7689908c8b0f6431dd8ed145d13f625b85f109f90ed61c58a248743271c14989b307420ed412c89f4876b0e8431d844b00e601c41d6804100860ed42338a37043a47da1dac03f00820db21d0c63b089601cc03883ad003201bc1da83a10c8a0aa419c8399007a010402191f71fde0acc91043a18f320e845244645b29e09644f843b58c76112c0398071075a010ca4683b513ba0e644079276876b18ec0398071075a00fc020836d089601cc03883ad007a010402183b5144a0e648fb82b71fdd0ed60208043043a0ed48fb463b85260064c7e8aa1153229143c6838b14be1594515839507e2636c54e948d07b22792313ca2f0d1628ca2f0c04929a915ae80992c709964b922b2c3490ad51446378865c89eb18a4a3844e7a91a2afa25cc1c5037a4442237d05303824092233c3b5146e0e4452643b587320e74512430587a20ed217fd1632b8e442200cc30500320bfa1d9c17121a500661828467003211bc1d9447781aa620cc5e446f860a119c012801880371efcafc401980360064b3581a488cf0c14233846f298a2a5c522966b13aa0524038801b02b62a84039991d150a0eb42fb8399226511be2378a65339e0f4456c446f933619544cb446988c64b4a233c305004a0eca22cca61052629a21dbca470526294a1d9ca5f10160f445524305a7f20bf655382fd1aad0bfe52b8aa715b6195453542fd95b6295c2b599d5069229aa166c47b0b710ab66648c828543112c98a42938f3e5e5a12cc2950e025e02022c63b30622612004c04b008e288488e9033001201141508fcb055a096437a86fb26ca0bf488b915b059a449c15989f313d60a4c31d914d09ce4502166c0fb31a109660048a21059a1bc412c82ff229a012c88e82ad00120b343789365222e0a847e584cb13c629d4159863b224e1d248ad42ff809644741568009059a1bc49b2911705423f2c510849b0e9e1d1c22c912722b64504159863b13d50b36023903314420b348a682ef81fa0eca166c2cd22b60a4c4df42cd859a0ab41508fcb008a002402390330096447413d86450c8e450488b84cb13c60acc89380fb06650b3615682a11f96012c88e8a2126ca0bf488b915b05262b0453d863b059a11648a042ad85423f2c004804b223a288438186f70dfa0bf48ad82ad09360b348a6829314f50ab600486fd0dee1c0c0239033144211648a082ef229a03f415642ef9442012c88e80090dee1bf417e915b0e060a847e58293099629ea150c0450012011c819804b223a2884bad851d229a0bbc38182c70dee1bf488b82fd22b60a4c1508ac085fb09ec24f866f0d550bbe02397c520650b3624d8499229a132c8a04045808e40cc025911d060644f417b9127008a011c81980f90012012c88e8303227a0bdc89386c9084644cc8ae93510c2207642ef42a18c7609668a080cb89321162022c427222100260239033009644745108f0d001201ec07d80fd229a011417f8303060a032c066913d0db25ee4998915b0eba222c1498b5b15aa10244eb4045808e40cc00480fd229a03dc7e580fb224e01e4025911d1442095c12e9645042a19c43379117059a456c3ae82b3052627ca004c0472066012c88e8a211e1a002402282fd042a096412b4293876e1ccc89342599442012c88e82590cde456c02390330012011423b86731e1a0bf4144852312d614748a6827704f2449c3ae91330e66285c5598a4b0f760a4c56a97c103c210ac8884293808e012c203871905de4df43fa42599442012c88e8009008e40cc0228f0d326e0bf2022c0db005600a404c809b26ce096423d4009808e40cc025911d1442011478682ff05ee0c0c18282a105fa449c89e86d901b212b4bdc844122b60024149875d0eb614c424d851708f2) (q (ReplayFast.packedGroup 6 0x2506203894094a7610c4734a278e0612dc2f695e7144d293e3c98640949b0f6c1e88d248033006463e4a4b803232c2524c0191515274e00c89d2903b006440e4a478032501a522c01915611dbe00c876e94870064cf64a418032562251ec019336d28ee00c998a88eb006423a44538032114a51bc0192d7928ce00c9334945f0064c794a2d803264d2515c01926f528a600c8d06944f006463446b780321ada2a4c0190a91280e00c8a02944b0064c7f4a23803263da510c019309d287600c970e94370064a3a4a178032517a50ac01930cd284e00c9874941f0064c374a0d8032513a359c0190d65282e00c9338941300647c549ff803250124fec0192b0927de00c930693eb00649e049f3803250ca4f8c0192955111600c844493db0064a3149278032249a4f5c01925fd27a600c93e293cb00649e349e380324f0a4f0c01925f9277e00c935a93bb00649a64033803200ca041c01901051ba64ee86e9249e132c92046e989a61ba24eecfe71fca13247f14941848e25024edc71f1881254e53384070802359a49dc93b11f225224a0c953277266a23cdc6290f360cf44a049d98f021df43bb991e93af5e643f048298032129ca20426d8dd62fe2131c04d1051093e131824e808b09b4022422581d60892497c039125d259e37389668d831b7436047698f1a1da24eac7af335d25f637b99a08ce71b744be409d813a19ca4e3c78f203126fe3f48de8937b1e2ca7c48bf8f1a22fa438c16310e126ce088978c89fb03f427e49ab869201ca2b1c563330526960719898933f0224aa5499b811254ea1bac08906e91e9604487a48013012400447dd83b21f724cbc08929ed262e3d896e0930b0a74b6d497d8e12509a4bcc7b9287d25de044990486e302241b8493f8fa6322248bc089330923e63c88d6291ab1e4493848cb8f1a4a3a460c7a931b122fe3d498da91731e34c7c48b79c3a00123f1c0890fc522663709476912f0064255828528c521febe9946d0ac921f60eb956e90e3043c099403f8996622c41880a70006003c01f482981e632da17ec4cb05f9205e0e58163021e16542329754902b22f44bd47f5935652ea3ccc1ab20611e5e2bd810f02c623023a7c17302e21f2a3a3d1470a12453239bc1b7036640ca350d1dd20a614248eb449ba97a5afc25b98cb2a1a512424d849d26c213fc30e870330991a7e29f94c70a4e6284b34467380320a8cc36465d82465ca4a7a437381120dca32cc0051d66132c7ba46578d425252323c2b5102d191600c97f68c771654a3542e381ca0b8a313c3db07ba2c02232c83f118e031c00784648acb06e40fd44fd8a3a0362219c4c50866115a233c5170e850f7ec5280b3058a024a1dbc07b00f21aba1dac78b0f2e4f5a1b7d6bf2fd90bf607597fc85cb123424a92b0823f060c08f4293920a22443d7839512760e2433e966e843b025c4af4075820e6162039c08906dd01c603891cd08464712038c42f33c101be0f294ee80af05a40a640438d3e1d6201fc03b09961234a814019b1da006201ed06b24760b94901401d8822300200cc03d003a00fc03a801906320f6c50e401d807a007403a83db159d01060db81c9220900fe00e8075008600640378073066e00f4038803f00820ebc56c839d23da0d7c862404387b600f600e8075003201040218a3b13fa28cc36f870f0632289451b867308ce1ebcc8183dd2dde28bc4ed867d0d29007600e8057147a1c7c03a8a3b007a01041ee83d113b63bb4cba8a270dee4d7a02bc3db00ea00640208043143a087456286f100ae1964565867d291e0eda10ec07515b20e740398071075e006450e821d13ee1bdc03a83cd14d20a64bc0421d803201041548315043a357c8f64075803201bc0398075066e1bcc17e84fd145901d600c856500ea285427e803d00823fb415b91f280eb13f417e829300e601d41da83de8acb00f402082c909fa01c403998ed13ea0ebc4ed839d0ac913f617e82930fae0064038806f007a01040398075101263b43588337075e0b2427e89f50cae27644ed89f1073a0c64345922a89fb63b427e83d9146d13f603982fd00ea0a4c40486b1003201bc19b98ed142a13f41ec862689fb00f402091f1056e3faa17ec01d05f91166123895287bf1bcc38f875a876b548c35643338e421514b81401d8c8e13f400c806f00e60ed419b833305260f7c00e8041321218ec22c93bf0c8a27a231dc3df09fa64241998293079a18ea27ec333003201bc03983b5066e010432e8a65277e27d41ec84fc8cbb0f3427e465b8dba0fd438c942727524f72323c3b513790cce00e83b5159e0f7c18c801d15b20ccccb189f70f5200741da8acf07be1c64c8483d92b4a2b1451d89710112241c32d4333803a0ed456783df06662b1432396c6866701bc1da801900e60ccc00e8acf07be010402186fd2a8a197432c8a3b0f1219f4c638a528cb7010402189170cb61b6cc8646e9899e48fa355c7e91021191e2038a528acb00fc02091f906be436a1dac3b50c8d13f6c768a36876b0f6400e84fd0de60ed42b297810532266a2b2c01d07be13f4c7686f30032195c4ed89f50f1a1ea46af839d2b4a25bc48288290f9227b433e871d101e1d6a1dad8ed079a0ed451b44fd93ee1bdcbc098ed053228ec1e68a6887bf00644c5401d8032262c4cb83df09fa007418c856489fb) (ReplayFast.packedGroup 6 0x9dc04149c9885627226f1c29f081e0c426f0d06d22f206f48944ddda36e41b40d891289bb746dc0d49128808301046e7cd79204d0ece0ba83b29b9b42cc8d291b504d2366a6e4c16d02d6058c8834dc3909220ccbfe4acb809e2b2a17ed1791fda0bf49234b2194562c840db81b3204536e60779175010e0174077912524921a0c9284db79b6e4b9424592ca9b6f125424392d88d0707043414dafa0da5f449264da99b5203ac0798fe49b533f5407791ae9b4320443fc81ec9b3f45b482b81bd222934ce25c8d329b3746bc8da9105092a0e826c3d10d039647726bcc1b1036a41a26bbd22b084a48ea6bad08d0362453a6b7c17102ca428a6b4c41303e1358e02780f7010514e6b02853920cd010602081b12245310e18e83191885357e89b9187037a41ea6a6d19723c206a48a74d43885a10a48e24d33a02e42ac0d8909c9a5f039c8274d2d890e4b42692c0550932020a68fc11703825d2a689c7c12681341e023902e801b0034bf94ced821e053a675c48b0741339e44180da99cb05ecbf74cdda2be06c484d4cd9837206c48ad4cd3837206c48534ccd83623f2a65dc42d23d532de0e2808b032132c60f293ea950b133c5424c9da17a0e8488943d592662144462885d07aa064a644c6c70da613e2641c1e52add09966418c8904e209949064c89990647fc134922a9907099c139826f240531f6907826524590d7e1ad835f23e9092e1258b7298d305f440e452d8b225ef4296846a98c30bdc620c27704ad30a6ab1803287130e541238388983f577459b83cf16012c8687a9163036240ea515ca2b038606b40df902494570bfc0d581a9205512e623784b9035206bc81948178a1a205a237ca2b097211ba515d03921de072c8b44a15890e141c40b49a18af6134c5bc49118a1a2c82451c8a31222403c26490009223132c26792c291474adc80384d325c11ee6603850b0a0e422201fc48d007d0eee1c58bc886cf19545c4428f877602fc1b380bf051e0e2c1dd83cf16290eee14787b9043602fc1ff8779046a0eec1c58bc5176e29bc4b889192e1624445c143bb96b62d5c5ae88270f1a1a2c36e96b0851f0a3c5b083bb101666ca1ddc28f017e0d9e1e78b02851f02fc4d08bcd079e2c5411a80bf079e2c54b2a8bb7183e02fc1e78b15051e27141ff833b142a228c1dd818d14050a3e4e2877f0f061e141b380bf069a1de41478b2f0e5a28ac6964c1f8be22e0a50ac919043624424d0c7b9017e19543d7821b173e0f3c1cc8b0b119608d45cd4911ab8a2e8233cc3cf017f0d245b880bf16e62d343bf877912222dbc33c8b7529a2202c5b199b326922c145b2870d0a662a6c49c890511724cec5b54679869224445b78b71017e2dcc5a683ff0ef2209c4b78905073222e45b586f916ce1e3c62598b52c262da433e8b6d2e1619e2488c349017e2dcc3dcc779262d199ea918b6c817f0d245a680bf16ea1ed44ce83ff0cce256c98493a12af624449cf93dd16de2c7c38b8b6d16ca28542a2952927f62da42fc8ae88ccf1e14a5e834916c62dc41a486eb133a0d2c1a687850f16199c3ec471b8f1662d2333c5e5145d02fe3f483490efe02fc5b282e7269102fe3f48349017e0b9e0128b66817f1dfc05f89a1163d02fe1a4877f017e0d245a6834b2a462db412387b905aa097c38d850107fe1cc436f83192436481419886672432141c2868cab274e0b9a333cb6d08c24de43339545272633b45b543ff86920ffc5a68c1f0efe0fb41f88b1f11062dd21ffcc1f0efe0ffc44183e787ca0f9c58e4ae38d4e127c9bc93c487ff0f941f58b6087f72b8c1ff83fb16392b8e57183f915cd307e60f83e907ca2b9a60fc34915d20fbc5a64c17a90a17bca0145858d0a16123cdc79b12d9278e4f193a29807187c30d8645830a041c3224c01852a2fe631786fd0db12fb63948d2c97c31b5c36894428033013c00c4b2181c6205a09bc167021e0d6c09b400189921234077853711c2237c45d946500025f720bac16f02e605d485a464d8c9a61ccbea4b1182121d54254855695ff043cbec4adb8ba2282a25cc1ab09712b662f794ca87fb2d3c5c383fd16c52b560a29051035206c481f4acf89261732565c0fb010509ee029827b01052b263858719188d2b16387870d0e123392561c5470a86020a560d179232e1ccc8d14abf839a440a1c4c7b507112af687f81b120812aee18094a90db12ace390821695630d2c11c4aa98ac25ada553c0df01ba00a403c825682af0b5432f82472aa6417ca6f80df01ba45cc013807701f2055c8d481a9223d274e26089d28ec7203c3b145898f5a4e4c4828c610cc616243e3419786a2065c1e24aa58f1a240c482863f0f92086c1c7807295470e543d787ca95334d9454c93409543453c2658fce953b0a04143837295371bbc9ce4a998d36644a54bc29730a109fe141827f05910afe08182bf152b024cc154a8d81c65dfa545c1690b9651f402b4a8581de5ff2540d3a90d8129f6c71897085a7045c1694a7b863a0c5466c40c98a16032253cc4112b0529d625e931d310266ea539c27d00e529ae4bd869e94d3086c4654a67825e0e3c1b84a65a64a5fca336c66d26810c5e18b992e949f12d42234039807200ec3728a4e94c7040c2ab4a619f9e402c2c8900294bf500430e4a5d8a6609b252bc41127e129560fe81ff0105)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a4c81a4099813202b4747984b0e623a2419c86170c2618243f48e7b0f9a00946cd8b890a662de2325d191036a43e204cc0ad1d1e1cc474483390c2e192c4e487f70f7a1fe404c82ff1561272632580ad1d1e1cc474483391016185c30987e91392373406e80d927fa1cb40158e7b1836201cbf883030cf63a346fa82651939272674e98090c96185c3f489c91cfd2ac657a8af115de2bb4c248af88c973a3c40586170e6236844418e910c9600ac01497f129fe3a3474e47cd89fe128cb2798f12a85194e0f297c68c97339c0f546498e121c345c7410b84f60c0c08544bfa94e178a04cc0dd01320362020c0411c2902be0578370887f189ccae8b168743549c0cb8c28815f2ac41b640ad8fd21cc41d084bf0c12184c30b880b015a060cb1e95d92cba174c044956d0956128ca8594fb121e3a1c6e68d8103d6384c60d40ad8c2618247448c55097e0e8405687311cc610fc2558e8d2b4e2a4c3de872517ba02bcb258453096e0a5c5fc40af8c92192cb2b80ae887f39ec1d084bf1d12182473186530ff62f74405861318aa1f343d2843e97bb1c0c15e8e3a887f5dec6349657015e10fca5e47cd897e0e8473186530ff62f747304653897e0e847448c551cf6202c3f487310ca662b49c4836d27f237b2329c88b0c2e184c30487e92ef6194c3b987f71cc23a1c3e64653815a201c367987b015e393c329822b2c96114a731d6bf097d37b60128ded1745398622884e12c4d393eca680ae9c73284c1b84c69896e0b1a25fc3a10c2631a474784be98d31cc47448e8f07423a742558e8d2b4e2a4c3928c689bdb0f6c1e88d288f9b38e43e68ded236912febf6872b097d31a637e99528dd33a545fc444186e20db43c182c687431fa439885bb0c12184c40583a10e065b3427f967305a2128cb218441004a2e645d08ba3173a2e243c593cc87430e840c1963d03061824090c12102790e863988e8f1d123a5c40586170c2618243f48e9f004a2e845d18b791d423a6c7318e991b52600440e8c690dd206247278e6107413a6e3c58b990b763a6c5c44ea1900e1dfca9e8ab69d3f3a2439898092b4e00945d183db2aea2cf274ec80b0c121fa42dd802517122e645d08ba30f163a6e9e68b9d1a6a63c4bf84e998a4e682cbb28e4c9d2f1cb419b8e4a9a1318c47978f211e4e3bfc78e8d090b2a0dfc6c84c9d804a327260dc02518360f445fb4e1f8e562b5c70f4d078092341a245c2630916607a74ac4a32c313a4e0da90969d1302047444e918e5a1fec39593c89d1f01ec03b85d29be700ec01a8df29d1b12ac3578e8980fa174a743c0251ca53a163be85dc9cc7398c7354e7f804a2bba73dc189158f2b1cb314e1195aa43f26face131c2237d2735d2432b7e174a21fc4a3087e60d2733c03104b539160498e449beb37d40da81a922ed398e17a82f922f6383a4c9c9931dc127264e4846e9bfb0a1456544bf897e02ca6cdcd9b1bf902be05680af308d39863998e589cb70af416286d89cb310ac216922a9cab1b1c36a82ce9c9f10b46fe476995ea2bcc5788aed0ed22be2726c6c92aad392e36299169c9329fc5e54e47882207c270bc68b0d0a385a722c4b7016535be3988e4482cf35bc0b34e45ae8e5062711c49d08fd36068b591df20aa58cc8f34d7791161cb4cb447cf872236023e6ce231aed11068bd8d3508824d9a3b2c7cd0eca1f3a721d7ef03e139067208423085e472a720d239084a46ca71fc28532493146396830a813300a404c9058989b0c746288399189930f618e831918790b1e16398329c7b222c3574e399c72471a245c49109164aba71cc42b0842498a717c16b02e24342715c17d2fdd38a60b697849a4f4774827850d23a9293652683d11a4d389e74799571d0d3896026804b008e417270ec27d324e0cc26e4c037007600d47d94c9d993a36a66d48e1c890b4b2424292b49a0f013468341679b92427c0b390b49c47109c217926a9c43098412e8264864703ec565832301ae0374015809b1c3f11f4d054e079c0e05940b891210e6644d26f9cdf31fc520c626988309b5303c46d44e1d9b5203d40768fda9c2b46b48d981cd220919fe33f868b1b4d384e70981a9035e456a709d101036a467a708c7331bf1383e293849d10d5373e6e790449c1706cc8974b219642498c89c837f24212c86590912f06f6446a590c37d070e482217fcb2105fd361e6c3904e9c0f05940b8912e9c0b03cc0248165305260726fccdf9035206bc8a64dcd81ee023cb0e80db1b42220a1d0c3a11b99380e81e81b121ed37b62148dec9c0343fc6ffc1b92045366e215842d24450e868e7936d1b360e826fed1af085246f2435c72b05cb14ac29384bb08f9098e07981fb10d621b4412826305c937e68ca81b521f537a60248de89bdf143493c453981e214e2515c88b0e5a538a17fc2ff145640e40e490ee9b9b37bc85b4d2f9a5e14e264ecc9d1b9937d687881af224d37c689981af21e535be0b58d6e9b9f373c6bc81b9224d33ae0889374993b32748ea910d216e33ac8ef4c9d8e663272697c0f51a5d08960da82249063622c6f888309be73ffc3998ffc906300ec412883109a65f7400795029be320c4b3e4c9d993a121c8ec4defa1661ccc85e4d9b8a6232743998d9a9bdb46ac39991c28883110423c43a1a39e0e848864de9809a012c88c4de580a6) (ReplayFast.packedGroup 6 0x6ac0d380ad0c0e0bc4bad85390ca62b046148121005e6054b6b402f8132025417882cf2eb6548c711817d07be056c016825f1c4a069c05686070a7200bcbed8c290242099401b816b04c50f7e30580ac85e359acaaa41aba9865554715990e815b02540be98a3012a02b4aaa809903be1882056c0ad013202540be8805338a3292056c09502fa628c04c8621012a0b3c07f817d2e82056a04ac2cf01321cc422880ad012a13cc27182f11cd5025616784510e62026408080b901660b1415e809530b639aa056c7b901320f7c5fd87310132548c1ef8e8d098a146c16784510f7210e47118c13122213a40d580ad0202548cc2586951add06ae3cc8d33097211bc0d5864b0f2e38021efc2cf08a204043dc80990dd24d24395877b07bd1ba604c86e887bf0f7c31042f1a9860bc4c2d46e98e621ba43104485837206d481b44518f7210e41678a4d08a2181c04c95230e621214b0e98a101ee5e0c9a497e306021decb4396311d1a1fda242c0992a461cc4746848488a32444603853f180e02649a4877b0e56244425382cf0f72114421c95232d322f82603c099059e1ee452684392c3a373c216832297f714fc3104a4d88720b3c04c95230a3629349a4877b2d323a1a4afc769181d146e3dc82cf0132548c2288911094e2fec711851b0a3a257c80d80b297f7026416787b908a210e4a918911094e29349a4872b0ef65a645fd8be192be02ca526c0990872548c55849118f72026431047b9859e03fc0c3843904011da63dc8c2f180d10e604c87312cd639ec735809919ce182c04c82cf087203fc0c387692cd6548c3f487311d123a3430a85d3066e128c65287ff100a1dcc0ed94fb1221268607480f520d924465608d6f21364b94b1992f88ed30b3cbf68769059e07ac74796308ed3182c16780ff18aa02cc0148a4488a3040c3104439acd60784bf1975a859f10e4aaa843902fa1cc404c9523059e3a34b358e891d1e628c2e984a309fe5a2430587ff0ee657dc19b95cd024235bc72c4439859e17b4228891108721cc404c9523059e3a342dd8e891d1e39ac31083392836530c178870326b20be4c2d877309ba5734310853f2a4635bc056876888a30b3c2f6809908a2244616781870c2a182cce284fe88730264b3587311cd610e404c82cf0bda1146cd28ce68873185404c966b0e62548c1678e8d098a182cb3484ff2ce620149c281e103b607fc21c8337066209f48b24439993a2f8456097fd106e36dc48888cd1c2902b60569976864744548f481cb20ad0b3e16795550e620264a9182cf08721144bf18ceb1c1e0be419892432b7e0c8a228c4390e621144374c4a711a11146ce787310132548c74684391d123a3c19c8e6b0e5a530c178941b059e4d643b984511342598c3bf8c130b760dc4526876888a31ba42284c139a86530c9c74abb957625aa21cc43918260264675c6071145304e3988439094e3a3c2ab4439859e555404c95230e623a3404c82cf1342304c6dc95231d1e38ecd03802b005e035ca0d8121185205ac64e8da92a4606943fb8ac119d65b5c4178af915ea2b9c3ce84389c771cacb814db98132548c3988e8d0132548c71182cf1342304c6d48121193a30a401a816b1d123a3ca6680d901ba1fdc01594c30606328cb3182651c7533ae3fb8cea98270b3caaa80992a461cc474680992a46383c4d082cf090a2ac2607cc151826309c6074c1b9d1e08025f0c0ed1b7129ee07680ef24a526863058615030e0b3c04c95230e6208048d880f9076e327460d80992a46383c71182cf1342555448849a18f72133c5bb42cf813259ac74487311cd6598c1678ce691474d243be931a859f1cc404c966b1cd6548c7468e8f1d1231540c386150c16020c64e8c291836128c4d099cd17c2228c92382cf14f62c1a550caa1228533ae6d48121185233ac5604e919d2206241b84e9186e253c41ba4e878c0e383a731c411324220143bf95b0922336dc8a7900721c64b2c97189112119380e36f86e11709361e0f394de949b30dc70188ad1b0e0d6c5268b489cc305ac0b290a89c9f05ac0b890da9c7737a41314e158f7214da709d103036a4682708c283221d3776747984a99bb0e9c6734485824233746ee87330909380e21589b69aeb03bc07a80e91f59122e1a78032890b35d48f0426384c6607c24584849beb471488a837f235137b657c8aef15ce19545744ddb8e664ada6e6ce2d160a0f745b94215842a095a6d0c16302da44da058c093016135b68db8425245917162e28d6c9b3f1c0c1674d9ba2be44a4399914e9a5f1ccc95645398a7234ba6c0c38706fe49b26a6d13f223e0dec89b469585821a526a1c2f9271d339e6a191b7085648b23fbc121158206a46a687f70e66457a66cc02701b132767f690130e66401a634c17d313930a686590ed0e66438a60dd2e124b61ccc97b41aba096380c0d581a920592f762bd84c916f12b5692d90cb0af6491a4e4cd9f1392410c0d89102951f507c0c849c9835606a481b47f79bb645e23ccce1115aa1e648284121a69646da04cc6130c1204843fb8099151e272404b81a502564c6a547ce8f0fee048454789c901311fde30486130fee026409081e713931cac10b47f7a88e02623e6c4bd15ad048630481310133182404c81832c7a048204cce8918aa3a3c04c817d010612ac74e40ad99b2)) (q (ReplayFast.packedGroup 6 0x36e12f825d005201e406d4edf9dbe46fa770c50b0a0e419276fc16d02e242e276dc48d092a4aea76cc48f092e4ad276bc4930a6e515c2e54ed587220cf41f887b528e65c021afc35f217e0d648664ecfaeb23b3a331c3eb0cc533ee14b89f6999f1cacbfd931d262212f40f3860d0a5532fe6778cbf0caa333a61ec6850d1633ea2e5c4930b950cd661e83349da718440ca4ed187322f12767c2990e02392c72686d89a2f0e6468b4d4b9a320e646a54d3f98ce34fa110c10104425a1a763cec72f81362e1c8839d1b153b3641f97f29d970e441ce8d949d93103435b4ec78efa4c62551c7911545080e36e820290f70fd443d4ec5862a323a3b3c68507320fb43b3492187ea55ec9be89209a671c84be2910b1a653b061cb92929ca30094728476b8e1a1a143b5471587da1c54ab44ebf8a9a1bd427d4a1d864a1c8cce549ff833e27fc50e4ebd81de348a3efc6f3101e1f7a75dd4fd2c253ae6adf8a0a9c4f389ccad4eb79466278275ad3f119b6079cc8e4eb3a1b22db23e3c78b0f8d34c60bd969c8cc70fd469844778f2a1e2c6eb42918e121a1414886630482118423b4eb187d64e7a757d4bf123d3ab6a928eac9ccb67c49da498d931a3992756d6190bc51d9eab2876721b13aae2c7858d2289162670693850bf90a4e19e829286f3584c1bc85889d531a14c5a4ea79d424e7a752c0e92626580a751c40d03e53a861f181f3833e07cc35b4e9f853e664a74ec723064a6452721c2532d29281e3c0877b140d282672181ee940f1e0c5048a069d371b2436787588f9b1f3491e4e458d921b3c7224e2984ce09bc90240e784de039c7144e97893e58ec13d4c89800a11246444e3f9d2e3a340df90328e931d2471f4e99894258621ded685077a0a940968032936726cc92e4e9783863a324d9d01121d64a4c4d995c30c8d3a4e36486cf0eb93a3683f918b037a44f23fbd19d22ae06fc3fb4e87aa1a4d8cbd34e858de61f9273dc525313e149a64ad265192a4724217923497af13f40159824836f06dc0d68bd6836f462c0db90409cd71b2c368875c9cb30444c208de685a70b4cb7c97ce9c7b4aac0d9915c801b02140064e2599a6407a666cfdd199a3eba70dd07f227a06c48e54a0394060dc270bc68b132d3856a36960288bb1e54cb7408188be117404097b69c2715ec87240b1820602c4c524e0f81963ddc9c24dc38812100c5a643fb87f6370c58f4e0b8f661ed45aa4c018e5e3002703c1032c6101ee03d99d08e831d04b594e01af36102e201840b163d085613c82149bd31e446f44cd796e6335c5e54dff8f1656b26f9c6cb061537a63d496af0f91376ec6a8b3c9b870fd41f98afc93d7067c4f54c8d88561084ac587ca8aa332341e78dd88a9715442a58082883b370c20f841d2355370eca88429235936e686e926906ba47ea6dbd0530392444268ac73f1a2936a637b93e49adb10345164d438d921b3c3af4d33af8a581a697cbc516de0eec5ad4cd799ae2f3a2dfcc770b7d1db68ab876d233934563a586d899db45340d9929e99d71c842974c9d860e1c8c12a825129c531de25584a70ec1319e1cc839d1a2931563698a09261d0ca602780550a4d0bfe0d282fe864f0c9c1948082985f0cac1968082983710449224c0f8dea564a4c5c02932f90a36146898a980f026c2f142cd8cee0b325fdc50b0a0e41325f0c2f7066d2b060e29048957b07340e79036956301f471e4a75972e2e4c5b2838b16a112e6045887e88df12e42378abd036a37fa227c68f089d1216a3f852686470c8c24299fc94cb2be457e8ae907162b9a2b2c0e50ac929363c593ac807f03bc01f487f81e621fa521ca4326210bc6aa982f0876705ac1d944b9831a12e2525ca752621032607480c8862f1b8c18b449b8bda126a51dc1632d1527d60b18cec8c9b0a0432645fd8e4217f232ec1e30cb927263be811e8ac7013c52544bb8976158a4afc3bf13e924463848c66921f1f0451d4475811211d247fce0b24c51fde89d918903824aa23e6cd2f25411ee60418a13153909361f9824c8f330fa4cf4479785020862374c22d06e51a5680790e9212a4564532893280e301c46b6923c83e316a40f84653a58e376c92342d381160b4a325c131294e177a28dc0ef1b8513ce971966524b9080e101863e89db23fc4e744e39c8248a49348427238102b670b80ac88a34e849d484e688735fb448797c487bf31dc26784d324dd0db6c5481ea86730c6418e8c44851f0db4147837085e3591412f834b00e50b3e1df8418813309f404c40b189da02c2132d6ad0e7108fe36e86e3161d0266057823e805f00bc0c180990e561f342e941ab835645b488a81c123d1098e07e94f48357384c0d481af22b902b6bc58e1a81330264017818304c66674bd798a32d761cc4a9180ad0356304c4e485e51d1e3a2471185bb0672257ccd9814284c702640568731035600bc0c18c1a835759ac73540ad805e060cb1e96bf1d1e00bc0c1975d005e060c2e984a331461cc404c95231d1a3a247118df3015a36a4bd781ab2b721fdc55841ab8242548c0d3966b04ba5aec6f483ad1c0e099413140ad805e060c04c87312a463a34c51831b0c1662fc742811e812b076c673402f8132548c04a80ad005e5f8caaa81e91d0d00be04c809505e21cc473580952aaa026439895231d1a0264167809507be) (q (ReplayFast.packedGroup 6 0x22443f4802517322cf4add8b52925b00945d14921804a2e8247acbad179650245e648b7800a0d2404488110ff21e1c2ea8a368d571aac31148ab94de65ec5b648738f82274451496ea904312f44aa480787d62d323f0cb491daa2d7a3dbd99516d11e6657283db15f51b365778afb15fa2b9c3ca8dbf32dd111e22384b18c4612c436643fd97060ff44134783904e4f74b988da68eeb2e2c319cb9517262e241568b76896300744084447888e158431187750962006c24f86c7146e175c9ef863315611e060128e688ef7009470447759022188a36ad9890f2a1e2c5d041c3978a2e045e38b9f055a2eaa0dbc6d5036e071c0dd81cf207106de36a81b722d2070c82946d58daa1dd456091628eeb06bc0dc903a8dab06dc8e54447888e188a369caf915e22bac57782ad15f5111e40886cd27f228dc99785d50bae18cc4459527076e283c06b8447093e21ac23f4633800a1fec3fc83bf13e618cc3c346cd90221b1e3f4802516ce1a661e88ba28cb3009431ac319173d18ce32187a48c631e641f58ae88c5f17ec2fc8b8a8b8b1c2c38b8b90858b0b146aa45b59b9e10a461b4563804a3072050c48d014114be7658d4a84af310412b44398a7e10e2296c719124113767778e868757063471f4155867a05521c4d77912ed0e06405933284cf1d5475c400d81c60032126c4dd1d3108261a48a4882170bd40854155880e0e22068c7b7041102f6244852c8143132c07797ff28ce14f2002c6d30f02176c05e860b017a001430883811526015402980510c62028205ec0051526015402980510ef61e043188ad3017a181c30680a1814221ca05ec6cd000a013c36980550a5e1e043bd8ad3152601443178631017a18240508ab9155a2abc5448681132502f600287810ef62b4c034806d0ba6188a008c681132d0016008824d0b6a18343038109017a183c366877b0ffe00142a999870d8e5224c2f8cc70eea1b4c3c0965d140e178c7808dbb1a1210647b340058d8e1dd43f080050c5e18c431a8f331f463e9c068848f02e605541d58e272ec224b41ed83dd1e1102f6008860d0d8e181c12685b5017a5224c2f8cc7000a11243188d7118fe3e3a126c0110c1a183c78840bd8c0e18341264011800a1b3431786c70c62004430480bd1912158c6bf87591f4e3e5c76188b70996099a05ec011017a004430486c70d9a1e0c31786350b8a577c6bf83750eb2338c00885c50c5e18d4aef878306ea38422e2c0110ac718243058f10849b00142248d71049a64c21d5c4211ef1093631786311ca618ca008c5ef0021017e1f58b708023004402f824d00221b4c3c087750bc6281c7808dcd0f063954776810526a20dc2126c011155617b4c964011875659741d580110da61e043ba8a070bc63c046e6856319120014224877b0d9a1b543c18eed06e201bc5668807062200ec12688ab0cb22de21d5c62300221b4c3c08775140e178c7808dcd0ef61b3472a8f0d1932621c403863d10210c6ebaf807284cf02b470c41559ee210ac79940119b82004201dcafb002f0f4457440118ef61e043c1877500223bd478385e5000a00ec36a87830c5e1b1c3188635002e055418d83ab06265e1caef88f531120dd426282a90b8a3bac8e98e2904ce01944668cd50e6214f47a2892f1e7117163c1862f0c6a577c1ba83a6875732f478c815486371e0c31786350636577cc44837507561a647759739168d0eae154878306ea005c77a8f070daa18bc31886350d4e0eac4ab8eeb1e110c6e00284490d9a18bc36386310ebe1a9c18d85c51ae218ce31786311cad1716318862f0d9a1b1c3af86a719763d7a0aac77b0f021e0c3188633025a05542e285b3104207ac2408f0a8757279c03f828507553c363c0877b0b663224002862f0c6218cc410848101423c3278cc5ed2bd658c2133c26704e609a479f42679ede099c7a44cd58c5e18c45a08b431692424466a8b449e2f2eac2fa8b909e233d8c2168f329e1f368c5dc4f0d96f62e9c2258b989e1702845784f099e7a24bc7a64f07800a12342478f909deb3bd4bc74f0587e22d4a781c28100e53c0636986350c66068c5074e298096012478042c185825bf26a6c02100d204f2549c06d00d62a4a63ec71f1df930e633586a697eb0fdc6ff4a3bab9628ea1c3cd4d06fa0e1a39dce2918f9024e39d8745012508ee72582c91c9a4dfc11d4bf197e21ebc3da8c3897e32fc43d48bf48ae315c42234eff8052007c013829b1481360690a8d81227d3bf63b096710ebd34b624a84931a590e861d0819b00653bee3d496df0f9528ce51992de9d0b1bcc74287e10c16362a77bc495091a4b1a779c9312e6e57640a1807f12790e1e1c3920e9de30a7ca254ee989d26002772d7c52fda2874a51975a9d9b1814766890a99c764c4671909094671ccc978425fa82212ec14b8a3284af097c12b49438d96250a76fc72118f61d7a76dc35d2459097e32b825e98ab04041109952952b040c54a4a4398aa67d4521493d8ac216c42d987c112793b6685190c1070e433274bd62f0b6139163698e4489ff0eec1cb443989fe329421c995e9b171dcc3bb85b29a8303a469fc50b2c05349e87392e90aee4b0268bcd8b1a2e3502633c5a529251f3e69f8c670f9d2fee5fd8d2687670ecc76c92dd09224aca337ce970cde0eda1d9c4931db505d61d981751dbd) (ReplayFast.packedGroup 6 0x92c70589f3140e258c4b0895b11a6248c475930908061aac37782071e2e28a44e393b517251aae70584bd2872149438387270fda4e7c4a986ab138e2da42008b268d572e7c5cc86ab1739100e4ad930912c6234c7058a6f0dde1fcc3db89a708062bc2537c4bd0a4a1c1c3978e01273d1bbe2e286ef0fd91fce2e287f3273e3c5c3d98a28927f0fd4b6946ef92e225b44698819040e136c5c28b9511322f1a26dc9f32d45081e5bc8b9f11322e220d9c0b73002264c0d996610c4616c49b787a70f8227fc0a29801089217945378b8517962e8c57d8b5f17821024315820727ba2ee44b8896f11a62244ad98b4911ae2c5c377881106662e54257893f055e136a537c5e51022052c3ca8a49146e117e00285d727be4d1403f86f108bd29266df850f083655ec4b68819297655dca9e8b06836727fc4c98e0b016e11242f28a49175e2f2c5d18afb0b7a271c2fc91e311ce4c2447187f10366166a524c9930c4617942cc881094532dec44c8b8a8d8f1b1c57c4a078fb21b54aae49e78dda279a4f9c6df0dd62e024f3d5870f2a0f7458549d1969e0e2c5c147b58f521ed45ae48e9a47a10b48e64527a8724c6432e852691b300ac01884c113c12226af58cd929d9097e4ad83f711d1056625e8c9e82831024b9840b7828202dc4068622816f05042f280b70c4636b40ac825f0feb27fc125425f9b5a097c2cec51513fe196228ac5150f521e2ca5d895b261256942ce871707a25c0458f8d6d1699167653a8d6d164514565d08a7f16ba1e541d887f51ada2c7a12fc56104be5c146e641598bca0d145d18b8517962bec3d483f702b22e5438b93f312de241412585150dce1bbc5dc8b172a8a2d24cfd867d322616746c54515800a1c5c2b0851517821f042d9899b0b3b05143f04515800a2bec9f9896f112225c425787170bf60fdc3d487d30c56081c5dc86f10a2a2cc49a285d7146d145646c80c32716145458b84612a8a16c45a481452b662d7a0acc005097a1c8466d96b906662f0423082072bde05645dc434582960d142ce8b8315d62ddc1fb85fb1bfe0f6cba486ed2a8a2ce22cec6eb2f5625844ad8891261216743d4888915da1c5c4b2cdbf273d22262ce87a90f2a15841fb93f327c22e3c3e085b3028a29d4002899b16a256d459d459d95f24fcc5c94345800a052c3ca84bd0e425ae41a28aeb16fe0fdc9f083d10db61bb49af8b62868b5ae425e87950dd616746df87a9000a5eac4ad93092b4a1bac3ca93e116564c7c1a2459d95f2534c5df414b95de2de45d083f70dd61ea43c593e111125ae45ce40b7828217944c98e0b0b3a2e8c5d78bcb0f1e16f405b814b172a17d4acf8b5e8297069c2de878f0ab650e41998b3108c21c641fa95a51df625bc1ce839911d623cc0a5857e816f2ebc2de855b170a1f4c57d85f92a3e3e6c96d92b912de0d5c265844b169240245dc95452efa02da2cec6231c1616644de87950b3a1dd45c18b7b16ee16f42fa89648eeb382cbd5895b26121dd4ad28b2707a23a8c5b44775af56256c9848961120a382c9da8b930eea16f45ff930b0cfa2e3453b8b3a8b3b0014a1c833308c216741ee83d1160e4fbc5b1459d9c165eac4ad930913a21674ad28b268b3b5eac4b0890511e623ac0d3855b0b392746ad28b2e937b382c5bc8b9917421bac3c587d912b64c249da95a5171250e459245998a72166433bc677137a25b440c97ab15d617ec5bb49bd934e2bc49f98b8a934f17e49da8aec8cef1e54705867717062dec2de8965991a478a33bc7950dd65eaca9089a68b33336c19984610b3219dc57588f78bf22dea33bc00508c21c8425e87951c161bacbd5896312c2256c48c930911ee2bc41fb95a527c22c9c5d4847312ca034c98c89e10efa0954cfa87450ced2596002931f161a025c1eb8b69268a283c378834f32da1a345d348f7920a23cc475855b0bf22be42cec5bd0afe1804985814b829616722ccce0b137a2e0c5758b7b07ee259447b8598937b1e543758dc68a732bbc5bc8b99174217e429c488995de2de45c49907111252ea4d3cb8b15da1ecc615479b8ab61e6a4c9cdad0c451d76b8c875d12af0f445a648138f161baca5d8dff12b64c2458d942f07e2255a376c6ed0dd62c1a12fc00504be4c423aec3d110250e86a9383a081731bdc05c41598cfa1bc4179875c817354c44ed8198816f5fb405b80b908de009c03b815892ef16f4625838f19291aae613858d0d550ff61fe8b8692af2d44b8c8b58925f3aec35543798f1666244b089050fa21c24342837913791aae3d5892e8cb30f445b144b19c4a22b2223c3ef264105060a08b9f0d560094311414189621aac22386230bca24844968e7f0f161b5432c8140916f2bec57c8af50daa1e2c9f088b712c125566c483bb1ba90506b2e814302825cdc03b80270ad24c6406c846e925f1c24c9948ab904e22ac5ac48b795ce65ec57a46c78da61a1457a44478c4620443f48c05088e188c40887e9124224b43c585e50daa19664b0890510221fa436388b7111600945a98ea9173914e63758bf4888f188c40887e9180a188c40886c70bca111c31188110fd224b436a8963120e24841d381751c060ecc00e8e7f125e161c00d98c10a1e28dc9ef865d00ee56fc29c96311b920e9c40887e9004a196468d89a71a2e489434b84e4925f20442f286d512c2)))) (q (q (ReplayFast.packedGroup 6 0x2be457685bd08d1034606882e317522d5412394b685c70b8c33e8b1125e617dc31942e3b2264e1c2fb82e281a32efc5ae8ba1175a2e4c389824708c6156c2fb80d0817711bc57d8af515e22bb42318a6123b60f7405d914a843b017c05b860d031608740d5991d2db2097a171cb8d172a2d4435f8b8e84bf097c0ae421d95f61e641ee956d15c1062e02f80b70c1a0b8c0c597230a8a4fc46158cb1064637b20e1cbad16aa2e6432a8b6883170b8c2f680b70c1a017ca9181c30036062c3638af68387048c0d281c328024f7a0e1d5230a861caca3d821c831702dc306805f31020b8c2eb95230036070c2a1872b26925f8c10e83230f4e10540d282f9023a373460082c91e1e086c2118ac303160e3c724845f1196263222fc3d111962dba211cdcd04fe339a1dac3fd175d0b8e05b860d00be506c13182e32e461c7c9f893eb0782175c39e874328de0c8c57d834587ba2b82171c0b70c1a017ca0d850f2a460b8c6208af515ce2bdc3b38af885c74f7ca7795bf19cd097e2f6940081775d148c9405f80be02ec3fa8bce849729946e640bb80be02dc3068531179e2bec2f68b8504be2e5438b85fb095e0fdc5e587a923d24aac28981f70176030c0d882e304960c8c8d0965d00de267c3f0425f97462bec5e785310a8a2f1c70183f71796596c4138baf12e25ae448385271781052ea7a832280bf02dc2f2805f0a8a153412f814b0b3a2e946ad89690d921b3c6ab83dd03322c620a5c25f016e017c2a685530bca052c1ab8457068a356a0a5c25f016e017c2a685610aa617941da814b068a1e54c0096192dba4dbc2d885e30f4e117c52443b58a9a15142988b97170e2e943758795179a52ec4b1896111a624144b39863177611245b08d57316a02246054357994e236212fc0b700be15342a285530c1a179412f83570846236422b83b509b617d45bd87751731136e5c4877516ed0ed61da92ef09b61dd42de8b7a89b727fc55b4423876a067c55b842309b62dec2fa8b7689b70ed43c594bb12b64c243774423a5de16f41fec3d116d10ed65d68b83174239945c943578fa22ec45d28bcd170e1eb42de855b17fe5eac7d08bbb12c21bc4475890506ae317c0448b4a84bf02dc02f854d0a8a18342f2825f076a19dc29c43b597622e945cb8bcd0b7a17dc977425f95e22bf45778aed15f216f42fa92ee838730ac191405f8bda070c05b860d0bca136c1da8ef313e6281c4ad930912c224144b1890711a61f44298805f28020ff42e287b5273e1fb41f1825f145a145432c425f87c60fec31885c50a620ec4523839704be06840d199bf116e19f443943fd970e2e945b08b9716962f34c318aa30aee15b477c88f880bf27cc503895b261225842b085312e322f0c02f97050845017e5e18d2f07fa1e0c02f89111155136e4f98a0712b64c244b18907124625842b085310112136c35b85c50f6a4e7c1f183ff2afe1d74b898dbe8ebb1ed42e287ed273e34bc53a805f0ed61e2c45546b79786356c3e0899a89b727cc503895b2612158429897191786108cb82875c8847108c6df878288472f145ad838b072e568ca178c2c84bf30ac9ef8322838717b405b860d0a6217944f9825f09b6281c4b0890508462eac5cf81c3178a19f48f28c4a884727cc503895b261225844828963120e382c38593a10e720f8c18984230d6e2adcc8d8a7f12ee2d52211c42315e22bbc6258af889b7097c05b85310bca2e1c5e48afd174a1e541368b331d9236f212fc9f30bca136c62a8a071c16097a62acbab173e0fdc3d98795331d136e5d88ba509b625844828bcd0c022d820a0c14117562e7c5e2957316b505060a09a0916a931061318322985703f4a664bc3970e2f245e68911178500160028efe8e7b001439e4a95800a2a52049c0050125309e0028c66844300141104c1d800a3152602c0051a612fd600299f48e8300143a04bef800a396a058c00501612e2e0028d14970300146d44b2f800a64aa55dc00515750b1e00282c693c700144f14aa9800a2aa215fc005057d289e0028a2688cf00142334b23800a6042569c0052a8120060028800858700141614acd800a5ada4e4c0051391047e002811e958300145f742f3800a0bca55cc0052d4d082e002820a95630014c324a41800a2902557c00527b12ab6002934495570014c3b4a93800a4d5a544c005237529de002969694df00147454a65800a4c7a529c00531dd28a600294b8938f0014c38499b800a266a28fc0050a3d26f600297ca934f0014b254363800a0d8a3a1c0050e85264e002969a8fc700143f1496b800a5a624afc0052d41254e00295c890270014b4344df800a137a3f9c00512bd1ede002896a8f0f00149d146d9800a4d7a36ac0050db1166600287868a4f1a14cdf44038dbe66fa05bc5ed016d081e7688b5a8367330c6748cb30caa337a05bc5e5016e11240d987e93002188c496880d13e6281c4b188d3004a38ec10341b3816e11242f298010366264c20185612cc216c43d3824b0a4e34bc1998a750cb229fc40985150bf600ea293c6d512c6256c469930927420ff46e1889914ca149c53a44038bca02dc0d98993300211243118403066616645d78bcb17462e5452989c68b3316644de86ef12de25b447588192f562dec4e38b828ddf382c3778b6917161c5c75846efa76a1aae1e88b648807) (q (ReplayFast.packedGroup 6 0x182c56a4001b17e432c0b1801324a60b4c244844d16463fb453d800124b6182c92e88f924ad1136009925309120b4c246906d134214dc47088dd117620e4226800f018e072c92e44898a020c84836850b24b90bbeb1c983885a7131426584a68027041c30a860f24ba495c92d81690b1e12249238573091e0b4c68f90cb22f20bbcb6a80130b56131426984a7b25a3fb2244d25d0c2a495c2c7860f24b6122421d84a7219615d4b2382d322f2125c92f96750cd22aac2ce81a7039613f483644a7891210ec30a925724ba183c083817f1a4a129cc5f8a5b304a45e444a8d1f092e25ec34e925e894f497430a92570b1e05a483698bf1aa645e2244d25d0c2a495c307925b249a122416990cb317e183c12685de85df069cc2c42d38b1e15d40878a38844b46dc0d7861f0c4200648bc8117236e49741698fed044a021c54742d3ad7e46dc8bc84a724ba0b4c2a282ef0c761f8492642efa36e0394bf6906c85a7298c28082ef0c760b4c926851d20d90bbe08b816501ca41b4177924d0b2a1a0c0078c64905b29ec04384cf105a029a44ad25b0b0e495c2b9924712825974894861f0c3616c4c5f8ee922f23fb404388949283069c4a0956f225125060d791b7317e45e40e0925c925300648bc43ff8b1e167200cc92912d225040b581f5125206244b381af07fe33948948871108a21a40fd8e8900310ffe0448587118a44a403785a30b5248f41ff859892d35db486541f583ea187a00cc0f301ca494c00c906c92cf0d4c4a0c3a7125106be0d79129036a49720d7c1a724ba06bc8bc812329da24a60fa8ce684e7061491681792252061c92b817f219641b413992530c1e496c92e85750396163c4998851108a04da139c07f02f244a40c3925702fe432c0c2816101fe41b44d0849304e6493440b925c84e7495c86582730aea679492d84ef2c4509ce24989a1006e48b4894805b026e210c424884d04e6213ca0e88e5098a2b3cb18839b1bc23972139c493245a2124464941d0a7a1cec13987310cde497a47cc58f18f123d614389dc916f22dc83c92850a1249f245bc8b720e2141c83948b78a1637ba255c4ab22611d1e3a3903291571554b8f48738836276c18547f587b2189c5a442c196be2f3c5d78b9512822f02080c10105811fb62ba85c88fc351242ee403f8aee00fa3c1c14908bd1dd64c99372858b017c30f4221983a0884162476b947624ca3aec05129491d3e1a496588e7b202cb354707a88e0c82377c31d160d1b661ce8c4c8da7385c41346cd80be1872363c1db2ad9087ea99821f01bd1afe5df8b590caa2e7235bc6290d1624a2211c4232de9143e502850e8d0f0fc45e84677873a3bea32cce0b17621eb45e6459f8b3e287c680868b1a05167e67f8c3d19f9143e331850e88cb03a428484648b3b05a408789330aea5ea2255c5910b1e49f20a0c4ab1d362b5a06bc05f028200bc06b8af700be050406b95231d12598c30395550fae4fc4318933f0bda19640b38af512fe2be457389810da60e646fa86870d12167c94340d7805e3a24b31955501ae2d6c5e283990b39035ea918e891d1e181caaa87d70e3e4fc4318867728360cbc06b86f70db2175c2374677882a14e674e8dcc82831f5c29c805f0bca05043668af682831f5c74496632aaa17942ce85ed13e6281c4ad93090282314c47a459da52647140da91368a73179429c8bf115f22b9c5788afd15de1e2c3008dbf2c1514e602f8e8f0c0e16ecaaa85e50bda06ac0a585d71d3a167455686f10cee382c29c8dbf13ce1e542fc960b16aa03045d64677974a2e1c5d88bf31775167620c859d1ab519660c1963d1392601c74d85e28c6709e4ca340d781ba035c015809b1c3d052e0a581aa8c6331dc63e459d87ee15b695591cd036a44fa1f2cb7507ca2d82172c72105c9149e04498ea8a2b1bdc36c431ba19e32e418d451393d23674019450f99820f9466844dba5464a642bb90dc88d31d3cc0f433f999218020d9c70d0e1e06ca146c33f0519117e3d795b288b32dbc5b88b4d07fb1d9c5b64367973e2e845a987671739087e04d86d481a3675459a40bb8cfa1a1410f40b793a22d8a038d9d518c5017e2f785e5016e183402f9523017659ac03880d12e4615142a6845f06ce2f045af8469175d0d9e12583fd0f160f445b68b65169a2d8c757845884972efc5ae8b7117261af45d640d1816e017c05d80710c1a59aca9185e504963924068940b0e0e117c0c58d3d06ce066a22fc4231661034672480d10316117c56283671a79117e5d5845f177911a65ca86bd16e5117e5c88b6f04bf1af45ad424bacd614c429f947b1c9203440c5878b0cb209b40cdc3d116dd062e5e08b5f0ece2f1a038c60d2cd6104460d8e632fc64fc40cd98791c8e28240bd95bf00e102ee02f80b7031602ec12f803b0c5a18349f884150efa1514a9197230aaa092c0ae815f00fa00b4013825b01b2178c36b8c51064a3732125c46f2952092a12fc0bb031602dc12f805e88470f4458f436786321a14526425f8c1a0d9cc8e966704bd0d9e0d5803a85c72d441b38b64843b2c9458f8655163903465988b2d164e2cac1bc8b1c8177062c05b860d00be548c2f283b128362c7c10e85550aa65c8c38f862d0a8a153423f8ac10ee6520405d81452e4e05740af807d005a009c12e89e1049a03445778af515e2) (ReplayFast.packedGroup 6 0x1634926405da4be12a4000912900ba46dc50b8013050245e48f982b72efd01760d781fa80af16ec30d800d80ba003492b860b236e0004894965d219605ac303925301e606bc92e81fb10ce21b446188c900ae173c2d3924d0a0e5fe4c1797df0866491a02ec58700af003492b860b0c0e494c00091292cba432c02b906d2fd646dc07981af02d607ec43494650c0e494c30591b7000244a402888d906de17b465182fc80af46dc92e8001225205f402b97ef22f1015e0b584b8801b000489480510b76017c307925d001a161c2c6924d2d760004894801522f2494c249925d02f216ec865803702de044402b8fed01fe26f402d906d1342142c0e29603107a211c41282611a4a679409a4057806e0004894801522f24974929817914f601140d381ff03ba016c836850b2c065fd441e9247104a0984692404580025744894400d800244a402885bb00be05e4006800f83ae4f7a006c001225201442dd805f0c1e011400791791fda494c249925d000244a40bc85bb219605bc0888a390af267942b7800d20da03e40ee8200801b0444043850b038a249400697f31d9a131426384d1107a20ecc0088b3108e21749268de7031e0a342354045a2f2000489480510b76017c3079253092649744de805b20da2684285808b038a3a94063883d1082211c47e88cd115214ec30286e10e16003c865803702de20942e585c91bce1e3c3d48697073e5bba009c12303ae551a007c0012cba44a2000c001044a003c929860724ae49742c7805f0eba26ba007c013001e00041128d4d00bd004e009906d001e00048db97af030649748bc850b2c2e161c2ca84432499004e0078001236e03cc0d78225009e004cbf680f700be13bcbd78183248e49748bc8e050c76098440e924c80273fb4027800f000246dc079853102ca06bc0fd886928ca004cbff80a7248e1314c00924d24ba188c31d97af22f1004e0008225010e45e4bd7805e801f00048db80f3044a17940b281af1eca3d84865810f00263fb40fd937510ce21a44368839109e5194422888d11925cf472e88710ab61eec19e99f30f3a20ac3b8893711ce0114836804f00be16ec2be848d09963814bff80ab10de14f400786e3089e5582022d837134a5fcc04284c709a24e2c0524013a196043c00091b701e608942f281af1eca3d84009925724ba0114c0d96d710ce51ac31d97b526ea20e42c98597249a0cf43ce849d1056239c2be8e0504c20e4c91681891ac604ba022c00124ba46dc8bc80450b0e1654926805712d6079c91e8425245a062422140578002497402285970b26043c8db80f302ca06bc7b28f6120da142c0fd937510ce21a441c8881061e2114064887133e625b43f78602808b000492e91b70a6206bc499885911520114836850b0bfd0116a9597ec8027000429885bb0c4500060099253000245e408b805d0c16497492b81c10b1e124cb6a805710a22154a32885d107e011486599e5017a3fb4c0584ef011e60046d740bd822e29ec043977f031e0f4c462404580ba182c92b925d0b1e00048bc81170382015c42a883f0026494c0bf8d4d008a3fb453d80bd01f204be69f906c817b124c0b480490b1e015c427967704c221544648a8b025e132c9238d252796493492f85070d1202f2097c2612fbe14f4926869713ba497a022c05d0c16495c0009179022e49742c7801324a6124c0e0817f028602244af9683004e015c42a88c711922144446885710f22a2c07f98053016092426292472a8a0aa4c4797e920da49347728c3924be52cc022836523e50176009861b025e432c0bf925b000245e408b801324a649740e0882d1fda03fc0a7924d093a20740a6805d0b0e110a0a6c0ff24a61404285906d011e5fb44b597c52eb6078414a8e4326f24cc4c23405d8382045c2ff89091216214c464883f029a018c02e97cf0a6e41b426297ec829f070408b84870a0e16542ff89091216214c4648465029a41b402e98212fd904be00091790026494c92e81c1025e4934283859505a504be92d800122f2053c2ba925724ba07040c3812f15aa600426284430b0e24cc42888b507aa17aa0a7d25b02c600048bc8117026a2134480801324a64974b2385e90b2a1314264924d3002491a000c01324a60e6c226906d1342053c92d80010462432c0b1810f05de3fb4c96925d142a126c9264231829e004cbd7861a80030004c5f90ca800314040a7925b0026494c22689a120da0e6c0009247009200dc0b1810f05de3fb407f984d325a09cc27084f1098a14ac92e8c310da2072c24c843b1a4a254c13085871a461dac4bd84950462497c8f988f51db5113600987dd0642056459183210a42000492384990026053c27b9800873700049238013317e432c0a7925b0aea495c251839b03b22c8c3ee83210e5e60ec25984f70d3d0e6ec5f90cb24ba004c929906d134228549268001248e62fc865814f24b615d492b84a3002610ec1cd8587307a5fc21cdd8bf2196497483681cb0026494c28582d3abe624ca0a7d8bf21960004923801324a6182c92e92570b1e124c0a7906d1342072c40b8933249a2154c0088c9098a623a0a7d25d317e432c92980f903b22c8c3ee83211fda1cbc2808a7b029e1314685983a829f124c2c7810f02c600dc02485371a463b5c4708853029e0e6c9a8922c80031124c5f800133ca))) (q (ReplayFast.packedGroup 6 0x1444088322847b08f41ed899507a209244ce4053846a13b402983db132a067c124d56d049108f61e8819f1339014e02a804f2936268c11a89cf00a6008400f8051130617ec11e846f034a26642048e1b13b60f0420d98e712fa09261ee8986847b01a40338200846b019c03482350402260c11e89c1101a013c0288322846b08f44e0880d27e2104411a423d938a157c4dc823d08461d9c4cc423d87ba261c029804f0e5a0a54188840f046b0f444ce423180a6013c3968de30042007c02780510462069423789828463013c0288d68844b4c440d181a1097a1c8437886d515a6027415184710a26098c675421d8252122c0d241a988462bcc57b990915f1062e405952282c725346f881b50352460a0aed0690a1249420a7c33118920002096cd3b003a39240968d3b003a59ac39588050ffe1dfc0a7800507320f8c21180f705e205741a0816329b23c3c4bc83d11781058e37b963f2bf6149c11a83690eb612f4161415d96c62db4123920f2c7e149c10d82351a8a3c3a002c0051012062a002c5fd0a521cac259814f02e21bdc002821d044a17f4294814f09661cac3c3817102c629dc37b8005058e08c411e938508761efc0ae423d829e1bdc0028a770e5612cc0b885fd044a0b1c1188bef181e127caa283690d5a01cc220807d069a04f2118c7bd08e61f8c5104225829e12cc395878701ed0876706843b1d6d082e34d917a83370e642ae418baa46062a0a7c14f1a76202c0cd9428829f04b400e814f18ea0f4432a8550829f053c00e854e83ff0c5458941fb9d8a33d20fac3190845066e2f78164825b04b400e819a825b07d409681651016548ca3d99b316a62d645aa8b5d160616f463541f5825a2d6a0cdcb4d079a2cd20aec1911426082c0ae82a68317442c259872b33b62014a51947b050a576c5f78588825b34ec0968b5e828362ccaa2412d8fae04b400e81410fae0594209801d01aa51341e8985682830f44657412d85aa05940968637101a51ec0b293f12a461cac2a2814123fa336a0a0c5451d1e3a242df81410d5a0cbc37b9488825b05940c593490efa1dfc3b9947b27e2548c16a8b570a8a0ca437897bf292e1a94351993914aa0b9416281e703d237f4aed8183152e04b452089e9057a0aec3328589300214420c5c80d02cb044c00e8143978a066c4c6411382260f440a141638966058a0a1c18b1796050cb35821c828705940c58bcb2c12044c3ea801d0e561fa40128cbf08262214445877b1cbe1b840a1418b974626fc0c58bca835f33bc3b38e5e83230224509859882e31c0c14b86d482cb1cac667940a82c71c0c36a415d8e061b5414d8cfa829b630c4788672822700740a786df0fa21cac0898b6d029a104c6fd87a702862dc20a6c01d022611642114113803a053c0a680890fd21ef4a918883004a1b7c6628d5d08ee375c387831932061ebc1cc8dd32dde19f4089414f803a2dca0a6c01d16e6007411e414385224e4c49c80d502860ba4144830c828718ac38486850522247c9c983a9127212b4604413580aa2364240412f8bbe1774367999081ef0c14071cb7301930f6c1e88b36818f0a5c31e87232c3a02f637b8325334e083c16540b5897a336c39080b385e6525a047c4cb1d79015e40793b0808b0cc4000402baa8e57443df899280331dd42d49554801f10a4000400d892659da003c173092e607a000c0012252001c0b0801924ae05bc865811b02b6003400781948033001c0009129003246dc0b8816b245a432c08d8045000e00648db8001225205ac865811b02c2056a00cc00f22f2001c031800d24b60004894861524a6497400c81a703fe0774836850b1d4a131426484cf248e3fb4059802b19450066006800f032a001c0b0800102ba44a2007c00702c200048948019001e46da00cc019000244a40918007001a05c40b581f5245a432c022c5a90b460d8a00cc0012252003400a8019236d001e0068007236e24a40478045000e46dc0d7800d24ba015c055906d031a029a055c0e51c2a159202bc00d00ae495c022925d031a001c8db81af000244a404780a720da022c2b2850d10ce493442d968d021a0642053c0fd0c95023e006818d032a0004894800d00ae495c0be805d80a2056c0168a44808b00343108007801a00048948007008a075c0ca404580ae495c0009129008a597c8bc4045800e0034ca2400780ae495c92e861524a60004894801522f201748658111008a069c0ee906d1342022c2858007018d017600096bb2251015e000912900ae432cb5d805d001a00048948057219621f40ca4061895209ea02bc5bb001a187c02b800d24b616ec000912900a2300c92f849700c2161cbd991790246075ca764061801a496c0009129002a45e4afe81111086216cb9381a703ba0644045906c80af003492d80572bfa45e402e8001002644a202ec00d3175015e2dd800d0c3e48b402e8fed001a496c2ba884d11ca5eec92f884910ee0004894817901fe018402b84a9142e09ec1308281240a47cc025835d2f5a5e84af08637248e0aa427480b480c348b402e8fed000244a4006925b0aea213447289011086216c03087ed0b0e00548bc8111001a496c92e85e9098a5fb465b906c80bb003492d8575109a2394bdd884510d2212441980012252015c02e806101d6038c3f691b720da161c0ee8bd724ba) (q (ReplayFast.packedGroup 6 0x1cb43ff87bd16da118c96b847f1c4659b4afd9386867f12042fb966b17c60cfc5fb4481a98a2da223ad6b916d90116398831d008911ae0d1829a88cb1cc418c859e88c3241c46986e109b21ce405183132b2d114e36887fb26e1113e45f8b9a81fb03f455d40438e3a154c02141d5a7ea159c0ea829a8717316c1c58c8a877b250c1de8c80889b1c8cc85834901120a7c37b8515064a18f4c6e952d04620924bf285991a260c2a174c6df0f16251c2319393125e24e421482e8886f2f14cd88b5a87af15840ca85e30c0e350a0c5cbcd179229445dd415d9ade0312069c0d3174a5c8c0ae8b6703165314405869883172e7c2118319079a2cf41e88ba3101666cc022415d9742034c5d29723173e1efc2dd98c10846057433e86850d162e745cd818b1a6a2e8c2d08437068b0f6c59e415d973e2e845a983670732062c3b28ba3342e2542069cba10b761ea4782815d01a62524984939f27ba2e7438b96b91711034e3d4930b0f8e2cf40698ba282bb3c145d087a90b7619f40ae939f068a25bc5d1890526162cf4069c763173e64a4069434597421e2c33e815d0b76236c77d415d8e221c5c5ce95a91711034e4318b9a80771b4436580fd0f6d005e0698af700762bec00b895b261205741a28afc869f4a2cbe385692631034e0ae8afd01a6108c01d8afb002e256c984844c81a700ec57d801712b64c240ae8afd08c211942278af508a62b8401d8afb002e258c48c84bd15660564069847315de0f5c5748801155a0a6c57586f1069e65b43468af288cb00ec57d801712b64c240ae8afd0a8a1186576871715f21ea44b2444f80762bec00b895b261205742278afc88a700ec57d801712b64c240ae8afd15ce1fbcb80991b08461c5c57b8a65097a2bb2227cdbf27b911363f78ae6807700ec572844d07b22b82226c03b15ca057457e87010bde113457b8af90fce22f4577877915e60d541e6882715d20f8ca9e444d8bde1c04bab403b80764d3c570403b81124c5c33c8af7063a0f3c574992900762be20d4c60d0c221824219403b95ee057457e8af3035200ecb634345b2362b9a01dc3e329c1005e00b8aeb2f562bba00bc15d15fa1f5c226801715e60f743cc803b15c21c0c14c834515da12cc4e38ad326ba2bdc211865b15e90d161a4956d15e61b943c9815d15fa2bbc48b821b0452632c9fa81a115e2082401987b3276a17d43be897112de24644798641089215cc52784612705005e1a280170fae235c3cc444d8fae0f74a9a8ae115e6113446b803a889b1f5c3cc444594d610e20aed9cf15f60f743cc803b15c20d2446b8d7315ce2bcc21180b915ee640c57c40b982ba02e2220c319000108962208af7044a2bba220c71f0882502c578444195de2be46f685bd0e3e673c57d879515ce03044a5881907ba5eac5708a5315d508963f480250e62673c57d8ae72a462bd46f6941b08460f6c18c814d15ca000457988d70661007e00f8224843b007c10e4191803e0642162c01f058910ce00f86cc8813007c2894357803e0d5a05cc01f0171035e00f80d680bf007c02f43d5803e23621d0c01f07410f4e00f8a02877b007c32243a9803e290a1d2c01f1d6d0e7e00f89fe84cf007c133439b803e0ef21c9c01f13d50e4600f8d6c86df007c2a54327803e0c9a1b4c01f185d0d8e00f87b886bb007c71c4341803e278a19bc01f15b50cbe00f8ac28653007c513409d803e027218dc01f10510c5600f9816861f007c44b430d803e2a1a104c01f04110bfe00f89d283ab007c0ea42fd803e291a17dc01f1489066600f819885df007c3b742d3803e11d2168c01f08a50b2e00f8a36858f007c51742c3803e152215ec01f14450aee00f8a1a854f007c509429b803e283a14bc01f14190a4600f97c2851f007c359428d803e282a13dc01f13f909ce00f89f684cb007c3f94257803e27c2124c01f088908f600f89ec846b007c4934231803e27a2105c01f13c900ce00f80328107007c041415d901a057438f99ca82bb007c1a48d730e3e1bd40ae96852ada0f2412b90cf06361b5cbaf820b00e609f4197854b1312604c3ac415d803e4fc438f8a2480db3f2c0de8fae80d7072487f4069823e0dc2033c1b52091015638f86d480a71c2c1324051a2a606f4847404f8f2a19c2011c78f1df500860ae924a803f007c010806700d208040118413081a13b2011c02100a6272c21180230c22203c40588bd138a27044e799091369008e029940f1395008600f83e300a6272c034806700aa008c035806d133200843808235009e4cecad799b313ae1f9467389b50ee627144c8819b047a0cf4211833712f21aec4dc404f80a6272c40780211332007c1f180531396019c03589c1138a0e640278423066e1d9c4dc855f139e13b445f8ecf136a5d8c2f988bc809f26644e28399046a007c0278051046213b42068c37130508f614a82cb05a20bec110423580d201ac1d64021930e01a4033806b00da00841ec8990804301ac034805313960eb4010813d051d007e0348067003e08d4100823d09d9007e11a8021003e013c028994305fe260a11ac23503e6260a11ec0531396157c405873d137227149f8842313321d9c4e04235834e01a4033804f00a201ac0368201046a26444cc83a5072230da11ac053139617bcc2a405380a608d411e898300ce01a410087d7009e) (ReplayFast.packedGroup 6 0x108c5d799c90809062e14982eb0316080c111805312e225b448388190d82100cbd5867d173616b41a2422380a625b440c97ab08a22c2a101c18b04062e820c5c0c5174a0314398829305d61b84262818b18de5eac4b188d330c611241ee8b192a8a355a101c28b2f5505762fd85f7176104d64cd8418818b028c14982eb018a17940d49523040605745df8bc10f1e09b421194c3081e1afc09a415d85d60a4c05180c50bca080c0ae8bcb0d0a1e3c38686e11fe2612449c8baf272624143df85610b09057617580a3018a17940d49523052612bc101815d04461c343ca89112f5609b41ee896308462c5437e846084472edc5dc89111765057631b98d702b9080e1118ba0818b03140518bcb018a0a4c17584c50406179cbd5896311a62264224828905571fa449042898e624b840979717280200bcb1e95a084072e84062c2eb0526028c06284c504062e8c5cd98f107ba2c2cc5b834484472e8c3c58911173a222c52e842307a2103c13542038526028c11182eb0fd2080c48880252e2e548c01792eb1751080e1019717175e00bc97542238bce080cb8b95231f6e2eba101c7e91259031626280c50d161e34257870d0dc22f7c360820331c62e8c49c821b12a21f449c986b705120aac585822317321eb44a387c9173a0d643de8b3d154a1f8c3c2834b058d088e98084b30d9264fa062c68b0f1a12bc0628ba32a6a4eac36040a3b39e0a4c17582e3174217bc45e8bb70c522f343e984af0e1a1b84225822309ae028c0228053162a25c43808907121a1ce41448c5c8723011458a42238446233a171c29305d617bc1e683a1117a0e441e7804500a62a0417143cf895e1b84102804500a625c4469890709b21b0444f80a3161e0c4c76743cd87421ea438686e1098a179445e8391079a0224102804500a625c44b7890731c6241439a889f340a2d045878d6f0626108c98587012b2e2f64c6e87290b760afcc968432879b179445e870d008a014c53e82e2872322f41c88be9008a0facb528b0e872302241c843a189464cec5dd8bdf17490e461f596a5079a2d021aac04516150b8e5f48b0e85272e4c1498b9707220a4c1aa8b95172e4d3c2238b3a85270d545ca82eb0dc20b8c5a883cf07422cec24e83e3081e108c655876712720a4c5c7449d8fd2128ca1a43cf86aa2e545a8849d05d62c2454d8939120a22e45c686f90fd2128cacd83ce893b1c2c5cb86490f7a1c3c211959105c50d563708b9306aa2e5c24e870f0c92108c3de95910d5512765c984b90d1612745c644b985d62e4c3c586e10e6a24e448298b516a112761ee8b090cfa16b41ed8b3a86ab1c2c568804500a60f6c1e8868b161225c459d8b65171a0a643d142eb85d614cc24e8355004a2e221aac53312c612745cb83552a462e3c48384b928360f4409a44b9884634ac5c944b3adb206a40ca44a783ae077c5f3449d85160bae1aa853305d50d562998b930a660d545ca44478f5201140298b0912de2414cfd868b171a1e7c56e43cf96760f6458443558a66673c5cb8355079e2cea1aac5331712673c5cb85ef00a60d5445e8b8c879f4d3c1c8c45116110baebd58b888517256c111d30900a7014c21187b52b49014ec8d80530762088c14587b116b20e4400b93f32d722d42145c70b273e0f8c0f98dbe84471c2c70584b3273d014e11183eb104e0baa022c053002e0aa425c828b008a06a41c9428b89721274029c3dd00a611445e5405388a20fdc385828b1c164e7c1e78b71094e1b8c18e8bad0bf2014c24a897310ca25bc44881a705521fa4c948d6f176e1a3c1ec8b470692111c16a80450352106cc2a44478cbe270c211829f07922d740c68447029210ac0fb84c783f20d0a145c4a708a20a2c32f83dd179664a46b7428b8516129c33e8451172656a45df428b88a20aa438587310fa6131c211833107ea0a2c4b882ebb2362d72145c28b0dc60c74443890705d650c4282850b1eba4e2a263c451063a131c00b93f312e2241c44f8d8e898f0e4425cc451079e2dc2259c3e307ee005c0f98b4c894f1b8c18e84e7126a4c24c8d8b5d08a31b8c18e87a9094e0f3c22883f107ea12cc21144a789721a2c26381a9117a129a263c4b90d164cec2f784a689731a1433e831d05521cc43f48811008a000435484c709720fc41cc8c3b24da0f743fa840d05ea0be45e0899f002e46c4ccf96bb136d131e1548dcc89730f745af44b3969a1b8c18e87a908a20f8cc8586e3063a1ea42738939120a67ec59a44a7894e0f3c5b544a7894e0e645ab44a78dc60c7425383d91681129e3d4870b2ca6615437f83e316fa11449cf867d1ade25c44b78907120a227c5c695a9174e312c5cd44a3901636b224ecea3002d126e38496ee891f15d4b24448b8ad200ca1cec79107d60e7446044538e562aba1d0d9b30e02114c0ccca530331065e0cb83a084134fd410443b5876a235c5d386dd2a620f8c1a487e9175a196436943b5876a2da49a783cf16191226307805e8337066c5ae819b073a2cd2240d0cf23610cfe1a48aa485cf032cca5951484d71fa41738135826a673c5b94135867e12042448dcb1ace161c396966b0ffe2ff43de81490bee09ac8ae92d727d604d2244c58709110cfe19f84810b0e2d94244c72d0ffe1ef4b3588a301ae0d5c3078159104211f40668d0a867f120419f85010b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1364c65807a86ef003caeb992d2a7a1e14a5e419d9c8a112ca5e415f8646005a040c62f002d01ee1ed8baf0bf22f3a007c395053201ecc748ecf1022003a03dc15f053206743bf83c907860e54c748ecf00f6076c40891c5085a000203dc15f0102267c14c839531d23b3c7268e4b2e3655bc4088001226e339c949985900ea03e403d852b250e41ec94a850b03961ccc608408185925c6c14c819d0efe0f241e1839531d23b3c408808105021ac4ad382c503b6343a040c4d7072a0a64c748ecf102200040ce877f0792057c6cf8e4b2e360b242148ff71022000407684292526436c67384c106ee1cec00991371b420204305804308724a341ed956732c1020686d92910922020493b44918af6124441844d988524a4a26bc395053263a4767881102be06743bf83c90276339a0cec15f072a0b2414c98e91d9e392cb8d84d709b20ddc0ce86a71022130226cc2c91c9a55b411484d889af0a64c748e4d1c965c6c16484d7033a0ddc107956d09b3112c4cd44d7ae360a64c74843888974cbc14d85d531e110e66b797351789057e13f954f053263a41ca827f1d9e20440af4395853263a4725971b0872104402b87bf0ff21ef41ca844b04fe553a225d3f90762112a260c00108524a52225c44b0d4e128625084b1978a0e5c9c344a18d4e000421484652529112e68783b9830e174a1cac0571c9610e43fc8ce704fe057eb3182c480af392c3ff8439053206a4726844b0792104402b81232602057a02bce4b0ffe10e414c98e903521044164971b1c9a367c22583c931e24fe4b2283950c2e18643ee8d0f305a14ac358917b08f64a9400b842300ae028c5be8b4f029a2dfa1cace4b1d9e10e414c82c92e3639346cf844b079210449fc84a1072a047c21982630b6a005a1cac7ff27f2086c4cf8043002e06a498082ab07720e5461b94f504c612be74784328943392c3ff8439053206a4164844b079263c41d3822908d512664568cd3202a06d4258444b877e0b2a21cd3f72a790ee65ab8b5f16a62a0c5a743838dea13e209ed91302790d1ea93898a855b4c44b8384d0816f02dc5c3422381f637920dbc1b72b410836111912a836f15d4870417198de2f3a096cca308ae128430d4119836e07bc00b40d780be1892068c39b0bb5032607a80ed200d02ce06b862080af2d6c5c88bab176a5424c3f8149177a287c8a4404381a2010c08c813101662d1402b819f019102ce0218119263615a4c788131097a1c8466d8097006602cc59c8171204102ce0218333168e2cf408c931d167e16f405980d1098a0ab45f998010cfa644c5a0411980862cf40968b4b168e03443d484bd0bda2ce4bd5895b2612014cad28b450846299431340b380862cf40968b4b168e03443eb87a9097a1ddc3d2931b297a0e6c0d48b392f56256c98480532b4a2d14211872119b61bc49fd80b281a32d242f78043290a1ddc3ef8b45025a2d2c0228be91601015e0968b4b00864c7459f8017341225b440c84bd167a5eac59c853f08721a7c24c983d12d613da021cb47025a2d2c48e80571672135c5a480a3168a1bcc40785ef0fbe1dcc3c48b3d0f3e2d0406884c1008632842258b3b025a2d2cb609999002d010e22586e70c5204b45a587a901462d1459d84af0e2e1f4c59f85f50ab616f43f58b43008611e4c22867d29b6244c48d930911c6207c41588ef3352166c1dc8383023208341a38581109621c2068c0571672135c5a485ef01462d1440786f32819015e26b8b49167604b45a584b70be2632c59f8b470bea015c5a2941501a225c459b89232dfe251c5a1804516022fa414c8bed0ef25bda02bc4d700ae2d22068cb47025a034226bc4d7167e632c5a3812d16962cec38b87a909b2256c9849907002e3a9c48e44d996725eac59e44d796762cf40968b4b0bea2d1c58d896f120a066c625412d967a62bc59a812d09b22d1a096c12d168a59aca918b3508462d0c3b38b46825b138459a84d7167e295cb359523166e108c5a1812d0d7a2cea270cb47166a136600b84d7167e05241cc83a709b22cec2fb929289b3135cc8e93eb226d135eb918b4509ae028cc658b3889af4c740d4947a89a32e140518bc68997203443a44b9901a672a255c331000207fe21181f503fd0ce60b787ec83ab1e140ea40bd8e4602f20fdc33903f500fe0b7803e828b0514255449d8e9a1d02235c20b08d503c607880008913078ca6441138e62044a1cdc60709110e1e0b78de682af069c0ab437d901e3a1215fc3c10735039e02380e681630afc058435f870e360204cc099015e0d7a1bdced906f6430c1bf90a486f70df41bd90a0861f0c3c146861a88c319545b14447a4da4a9c3e292ac86bf0d7c5a34345814602da09ec0af027a00b465c834488070bdc9c7400d909e00321e7c0f90c950f3607c81dd1a190e8628f975a86b35d4c100434da3d203ac8084345869a01ca175c16f006e124c34842e38a3658da149c12303c653b2145c17f010506b60d680168513437485781bf214d09b617b9886844749a40e5906e84073a340c5c18b038a0704815418ba076072c87a40c5a55642646c38c0701bd028e05180c503162f3c5e5829305d61b845d18bdf1772080c2288b1684072f3c0298bcf17961c344b8896f120e224448287350cfa16b45a487350d0a2f0433e87390f524c2c18c85bd16be) (q (ReplayFast.packedGroup 6 0x30dc92195bf11a2066c141832e83030cc40ff8dce82ef137c703415390161fa4496802507ba0f6c585956d008504f6406840f082257d409e880b033a10fa09ec411305a553c3fc808912be267a02bc40f074e57acc4a956d2c62015a08ec27717c1046e6fc914d19da06c464c908a821309540194103868a0d5c69740fd805e0b1206bc4113436104c20880d708460e643c583d11d65035e44584111b45027603982870a4d020e06b8349008203f43b08c77013a060c04180792cc603f4673408381060c34781409d8692010407e8761153a027207ec0fd06920a0c04480d72f5e55b41e481031d3e3a3cb91827b0b5207aca9c410386920a0c07d95db1d3e4dc207ec0fd01af010406b40fd86920a0c1a4809dacc60dc2020c055023603f402a8349098a042464084a9013a041c1de8959008201ca04ec4c50212015464084a905460a6401d80950692022467395eb061a0a1c1ba8239286e1f0c0ea859880ab0e7c1a48553007654e42a28c2b0c1a15343a587570e7e02240cc98f1013a115c48b937115323662020c281051500ee02a803b0ff2040a01dc11d003a0d246b9809526e2042401d8389002e0104216841f2c9a412208ec01d01fb0d2407e41038206046e08d82c482070d2453c80fd80ea256202ac349011216642b39413059602743a585d900a902561a48089155204f41a481530792025407e874331be63a4117810306de58c207ec0fd027a235c1a4815307924dc404a811b0d9e027c0bb899f00e60474117844d0836079411882292c8a243c5084177ac7e0eb209ec095069203f43a78177027a01cc293975f050e668a09ec0fd0e9e05dc08d834902a60f2404a93df046e4dc420d89db069202241268a9906160a34141975f027905de0a9874306920f249b880950236276c20d93df0daa08dc1ca82750422149a07ec34902a60f249b8811b0e7e1d445c580fd28760794118891681fb054c3a587570e7e0d249b8809501fa0aec13a8d9882a71d3c36b809502361e8409cc05f260104261a4810905063a7a04ac349011201f403b813902ee0a94151829f04ae09cc3e0821502a6065c1e085271d3e3204c0980950302061415f84bb30f207aa04ac2990129065e0a983490112095c3e0829f053201dc0cb8213133e01cc0bf84a10579084e0a987c100ee01f404481852bfe084c15ecc81302612ec9e4421582ee04e410a818502f60a7c01d815e842b05dc14f8349053204e44cf807302fe0db20bbc3490792067ccee8349079204e403e811b0e4650ec2938211042a0bb40bb82bc85db0854391837102f60af611b830b08ce16c211bc09709fa16c210ac72327b6667c6158755061508461a483c926e2022417a820f268250dc3e08239134e113209cc07702360d24044873f0eae1d443a58139030205ec1ba8211042a0f245c58aab046250ec06c830b041e4d04139958084635914ab384c8842b05ec03e829905460a7c10a82372ace0bb2108c139069206041ba817b0a821d2c39f811b26220af40d09527046104e63a587510e7e046c1a48089133e01cc0bb81390162153418d95a9046208445c584c98a2e16c2118c74b0ea21cfc03e82310a2a5e4c11b431b8e961d443ab873f00fa003c2d89801046e2a64018956730b9046e1a48e9103060aec1a481830636046c3098c81050e3c0a08dc4c90692046c9b883c90c2a2f94131861302bd13261a4827503060c6c08d8723053e35cc18595390a8a30aa13ac27904ea01ca18dc2830635046e08d993a86db1284673411b86923a442a286152876047c08d84c485070a0c539411b854a0f04c3c836d023607aa262c34927cd02561a48073081a128404a83c909560d2403984a1133e320414082bb02fe339a250c1092df90d161a28d2e889f113c5cf4307830a0e9caa7975f069260b413c830687cb2dac45f8b6e860f64642069691060d0d661f88b02825704ac1f1833932160b42161c2bb065e0b0c5e4835781462e1a095c12b06730f941f8880685a3108c49f83ed16c104ae0c28ea106b104a620a8804822f266c1ab81908123632c25e85ed0df65afca5e94210d3e14fc27d98f1012204ac22a895305a260f414e9782815f0dc44cf80af02521bc459740f583fa005c19c81c101ea404430c900481eb135c0c3817f067206fc0e08117037a01240d3818500fa3ed480690091fea3ebc7fc857509823fa413780f52f990ce626b81a702f206140bf818702c201f47d88fc71f7a3f24afe85751092213447289011f9e12847e581c70bd23efcbdd99451f9a13047dd826f0c323f147dd84c5006e14c424984c901ea0ce47e0941d0b1a012c7e18fb91c1e19ba250c4a11f51135e0bc84d70c223f3a26bc1c134190266c9287490e9a1bc422380988983576cbb382f90dee2ac2250c1bd038a3f2a248c1c5038240da22dc1bd2131062e0c581cd039e071c811444b839e073481843c3a07e072c87e43958d8a37ca1bbd2a9039641f211dd5270475091603c8632833b0b2c03dc24506ee076c007807b0c2263c430c8d0f01fe0a644a7992d08362a4c652845b033909161bb800f00f664b43fd8a5280f7003c1bb81db1a1e01ec07f8299325a08040c383950e4a1c0c367805527f2253c122982d0762067411586af09410e5626f88130c3501ee007992d06ee09140ed98bf2762267c00b80430002) (ReplayFast.packedGroup 6 0x27d40a890eb039a437a056c04910aa216445480ad25c60d34c1492c4815b17fc0e681b52399016e0c081830d92013cbd793010c161b140d4940b073605b42c381211852366c279819115fe06d428095f2809f060c36286c9260206a41cd85ef0bca1b2c0c0816d319615842c3962d1b1616cc2d895ed00be6004c9698bf009e016c0568d9b00920322056c7dd03b262fcc9698010e62326417b81ed06120d7c0568b570cfe15aa02dd8bf325a16c4c008d8b0e62161c295805b019207b405180ac83db2fe435a8d1081930ecc6e480010ca630a46cd80c9146605a42bb8b7909ca09c42b5404fb17e1b14a0586cb0d921cc424f86af0cde30e454e828117f2086460f819f0342068c204804e830706040b68731319615840c1992d03da080cb168d8b0b6616c40fd839b317e6004ca08c39015a1cc421c856a815b2de405692f121da15dc9634203840607b40c098cb030664b40b685870c165ebc30a931d06424b8484a92f522b2142c0e58694840705b42f2931d03da5c5c0c881fbb1e24c742b0962d0b62617430d41ed8302632c0c1816d0e62158401081a90c2e4c74b168d8b0b626004ca08ae3317e028c0818b7d170e2ddc5bc8b8303da067c4fc85fb002d07b65bc80ad1a4d060e0b68183004206a498e98f1032206ba0d9c3f1036506462dd81810e62632c051810301a62d3c5c38b83033e36fc385819083670e6477d41af8ac258b42d8985d0865060e39898cb058a16ec2e785d103060e6c98e97170aae01e416180d301461c2c5a78b8307e206461cc802283070b140c098cb0306067c0c880a301a6065e5a78461170506460c08183033e18842f7873102ca5ae41d4873119ae108c1e884588307060cb5c947b030218842eb82c502da1cc40af819102b239ecc4383fb08360edc3e64191812e158423885a50a4606441798cdc8307060431085ef0bca05b4c65804f298a537c0af4181b196158498c8195096617942f7804f030205b40f683e3032a1cc402f85ef0bca12cc2b093193196028c15680d3169e11745c341818ac2178c3648731032a17bc259931902da632c305962d1b1616c4ca080a3055a2e0c6b78ad1170d05b639898cb0ac205b40a985e50bde06a408c93190966013e3988017014613445a78b87009e2de20b6c731319605b4980931d032a5b0436781e52a92040a0b6c731319606a41cd816d033e175c00981e303ca04e49228485020505b62f785e50e62632c2b093190966028c1568b4f170e2de41f8845c82a7632c98e81950026597c52f93de8233004cb2f82c480e707ec00040578cfa1a2c2d68b56804b09ac21140218fd20094010880d1016015c15580731bb20f746368153082a222c08c415384d62a245bc40d7b0b20dc202bc7e9004a0084405805701ae203440581650fd200940108153199601cc6ec8dd51b8a2db41748dd082a7035c3f4802500422034405811902a60f4455a415382a60f446c6415387a206ba08ccdd51aba0ff421140d7901a202c0b287e9004a0084445841300ae01cc6ec8dd508ee3574211881b06321b7c0d983db07321ebc03496ef1a52245406b40738fd2202c1e8892c80af375c1e88780807b0d2c44e822900e609e4293402b871e10ac20e4021803a015c17e802b0336015c0d4944700ae54c401e802100560e3c1d8880d0352648c08c8153066205b427180170662373c0fd85f7188505b61cb8e4082a7008408c8057035263c423581a1051e648ca98802b101a1cb4188818304a264f430e802f040d04660d4805700560e3c1d8880d032d00f602b81a9045e054a010c0570042004c17e4021803a015c17e98bf00ae203417e81192a6249ec0c0982d1456108c40580570056186430b81a9101a0bf44458d0f305a1abcc7881192a6249ecc268181042a28ac23d825d071e38840b6834906e607fc010803d1dc22c8201ec80d16b6015c44581a9305a63c468781192a6249ec0c08a2b04ba1abc01e867f16ae08b4235416d82da31641ee8d8282db341c1c7837b164200dc0b68d751a5a348c051945483030d24015838f0fba62fc0c08372823300acc578d1680d70eac101806b208100ae02b82fd003a046411880890056015c30b86190352642c3ee888b31e2343cc16821508f6553c12e85b1116e084c0a28ce08463007408c80570462551cae88013024a1efc6b083ca846304641d3801d00ae185c30c81a910160bf4383888b31e2343c10a847b0b62051445b8e3707b634e210ac88b2ff621aa109c47b0b62051445b8e311afa23b460641838e5a4e6a08cc11900ae084c0c181a904620852119c635084508c60d38c37045f648c9f54215803a005a08cc21300ae0462109c05705fa4fe402b81a9003a511ca6f4145828a44c4899858d2259084620e842132a1060e0c183a6832f648ca2394cf1856138c30e802f072d060e02b81a926e21b4436b94448303015ca98880d053e1cb4739822d0466222c3968d7704b638720bbc1c1038a40c209ec34912b1047e83c81bd226501a63c687af14e1015e20887f90ff62034405813d02a6005c1df8411081e015cbc1988729ea098c00795eb086601a421f405787821044207811f00ae53bcb2f93df133e10ccadf8177001e10fa02bc40f0302060c5298056830730dc4cf819a823f0efc1e08411081e047cab7843302ee06045298057001e))) (q (ReplayFast.packedGroup 6 0x22f406589451f55032e06582e704a619ea069c96f0191031e40784510042255440780b708a235940638949261203261cb8a90818f35941cc8c4b0036377a05bc1a9004267541f580b7063a5b1c45e8b56816f00841d8880f1a5d027e245931a81332ed421c833e812b23dc5c3408f83520002030c6190001016e01088108047013c07e401f9a1e60b4357401b80b6023c00d839b2d82007cb8b802280b7006c047839b26021b3c17d96c1003e5c5c0ca98cb0ac2016c0eb848903ca28f416281f10b6e3a54bd782ff0a1e0e9c0cd80d3219a49842bd926680b7154c2aa93010d9e1b5c36498f1263a15840fd85d10576018402d877f0cae61742dc408f80360e6c00f801b26020654a54811903f618540af40618d9e1b5c02d99a300c21e5a02dc3371bca09f4166877f0431007e00d860d0c26186498e98f1035e007c0a9880f027209340ca81230d9e1b24597809529de55bc021819b1f560f6c5d1401f803618340ca86130c324c74c7881af03ca078cb60856102460b1c09c809f0042013c00f880f0eae28f464e80f70dae0a9c169822705e2086200fd6c11a5d006ec65801f003600840d4931d2d82016c407808f1b5a034c66b80b706721ed453a99712f55023e00d805b101e007c0d481952d8210cc04781fd2bda58f44ac80f680b7007c00d81a92d820084011c04f1a5d006e00f804f003618842f780230f7e18b460d81428047006c31085ef003e008c1cf85390046007cb73801b0c4210cc2e785ef073e143c20b88e906d23732011c01b0c4217bc2f2801f009e632c5e28d2f076207cc1cb83e30191006ea07801f00b6076cb739691319664b40cf80230036069c02785871a5e171c04c85390cc5026695592a121023fec077850b010a58d202dc0230036013c2b081950bc62b6402d860b2bf616c424f8e9b178a12c41d899d512ae2f1a011c01f2dce632c2b081df03ae129c17e93190bc62b64b2e80231a865d7c1e980f680470bf4081401f803e008c04784332cbe18240ca408f80263b4a011c01f2ade013cc658561023206541ea85e32db21b24367802302f2182c68791b108ae1d7c5ad8bc507760e5ca828b9e8047158400f81190bc6130c56c84330b524dcc08b812500460f1407b40238ac2007c08c85e3098610cc2d48117074e5b6498c804f083202641d8810b16b5007e2b0801f0046521498c931b097a06a4a3d841908360b3c17781a103461cbc410815915a610241818219011e10cc613864f0f49023e00f856100464c6498d81a928f6106c4108c990e5e11b4b5c80d9305a3bf2011c01f011e031c06c8d0f004503660278bc516b6006c20c841b33aa0c1c085401b8036182cb8b40c7809e023c5ad801f3196158421980c70c4217942f780d90f7e599c4cd83b1074e042e7688ec081b32f145ad83e333aa0e5c064cbc7179227cc6ff40c78b76013c5e28b5b0f5e0f8c0108609102267549808381072e1b24ade87e712de3b443c4955e811f007cb9184190836023c21985cf0ba20c9c04c8609101e4c040ca820b1d265ebcb67899f018e10fa04cd723083610cc2e785d1064e106417789db3196188474e875f0ec20f5c2f7977d0de2042c16781a30f4a21cc06c957f00f23bf2047c01f2e46106420d89db060e343cc1680231d3a0df402d98bf015e10fa02dc1950c1624f2011c5610c22185cc788e96803f005c04c8023009e632c2b0805b011e03e406496b926324c6c25e846d1cf664b4308982d30020fdc1f483ef1b6a35ac6bd8db11b56007c3568b570d0215aa064c0f9064212fa047c05b0132008c027808f0a020fdc04c804f0ac20fa41f783f31ad636c466082fd03463bc4391829f1a1e60b411e942d1d2e58b4733408f87ee023a04cc0212489023e1f78d85156636c202dc0233196016c308860b1a1e60b492285b12bda24f4aa79801317e023c190820d12b227ec3e78d170bf6136a047c04f004618443058d0f305a1584b16954f013224f4c5f808e81332f143578446811f2acc05a87210dee026477e405b8046013c2b09301263a63c4c91932b305a343c74b85cf0c2e08f46a184371791008e02784330ba2016cb31975f050e57ac01180c9011e4c0498e99231d26529c5ad8bc509fe386a064c04f019218249808e932b8103263b095c0804710ccb3182870ba25d7c1c7804f0046032430492450ec2286461a40c9850e013c98081953246188436b8e93048a21ec2b14023886616ec02780c926024c74c9186211d2630442b18bc518321c5c01140c98866013c2f786090ec24aac1cb83d11865016e00b843300b6182404780ad815a38f48f440ad839a06ec88a408f8c1215b202dd9230c4210ccc6593011d2a0654bd7805b002e36b40cd8dbf24c2499c86691b917ba23fa02dc19508665ebc980809f31e20d72027c04f0ba2173c39881830d924c041cd81813196016c06497af0d961b2436296b918f660ec29283b70d4e025c25d85a517f2190c1b18ab9183e067c10e405b83061b2402793010d8a06a4a0598cb00b6292c0c8405b8302060c364804f2f5e4c0430585d10b9e0e6c0d486c502da632c2c3805b0192140463d983b015a2b2c1118dc9229e3f3c8a1911f222a098477b804b1cc2023a064c1830d92013c98086c50352502c0c840ad8d8a140463d983b193203ec5658223052e09840b3835f015a) (q (ReplayFast.packedGroup 6 0x2dec375878b0ffa034c0ab8d911b260c6402941578f7e1ef401080730ffa104410c8b0d01a62ea43df87671755034e37b88ab0f6e034a06cc157241e036c83d4073804208643df877f04ba01cc12d823101b231145e9950f1909036601087bf2a620e9c297926c80e7036401087bd0f7e295c0399531074e14bc9078b550846091c5d440d984ba008410c87bd0f7e1dccaa996453272095c52b80732a6259fc29780d884af1ef406d87bf04b6095a12ec0212fc5096e12d83f307de32d212dcbdb07da2faa12bc7bd267a64e4aa987bf2102094c223802f04b609740618bd304ae308a12ecc4504ae33d212dcc851c66095e38f946e84a7309467b80c31c6908c611894df079508663df83dd03f501ce02d8072829b324473b8cf7178a235c0a68e70836f06dc10c825187b6010a10ccbcd1ab20d246d681b700820f744a18b1900f60f2206bc219036e0f6c02180bf07ba2c646ad8dad04a2020c196830901ad09460db83db0086086405f82831ab60f7458c88d717762f345e48b610a4e1ebc1cc8a68849b0f6c0db42458b763bea121c24322a23aac8ab424384864b9c2ca92cc84873aac96a423f8d8e54c211cd1a108b6457211bd1030396410a033c1cb00cd08c614f9532845f08bc1ed81f084130d241044045808a080a008c011087d05c600881708227004408940e38022038a117c011060908a600882c0844f00446904223802238b210cc01120c5016e008805a842b00446cb4213802233e2108c0111c6d08360088c14840f00445e5420580223a02101c011162d07f60088b5e83f700445d741f180222dca0f6c011174507660088bc083af00445ca41d380222f1a0dbc011179d06ce0088e78835f00446fb4191802239f20c1c0110e09060600887a482e709c4134916e82bb18bc0ae8b9680470084afa802282db153438f84b9050a132a0b2c0212a45057e8d081a92339015e008878b05aa0e3c39886df0632016c00083312486015c9cb8d1b0b5a24e45ab89030c7e086c4d58b4c82a7054c7f082b11fbd054e15b82b523dd05460088dcc827312f409c41298a8a1c840108e9d0251050e0088eb502c903de00880f680e70cc4039402b8056084209cc5df0bb615a459741219d7e1534682410b811254c4132956c8207158416340538f56014a063c3a716f2345c06340fd973e028c5bc40d988724a52069c545291267aca4d40cb836e568470992bc8193188430d8d431d36061c18740c79fee4a44269927681830f7c7f9927280e3028c03840b786aa2e7a04cc01b03850046008940e80e32e1c0228b0680a71a1424d4011894600444078bc50722006c7058011101e06a4b2a8b47178a1f4c45e8b5d175a014c5db879b1741004640781a9117a026400896550e02036400d8c17173e2d6c5d585c50b7a06ca008c099101e06a4008802100e231cc05b80c1189e61541c9841a81831ea40088099101e06a403880b7188e56944b783f5159222f4587878d0cee22441fa87a90fa6318c27a845f0b16006c64740b7917a2c3c31487a90fa6318c1cc83f12bca326c05b8c4f067a030433e99fb12762524984888f15224e7c4ea84050e2e164c1208c8727b6323a060c0d3067a0fc41cc95e519361e343d487d31122241427a89d5080a03042c586b8816f31cc63183f1117a2c3c1cc95e519361ca416a878d13de1ea4b299327069250ec08186db031a2f54647839701920524b65959f12de265c0b981f90b822244349834280e3203c0088099004201c204cc1a9117a004404c80b707d6209c587823f0f52031c70b833b32fe0e2a05bc099004267540d488bd2caa1c041f58b5732121a2cad5839d052a32a204cc80f035202645f482052caa0e9c5f487890ef21ddc3b987010e1622f45ec82992a7a5cdc1f195ab104e2d5c4b78399036624142dd844f0c023eac5d388150b5d02660d488bd00222c3c11f8099016e03f40658c5681fb0e641f888be81971a2cc8487a9067e50ec4b7991b187d02de0d488bd00222c3c1ac80b6813306a445e8011161e032c04c80b6819706a445e8011161e1a2c11f87a901125c2c04c88272d8e25c44b786ef12320cfc6f58c6c818f2c3c05bd6c70db222fa04cc3f70d0d00460638451016e0aa440781a9004222f40659653264e1b1400881030726615404c878d07c6594c36d83490f522d6c20d83972b7a567c4b78997092e241434980fd1846180460c40fdb0aa0f8cade896f11220b545ad83990cbe4c9c0c687a9175626ec07e41038f82074c48b40fd82925b2c2e184c6813322f45da40118132203c0d480c7019661541f196530db60d2422887a901fa0e646d2801127b903f60d480c7019661541f184512bca203c5de4099901e06a406380cb30aa0f8cb2986db117a11443d48e8327ba02644b740cb901e06a445e84511432036406583d91a3a353c6a883992bc903663c687911a9d032e4078451074e008406583d905520cc43d48d1d195a28d419a8a310732569438c852d243e25c44b789750366090c20d8887120a22c40d38559316a10c4072849708d1032e0d488bd018e0aa414f872901961dcc3bc87db130a0f2410586d48197203c22880c716b65c2c1d380b7055206a46ed80cb0b760e5cacf40cb81960f6469b40cb873222f406587c1072e56f4acf89710b7a24646a482a11cdd032e3f386cb0d8a) (ReplayFast.packedGroup 6 0x8243be803d058d02660fb814703a100e601c89b080f755b40d08209003e235c59487a717762f346d680d7000210b4214807b179206dc041407b8d160c644658423043626ac04e830723d501e6002804f07b6010c59483d1017e54f400d83b517561bdc4ed8198809f0f7400283db00860f4405f804f1632006c58687b300f217942f6839f0dda2c2c00b879507ee663a03cc3dd07b60014021801b161a0f4405f804f16320e4c00b940912e225bc4b68919120a206400d8b1912ba06849fa98f108d601e458597ab160e12dc6388ddd024101e600d8b0d0f662c4c05b86df13521e543ec822d161e527458a404f803e35cc010862d095500ce3b681770785001600280bb040d00960108dac800b0f44012800516c62dc40f880b307b605445b780430a8a1c840198b6b16ce0c7c5ff868108ea070a019d545094a16b2012c151004a2dd40028b6303e22d940518b6f16e200cc3c586f704a2006c0e199790bca228417d4025800a2d8c01981f116e21e2c0109523004a050c5b6815101ee2d3422c8b650e261eac1cc96e50386118c56f867d0d025652002c03316e207c40278b75000a044c069404f82a2036403d8043017e02645b5804f16ca01e4aa285ad29b21154a734099813200cc0278b65110a108cc848b70809f2dc43d481f1009e026606c8b6e806702640f8803316de034c5b84099813200cc5b780c316ea2dc43d481f10dbe005cd0480b300f6010c05f8e1701222daa061c03316de2dc40f8802102ca4d24a3d8b4d16da1df40e1867506f100ce01980d916c6030c5b881f1016a2d9c3788b6b17fe0262019c0c303524c6c66d81312f4615a404b898b0065030e00b8b7101862dd43d48b65320e25b440c81f101b22d8cbd58b6681872d943988017005e0084b91800507c6070c5b185f7004a09ac061862d0efa0312002cb6f02a203745b28005025103760108b6f03e2054450e871f097205b41ed8043017e0374080852681bb1c7c010854d0dea054450e84b90a0228a4b9180dd070654343b440dd8dea153401081510e3e287425c850114525c8c26584b5319e1da206cc0d916ea0084cfc40d981ba2d94c6581c316e24ed44b7890511d6036407140dd8bda31c437a872102720ca469940d9817e07c43c584d508922d9c2de8c4b0ab6299c2c0404f80f6010c05f86df0166022402781c3276a25bc70b890516d61bec5b38c4b14ce22ba069c3d112ae05443c5807b00861cc45b2839901a60ce46ad88c1122a0f92069c73100b6006c0e182e90ccd02ce05980bb83e207b432a81fc81671cc405980a3032e03f2059c3d100f6010c04480bf16c62d9cbd5838514a2258c4b0895b16d6241c47589052612034c0e180bb01662b340128141062e2c12069c57f14ce312a059cb750f521c2c9cf89050f1602ec12c407b86a608ba03cc7270e060ca42f6813880e705c45d2405783520c8a00cc089003100be01094c300424914401807327e24e9412e802f03862e445b7842304be2ef2017c021248a00bc9d2825d100601cc21181c308b2092c1f392a70b7a0d9a029d4ef33c653b201dc27f0475007e0108073003e0b1401d84110f7e55542078017188206aa01dc07308221efc010801f058a00bc05981d300e6104401087bf003e02cc20787fd07c6014c3de87a70076034c112842303fa080c103805703b100ee039841100421efc00f80b3058a555420787bd1c4600ec03c83a7044e30dc45b820c80f3008400f80828077304c06e80790c61007e0398411081e1ff401080530f7a1efc3bf95d1003e60b468780d92a9e01ec3ee803b1dfa0b94082847f30b21da40a289590f9d00ee03987bd00421ff400f8411305a343c03d954f0f7e57440298545007611fc0cd814481b3007c0398411081e1ff401087bd0efe0364307812e81b360b46878efd09020a641e4407b8c2a08f477e401f80e6103c00f8411004257d4000807b03fd007e03984110f7e5744207802100a61ef43be8773076252f42f183d5025e60b468795f5003e1b24a12860b2a9e0004a5a8465096101ce010955080d349b483d81c9226d015e1cc8149048e1c54449838c80a70084a0d84230f7e0084039841102ae1ff43de8219161a014c37b821f0a2a4bec02b814d095a01a419580d8829b417c90c921b04a614346068d7d0732072c9079727223d036606c876904ce05346c88e7718420e64061907b074e553c041414d848e2fac06190890cc2426a06cce31048e35f2034c0210f7a1efc3d38001097251bc5bd867d00d20b7c16e82d71dce3b8c06c8215048e06ca06cc6eb0d864e4c48280d9293e1c6c73b40d99b2a1e2c21487c880d33d3c82f921924363d2c16c82e10a1a084471886eb1255015ec9c933d3345014e0ab87bf0f7a0864010807308222c340c8814d076201a410a8d911b261e2c36f83db0632014c02b8d1880d30e640348c231c6639d4061824701b101a63b38069036639b41ed88d71a8d06463df87bd043200845868213196a33cc67b8cf50f160e6401786df00a60b14189819c82af108c3df87bd004201cc3fe841104322c340698157029b08146ca814d0879055e3df87bd004201cc3fe841104322c340698157042a06cc3b3819082af1efc3de802100e61ff42088219161a034c1d881570a5e0e6402b8b5a82af1efc3de8219004201cc2088b0d08a6)))) (q (q (ReplayFast.packedGroup 6 0x235205cc01b007a010c00b80b9004a02c46df87b50fe225bc44880c50f06035e01c81fc818b0f6c0fd40b9807a0e9c0cd9292816f00e40eb406f802e0b141a7806e81630f6c103400b92d6002a029c1a927d100ae14c816500a602c41e380b7325a00aa058c29902ca04bc06e80b1025219f410d80830456083c0ce84330b7602e44b5819081730f8c01e840d0846066c6d687b52af625c44b78919120a1d9410398fb176d020e165820b02f5014e1d3803d853255b49b8808300b60374020803d02ca04bca96810b165225ac062817b0252092405c81350cda014a062c29902824dc201ec08300b655b406280d7017200f4b3197af133d02e614c93710172106a041c083047e042418491b102fe267a084c19d0107020c089800105324dc4ab681f5081a003c00b896b06460544084411386920a649b8956d050632640cf8109802e0c8cafb8c83133d01be747806e820f1cdc6db4045821206143d08109030a041c06881a70226076c1d380452ada105c14a8543046a277ccd5410982120e6c30f8189263a6672084c05b01a1008e9a984730211007e00f8023023904160b682170e4e041203cc0790896424c0e4915682070054091810282a301f49ef40adb40652a4056414f80ce06ec0e79024808b00e400b8151044601140d7840d00b6053a0a8c02302a1014ecd6805280471cc4011405580aa014a0ccc7312be9065e39882328193032402940418082014a0c8c87300a502be05780528107020c029418d98e2014a0c1d91100a502e605c805282f7145402940a5814a014a0a7c731029d02d605a805282ef1cc4a00417198fa014a049c09300a505b676f805282cb63a40294157b08a014a0a9ce9b00a5053624e805282972e2c02941479702014a0a2c5bf00a5050e19980528283276c0294139a44e014a099ccdb00a504bec6f80528253624402941218e86014a08ed41300a5041639886ae82031a6c029405b8e62016a07ec75300a503ee3a8805281d71d1402940e38e7e014a06fc72100a5037637b805281b71bd402940d98de2014a06bc32500a503563ab805281a7153402940d18a8a014a062c32b00a5030e3988182817f1d7c02940bd8ec2014a05dc01f0c5a008e02d941b0046108a05bd5272a7a0d441a040b3a24e45dc0de90688047016c02982d50882014c53c8022815b15a406840ab80423942033c1cd00cd029614e80bc814707146a04091837202aa037c1a7029501662f680910889014e01c81d2809b30dc1ad849880971404286836b24fd004e32395c3070d002e64c800e8007002c00180091112012c001800b154e012c001800b08060024181801309c5002e025800b05ee00240f481dd19e2138a005c003001207a40ee81e30096036c445800b00de26b454f80ac8017012cb22800b00065d6c00481e903c6069c02c804d253a462c7fc91fb00a648e4159882e801700240ee804d23ae000cbad81e90096002c029d7a501f6160c08e86f7049d012e001800900a6012c0ee95ce8097012c00491a7014607a421092128147012c8d3800300a64e3c06f9201004e012c00494ed0149014e025800900a607a490981dd234e1094213920b05b64802029c0030012004c029804b234e02cc90980a3035a45c2029c04b234e0a7c02580b3242600242128053241502ce025800300120be490080b3234e10bc444920a8167000c004801380266392056cc6109c50296217920a8027009caa34003897a000c980839b0012000c98881e300265fec02680a502b202b494e40a58012000c98880970246148c2049693014902b600b840b1399029600980a50012000c98881e3015a09b427140ad8026000c98880970012048c0f1804b009a485c291851d068e1022052c00326220a4c00440a389120022001c0130012000c02c804b2d7602740d381e301aa07cc98c8ec70eee1df4602806f21ba462c90996451b723962037ca0100de28fc2008a5880df280420383f914d9004e00481e9013a00240259311193201bc32e80130606469c905842f240102769f589d9263102660df915c81134aac84c81c922b901ee00d8187158d018e0e684f280ab041c03d403b8072080a005c00b005605ec20f800100760ebc13f80108077016c015817b000a01049b896cf1cd5002e00583a70055002e01d80991fc200e407580010016015402d875124661cc47f0808f246e133c29e88df116a17aa02ac0990002015402d8e6b26e2001202ac0990002016c02a80048017026401d80011fc203ac01c8089005602741b0805b00160aa4031923b092a125c91986132469018e2418751246612342498487245e48d4918864d0c12309c26e400b86ca431c03180391fc20d4c05680a5001604cc051884a815b00e41a988350147229c1f083b100090276164815304050266216803ba35a3f6415a803900560264101803b000902668d68fd9056a00e41019531000901ee08280f91dbd01e61bb913a809f02b42b6403d847e10cc162804100b500e600283db0086013cab6818d07a202fca9e83e31652005c03d80790bf250244b988650132235c4b88919007225bc48288910342082400f801b0f4e00f45db878b0f86106c5ab865f05aa5b2c0a498b52b3e0e641c681f90b8209a41a1403d800a0f6c021804f07a202fc594801700f601e4a04896d103254d42f2956d0342) (q (ReplayFast.packedGroup 6 0xc015896b0026002400680431b66033c019828924d21fdc247826f108a0bac01b4047802e000c007802b12d6004c0068043236205fc14480330fee57f44248833150a00d40df8037a556186494f4035a2ba18648a64033801e005c00180430c2245740df92aa80273f2c0df8ff8801f00340018043305a00cc4b580f91b66033c260820101ea00dc01a82b5002600ec1a9800f01ed00d60478061006900de86b8429219100ce02180170066184411c4033801a000c0218017006608e430c803700da011c24980ef099e5ff441b88cd00b614f2023d08b037a453201bc00d0006010c00b80ff09d64d4401b811f0aea57f442688e52f76186402381bd212e001402d80070126600a023c575022240cc8a6849301ce0014059805b000e053201bd01f037a429a01ad0c924b249442ba84cf009500360218035001a4b6c30c92ee806b010c001800d25de06a402d92e7006a402404380ef099e0284bfe92b9106e233429e8535090e125428092cf25da4de421d8101301d00d6c168d0f002e0a444b5817900a100360218187040203e4687982d047a185c03d83150006005c11c956f1365000e021800d0006466430b91a080070034021809b000602448ca80e901de41044b58fd080070294021800d006a000c01b817f09d601d40428fd1232a019446691a100b6411c0af4037806e0294021800d006a000c857804728b2173447d8845010a05e40c290ff026e460a042c00d008660b48d8917704de0eb48c14047801a42bc01b80030086468430c805b232a011c0bc818521fe460c08787c5233e03f48bb826f2f99011e0068043234218648ca805b02be60b46878201052203e47e89041099e07b404283dd015100de00680370146026c052808d0b7a010c0068035305a55bcb41804721fe04342f0954f0732460a052c00d02de05a4857956f21fd028e00680431a1e0384100817f215e15dc02f918e813700340218493232a024630c91a0811b00340468047006f00dc8574047801a010c00b817f2ade36cc8d88201016609bc023408d8086003401a8003002e208cc1f889b006e42bc0bf956f2e9a080487f835302920e8c023d5eb230500de2ba815e806b00dc01a90af09d63f42001c04700064102006c00d0092005c11b808b8086020e00d95d0801b0124021982d12d603e41e68db3019e08040b0818700d60e6c00f800c80bf5afc756400d802e017c04184c10019020e00b910300be461c1bf841b060645ca035c3cf0085012600d8021035201ac00b400da33600048818fd3230e465c858858f009227d4137800c80d704c40ae401f8042007c002405f957e4632021c06b0086005c02f846f0bba06544ec406b8086005c237806780365552026c0070021010e00d804d0085014e1cd80a6809b01342ef864b295212ba026c1a9002e06ac00c805e809705bc1714043859603da01ec14f00ce40ac0dc91088057062c035401d820e386a005c04d0085001e06281f3007a0e9c0cd80071262007400b802b1b66002c0b1402b803a005c01e800712620e9c0cd8053186e04ec02180a5004a357a00ec03d000e0a6400e81db02fe4f5409f401d803a1034211803d000e24c41f181eb131e00ac162401d881a108c01e8043000e0f8c0cd81e1003a016c05c817b00965764219401dabb20b12003c3e3007a066c0218083018a00742068423000e07a40f0808b00b6093438780b10f223bec2dd82c48117022c01e83a7034e066c14c82a901ba02341d0804b0296048486d91c51fee03c4b0f408d884600f41d3819b05320aa4015808d226e47140a397452eb63fda046c6cf01ba00f41d3819b055200ac89b91c5019202fcba282211fed022e01e83a702ce108c0d38043033643cc78a90ad1e2645848c3810f00b606a401291810f6a55ec05c896d02f6012c8be863901e6219c9ba8115109e67cc72e404b81361464c3c4007818a10342118053034e020c01e804307c60e9c0cd82990762022c0f580e3008e012c78a90ad1e2645848c3803702d6039402d81a9004a03748c087b50e3255ec05c897102f612b4046917d0c26035407d8a9522fe060c8c2964502e6001a046c56510da232443f850b011a14d4266890c8097014c01e83a70336028c16291c50096393c04840a380a6069c01e8043074e066c14c83b10552016c06e80b90326218442e883f106621a40518a8d0212184c54a81750aca3f5a084d1bd1c5e1592071c03d074e066c015907a8117069c0ef80e30116407483d90290352185c83b83ff20e9038e87990ad230e06a430b918107fe45fa045c08b0352185c30c80e3014620ec42e819281c74a04868912f07fe4a0a045c08b21b644dc088818f10be2184429883f1266028c2c792870c2a4a32062c017007a010c02980bb049a02962fc801b0189020e04181e70015020e1cf80828057007401e80430336016c0128719017200ac06a80a48173009438c805b01c6029605884330f220912041c0bb083602e402d80a50282020a05cc017007a0e9c0cd80530016046483d81cb226d014e01e819b074e4a4c05c80bb007a0e9c0cd8043021210340294109804a1ed421182d12b3a25bc448810b0212090464b80d682171c646f480b082130094168842300b602c433e80d72b3a25bc448845f007222440aa89050f221ed43e587d303b204e40fd858b1eda) (ReplayFast.packedGroup 5 0xbec01698f100020794b5f85dd0efa108c0ad807f02ee11e407d8157007208a2006d3eb0005000600f802f00b60034018841b005e0034018801b00de06640008037002a62fc3ee8059002e60b4687802307361854c78812d0196065a011c1050079003600d803100b2005c01b84bd013a00fc0068821266e0c8c1cd85470c2a6004c5f80cb0046005c9a8806901ae0e645d04023b17e18541cd80cb1c0e011420c899f018d003600d803100b200bc01b8097019a008c0068a6f097a106400380110186245c116865103aa0a6c2b8811680470334018896b006e025c01f801b013a016400b802f097a013cc5f969126a2061c0118159073602b4c78812d0196001c569821d0536031c37480c2804760b40668d0f012e010c00381a1053e324c01199468087025c07b8ca7054e256201fc05b005d00f66cd80630f9900c60198036805f00dc019801b005e04cc01b803d00ee53d401f8bf501d601fc018814308fa0954beb877d03524c6a01fc02f006e04cc04b81a931e2027a01ec02f0266050c068803703525a4498e84430c3900be0688037006600f42198055040200dc019802f002200dc019802f01a200f421998bf030a037c03e80ae807b00dc019801b0286034401e8443030e188201ec133006e006c74794f501a2050c04b85d5016a03647448181007a0be43058017024e013a01ec0bd028a19ac239821d0b3100de1658004806b01cc12180aa8067067c002402f81ba02d2015cfab01822de200ec8a5199a06d40dc8fa880332fec3504013807a0072006c3012f91002689e929f25324a740b484350b2261aa001c0170086000c00481c1038e003400c83cd227e000c00b80090382010cc16800d00260e6c00c896b079a36cc07c820101ea033c3058d0f0982023c8aa90a9229e44dc137803f00be450a00cc00d002e000c00481c1038a022c81b4013801a010cc168d0f002e000c004806b0922285c033861a801b016c00480490026003c0218017000600240e081c5001a00ac3d0861b003240da006c013002e000c00481c1038a010c00691b1005705e481b400d8026000c00b8009038e071484080431a1e60b41cd802b0026005c00180090382071420c800d206d00aea9181708027010cc168d0f002600bc01095230982014c0b840138036010c4b58003079a343c00b8009038201acb5f805f0c220e6c5508094801f013407b400daa8e106c092829f079100260218083001a000c02180170012003c017802b12d6004c0238033025606fc899912704de03b401b82890222012c0d480350fee15d4be6404b8006005c04c8032806f36cc0214033801e011c91c913d002e))) (q (ReplayFast.packedGroup 4 0x4a242b4984d000e0692004c0010016000c68798f1003e115c006898b0036040c23c801900060c8430b803508320022006c00b000662fcc968d0f31e2115c006801d0c2e481c0cd802a803b002c68780050192186c98083b880330ee430d400d8006002cc5f813c8013005c03c808107ee002495140058002001405d8007001a5bfc038400d8036002c000801700065744190800d00b6004a006c00500060efc005800d001d004e0448abd2102072c89f400db17e2562005c01b0062000c000800b185610cc74794cc8017007400b800d00ae0064006846f2f5e003423798f1000a068c009835d0015004e009805b33490066009805b0589004e006801d002e0064009401d801a00cc0f54019801a11bc00c839b01a6381c010861f01aa373c00e82b5000a001c01d4021801a008400cc00d08de069c00f80010866008c0d498f12fe2009c00e8005000e057432c8025016e00ecc8387d30e2e00643a382b5055e0ae44b88d790362046c76e8503210d009e00f8419000e3772011c00d064500863098322801b00340108ea3000900860068001004210cc0be8023035217b4715815b07aa00b40138005074a29e40038071300e054a011c021086605f402e800c804300341cd82fb18d2003400082fb0c3e00a4c3c8021006607ba010c00d0042) (q (ReplayFast.packedGroup 1 0x5400981350efe2562001c031000a002c0008003305a343c19080090c32285c00b801f0026106400380410021002600180050016002406d94bd031a) (ReplayFast.packedGroup 0 0x1e002c00f80370066005c00185d5317e000419081a90036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38661 : (runProg 6 (evenMask 217) (s38661,get4 s38661 0) p38661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h30 h32 h64 h78 h91 h96 h106 h109 h111 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38661 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3259 u125 125),(R Z6862 u64 64),(R u1 Z4 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4195 u91 91),(R Z7575 u111 111),(R (R Z805 u78 78) u96 96)⟩,⟨Z1568,Z4991,Z1568,Z1568⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z5660 u124 124),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3521,(R Z7008 u64 64),(R u68 Z173 68)⟩,⟨(R u68 Z1012 68),Z4506,Z7718,(R u68 Z1012 68)⟩,⟨Z1817,Z5136,Z1817,Z1817⟩,⟨Z2668,(R Z5814 u124 124),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z372 68),Z3732,Z7186,(R u68 Z372 68)⟩,⟨Z1169,(R (R Z4752 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1977,Z5303,Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z6182,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3975 u14 14) u78 78),Z7349,(R u68 Z586 68)⟩,⟨Z1350,(R (R Z4845 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2160,(R (R Z5461 u91 91) u124 124),Z2160,Z2160⟩,⟨(R u121 Z2942 121),Z6614,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R Z6900 u64 64),(R u65 Z25 65)⟩,⟨Z887,Z4251,Z7635,Z887⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5024,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5700,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩⟩,⟨⟨Z225,Z3593,Z7040,Z225⟩,⟨(R u117 Z1065 117),(R (R Z4578 u106 106) u124 124),(R Z7786 u64 64),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),Z5189,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,Z5923,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z422 65),Z3787,Z7227,(R u65 Z422 65)⟩,⟨Z1205,(R (R Z4772 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2016,(R Z5325 u91 91),Z2016,Z2016⟩,⟨(R u117 Z2835 117),Z6306,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4007 u14 14) u78 78),(R (R Z7396 u64 64) u111 111),(R u109 Z644 109)⟩,⟨(R u32 Z1413 32),(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2217,(R Z5497 u91 91),Z2217,Z2217⟩,⟨(R u121 Z2979 121),(R Z6685 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3390,(R Z6929 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R Z4322 u91 91),Z7663,Z917⟩,⟨(R u65 Z1698 65),Z5059,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R Z5747 u124 124),Z2585,Z2585⟩⟩,⟨⟨Z295,Z3641,Z7096,Z295⟩,⟨Z1114,Z4679,Z7813,Z1114⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5221 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2735 53),Z6022,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3835,(R Z7269 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z4793 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2059,(R (R Z5379 u106 106) u124 124),Z2059,Z2059⟩,⟨Z2894,Z6414,Z2894,Z2894⟩⟩,⟨⟨Z718,(R (R Z4036 u14 14) u78 78),(R Z7441 u111 111),Z718⟩,⟨Z1487,(R (R Z4896 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2250,Z5530,Z2250,Z2250⟩,⟨(R u121 Z3039 121),Z6756,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3446,Z6971,(R u4 Z154 4)⟩,⟨Z970,Z4398,Z7697,Z970⟩,⟨Z1765,(R Z5097 u91 91),Z1765,Z1765⟩,⟨Z2623,(R Z5782 u106 106),Z2623,Z2623⟩⟩,⟨⟨Z334,Z3691,(R Z7151 u64 64),Z334⟩,⟨Z1139,(R (R Z4733 u14 14) u78 78),(R Z7839 u64 64),Z1139⟩,⟨Z1957,Z5259,Z1957,Z1957⟩,⟨(R u53 Z2756 53),Z6094,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z546,Z3876,Z7296,Z546⟩,⟨Z1316,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1316,Z1316⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5425 u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2910,(R Z6489 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z739,Z4142,(R Z7478 u64 64),Z739⟩,⟨(R u30 (R Z1525 u14 14) 30),Z4936,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5556 u124 124),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3206 u94 94) u125 125),Z6820,(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3292,(R Z6875 u111 111),(R u1 Z11 1)⟩,⟨(R u1 Z819 1),Z4206,Z7582,(R u1 Z819 1)⟩,⟨Z1572,(R Z4999 u124 124),Z1572,Z1572⟩,⟨(R u112 Z2492 112),(R Z5670 u106 106),(R u112 Z2492 112),(R u112 Z2492 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3543,(R Z7021 u64 64),(R u1 Z181 1)⟩,⟨Z1023,Z4520,Z7723,Z1023⟩,⟨(R u4 Z1827 4),Z5147,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,Z5856,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z379 68),Z3753,Z7193,(R u68 Z379 68)⟩,⟨Z1177,(R (R Z4757 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1984,Z5308,Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z6214,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3981 u14 14) u78 78),Z7366,(R u68 Z592 68)⟩,⟨Z1363,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1363,Z1363⟩,⟨Z2191,(R (R Z5469 u91 91) u106 106),Z2191,Z2191⟩,⟨Z2946,Z6634,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z6906,(R u65 Z29 65)⟩,⟨Z895,Z4266,(R Z7640 u111 111),Z895⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5042,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5707,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z251,Z3613,(R Z7052 u64 64),Z251⟩,⟨Z1076,Z4598,(R Z7791 u111 111),Z1076⟩,⟨(R u68 Z1863 68),(R Z5193 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2714 u124 124),Z5966,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3801,(R Z7237 u64 64),(R u65 Z430 65)⟩,⟨Z1218,(R (R Z4778 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2026,(R Z5330 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2845 117),Z6326,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z706,(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z7422 u64 64),Z706⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z4871 u14 14) u78 78),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2225,(R Z5501 u91 91),Z2225,Z2225⟩,⟨(R u57 Z3000 57),Z6714,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3417,Z6937,(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R Z4354 u91 91),Z7667,Z938⟩,⟨Z1712,Z5071,Z1712,Z1712⟩,⟨Z2600,(R Z5756 u106 106),Z2600,Z2600⟩⟩,⟨⟨Z306,Z3647,(R Z7115 u111 111),Z306⟩,⟨(R Z1123 u94 94),Z4695,Z7821,(R Z1123 u94 94)⟩,⟨Z1935,Z5229,Z1935,Z1935⟩,⟨(R u117 Z2740 117),Z6038,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z512,Z3858,Z7276,Z512⟩,⟨(R u121 Z1268 121),(R (R Z4797 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2067 112),Z5386,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2898,Z6442,Z2898,Z2898⟩⟩,⟨⟨Z722,(R (R Z4043 u14 14) u78 78),Z7456,Z722⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4900 u14 14) u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2264 u48 48),Z5538,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3074 u64 64),Z6760,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3470,(R Z6979 u111 111),(R u68 Z161 68)⟩,⟨(R u4 Z980 4),Z4414,(R Z7702 u111 111),(R u4 Z980 4)⟩,⟨Z1789,(R Z5101 u91 91),Z1789,Z1789⟩,⟨Z2645,(R (R Z5786 u106 106) u124 124),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z341 4),Z3708,(R Z7169 u64 64),(R u4 Z341 4)⟩,⟨Z1151,(R (R Z4737 u14 14) u78 78),Z7844,Z1151⟩,⟨Z1963,(R Z5265 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z6110,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3880,(R Z7304 u111 111),(R u4 Z555 4)⟩,⟨Z1330,(R (R Z4817 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5429 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2921 57),Z6502,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z748,Z4166,(R (R Z7487 u64 64) u111 111),Z748⟩,⟨(R u32 Z1556 32),(R (R Z4956 u91 91) u106 106),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R Z2370 u14 14) u45 45) u48 48),Z5573,(R (R (R Z2370 u14 14) u45 45) u48 48),(R (R (R Z2370 u14 14) u45 45) u48 48)⟩,⟨Z3211,(R Z6826 u111 111),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3312 u96 96) u124 124),(R (R Z6882 u64 64) u111 111),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4232,Z7599,(R u65 Z843 65)⟩,⟨Z1595,Z5008,Z1595,Z1595⟩,⟨(R u112 Z2496 112),Z5676,(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3575,(R Z7030 u64 64),(R u65 Z206 65)⟩,⟨(R u53 Z1039 53),(R Z4543 u124 124),(R Z7729 u64 64),(R u53 Z1039 53)⟩,⟨(R u4 Z1834 4),(R Z5162 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,(R Z5861 u124 124),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),Z3763,(R Z7199 u111 111),(R u1 Z392 1)⟩,⟨Z1181,(R (R Z4763 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1999,Z5312,Z1999,Z1999⟩,⟨(R u53 Z2817 53),Z6234,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z3986 u14 14) u78 78),(R Z7380 u111 111),(R (R Z621 u14 14) u45 45)⟩,⟨(R u32 Z1395 32),(R (R Z4855 u14 14) u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,(R Z5476 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z6654,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,Z6913,(R u65 Z33 65)⟩,⟨Z903,Z4297,Z7653,Z903⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5051 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5720,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3619,(R Z7067 u64 64),(R Z275 u78 78)⟩,⟨(R u30 Z1087 30),Z4606,Z7801,(R u30 Z1087 30)⟩,⟨(R u53 Z1881 53),(R Z5210 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2718 u124 124),Z5982,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z450,Z3808,Z7243,Z450⟩,⟨(R Z1230 u96 96),(R (R Z4782 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2030,Z5339,Z2030,Z2030⟩,⟨Z2859,Z6342,Z2859,Z2859⟩⟩,⟨⟨Z710,(R (R Z4025 u14 14) u78 78),Z7429,Z710⟩,⟨Z1447,(R (R Z4875 u14 14) u78 78),Z1447,Z1447⟩,⟨(R Z2237 u111 111),(R Z5505 u91 91),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3010 57),Z6731,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3424,Z6942,(R u68 (R u65 Z116 65) 68)⟩,⟨Z944,(R Z4361 u91 91),(R Z7675 u111 111),Z944⟩,⟨Z1736,(R Z5085 u124 124),Z1736,Z1736⟩,⟨Z2605,(R Z5760 u106 106),Z2605,Z2605⟩⟩,⟨⟨Z322,Z3674,Z7122,Z322⟩,⟨(R Z1127 u94 94),Z4716,Z7825,(R Z1127 u94 94)⟩,⟨Z1940,Z5234,Z1940,Z1940⟩,⟨(R u117 Z2745 117),Z6054,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z518,Z3862,Z7283,Z518⟩,⟨(R u121 Z1280 121),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2072,Z5408,Z2072,Z2072⟩,⟨Z2902,Z6450,Z2902,Z2902⟩⟩,⟨⟨Z728,Z4049,(R Z7465 u111 111),Z728⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z4906 u91 91),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 Z2275 112),(R Z5542 u106 106),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6776 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3488,Z6985,(R u68 Z165 68)⟩,⟨(R u4 Z989 4),Z4478,Z7707,(R u4 Z989 4)⟩,⟨Z1802,Z5110,Z1802,Z1802⟩,⟨Z2658,(R Z5804 u124 124),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z351 4),Z3716,Z7176,(R u4 Z351 4)⟩,⟨Z1157,(R (R Z4742 u14 14) u78 78),(R Z7848 u64 64),Z1157⟩,⟨Z1969,Z5279,Z1969,Z1969⟩,⟨(R u117 Z2780 117),Z6138,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3884,(R Z7329 u111 111),(R u4 Z563 4)⟩,⟨(R Z1337 u94 94),(R (R (R Z4823 u14 14) u78 78) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2143,(R Z5448 u91 91),Z2143,Z2143⟩,⟨(R u57 Z2929 57),(R Z6530 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z756 u111 111),Z4174,Z7510,(R Z756 u111 111)⟩,⟨(R u32 Z1560 32),(R (R Z4963 u91 91) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u109 Z2382 109),(R Z5581 u124 124),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3234 u64 64),Z6833,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,Z6886,(R u65 Z20 65)⟩,⟨Z859,Z4240,(R Z7617 u64 64),Z859⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5017 u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u112 Z2500 112),Z5694,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3585,(R (R Z7035 u64 64) u111 111),(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),(R Z4566 u106 106),(R Z7773 u111 111),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z5182,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z5866 u124 124),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z401 1),Z3780,Z7220,(R u1 Z401 1)⟩,⟨(R u32 Z1191 32),(R (R Z4767 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2007,(R Z5318 u91 91),Z2007,Z2007⟩,⟨(R u53 Z2821 53),Z6270,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z7389 u111 111),(R u109 Z638 109)⟩,⟨(R u32 Z1401 32),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2210,(R Z5480 u91 91),Z2210,Z2210⟩,⟨(R u57 Z2954 57),Z6674,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3382,Z6917,(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,(R Z4303 u124 124),(R Z7657 u111 111),Z913⟩,⟨Z1680,(R Z5055 u124 124),Z1680,Z1680⟩,⟨Z2575,Z5738,Z2575,Z2575⟩⟩,⟨⟨(R Z280 u78 78),Z3633,Z7077,(R Z280 u78 78)⟩,⟨(R u30 Z1096 30),(R Z4612 u124 124),(R Z7809 u111 111),(R u30 Z1096 30)⟩,⟨(R u117 Z1907 117),(R Z5217 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6006,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z469,Z3828,Z7259,Z469⟩,⟨(R Z1234 u96 96),(R (R Z4787 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2054 u48 48),Z5364,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2883 u64 64),Z6378,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z714,(R (R Z4032 u14 14) u78 78),Z7435,Z714⟩,⟨Z1458,(R (R Z4892 u14 14) u78 78),Z1458,Z1458⟩,⟨(R Z2241 u111 111),(R Z5522 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3014 57),Z6751,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3430,(R Z6958 u64 64),(R u4 Z145 4)⟩,⟨Z966,(R Z4367 u91 91),(R Z7682 u111 111),Z966⟩,⟨Z1761,(R Z5091 u91 91),Z1761,Z1761⟩,⟨Z2609,(R Z5778 u106 106),Z2609,Z2609⟩⟩,⟨⟨Z329,Z3684,Z7126,Z329⟩,⟨Z1132,(R Z4722 u124 124),(R Z7832 u64 64),Z1132⟩,⟨Z1948,Z5254,Z1948,Z1948⟩,⟨(R (R u117 Z2752 117) u125 125),Z6078,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z541,Z3868,(R Z7289 u64 64),Z541⟩,⟨(R u30 Z1299 30),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2083,(R Z5419 u91 91),Z2083,Z2083⟩,⟨Z2906,Z6474,Z2906,Z2906⟩⟩,⟨⟨Z733,Z4122,Z7472,Z733⟩,⟨(R u32 (R u30 Z1511 30) 32),Z4925,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u109 Z2339 109),(R Z5549 u106 106),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R Z3179 u64 64),Z6784,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3495,(R Z6989 u111 111),(R u68 Z169 68)⟩,⟨(R u68 Z1004 68),Z4498,Z7712,(R u68 Z1004 68)⟩,⟨Z1813,Z5114,Z1813,Z1813⟩,⟨Z2663,Z5809,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z365 68),Z3725,Z7181,(R u68 Z365 68)⟩,⟨Z1163,(R (R (R Z4748 u14 14) u78 78) u124 124),(R (R Z7852 u64 64) u111 111),Z1163⟩,⟨Z1973,Z5283,Z1973,Z1973⟩,⟨(R u117 Z2784 117),(R Z6165 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3959,(R Z7342 u64 64),(R u68 Z577 68)⟩,⟨Z1343,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1343,Z1343⟩,⟨Z2152,(R Z5452 u91 91),Z2152,Z2152⟩,⟨(R u121 Z2934 121),(R Z6598 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u32 Z766 32),Z4184,(R Z7521 u64 64),(R u32 Z766 32)⟩,⟨Z1564,Z4973,Z1564,Z1564⟩,⟨Z2420,Z5654,Z2420,Z2420⟩,⟨Z3244,(R Z6853 u111 111),Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3260 u111 111) u125 125),(R Z6868 u64 64),(R u1 Z8 1)⟩,⟨Z811,Z4198,Z7576,Z811⟩,⟨Z1569,Z4993,Z1569,Z1569⟩,⟨(R (R Z2425 u45 45) u48 48),Z5661,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3536,(R Z7013 u111 111),(R u68 Z174 68)⟩,⟨(R u68 Z1013 68),Z4508,Z7719,(R u68 Z1013 68)⟩,⟨Z1818,Z5137,Z1818,Z1818⟩,⟨Z2669,Z5853,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z373 68),Z3743,(R Z7187 u64 64),(R u68 Z373 68)⟩,⟨Z1172,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1172,Z1172⟩,⟨Z1978,(R Z5304 u124 124),Z1978,Z1978⟩,⟨(R u117 Z2789 117),Z6202,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3976 u14 14) u78 78),(R Z7350 u111 111),(R u68 Z587 68)⟩,⟨Z1353,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1353,Z1353⟩,⟨Z2161,(R Z5462 u91 91),Z2161,Z2161⟩,⟨(R u121 Z2943 121),(R Z6618 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,Z6901,(R u65 Z26 65)⟩,⟨Z888,Z4252,Z7637,Z888⟩,⟨(R u32 Z1611 32),Z5025,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z5702 u124 124),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩⟩,⟨⟨Z228,Z3594,Z7042,Z228⟩,⟨(R u117 Z1067 117),(R (R Z4579 u106 106) u124 124),(R Z7788 u111 111),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R Z5190 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,Z5954,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z424 65),Z3789,Z7229,(R u65 Z424 65)⟩,⟨Z1209,(R (R Z4773 u14 14) u78 78),Z1209,Z1209⟩,⟨Z2022,(R Z5326 u91 91),Z2022,Z2022⟩,⟨(R u117 Z2836 117),Z6314,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4008 u14 14) u78 78),(R Z7397 u64 64),(R u109 Z645 109)⟩,⟨Z1418,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1418,Z1418⟩,⟨Z2219,(R Z5498 u91 91),Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R Z6686 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3412,(R Z6931 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z922,(R Z4327 u91 91),(R Z7664 u111 111),Z922⟩,⟨(R u65 Z1700 65),Z5062,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2597,Z5748,Z2597,Z2597⟩⟩,⟨⟨Z301,Z3642,Z7098,Z301⟩,⟨Z1115,(R Z4683 u124 124),(R Z7814 u64 64),Z1115⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5224,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2736 53),(R Z6026 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3837,(R Z7271 u64 64),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1250 57),(R (R Z4794 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 Z2061 112),(R Z5381 u106 106),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2895,Z6418,Z2895,Z2895⟩⟩,⟨⟨Z719,(R (R (R Z4037 u14 14) u78 78) u124 124),Z7442,Z719⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4897 u14 14) u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2252,Z5531,Z2252,Z2252⟩,⟨(R (R Z3050 u91 91) u124 124),Z6757,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3460,Z6973,(R u4 Z156 4)⟩,⟨(R u4 Z973 4),Z4407,Z7699,(R u4 Z973 4)⟩,⟨Z1782,(R Z5098 u91 91),Z1782,Z1782⟩,⟨Z2634,(R (R Z5783 u106 106) u124 124),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3692,(R Z7162 u64 64),(R u4 Z335 4)⟩,⟨Z1141,(R (R Z4734 u14 14) u78 78),(R (R Z7841 u64 64) u111 111),Z1141⟩,⟨Z1959,Z5262,Z1959,Z1959⟩,⟨(R u53 Z2757 53),(R Z6097 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3877,Z7298,(R u4 Z548 4)⟩,⟨Z1317,(R (R Z4814 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u121 Z2123 121),(R Z5426 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2911,(R Z6490 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z742,Z4143,(R Z7480 u111 111),Z742⟩,⟨Z1553,(R Z4952 u91 91),Z1553,Z1553⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z5557,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R Z3207 u94 94) u125 125),Z6821,(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u112 Z3293 112),(R Z6877 u64 64),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4214 u106 106),(R Z7585 u111 111),(R u1 Z825 1)⟩,⟨Z1573,Z5000,Z1573,Z1573⟩,⟨(R u112 Z2493 112),(R Z5671 u106 106),(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3550,(R Z7024 u111 111),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),Z4538,(R Z7724 u111 111),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),(R (R Z5154 u106 106) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z5858,Z2677,Z2677⟩⟩,⟨⟨Z384,Z3754,Z7194,Z384⟩,⟨Z1178,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1178,Z1178⟩,⟨Z1986,Z5309,Z1986,Z1986⟩,⟨(R u53 Z2808 53),Z6218,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z595,(R (R Z3982 u14 14) u78 78),(R Z7367 u111 111),Z595⟩,⟨Z1364,(R (R Z4850 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2193,(R (R (R Z5470 u91 91) u106 106) u124 124),Z2193,Z2193⟩,⟨(R u57 Z2947 57),(R Z6642 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z6908,(R u65 Z30 65)⟩,⟨Z897,(R Z4274 u106 106),Z7641,Z897⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5043,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5713 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3614,Z7053,(R Z254 u14 14)⟩,⟨(R u30 Z1081 30),Z4599,(R (R Z7795 u64 64) u111 111),(R u30 Z1081 30)⟩,⟨(R u68 Z1864 68),Z5194,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,Z5970,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z431 65),Z3803,Z7239,(R u65 Z431 65)⟩,⟨Z1221,(R (R Z4779 u14 14) u78 78),Z1221,Z1221⟩,⟨(R Z2027 u111 111),Z5331,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2846 117),Z6330,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z707,(R (R Z4014 u14 14) u78 78),Z7423,Z707⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4872 u14 14) u78 78),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2230,(R Z5502 u91 91),Z2230,Z2230⟩,⟨(R u57 Z3001 57),Z6716,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3418,Z6938,(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R Z4355 u91 91),(R Z7670 u111 111),Z940⟩,⟨Z1729,Z5072,Z1729,Z1729⟩,⟨Z2601,(R Z5757 u106 106),Z2601,Z2601⟩⟩,⟨⟨Z315,Z3649,(R Z7117 u64 64),Z315⟩,⟨(R Z1124 u94 94),Z4702,(R Z7822 u64 64),(R Z1124 u94 94)⟩,⟨Z1937,Z5230,Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z6042,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z514,Z3859,(R Z7277 u64 64),Z514⟩,⟨(R u121 Z1270 121),(R (R Z4798 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,(R Z5387 u124 124),Z2068,Z2068⟩,⟨Z2899,(R Z6445 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z723,(R (R Z4044 u14 14) u78 78),(R Z7458 u111 111),Z723⟩,⟨(R Z1499 u125 125),(R (R (R Z4901 u14 14) u78 78) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2267 u48 48),(R Z5539 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3075 u64 64),(R Z6761 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3471,Z6980,(R u68 Z162 68)⟩,⟨(R u4 Z984 4),Z4418,Z7703,(R u4 Z984 4)⟩,⟨Z1790,Z5103,Z1790,Z1790⟩,⟨Z2647,(R (R Z5787 u106 106) u124 124),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z345 4),Z3710,(R (R Z7171 u64 64) u111 111),(R u4 Z345 4)⟩,⟨Z1153,(R (R Z4739 u14 14) u78 78),(R Z7845 u64 64),Z1153⟩,⟨Z1965,Z5266,Z1965,Z1965⟩,⟨(R u53 Z2761 53),Z6114,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3881,Z7305,(R u4 Z557 4)⟩,⟨Z1334,(R (R Z4820 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2137,(R Z5430 u91 91),Z2137,Z2137⟩,⟨(R u57 Z2926 57),Z6510,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z753 u111 111),Z4167,(R Z7488 u64 64),(R Z753 u111 111)⟩,⟨(R u32 Z1557 32),(R Z4957 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2372 u14 14) u45 45) u48 48),Z5575,(R (R (R Z2372 u14 14) u45 45) u48 48),(R (R (R Z2372 u14 14) u45 45) u48 48)⟩,⟨Z3230,Z6827,Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R Z6883 u64 64),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4234,(R Z7602 u111 111),(R u65 Z845 65)⟩,⟨Z1599,(R Z5009 u124 124),Z1599,Z1599⟩,⟨(R u112 Z2497 112),(R Z5677 u124 124),(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3577,(R Z7031 u111 111),(R u65 Z207 65)⟩,⟨Z1044,Z4546,(R (R Z7731 u64 64) u111 111),Z1044⟩,⟨(R u4 Z1836 4),Z5163,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,(R Z5863 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z395 1),Z3775,Z7200,(R u1 Z395 1)⟩,⟨Z1182,(R (R Z4764 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2001,(R Z5313 u91 91),Z2001,Z2001⟩,⟨(R u53 Z2818 53),Z6249,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u45 45),(R (R Z3987 u14 14) u78 78),(R Z7382 u64 64),(R (R Z622 u14 14) u45 45)⟩,⟨Z1396,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1396,Z1396⟩,⟨Z2202,(R Z5477 u91 91),Z2202,Z2202⟩,⟨(R u57 Z2951 57),(R Z6662 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R Z6914 u111 111),(R u65 Z34 65)⟩,⟨Z905,Z4298,Z7654,Z905⟩,⟨Z1659,Z5052,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5721,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3620,Z7070,(R Z276 u78 78)⟩,⟨Z1088,Z4607,Z7803,Z1088⟩,⟨(R u117 Z1900 117),(R Z5211 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z5994,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3823,(R Z7245 u111 111),(R Z461 u14 14)⟩,⟨Z1231,(R (R Z4783 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2033,Z5352,Z2033,Z2033⟩,⟨Z2878,(R Z6346 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z711,(R (R Z4026 u14 14) u78 78),(R Z7431 u111 111),Z711⟩,⟨(R u30 Z1450 30),(R (R Z4889 u14 14) u78 78),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2238 u111 111),(R (R Z5506 u91 91) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3011 57),Z6740,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3425,(R Z6943 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z950,(R Z4362 u91 91),(R Z7677 u64 64),Z950⟩,⟨Z1744,Z5086,Z1744,Z1744⟩,⟨Z2606,(R Z5774 u106 106),Z2606,Z2606⟩⟩,⟨⟨Z323,Z3675,Z7123,Z323⟩,⟨(R Z1128 u94 94),Z4718,(R Z7826 u64 64),(R Z1128 u94 94)⟩,⟨Z1942,(R Z5248 u106 106),Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z6058,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z526,Z3863,(R Z7284 u111 111),Z526⟩,⟨Z1288,(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),Z1288,Z1288⟩,⟨(R u112 Z2073 112),(R Z5415 u124 124),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2903,Z6458,Z2903,Z2903⟩⟩,⟨⟨Z729,Z4073,Z7466,Z729⟩,⟨(R u30 Z1505 30),Z4912,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5545 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6778 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3489,Z6986,(R u68 Z166 68)⟩,⟨(R u4 Z990 4),Z4490,Z7708,(R u4 Z990 4)⟩,⟨Z1803,Z5111,Z1803,Z1803⟩,⟨Z2659,Z5805,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z352 4),Z3719,Z7177,(R u4 Z352 4)⟩,⟨Z1158,(R (R Z4745 u14 14) u78 78),(R Z7849 u111 111),Z1158⟩,⟨Z1970,Z5280,Z1970,Z1970⟩,⟨(R u117 Z2781 117),Z6146,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3885,(R Z7331 u64 64),(R u4 Z564 4)⟩,⟨Z1338,(R (R Z4824 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2147,(R Z5449 u91 91),Z2147,Z2147⟩,⟨(R u121 Z2930 121),Z6570,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z757 u111 111),Z4175,(R Z7511 u64 64),(R Z757 u111 111)⟩,⟨(R u32 Z1561 32),(R Z4964 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2388 112),Z5582,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3235 u64 64),Z6835,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z6889,(R u65 Z21 65)⟩,⟨Z864,(R Z4242 u124 124),(R (R Z7631 u64 64) u111 111),Z864⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5019 u106 106),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z5695 u124 124),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3586,(R Z7036 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),(R Z4567 u106 106),(R Z7775 u64 64),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z5183,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,(R Z5867 u124 124),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z415 65),Z3782,Z7221,(R u65 Z415 65)⟩,⟨(R u32 Z1196 32),(R (R Z4768 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2009,(R Z5322 u91 91),Z2009,Z2009⟩,⟨(R u53 Z2822 53),Z6294,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z639,(R (R Z3994 u14 14) u78 78),(R Z7391 u64 64),Z639⟩,⟨Z1403,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1403,Z1403⟩,⟨Z2212,(R Z5494 u91 91),Z2212,Z2212⟩,⟨(R u57 Z2955 57),(R Z6677 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3384,Z6923,(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,Z4306,Z7658,Z914⟩,⟨(R u65 Z1689 65),Z5056,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z5741,Z2576,Z2576⟩⟩,⟨⟨Z281,Z3635,(R Z7079 u111 111),Z281⟩,⟨Z1103,Z4674,Z7810,Z1103⟩,⟨(R u117 Z1909 117),(R Z5218 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6010,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3829,Z7261,(R Z487 u78 78)⟩,⟨Z1235,(R (R Z4788 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2055 u48 48),Z5367,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2890,Z6394,Z2890,Z2890⟩⟩,⟨⟨Z715,(R (R Z4033 u14 14) u78 78),Z7436,Z715⟩,⟨Z1473,(R (R Z4893 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2242,Z5526,Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z6752,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3441,Z6962,(R u4 Z147 4)⟩,⟨(R Z967 u91 91),(R Z4368 u91 91),(R Z7684 u64 64),(R Z967 u91 91)⟩,⟨(R Z1762 u106 106),(R (R Z5092 u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,(R Z5779 u106 106),Z2610,Z2610⟩⟩,⟨⟨Z330,Z3686,(R Z7127 u64 64),Z330⟩,⟨Z1134,(R Z4726 u124 124),(R Z7834 u111 111),Z1134⟩,⟨Z1949,(R Z5255 u124 124),Z1949,Z1949⟩,⟨Z2753,Z6082,Z2753,Z2753⟩⟩,⟨⟨(R Z543 u91 91),Z3873,(R Z7290 u111 111),(R Z543 u91 91)⟩,⟨(R u30 Z1300 30),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u57 Z2086 57),(R Z5420 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2907,Z6478,Z2907,Z2907⟩⟩,⟨⟨Z734,Z4126,(R Z7473 u64 64),Z734⟩,⟨(R u32 (R u30 Z1513 30) 32),Z4928,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5553,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3195,Z6787,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3498,(R Z6991 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1006 68),Z4499,Z7713,(R u68 Z1006 68)⟩,⟨Z1814,(R Z5128 u106 106),Z1814,Z1814⟩,⟨Z2665,(R Z5811 u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z366 68),Z3726,Z7182,(R u68 Z366 68)⟩,⟨Z1164,(R (R Z4749 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1974,Z5298,Z1974,Z1974⟩,⟨(R u117 Z2785 117),(R Z6166 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3963 u124 124),Z7344,(R u68 Z580 68)⟩,⟨Z1346,(R (R Z4840 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2154,(R Z5453 u91 91),Z2154,Z2154⟩,⟨(R u121 Z2936 121),Z6602,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4186,(R Z7536 u111 111),(R (R Z780 u14 14) u48 48)⟩,⟨Z1565,Z4975,Z1565,Z1565⟩,⟨Z2421,Z5657,Z2421,Z2421⟩,⟨Z3246,(R Z6855 u64 64),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3261 u111 111) u125 125),(R Z6871 u111 111),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4199,(R Z7577 u64 64),(R u1 Z814 1)⟩,⟨Z1570,Z4997,Z1570,Z1570⟩,⟨(R Z2426 u48 48),(R Z5663 u106 106),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3539,(R Z7015 u64 64),(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),(R Z4514 u106 106),(R Z7720 u111 111),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),Z5139,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,(R Z5854 u124 124),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z377 68),Z3749,Z7190,(R u68 Z377 68)⟩,⟨Z1174,(R (R Z4754 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1981,Z5305,Z1981,Z1981⟩,⟨Z2805,Z6206,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3978 u14 14) u78 78),Z7351,(R u68 Z589 68)⟩,⟨Z1355,(R (R Z4847 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2162,(R Z5463 u91 91),Z2162,Z2162⟩,⟨(R u121 Z2944 121),Z6622,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,Z6902,(R u65 Z27 65)⟩,⟨Z890,(R Z4254 u91 91),Z7638,Z890⟩,⟨(R u32 Z1612 32),(R Z5026 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2506 112),Z5703,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3601,Z7044,(R Z249 u14 14)⟩,⟨(R u117 Z1069 117),(R Z4582 u106 106),Z7789,(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R Z5191 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,Z5958,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z427 65),Z3792,Z7232,(R u65 Z427 65)⟩,⟨Z1212,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1212,Z1212⟩,⟨(R Z2024 u111 111),Z5328,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2843 117),Z6318,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7411,(R Z646 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4867 u14 14) u78 78) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2223,(R Z5499 u91 91),Z2223,Z2223⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6698 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3413,Z6934,Z88⟩,⟨Z928,(R (R Z4330 u91 91) u106 106),Z7665,Z928⟩,⟨(R u65 Z1703 65),Z5064,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z5749,Z2598,Z2598⟩⟩,⟨⟨Z302,Z3644,Z7107,Z302⟩,⟨Z1118,Z4686,(R (R Z7816 u64 64) u111 111),Z1118⟩,⟨Z1924,(R Z5225 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6030,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3839,Z7274,Z493⟩,⟨(R u57 Z1251 57),(R (R Z4795 u14 14) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u112 Z2064 112),Z5384,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2896,Z6426,Z2896,Z2896⟩⟩,⟨⟨Z720,(R (R (R Z4040 u14 14) u78 78) u124 124),(R Z7443 u64 64),Z720⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z4898 u14 14) u78 78) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2256,(R Z5532 u106 106),Z2256,Z2256⟩,⟨Z3072,Z6758,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3465,Z6975,(R u4 Z158 4)⟩,⟨(R u4 Z976 4),(R Z4410 u124 124),Z7700,(R u4 Z976 4)⟩,⟨Z1787,(R (R Z5099 u91 91) u124 124),Z1787,Z1787⟩,⟨Z2635,(R Z5784 u106 106),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z339 4),Z3696,(R Z7166 u64 64),(R u4 Z339 4)⟩,⟨Z1146,(R (R Z4735 u14 14) u78 78),(R Z7842 u64 64),Z1146⟩,⟨Z1961,Z5263,Z1961,Z1961⟩,⟨(R u53 Z2758 53),(R Z6098 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3878,Z7299,(R u4 Z551 4)⟩,⟨Z1328,(R (R Z4815 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u121 Z2125 121),(R Z5427 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R Z6491 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z743,(R Z4150 u106 106),(R Z7482 u64 64),Z743⟩,⟨(R u32 Z1554 32),(R Z4954 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2348,Z5558,Z2348,Z2348⟩,⟨(R (R Z3208 u94 94) u125 125),Z6823,(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u112 Z3298 112),(R Z6878 u111 111),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),Z4218,Z7586,(R u1 Z828 1)⟩,⟨Z1593,Z5003,Z1593,Z1593⟩,⟨(R u112 Z2494 112),Z5674,(R u112 Z2494 112),(R u112 Z2494 112)⟩⟩,⟨⟨(R u1 Z187 1),Z3560,(R Z7026 u64 64),(R u1 Z187 1)⟩,⟨(R u53 Z1032 53),Z4539,(R Z7726 u64 64),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),(R Z5155 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z5859,Z2678,Z2678⟩⟩,⟨⟨Z387,Z3756,Z7196,Z387⟩,⟨Z1179,(R (R Z4759 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1995,(R Z5310 u124 124),Z1995,Z1995⟩,⟨(R u53 Z2809 53),(R Z6222 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z599,(R (R Z3983 u14 14) u78 78),(R Z7369 u64 64),Z599⟩,⟨Z1366,(R (R Z4853 u14 14) u78 78),Z1366,Z1366⟩,⟨Z2194,(R (R Z5471 u91 91) u106 106),Z2194,Z2194⟩,⟨(R u57 Z2948 57),Z6646,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z6909,(R u65 Z31 65)⟩,⟨Z899,(R Z4275 u106 106),(R Z7642 u64 64),Z899⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5047,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5715 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z264,Z3616,Z7057,Z264⟩,⟨Z1082,Z4600,(R Z7796 u64 64),Z1082⟩,⟨Z1871,Z5204,Z1871,Z1871⟩,⟨(R Z2716 u124 124),Z5974,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z436,Z3805,Z7241,Z436⟩,⟨Z1224,(R (R Z4780 u14 14) u78 78),Z1224,Z1224⟩,⟨(R Z2028 u111 111),Z5335,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2847 117),Z6334,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z708,(R (R Z4015 u14 14) u78 78),Z7425,Z708⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z4873 u14 14) u78 78) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2235,(R (R Z5503 u91 91) u124 124),Z2235,Z2235⟩,⟨(R u57 Z3002 57),Z6719,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3420,Z6939,(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,(R (R Z4358 u91 91) u124 124),(R Z7672 u64 64),Z941⟩,⟨Z1734,(R Z5073 u91 91),Z1734,Z1734⟩,⟨Z2602,(R (R Z5758 u106 106) u124 124),Z2602,Z2602⟩⟩,⟨⟨Z317,Z3651,Z7119,Z317⟩,⟨Z1125,Z4708,Z7823,Z1125⟩,⟨Z1938,(R Z5232 u124 124),Z1938,Z1938⟩,⟨(R u117 Z2742 117),Z6046,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z515,Z3860,(R Z7280 u111 111),Z515⟩,⟨(R u121 Z1271 121),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2070 112),Z5389,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2900,(R Z6446 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z724,(R (R Z4047 u14 14) u78 78),(R Z7460 u64 64),Z724⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2268 u48 48),Z5540,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3077 u64 64),Z6762,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3472,(R Z6981 u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z986 4),Z4419,(R Z7704 u64 64),(R u4 Z986 4)⟩,⟨Z1796,(R Z5105 u106 106),Z1796,Z1796⟩,⟨Z2648,Z5802,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z346 4),Z3712,(R Z7172 u64 64),(R u4 Z346 4)⟩,⟨Z1154,(R (R Z4740 u14 14) u78 78),(R Z7846 u111 111),Z1154⟩,⟨Z1966,(R (R Z5274 u106 106) u124 124),Z1966,Z1966⟩,⟨(R u53 Z2762 53),Z6126,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3882,(R Z7306 u64 64),(R u4 Z560 4)⟩,⟨(R Z1335 u94 94),(R (R Z4821 u14 14) u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2138,(R (R Z5444 u91 91) u106 106),Z2138,Z2138⟩,⟨(R u57 Z2927 57),(R Z6521 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z754 u111 111),Z4170,Z7501,(R Z754 u111 111)⟩,⟨(R u32 Z1558 32),(R Z4960 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R u109 Z2376 109) 112),Z5576,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨(R Z3232 u64 64),(R Z6828 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,Z6884,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4238,(R Z7604 u64 64),(R u65 Z849 65)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5010,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u112 Z2498 112),Z5678,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3579,(R Z7033 u64 64),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),Z4548,(R Z7732 u64 64),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),Z5164,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,Z5864,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z396 1),Z3776,(R Z7201 u64 64),(R u1 Z396 1)⟩,⟨(R u32 Z1184 32),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2003,(R Z5316 u91 91),Z2003,Z2003⟩,⟨(R u53 Z2819 53),Z6251,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z3988 u14 14) u78 78),(R Z7385 u111 111),(R (R Z623 u14 14) u45 45)⟩,⟨Z1398,(R (R Z4857 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2207,(R (R Z5478 u91 91) u124 124),Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z6666,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3378,Z6915,(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,Z4299,Z7655,Z908⟩,⟨(R u1 Z1663 1),Z5053,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5722 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z277,Z3621,Z7071,Z277⟩,⟨(R u30 Z1090 30),Z4608,Z7806,(R u30 Z1090 30)⟩,⟨(R u117 Z1903 117),(R Z5213 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z5998,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3826,Z7246,(R Z462 u14 14)⟩,⟨(R Z1232 u96 96),(R (R (R Z4784 u14 14) u78 78) u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2051 u48 48),Z5354,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2880 u64 64),Z6358,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z712,(R (R Z4028 u14 14) u78 78),Z7432,Z712⟩,⟨(R u30 Z1453 30),(R (R Z4890 u14 14) u78 78),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2239,(R (R Z5507 u91 91) u124 124),Z2239,Z2239⟩,⟨(R u57 Z3012 57),(R Z6745 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3427,Z6944,(R u68 (R u65 Z118 65) 68)⟩,⟨Z956,(R Z4363 u91 91),(R Z7679 u111 111),Z956⟩,⟨Z1750,Z5087,Z1750,Z1750⟩,⟨Z2607,(R Z5775 u106 106),Z2607,Z2607⟩⟩,⟨⟨Z327,Z3677,Z7124,Z327⟩,⟨Z1129,Z4719,(R Z7827 u111 111),Z1129⟩,⟨Z1945,Z5249,Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z6070,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z532,Z3864,(R Z7286 u64 64),Z532⟩,⟨Z1290,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1290,Z1290⟩,⟨(R u112 Z2076 112),(R Z5416 u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2904,Z6462,Z2904,Z2904⟩⟩,⟨⟨Z731,(R Z4082 u106 106),Z7468,Z731⟩,⟨(R u30 Z1507 30),Z4917,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u109 Z2328 109),(R Z5547 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6781,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3491,Z6987,(R u68 Z167 68)⟩,⟨(R u68 Z999 68),Z4491,(R Z7709 u111 111),(R u68 Z999 68)⟩,⟨Z1805,(R Z5112 u124 124),Z1805,Z1805⟩,⟨Z2660,Z5807,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z353 4),Z3721,Z7179,(R u4 Z353 4)⟩,⟨Z1160,(R (R Z4746 u14 14) u78 78),(R (R Z7850 u64 64) u111 111),Z1160⟩,⟨Z1971,Z5281,Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z6150,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3886,Z7337,(R u4 Z566 4)⟩,⟨(R Z1339 u94 94),(R (R Z4825 u14 14) u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2149,(R Z5450 u91 91),Z2149,Z2149⟩,⟨(R u121 Z2932 121),Z6578,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,(R Z4178 u124 124),Z7513,Z758⟩,⟨(R u32 Z1562 32),(R Z4965 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2418,(R Z5584 u124 124),Z2418,Z2418⟩,⟨Z3237,(R Z6836 u111 111),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z6890,(R u65 Z22 65)⟩,⟨Z882,Z4246,(R Z7632 u64 64),Z882⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5020 u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z5698,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3589,Z7037,(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R Z4574 u106 106),(R Z7779 u111 111),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R Z5184 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2696,(R Z5869 u124 124),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z418 65),Z3784,(R Z7224 u111 111),(R u65 Z418 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2010,(R Z5323 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2833 117),Z6298,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z3996 u14 14) u78 78),(R Z7392 u111 111),(R u109 Z640 109)⟩,⟨(R u32 Z1407 32),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2213,(R Z5495 u91 91),Z2213,Z2213⟩,⟨(R u57 Z2956 57),(R Z6678 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3385,Z6924,(R u68 (R u65 Z62 65) 68)⟩,⟨Z915,Z4310,(R Z7659 u64 64),Z915⟩,⟨(R u65 Z1692 65),Z5057,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z5743,Z2581,Z2581⟩⟩,⟨⟨Z289,Z3637,Z7080,Z289⟩,⟨Z1105,Z4676,(R Z7811 u64 64),Z1105⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5219 u91 91) u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2729 53),Z6014,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3830,(R Z7262 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1239 57),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2056 u48 48),Z5369,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2891,(R Z6398 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z716,(R (R Z4034 u14 14) u78 78),Z7438,Z716⟩,⟨Z1484,(R (R Z4894 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2245,Z5528,Z2245,Z2245⟩,⟨(R u121 Z3036 121),Z6753,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3443,Z6964,(R u4 Z152 4)⟩,⟨(R Z968 u91 91),Z4379,(R (R Z7686 u64 64) u111 111),(R Z968 u91 91)⟩,⟨(R Z1763 u106 106),(R Z5093 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,(R (R Z5780 u106 106) u124 124),Z2611,Z2611⟩⟩,⟨⟨Z332,Z3689,(R Z7142 u111 111),Z332⟩,⟨Z1135,Z4730,Z7835,Z1135⟩,⟨Z1951,Z5256,Z1951,Z1951⟩,⟨(R u53 Z2754 53),(R Z6089 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3874,(R (R Z7291 u64 64) u111 111),(R Z544 u91 91)⟩,⟨Z1302,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1302,Z1302⟩,⟨(R u57 Z2091 57),(R (R Z5421 u91 91) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2908,(R Z6481 u111 111),Z2908,Z2908⟩⟩,⟨⟨Z736,(R Z4130 u91 91),(R Z7476 u111 111),Z736⟩,⟨(R u32 (R u30 Z1515 30) 32),Z4931,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z5554,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3196,(R Z6790 u111 111),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3500,Z7005,(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),(R Z4502 u124 124),(R Z7715 u111 111),(R u68 Z1008 68)⟩,⟨Z1815,Z5129,Z1815,Z1815⟩,⟨Z2666,Z5812,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z367 68),Z3727,Z7184,(R u68 Z367 68)⟩,⟨Z1165,(R (R Z4750 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1975,Z5299,Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6170,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3971,Z7347,(R u68 Z581 68)⟩,⟨Z1347,(R (R Z4843 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2157,(R Z5455 u91 91),Z2157,Z2157⟩,⟨(R u121 Z2937 121),Z6606,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u112 Z791 112),Z4190,(R Z7561 u111 111),(R u112 Z791 112)⟩,⟨Z1566,(R Z4976 u124 124),Z1566,Z1566⟩,⟨(R (R Z2422 u45 45) u48 48),Z5658,(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3255,Z6857,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3263 u111 111) u125 125),(R Z6873 u64 64),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),Z4200,Z7579,(R u1 Z817 1)⟩,⟨Z1571,Z4998,Z1571,Z1571⟩,⟨(R u112 Z2491 112),(R Z5668 u106 106),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3540,(R Z7019 u111 111),(R u1 Z180 1)⟩,⟨(R u68 Z1016 68),Z4517,(R Z7722 u64 64),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),Z5144,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2674,Z5855,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z378 68),Z3750,Z7191,(R u68 Z378 68)⟩,⟨Z1176,(R (R Z4756 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1982,Z5306,Z1982,Z1982⟩,⟨Z2806,Z6210,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z3980 u14 14) u78 78),(R Z7352 u64 64),(R u68 Z590 68)⟩,⟨Z1358,(R (R Z4848 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2189,(R (R Z5464 u91 91) u106 106),Z2189,Z2189⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6626 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z6905,(R u65 Z28 65)⟩,⟨Z892,Z4258,Z7639,Z892⟩,⟨(R u32 Z1614 32),Z5027,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,Z5704,Z2507,Z2507⟩⟩,⟨⟨(R Z250 u14 14),Z3603,(R Z7050 u111 111),(R Z250 u14 14)⟩,⟨Z1070,(R Z4586 u106 106),(R Z7790 u64 64),Z1070⟩,⟨(R u68 Z1862 68),Z5192,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2713 u124 124),Z5962,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3799,(R Z7235 u111 111),(R u65 Z428 65)⟩,⟨Z1215,(R (R Z4775 u14 14) u78 78),Z1215,Z1215⟩,⟨(R Z2025 u111 111),Z5329,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2844 117),Z6322,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z705,(R (R (R Z4011 u14 14) u78 78) u106 106),(R Z7420 u111 111),Z705⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4870 u14 14) u78 78),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2224,(R (R Z5500 u91 91) u124 124),Z2224,Z2224⟩,⟨Z2999,(R Z6710 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3415,Z6935,(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R Z4346 u91 91),(R Z7666 u64 64),Z935⟩,⟨Z1706,Z5069,Z1706,Z1706⟩,⟨Z2599,(R Z5755 u106 106),Z2599,Z2599⟩⟩,⟨⟨Z303,Z3645,Z7109,Z303⟩,⟨Z1121,Z4690,(R Z7817 u64 64),Z1121⟩,⟨Z1928,Z5226,Z1928,Z1928⟩,⟨(R u117 Z2738 117),Z6034,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z500,Z3854,(R Z7275 u111 111),Z500⟩,⟨Z1256,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1256,Z1256⟩,⟨(R u112 Z2065 112),Z5385,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2897,Z6430,Z2897,Z2897⟩⟩,⟨⟨Z721,(R (R Z4042 u14 14) u78 78),Z7455,Z721⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z4899 u14 14) u78 78),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2258,Z5536,Z2258,Z2258⟩,⟨(R Z3073 u64 64),Z6759,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3469,Z6976,(R u68 Z160 68)⟩,⟨(R u4 Z978 4),(R Z4412 u124 124),Z7701,(R u4 Z978 4)⟩,⟨Z1788,(R Z5100 u91 91),Z1788,Z1788⟩,⟨Z2639,(R Z5785 u106 106),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z340 4),Z3707,Z7168,(R u4 Z340 4)⟩,⟨Z1150,(R (R (R Z4736 u14 14) u78 78) u91 91),(R Z7843 u111 111),Z1150⟩,⟨Z1962,Z5264,Z1962,Z1962⟩,⟨(R u53 Z2759 53),(R Z6099 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3879,Z7303,(R u4 Z554 4)⟩,⟨Z1329,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1329,Z1329⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5428 u91 91) u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2918 57),Z6498,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z745,(R Z4152 u106 106),(R Z7486 u111 111),Z745⟩,⟨(R u32 Z1555 32),(R Z4955 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2365,Z5572,Z2365,Z2365⟩,⟨(R (R Z3209 u94 94) u125 125),Z6825,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u112 Z3304 112),(R Z6880 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4230,(R Z7587 u64 64),(R u65 Z840 65)⟩,⟨Z1594,Z5007,Z1594,Z1594⟩,⟨(R u112 Z2495 112),Z5675,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3572,(R Z7028 u111 111),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),Z4540,Z7728,(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),Z5161,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,(R Z5860 u124 124),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z389 1),Z3757,Z7198,(R u1 Z389 1)⟩,⟨Z1180,(R (R Z4762 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1998,(R Z5311 u124 124),Z1998,Z1998⟩,⟨(R u53 Z2810 53),(R Z6230 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z3984 u14 14) u78 78),(R Z7374 u111 111),(R Z620 u14 14)⟩,⟨Z1394,(R (R Z4854 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2196,(R Z5475 u91 91),Z2196,Z2196⟩,⟨(R u57 Z2949 57),(R Z6650 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z6910,(R u65 Z32 65)⟩,⟨Z901,Z4290,Z7652,Z901⟩,⟨(R u32 Z1623 32),Z5049,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5719,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z270,Z3617,(R Z7065 u111 111),Z270⟩,⟨(R u30 Z1084 30),Z4604,Z7797,(R u30 Z1084 30)⟩,⟨(R u53 Z1874 53),(R Z5208 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2717 u124 124),Z5978,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z440,Z3806,Z7242,Z440⟩,⟨(R Z1229 u96 96),(R (R (R Z4781 u14 14) u78 78) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2029 u111 111),Z5338,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2848 117),(R Z6338 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z709,(R (R Z4016 u14 14) u78 78),Z7428,Z709⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4874 u14 14) u78 78),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2236 u111 111),(R Z5504 u91 91),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3003 57),(R Z6728 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3422,Z6940,(R u68 (R u65 Z115 65) 68)⟩,⟨Z942,(R (R Z4359 u91 91) u124 124),Z7674,Z942⟩,⟨Z1735,Z5084,Z1735,Z1735⟩,⟨Z2604,(R Z5759 u106 106),Z2604,Z2604⟩⟩,⟨⟨Z321,Z3671,Z7120,Z321⟩,⟨(R Z1126 u94 94),Z4714,(R Z7824 u111 111),(R Z1126 u94 94)⟩,⟨Z1939,Z5233,Z1939,Z1939⟩,⟨(R u117 Z2744 117),Z6050,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z517,Z3861,(R Z7282 u64 64),Z517⟩,⟨(R u121 Z1279 121),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2071 112),Z5404,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2901,(R Z6447 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z725,(R (R Z4048 u14 14) u78 78),Z7462,Z725⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z4903 u14 14) u78 78),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u112 Z2273 112),Z5541,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3078 u64 64),(R Z6763 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3475,Z6983,(R u68 Z164 68)⟩,⟨(R u4 Z987 4),(R Z4474 u106 106),Z7706,(R u4 Z987 4)⟩,⟨Z1799,Z5106,Z1799,Z1799⟩,⟨Z2649,Z5803,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z347 4),Z3713,Z7173,(R u4 Z347 4)⟩,⟨Z1155,(R (R (R Z4741 u14 14) u78 78) u106 106),(R (R Z7847 u64 64) u111 111),Z1155⟩,⟨Z1968,(R Z5275 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2763 53),Z6134,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3883,Z7320,(R u4 Z561 4)⟩,⟨(R Z1336 u94 94),(R (R Z4822 u14 14) u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2140,(R Z5445 u91 91),Z2140,Z2140⟩,⟨(R u57 Z2928 57),Z6526,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z755 u111 111),Z4173,Z7503,(R Z755 u111 111)⟩,⟨(R u32 Z1559 32),(R Z4961 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 (R u109 Z2377 109) 112),Z5579,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R Z3233 u64 64),Z6831,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,Z6885,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4239,(R Z7615 u111 111),(R u65 Z851 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5012 u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 Z2499 112),Z5693,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3581,(R Z7034 u111 111),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),(R Z4554 u106 106),Z7771,(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z5179,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2684,Z5865,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z398 1),Z3778,(R Z7212 u111 111),(R u1 Z398 1)⟩,⟨Z1186,(R (R Z4766 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2004,(R (R Z5317 u91 91) u106 106),Z2004,Z2004⟩,⟨(R u53 Z2820 53),Z6262,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z637,(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z7387 u64 64),Z637⟩,⟨(R u32 Z1400 32),(R (R Z4858 u14 14) u78 78),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2208,(R Z5479 u91 91),Z2208,Z2208⟩,⟨(R u57 Z2953 57),(R Z6670 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3380,(R Z6916 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,(R Z4302 u124 124),Z7656,Z911⟩,⟨(R u1 Z1666 1),(R Z5054 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z5723,Z2560,Z2560⟩⟩,⟨⟨(R Z279 u78 78),Z3631,Z7076,(R Z279 u78 78)⟩,⟨(R u30 Z1093 30),(R Z4610 u124 124),(R Z7807 u64 64),(R u30 Z1093 30)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5216 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2724 53),Z6002,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z464,Z3827,(R Z7247 u64 64),Z464⟩,⟨(R Z1233 u96 96),(R (R Z4785 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2052 u48 48),Z5359,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2881 u64 64),Z6370,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z713,(R (R Z4031 u14 14) u78 78),(R Z7433 u64 64),Z713⟩,⟨(R u30 Z1455 30),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2240 u111 111),(R Z5508 u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3013 57),Z6749,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3428,(R Z6945 u64 64),(R u4 Z144 4)⟩,⟨(R Z964 u91 91),(R Z4366 u91 91),(R Z7681 u64 64),(R Z964 u91 91)⟩,⟨(R Z1760 u106 106),(R Z5088 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2608,(R (R Z5776 u106 106) u124 124),Z2608,Z2608⟩⟩,⟨⟨Z328,Z3683,(R Z7125 u111 111),Z328⟩,⟨Z1130,Z4720,(R (R Z7831 u64 64) u111 111),Z1130⟩,⟨Z1947,Z5252,Z1947,Z1947⟩,⟨(R u117 Z2751 117),Z6074,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3866,(R Z7287 u111 111),(R Z540 u91 91)⟩,⟨Z1291,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1291,Z1291⟩,⟨Z2079,Z5417,Z2079,Z2079⟩,⟨Z2905,Z6470,Z2905,Z2905⟩⟩,⟨⟨Z732,Z4107,(R Z7471 u111 111),Z732⟩,⟨(R u30 Z1509 30),Z4919,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u109 Z2330 109),(R (R Z5548 u106 106) u124 124),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3158,Z6782,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3493,Z6988,(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),Z4493,(R Z7711 u64 64),(R u68 Z1002 68)⟩,⟨Z1808,Z5113,Z1808,Z1808⟩,⟨Z2661,(R Z5808 u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z361 68),Z3722,Z7180,(R u68 Z361 68)⟩,⟨Z1161,(R (R Z4747 u14 14) u78 78),(R Z7851 u64 64),Z1161⟩,⟨Z1972,(R Z5282 u124 124),Z1972,Z1972⟩,⟨(R u117 Z2783 117),Z6162,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3931,(R Z7340 u111 111),(R u68 Z574 68)⟩,⟨(R Z1340 u94 94),(R (R Z4838 u14 14) u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2151,(R (R Z5451 u91 91) u124 124),Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z6582,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u32 Z764 32),Z4182,Z7514,(R u32 Z764 32)⟩,⟨(R u32 Z1563 32),(R Z4969 u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2419,Z5586,Z2419,Z2419⟩,⟨Z3242,(R Z6838 u64 64),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,(R Z6898 u111 111),(R u65 Z24 65)⟩,⟨Z885,Z4250,Z7634,Z885⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5023,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z5699 u124 124),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3591,Z7038,(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R Z4576 u106 106),(R Z7784 u111 111),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),Z5188,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z5871,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z421 65),Z3786,(R Z7226 u64 64),(R u65 Z421 65)⟩,⟨(R u32 Z1202 32),(R (R Z4770 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2013,(R (R Z5324 u91 91) u124 124),Z2013,Z2013⟩,⟨(R u117 Z2834 117),Z6302,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4002 u14 14) u78 78),(R Z7395 u111 111),(R u109 Z641 109)⟩,⟨Z1409,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1409,Z1409⟩,⟨Z2215,(R (R Z5496 u91 91) u124 124),Z2215,Z2215⟩,⟨(R u121 Z2977 121),Z6682,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3386,Z6928,(R u68 (R u65 Z63 65) 68)⟩,⟨Z916,(R Z4315 u91 91),Z7661,Z916⟩,⟨(R u65 Z1694 65),(R Z5058 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R Z5744 u124 124),Z2582,Z2582⟩⟩,⟨⟨Z291,Z3639,Z7086,Z291⟩,⟨Z1108,Z4678,(R Z7812 u111 111),Z1108⟩,⟨(R u117 Z1913 117),(R Z5220 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R Z6018 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3833,(R Z7264 u64 64),(R Z490 u106 106)⟩,⟨(R u57 Z1242 57),(R (R Z4790 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2058 112),(R Z5370 u124 124),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2893,Z6406,Z2893,Z2893⟩⟩,⟨⟨Z717,(R (R Z4035 u14 14) u78 78),Z7439,Z717⟩,⟨Z1485,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1485,Z1485⟩,⟨Z2246,(R Z5529 u124 124),Z2246,Z2246⟩,⟨(R u121 Z3037 121),Z6755,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3445,(R Z6970 u64 64),(R u4 Z153 4)⟩,⟨(R Z969 u91 91),(R Z4382 u106 106),(R Z7687 u64 64),(R Z969 u91 91)⟩,⟨(R Z1764 u106 106),(R Z5096 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,(R Z5781 u106 106),Z2613,Z2613⟩⟩,⟨⟨Z333,Z3690,(R Z7144 u64 64),Z333⟩,⟨Z1136,Z4732,(R Z7836 u64 64),Z1136⟩,⟨Z1954,(R Z5258 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2755 53),(R Z6090 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z545 u91 91),Z3875,(R Z7292 u64 64),(R Z545 u91 91)⟩,⟨(R u30 Z1305 30),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2093 57),(R Z5422 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2909,Z6486,Z2909,Z2909⟩⟩,⟨⟨Z737,Z4134,Z7477,Z737⟩,⟨(R u30 Z1518 30),Z4935,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5555,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3205 u125 125),Z6797,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3505,(R Z7006 u111 111),(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),(R Z4504 u124 124),(R Z7717 u64 64),(R u68 Z1010 68)⟩,⟨Z1816,Z5134,Z1816,Z1816⟩,⟨Z2667,Z5813,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z371 68),Z3729,(R Z7185 u111 111),(R u68 Z371 68)⟩,⟨Z1167,(R (R Z4751 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1976,(R Z5300 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2787 117),Z6174,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3973 u14 14) u78 78),Z7348,(R u68 Z583 68)⟩,⟨Z1349,(R (R Z4844 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2159,(R Z5458 u91 91),Z2159,Z2159⟩,⟨(R u121 Z2938 121),Z6610,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u112 Z793 112),(R Z4194 u91 91),Z7567,(R u112 Z793 112)⟩,⟨Z1567,Z4977,Z1567,Z1567⟩,⟨(R (R Z2423 u45 45) u48 48),Z5659,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨(R (R Z3258 u111 111) u125 125),Z6861,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38661 ok38661)
