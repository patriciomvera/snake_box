import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40962 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7852564565) (lf 972885277557686304) (lf 90117)) (node (lf 125906229436579) (lf 3408255) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570650179) (lf 15301640246) (lf 5570650179) (lf 5570650179)) (node (lf 122610379350227) (lf 1022424878693253158) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1384593) (lf 1148555360443547838) (lf 8191327243009885143088) (lf 1384593)) (node (lf 6862972516324592599178) (lf 126452897726548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1117018059967332436) (lf 1663051) (lf 1663051)) (node (lf 123709958095064) (lf 1022439174492110918) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 3422724115) (lf 3359023) (lf 7674737355146901635140) (lf 3422724115)) (node (lf 11216124826914660876304) (lf 17046683655) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712209) (lf 1022399588180606988) (lf 1712209) (lf 1712209)) (node (lf 132506789404901) (lf 792711602964267022) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12550627475) (lf 3408215) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 9371981913024715604014) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 15234940950) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584210991) (lf 84672461881366) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1335431) (lf 7986667575) (lf 7010591500505180471332) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 11678031918) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 8265105217603160948794) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853197) (lf 1022435874480783408) (lf 14832853197) (lf 14832853197))) (node (node (lf 11476770955) (lf 3326217) (lf 108863999754296) (lf 11476770955)) (node (lf 95119232770189) (lf 14362001415) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 123159664394326) (lf 51132727140421) (lf 51132727140421)) (node (lf 64328208785445) (lf 14496325720) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 46732801122323) (lf 3178809) (lf 120959567364166) (lf 46732801122323)) (node (lf 3691421747) (lf 11543412780) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 15234859020) (lf 16175079633) (lf 16175079633)) (node (lf 9150666052579048063144) (lf 108861181181966) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14765211788) (lf 3244383) (lf 14765211788) (lf 14765211788)) (node (lf 136901614280873) (lf 1008905279020630068) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804116066455) (lf 90166597550112) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129454063665) (lf 8117459187627968741398) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1613957) (lf 13872496543863466164280) (lf 118758262374436) (lf 1613957)) (node (lf 7046766631) (lf 442373) (lf 7046766631) (lf 7046766631)) (node (lf 13490512067) (lf 1008918473160163404) (lf 13490512067) (lf 13490512067)) (node (lf 17114603743) (lf 12348842040) (lf 17114603743) (lf 17114603743))) (node (node (lf 1171471) (lf 3293461) (lf 972885277557686332) (lf 1171471)) (node (lf 25841409253391) (lf 1035953267547095140) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960662733) (lf 136354072559706) (lf 130306960662733) (lf 130306960662733)) (node (lf 57731273252903) (lf 666609714691473420) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429659287) (lf 3309887) (lf 127558247841886) (lf 14429659287)) (node (lf 64325524332597) (lf 131952938975276) (lf 64325524332597) (lf 64325524332597)) (node (lf 6107586627) (lf 137998641659924) (lf 6107586627) (lf 6107586627)) (node (lf 109412288176133264657432618) (lf 6789140490831622602772) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 122058542596238) (lf 3539303) (lf 122058542596238) (lf 122058542596238)) (node (lf 1126004372998078618) (lf 8855464075059188760628) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287332377) (lf 124809334456352) (lf 53332287332377) (lf 53332287332377)) (node (lf 1085497268139327664) (lf 114359544709146) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 335889) (lf 1040507) (lf 118758396592166) (lf 335889)) (node (lf 15637881001) (lf 963882479503720524) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 126457528238156) (lf 5973286981) (lf 5973286981)) (node (lf 53332690018385) (lf 1022431477373730878) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2214731789) (lf 3391779) (lf 14898937916) (lf 2214731789)) (node (lf 96218744414351) (lf 15435874311) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730823) (lf 9372026978707803340900) (lf 16040730823) (lf 16040730823)) (node (lf 66527500755045) (lf 7231952416195958210572) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14563877015) (lf 3342663) (lf 14563877015) (lf 14563877015)) (node (lf 1098979476296319124) (lf 9150422825756193669166) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995510293) (lf 16845537300) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941613) (lf 936830091722719252) (lf 1941613) (lf 1941613))) (node (node (lf 8338730055520019054755) (lf 3391859) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 12482723894) (lf 17114325179) (lf 17114325179)) (node (lf 1008925627905540248) (lf 1022421580024102948) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007219) (lf 855785088431357984) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 548871) (lf 16712114357) (lf 14496235552) (lf 548871)) (node (lf 125906229502117) (lf 3539327) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 1144040757645852726) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029675210) (lf 972868785621631014) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1646761) (lf 3195139) (lf 120958090969136) (lf 1646761)) (node (lf 33538393350181) (lf 1089620) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 1117019159478976596) (lf 6107521035) (lf 6107521035)) (node (lf 1859683) (lf 1022435876628267088) (lf 1859683) (lf 1859683))) (node (node (lf 5570256915) (lf 3211569) (lf 8560226106682844512324) (lf 5570256915)) (node (lf 11879702673) (lf 9371729710346070769708) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192777) (lf 1022408384273760268) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905372803303) (lf 90169483231246) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14698373275) (lf 3178841) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136297) (lf 9372062977818008420398) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038389123694614) (lf 1022408385213284378) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175194343) (lf 10066591766) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1597579) (lf 17114783975) (lf 8117396144929766834212) (lf 1597579)) (node (lf 127004935774371) (lf 1026919677798285319) (lf 127004935774371) (lf 127004935774371)) (node (lf 918844288368394372) (lf 8855446063959214129210) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690034775) (lf 11811971120) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1155085) (lf 3260685) (lf 8117540271112959230008) (lf 1155085)) (node (lf 130303739076749) (lf 14630469639) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 126458199326806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307766132933) (lf 14764761180) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10182981059645284720644) (lf 3309881) (lf 118761215164496) (lf 10182981059645284720644)) (node (lf 3691405347) (lf 117659287601196) (lf 3691405347) (lf 3691405347)) (node (lf 132505178579145) (lf 1022408384407977998) (lf 132505178579145) (lf 132505178579145)) (node (lf 9150666052578913616040) (lf 122055320911886) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14966546583) (lf 3490145) (lf 14966546583) (lf 14966546583)) (node (lf 1116994424494424216) (lf 1144013269855010868) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076770979996205891734) (lf 124806381305888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577312605488510795824) (lf 8191345243114743496726) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 319495) (lf 136905775456473) (lf 6789194543922755797030) (lf 319495)) (node (lf 3825606697) (lf 139646903238710) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 13690896460) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070935) (lf 124807723647036) (lf 14967070935) (lf 14967070935))) (node (node (lf 96216999387275) (lf 3227927) (lf 999907975236206652) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 1117018059967332359) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 125359358771296) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407277777063) (lf 84671790792716) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1677910037) (lf 3391811) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 139649520484396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1022418280415428628) (lf 14430134419) (lf 14430134419)) (node (lf 1941707) (lf 7674584206371291693076) (lf 1941707) (lf 1941707))) (node (node (lf 158336117121040) (lf 3391851) (lf 158336117121040) (lf 158336117121040)) (node (lf 33539064504365) (lf 8855473082258443518004) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526963769369) (lf 127558583386144) (lf 66526963769369) (lf 66526963769369)) (node (lf 958515) (lf 127553684439066) (lf 958515) (lf 958515)))) (node (node (node (lf 598057) (lf 2056411) (lf 127554489745446) (lf 598057)) (node (lf 3959808043) (lf 1117004866834595916) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 136353133035596) (lf 7047159881) (lf 7047159881)) (node (lf 53332555800609) (lf 12751495230) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5436088337) (lf 3178789) (lf 8117459209618201296958) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 16107044869) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730767) (lf 131956831289446) (lf 16040730767) (lf 16040730767)) (node (lf 62129454243881) (lf 8117423153333391573004) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 972878684850667668) (lf 3490125) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638441930803) (lf 11677630510) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974708232082422267924) (lf 1022407285433204758) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7315693645) (lf 9932603412) (lf 7315693645) (lf 7315693645))) (node (node (lf 29140078370853) (lf 3539315) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 688182) (lf 12819325103) (lf 12819325103)) (node (lf 1117015867454455960) (lf 1130517866685792292) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023603) (lf 12348489760) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 286739) (lf 8121147495) (lf 15570108448) (lf 286739)) (node (lf 8412526040113556504708) (lf 11543814188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1144050653250650166) (lf 1613893) (lf 1613893)) (node (lf 9224371956382669815962) (lf 1044959919260631078) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1812045835) (lf 3416479) (lf 882806686598266936) (lf 1812045835)) (node (lf 33538124849165) (lf 1008923973335646294) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 16107044948) (lf 13758980235) (lf 13758980235)) (node (lf 811043) (lf 1130531063778312272) (lf 811043) (lf 811043))) (node (node (lf 14161191059) (lf 3424565) (lf 118760409858116) (lf 14161191059)) (node (lf 132503030833321) (lf 9371756731943835041836) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716473473078722576) (lf 124803965485068) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 136905372803301) (lf 7231952417295469838350) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14698373275) (lf 3342681) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289750364200) (lf 12080037940) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 122610110881991) (lf 1022425977399590938) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114718439) (lf 7969822184643240591382) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 7158066364012550996100) (lf 2039929) (lf 936838887815741476) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 12080021511) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649892996) (lf 125356808634426) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1576312652513886294) (lf 124806918275128) (lf 1576312652513886294) (lf 1576312652513886294))) (node (node (lf 9887797121270128132100) (lf 3211535) (lf 120958627840056) (lf 9887797121270128132100)) (node (lf 1062946280693907596) (lf 1026943869403299936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 139652339056726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 134705543946405) (lf 15235530846) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 810731505810817156) (lf 3473723) (lf 8191345279398627213400) (lf 810731505810817156)) (node (lf 12148170899) (lf 9371927868729675431980) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 1022431474152505358) (lf 132506252353737) (lf 132506252353737)) (node (lf 892971) (lf 82473304375316) (lf 892971) (lf 892971))) (node (node (lf 12819030159) (lf 3424613) (lf 12819030159) (lf 12819030159)) (node (lf 33539064422427) (lf 9371909858729212428340) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348821) (lf 124807723647008) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057856721) (lf 10335027226) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 101166210285606) (lf 1368199)) (node (lf 11879653543) (lf 1026922978548154426) (lf 11879653543) (lf 11879653543)) (node (lf 15503909063) (lf 8412724216084984234060) (lf 15503909063) (lf 15503909063)) (node (lf 17114587351) (lf 124809065988156) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745222795) (lf 3162395) (lf 999913472794427452) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 15301640199) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 131956428636256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805189808295) (lf 9395503116) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214797333) (lf 3195205) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740181) (lf 9371756733043346669614) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 1022431474555158548) (lf 48933972369477) (lf 48933972369477)) (node (lf 1958091) (lf 7010591491709087449108) (lf 1958091) (lf 1958091))) (node (node (lf 2617548835) (lf 3285391) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 1022408385884373028) (lf 123709622509769) (lf 123709622509769)) (node (lf 811091) (lf 11140382752) (lf 811091) (lf 811091)))) (node (node (node (lf 1253511) (lf 69826438225983) (lf 999895880608219184) (lf 1253511)) (node (lf 11611234467) (lf 13691314252) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1144031961552699476) (lf 15638012103) (lf 15638012103)) (node (lf 12986944728738600517664) (lf 990899676805562436) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 14026940559) (lf 3309861) (lf 8191291221909447508030) (lf 14026940559)) (node (lf 1450033) (lf 16643981317) (lf 1450033) (lf 1450033)) (node (lf 16040648847) (lf 139653412798566) (lf 16040648847) (lf 16040648847)) (node (lf 62129454227497) (lf 120955675049996) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1270046982567772170) (lf 3260753) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 65425170178103) (lf 119858445107246) (lf 65425170178103) (lf 65425170178103)) (node (lf 48934106587159) (lf 124804636573718) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175177933) (lf 7305793440084505690132) (lf 16175177933) (lf 16175177933))) (node (node (lf 88253503491431971867082756) (lf 3424633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12752191664) (lf 1117010363385823286) (lf 12752191664) (lf 12752191664)) (node (lf 51133398212635) (lf 1044959919126413348) (lf 51133398212635) (lf 51133398212635)) (node (lf 1859795) (lf 120952453562400) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1204357) (lf 8523800663) (lf 6789194542823244169252) (lf 1204357)) (node (lf 30239724216359) (lf 837765197262700590) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042054213) (lf 1008908577555513402) (lf 55531042054213) (lf 55531042054213)) (node (lf 51133398294605) (lf 1022424879364341808) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 2885902347) (lf 3211529) (lf 12348522552) (lf 2885902347)) (node (lf 90673421238059478307651596) (lf 1080981567373705302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 8265123247394833252438) (lf 14698504387) (lf 14698504387)) (node (lf 1859747) (lf 990910671921840216) (lf 1859747) (lf 1859747))) (node (node (lf 12013756563) (lf 3408183) (lf 8560226107782356140102) (lf 12013756563)) (node (lf 16174686377) (lf 9371783753541599313964) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1022435872064864268) (lf 16174948557) (lf 16174948557)) (node (lf 136904835899561) (lf 9529950222) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14832279693) (lf 3473755) (lf 14832279693) (lf 14832279693)) (node (lf 11511308765289616048152) (lf 102266661453876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 1022439171539320858) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718383) (lf 10066821142) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 565253) (lf 66528306077753) (lf 108862657576996) (lf 565253)) (node (lf 1384489) (lf 8926167094) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 9372026955618059157562) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140202833862875) (lf 1022435875017654328) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 11611021453) (lf 3178773) (lf 972881979022753852) (lf 11611021453)) (node (lf 26941189349415) (lf 15033475168) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849485) (lf 8486529214475047567450) (lf 121509793849485) (lf 121509793849485)) (node (lf 9003056068993060733092) (lf 639588115048153100) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10256777027746147745798) (lf 3195197) (lf 127557845188696) (lf 10256777027746147745798)) (node (lf 1482805) (lf 125355869110316) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 15234875406) (lf 5839167571) (lf 5839167571)) (node (lf 909355) (lf 81367887249428) (lf 909355) (lf 909355))) (node (node (lf 104463940632718) (lf 3359079) (lf 104463940632718) (lf 104463940632718)) (node (lf 94905178115550791936065562) (lf 9371927873127721943092) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 124808529051680) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919587504) (lf 101165404979226) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 204807) (lf 9187586568371679461560) (lf 104464745218086) (lf 204807)) (node (lf 12416524453) (lf 12482723847) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 9150611993433217990732) (lf 5436416071) (lf 5436416071)) (node (lf 1843297) (lf 811068) (lf 1843297) (lf 1843297))) (node (node (lf 1140973581) (lf 3211553) (lf 14496235580) (lf 1140973581)) (node (lf 97318524477583) (lf 1080990363466727526) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415751) (lf 139653010145376) (lf 14027415751) (lf 14027415751)) (node (lf 9076843046387410583718) (lf 91268860657676) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5972959257) (lf 3211591) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 1116988373153005614) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 1022438071625023508) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056395) (lf 8117396136133673811988) (lf 2056395) (lf 2056395))) (node (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 139650057355316) (lf 69823216672815) (lf 69823216672815)) (node (lf 136903762043033) (lf 124805576097828) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023669) (lf 972874282441244704) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1253509) (lf 14093884496544365527102) (lf 108863462883376) (lf 1253509)) (node (lf 12550791339) (lf 123151745449991) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 15033172052) (lf 14564335817) (lf 14564335817)) (node (lf 123710025212113) (lf 16845930564) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 936845489248256140) (lf 3326247) (lf 118760007204926) (lf 936845489248256140)) (node (lf 62125695672361) (lf 1144050653720461432) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071971074081079438) (lf 127558583541864) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 66528037642281) (lf 81373390077966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269907) (lf 3424597) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407855654) (lf 125356003328046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1022435872735952918) (lf 48934106488855) (lf 48934106488855)) (node (lf 15906480301) (lf 118757188632596) (lf 15906480301) (lf 15906480301))) (node (node (lf 88255274414894044227608580) (lf 3219847) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1507504) (lf 14630469686) (lf 1507504) (lf 1507504)) (node (lf 104576584825608357357961242) (lf 1022418281623388198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007157) (lf 972881979022753824) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155653) (lf 7852564533) (lf 13153894432) (lf 155653)) (node (lf 99517413531813) (lf 3441023) (lf 99517413531813) (lf 99517413531813)) (node (lf 97322144410151951708749891) (lf 1144039658134208566) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610379350171) (lf 1022425978204897318) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1646737) (lf 1148555359906676926) (lf 118759067680816) (lf 1646737)) (node (lf 1417261) (lf 136347495596039) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 15301640276) (lf 6107537483) (lf 6107537483)) (node (lf 123709958095056) (lf 1044959921408114758) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5570207763) (lf 3408175) (lf 8117459212916736180292) (lf 5570207763)) (node (lf 11879702701) (lf 17046757502) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 1022401787203895308) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835916005) (lf 936826793187606542) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14698111123) (lf 3424599) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813353) (lf 131953073193006) (lf 31339772813353) (lf 31339772813353)) (node (lf 65427317907479) (lf 16845553686) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523735143) (lf 828744798566613014) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1597575) (lf 17114800375) (lf 7231952429390097743908) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 11678048302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 117660227125306) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101305037) (lf 1022438073504071728) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3178765) (lf 7969930289725995352120) (lf 13624254603)) (node (lf 97318390243469) (lf 14362402902) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 8486529212276024311894) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076773038304280644) (lf 15235481688) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 46732801155093) (lf 3211577) (lf 122059079008326) (lf 46732801155093)) (node (lf 3959857203) (lf 1144008871808499756) (lf 3959857203) (lf 3959857203)) (node (lf 15101206673) (lf 16845471756) (lf 15101206673) (lf 15101206673)) (node (lf 8855486620552901755048) (lf 114358739402766) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14765162636) (lf 3318163) (lf 14765162636) (lf 14765162636)) (node (lf 136901614280857) (lf 1026919677798547508) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798002144061571270) (lf 124805575901216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312605488510992464) (lf 108861718052886) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1105927) (lf 13872496543863466033208) (lf 8191345250811324891172) (lf 1105927)) (node (lf 3288670245) (lf 1089590) (lf 3288670245) (lf 3288670245)) (node (lf 118210990497987) (lf 1026932871938080844) (lf 118210990497987) (lf 118210990497987)) (node (lf 1843423) (lf 15235219512) (lf 1843423) (lf 1843423))) (node (node (lf 1215980696489771014) (lf 3326229) (lf 990899676335603772) (lf 1215980696489771014)) (node (lf 34637770711055) (lf 1035953267681312868) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 139652607492186) (lf 121510062301325) (lf 121510062301325)) (node (lf 108203214782563847118798918) (lf 7231790286609372577804) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14429642899) (lf 3350935) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 9372026947921477763116) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 1022407285298987028) (lf 6107586579) (lf 6107586579)) (node (lf 1958125) (lf 738671706776043540) (lf 1958125) (lf 1958125))) (node (node (lf 158331889188880) (lf 3228009) (lf 158331889188880) (lf 158331889188880)) (node (lf 1126004372998013082) (lf 9150611980239078457396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426865737) (lf 122052435230752) (lf 66526426865737) (lf 66526426865737)) (node (lf 974965) (lf 118757591285786) (lf 974965) (lf 974965)))) (node (node (node (lf 598033) (lf 1007707) (lf 8191345251910836518950) (lf 598033)) (node (lf 1400875) (lf 1008918475777507404) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 9150666036628746534988) (lf 7047028805) (lf 7047028805)) (node (lf 53332690018337) (lf 972881979761164350) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288473613) (lf 3457315) (lf 15570108476) (lf 3288473613)) (node (lf 105015105872015) (lf 15436144742) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027382927) (lf 136354743648356) (lf 14027382927) (lf 14027382927)) (node (lf 57731273498697) (lf 101164465455116) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12416393365) (lf 3375437) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 102266258800686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 1022401787874983958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194661) (lf 972858889278554132) (lf 7584194661) (lf 7584194661))) (node (node (lf 1351717) (lf 3424627) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 13690830902) (lf 1564847) (lf 1564847)) (node (lf 1117015867454570648) (lf 1022424878559035428) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2056439) (lf 936849882931986464) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155659) (lf 16443547829) (lf 999920069864292384) (lf 155659)) (node (lf 6641602578041397330052) (lf 9060139013) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 16107044918) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029675162) (lf 1022435873809694758) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7379454317793767374980) (lf 3227907) (lf 122057602613296) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 688135) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 15435874388) (lf 1679563) (lf 1679563)) (node (lf 827491) (lf 1022438075651555408) (lf 827491) (lf 827491))) (node (node (lf 10134659219) (lf 3260721) (lf 114362363281476) (lf 10134659219)) (node (lf 16174686383) (lf 6862999537914772619308) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192721) (lf 1022413881831981068) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789404873) (lf 91268994875406) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12550627475) (lf 3211609) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 139649654702126) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110882003) (lf 1022413882771505178) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114734831) (lf 90170020102166) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1335443) (lf 17114783959) (lf 8560118002699601379364) (lf 1335443)) (node (lf 127005338443943) (lf 1116991671687872519) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 123157785346106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825498701915) (lf 15235153968) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 9887652990688889487364) (lf 3293453) (lf 8191327247407931654200) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 14630838362) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344237589254090412032012) (lf 131955757547606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 134705812644037) (lf 15235514460) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10268876947) (lf 3359035) (lf 120960238452816) (lf 10268876947)) (node (lf 3959840787) (lf 9371909854331165917228) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353741) (lf 1022413881966198798) (lf 132506252353741) (lf 132506252353741)) (node (lf 909421) (lf 127552879132686) (lf 909421) (lf 909421))) (node (node (lf 12819062927) (lf 3514795) (lf 12819062927) (lf 12819062927)) (node (lf 1531963) (lf 8043744285419708792884) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 124806918242336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312605488242360368) (lf 120956346138646) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 581639) (lf 136905775325369) (lf 8560081975002093977638) (lf 581639)) (node (lf 7046832169) (lf 139647037456438) (lf 7046832169) (lf 7046832169)) (node (lf 14430036163) (lf 1144026463994544204) (lf 14430036163) (lf 14430036163)) (node (lf 17114587355) (lf 124807857881148) (lf 17114587355) (lf 17114587355))) (node (node (lf 11745239183) (lf 3277079) (lf 13288128572) (lf 11745239183)) (node (lf 91277957880799342247591950) (lf 1117018060974129252) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 8855473106447699329120) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108608413863) (lf 738667307118886924) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214797335) (lf 3457347) (lf 2214797335) (lf 2214797335)) (node (lf 93091568007182266614972436) (lf 8264952088618760306734) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569923) (lf 124804502355988) (lf 14698569923) (lf 14698569923)) (node (lf 1941675) (lf 90169885884436) (lf 1941675) (lf 1941675))) (node (node (lf 1297089471455625232) (lf 3441003) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423171021246464044) (lf 9150620987438333214772) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 103971162662587912732344344) (lf 811040) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 974947) (lf 828752495148040224) (lf 974947) (lf 974947)))) (node (node (node (lf 79791760605869320014184452) (lf 2056379) (lf 828759092486406192) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 13690830853) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 9372062994310682837068) (lf 13490512069) (lf 13490512069)) (node (lf 53332555735073) (lf 16845881406) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5436219409) (lf 3195173) (lf 108864402407486) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 16107217008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 9372026979807314968678) (lf 13624729743) (lf 13624729743)) (node (lf 66527500755017) (lf 104463000387596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 31339772796951) (lf 1144009971320127534) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 1022408384944848918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7315693613) (lf 7969849205141493235732) (lf 7315693613) (lf 7315693613))) (node (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 139646433132598) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 1022435873675477028) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 104457765879840) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 548883) (lf 8121147479) (lf 747687702123823140) (lf 548883)) (node (lf 8412526040113757855876) (lf 11543085063) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 46734412128323) (lf 17046683702) (lf 46734412128323) (lf 46734412128323)) (node (lf 1810525) (lf 15235072038) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3514795) (lf 936849882932019256) (lf 2885787659)) (node (lf 59927477723173) (lf 1026938369496236039) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663171) (lf 16643981396) (lf 1663171) (lf 1663171)) (node (lf 1876195) (lf 13959454800) (lf 1876195) (lf 1876195))) (node (node (lf 10403111059) (lf 3473717) (lf 120959433146436) (lf 10403111059)) (node (lf 11879686289) (lf 11543167020) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461164236816) (lf 1022421578413490188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789388489) (lf 101164599672846) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094669) (lf 3359067) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289750364184) (lf 1144013269854765108) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 135804653084887) (lf 1022431474957811738) (lf 135804653084887) (lf 135804653084887)) (node (lf 1958119) (lf 8117396137233185439766) (lf 1958119) (lf 1958119)))) (node (node (node (lf 106501) (lf 66528440295513) (lf 11006345252) (lf 106501)) (node (lf 1035920284480454790) (lf 12080701492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 1576329145255452758) (lf 1022425979412856888) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 9887797121270329483268) (lf 3244303) (lf 122058139484216) (lf 9887797121270329483268)) (node (lf 1062944631225090188) (lf 1035951068658057312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301387) (lf 8412724223781565628506) (lf 121510062301387) (lf 121510062301387)) (node (lf 9003074085041039229124) (lf 16846143582) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1237015) (lf 3506491) (lf 120960775323736) (lf 1237015)) (node (lf 12550824099) (lf 8855446056262632734764) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 1022435872199081998) (lf 132506252353681) (lf 132506252353681)) (node (lf 909411) (lf 84672327663636) (lf 909411) (lf 909411))) (node (node (lf 14966513807) (lf 3457381) (lf 14966513807) (lf 14966513807)) (node (lf 34638576115739) (lf 8265123228703135580212) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106603593) (lf 138001863180320) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507057660081) (lf 90170288537626) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1630343) (lf 1121531563521933528) (lf 855775192826740774) (lf 1630343)) (node (lf 12416524455) (lf 1026922978682372154) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 123158993305676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827031) (lf 124809334456380) (lf 1827031) (lf 1827031))) (node (node (lf 1171595) (lf 3244315) (lf 13959299132) (lf 1171595)) (node (lf 97318524510375) (lf 15301927012) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 9372026976508780085344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870068535266394310) (lf 6789140486433576091660) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3825410069) (lf 3260741) (lf 3825410069) (lf 3825410069)) (node (lf 99517816152213) (lf 1008901980485500974) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 1130517865612050452) (lf 48933972369429) (lf 48933972369429)) (node (lf 1958059) (lf 7231952420594004721684) (lf 1958059) (lf 1958059))) (node (node (lf 3422855203) (lf 3375473) (lf 3422855203) (lf 3422855203)) (node (lf 34638576148527) (lf 131953475846196) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930391) (lf 747687706351681572) (lf 136904298930391) (lf 136904298930391)) (node (lf 811059) (lf 96761050169376) (lf 811059) (lf 811059)))) (node (node (node (lf 1384583) (lf 14093884496544902529118) (lf 11811651632) (lf 1384583)) (node (lf 12550774955) (lf 1144026464598868044) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 14630469716) (lf 14027399365) (lf 14027399365)) (node (lf 12986944728738600452128) (lf 1022438074846249028) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 11879456909) (lf 3162407) (lf 114361960628286) (lf 11879456909)) (node (lf 62125695688749) (lf 16644087928) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845455) (lf 136355548954736) (lf 16040845455) (lf 16040845455)) (node (lf 66527500738633) (lf 122055186694156) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1270064574753816586) (lf 3342673) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 31339772698647) (lf 8486511175887282241582) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 1022425977131155478) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177901) (lf 107762072190996) (lf 16175177901) (lf 16175177901))) (node (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1556664) (lf 14362001462) (lf 1556664) (lf 1556664)) (node (lf 52232909840411) (lf 15235055652) (lf 52232909840411) (lf 52232909840411)) (node (lf 1859763) (lf 122052099407904) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1335429) (lf 8523800631) (lf 7674638258362913259556) (lf 1335429)) (node (lf 56628540153895) (lf 963865986829303854) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042086981) (lf 12482936890) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555767885) (lf 1022425978875985968) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 5033385995) (lf 3227913) (lf 7969876246530466807864) (lf 5033385995)) (node (lf 90673421238057828838834188) (lf 1117010363385823239) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 8855419057754612645974) (lf 14698504331) (lf 14698504331)) (node (lf 1876069) (lf 1022438076188426328) (lf 1876069) (lf 1876069))) (node (node (lf 14161240211) (lf 3424567) (lf 114362497499206) (lf 14161240211)) (node (lf 16174686353) (lf 8265060173910305767468) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1022438071088152588) (lf 14027432081) (lf 14027432081)) (node (lf 136905372803273) (lf 8117423154432903200782) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10335977612) (lf 3490139) (lf 10335977612) (lf 10335977612)) (node (lf 12416622761) (lf 9371783757939645825076) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 1044959918455324698) (lf 135804250415255) (lf 135804250415255)) (node (lf 1958063) (lf 8117423158830949711894) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1155205) (lf 66528305946681) (lf 114360215797796) (lf 1155205)) (node (lf 2751782949) (lf 117656804573238) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 136351925076026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321435) (lf 1022438074040942648) (lf 15101321435) (lf 15101321435))) (node (node (lf 13758505101) (lf 3195157) (lf 999903577189630012) (lf 13758505101)) (node (lf 34637904994343) (lf 15033171975) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 125358956118106) (lf 121510062301381) (lf 121510062301381)) (node (lf 9003074083391570215076) (lf 7674485122781442850828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 84023517546404981246148614) (lf 3244349) (lf 8560289170271767347292) (lf 84023517546404981246148614)) (node (lf 33538661834773) (lf 9371972904725949218860) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107603027) (lf 16845488142) (lf 6107603027) (lf 6107603027)) (node (lf 811083) (lf 882786895388737556) (lf 811083) (lf 811083))) (node (node (lf 122056126677134) (lf 3408231) (lf 122056126677134) (lf 122056126677134)) (node (lf 94905178124557991190806554) (lf 123157382692916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348761) (lf 118753900298272) (lf 53332287348761) (lf 53332287348761)) (node (lf 8892402629997261095088) (lf 990876586591354906) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 335879) (lf 1121531562716496056) (lf 107763280150566) (lf 335879)) (node (lf 15637749925) (lf 12483354682) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 125358016593996) (lf 5973286983) (lf 5973286983)) (node (lf 53332690051161) (lf 1859644) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 2214731791) (lf 3244321) (lf 999920069864292412) (lf 2214731791)) (node (lf 131403519221927) (lf 1117019160485757030) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966989003) (lf 126459138850916) (lf 14966989003) (lf 14966989003)) (node (lf 9076870067985174806694) (lf 7674638245168773726220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5973155865) (lf 3227975) (lf 5973155865) (lf 5973155865)) (node (lf 134702322458773) (lf 11677384750) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 1022439171136667668) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056363) (lf 101165002326036) (lf 2056363) (lf 2056363))) (node (node (lf 12013838499) (lf 3482023) (lf 12013838499) (lf 12013838499)) (node (lf 1432213954964668462) (lf 981886979388424246) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 136904298930377) (lf 90168208359460) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056437) (lf 999895880608120864) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1384581) (lf 115457101795695841518534718) (lf 7969930285327948841008) (lf 1384581)) (node (lf 11745452171) (lf 123154362794068) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 1144037459110920276) (lf 15638077641) (lf 15638077641)) (node (lf 123710025179345) (lf 1022431477910601798) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1204243) (lf 3375405) (lf 120959030493246) (lf 1204243)) (node (lf 62125695672337) (lf 1144050653854679160) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978771065159822) (lf 2056291) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 108807751456828358694338600) (lf 7305586271203111387150) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269899) (lf 3473749) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 9371972905825460846638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641470535) (lf 1022438071759241238) (lf 52232641470535) (lf 52232641470535)) (node (lf 1957999) (lf 120956211920916) (lf 1957999) (lf 1957999))) (node (node (lf 99517145063587) (lf 3416479) (lf 99517145063587) (lf 99517145063587)) (node (lf 1597507) (lf 1080987063388209206) (lf 1597507) (lf 1597507)) (node (lf 104576584825608357357895706) (lf 124805710315558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131109) (lf 990896377800671264) (lf 8121131109) (lf 8121131109)))))) (node (node (node (node (node (lf 548869) (lf 7852433461) (lf 13288128544) (lf 548869)) (node (lf 125905692598437) (lf 3473791) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 1117019159478976566) (lf 13356277955) (lf 13356277955)) (node (lf 121510733439131) (lf 1022431475763118118) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1384601) (lf 9408965512754617893054) (lf 8191345257408394657840) (lf 1384601)) (node (lf 24741897609229) (lf 136348502523988) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 1144039658134208596) (lf 5167996939) (lf 5167996939)) (node (lf 123709958062288) (lf 15235334214) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1812127763) (lf 3440943) (lf 8560181070686570725444) (lf 1812127763)) (node (lf 132503030849709) (lf 6641611587432091074604) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395921) (lf 124803965255692) (lf 53331750395921) (lf 53331750395921)) (node (lf 128108608659657) (lf 9529720846) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12550627467) (lf 3473751) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813337) (lf 9372026949020989390894) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 124804904779802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7449927727) (lf 972859988789952534) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1204363) (lf 16712130791) (lf 7674674287159932289060) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1144009971790233646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 8265123232001670463546) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160135155916) (lf 1022439173015715888) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 10403045515) (lf 3195149) (lf 8191291218610912624696) (lf 10403045515)) (node (lf 130304007577765) (lf 14630469637) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 125358687682646) (lf 51132727140365) (lf 51132727140365)) (node (lf 107598678076773038304280612) (lf 1022439175968505948) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182836929063844724740) (lf 3227961) (lf 127556637229126) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 8043744281021662281772) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 124804099473422) (lf 16174948497) (lf 16174948497)) (node (lf 9150634525732254580904) (lf 118756785979406) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403111055) (lf 3375457) (lf 10403111055) (lf 10403111055)) (node (lf 16711622825) (lf 1116991671688134708) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 124805710135328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13577312605488510992432) (lf 114359276273686) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 122887) (lf 113643491687329514818043960) (lf 122056797306916) (lf 122887)) (node (lf 3825541157) (lf 442375) (lf 3825541157) (lf 3825541157)) (node (lf 14430052551) (lf 1035940071327039564) (lf 14430052551) (lf 14430052551)) (node (lf 17114603743) (lf 16845832248) (lf 17114603743) (lf 17114603743))) (node (node (lf 9961448974183116652550) (lf 3162391) (lf 999906875724562492) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 1080989262411497479) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 8486529217773582450784) (lf 130306155323533) (lf 130306155323533)) (node (lf 108203214782563847118798886) (lf 81373255860236) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 963853893275631750) (lf 3547567) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661720085) (lf 136350985551916) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1022408384810631188) (lf 14698602707) (lf 14698602707)) (node (lf 1941731) (lf 7010501419716539875348) (lf 1941731) (lf 1941731))) (node (node (lf 1297089471455625232) (lf 3309929) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1126002723126591642) (lf 125356405981236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426865689) (lf 124809468690464) (lf 66526426865689) (lf 66526426865689)) (node (lf 958563) (lf 8191345245313766752282) (lf 958563) (lf 958563)))) (node (node (node (lf 335897) (lf 1007675) (lf 120957419880486) (lf 335897)) (node (lf 3154485291) (lf 1026932874287022156) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 131955086458956) (lf 5973352521) (lf 5973352521)) (node (lf 53332689952801) (lf 1022435875420307518) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957261) (lf 3506467) (lf 7969876249829001691198) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 1144040758115811430) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845521) (lf 9372063007504822370404) (lf 16040845521) (lf 16040845521)) (node (lf 66528037642343) (lf 999876089398919180) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14563877013) (lf 3440973) (lf 14563877013) (lf 14563877013)) (node (lf 1098977826827436180) (lf 9371783754641110941742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762089264516544363790356) (lf 124804636344342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194637) (lf 990873288056471572) (lf 7584194637) (lf 7584194637))) (node (node (lf 24741763391523) (lf 3473779) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114325167) (lf 1144026463994478646) (lf 17114325167) (lf 17114325167)) (node (lf 1117012018962432152) (lf 1022425978070679588) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2023651) (lf 972878680487821344) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 286731) (lf 2023543) (lf 14764703776) (lf 286731)) (node (lf 8412490009117514285188) (lf 1105925) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 1144046255204073526) (lf 14161633475) (lf 14161633475)) (node (lf 9224371956933029609626) (lf 1022438072832983078) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1138699) (lf 3260675) (lf 127555160834096) (lf 1138699)) (node (lf 33538393350157) (lf 1106004) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 1144040757645852756) (lf 13758980291) (lf 13758980291)) (node (lf 843875) (lf 1022439175163199568) (lf 843875) (lf 843875))) (node (node (lf 10403094675) (lf 3309873) (lf 8191327254005001420868) (lf 10403094675)) (node (lf 132503030849681) (lf 8855247897879028072492) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396644407632368042000) (lf 828739303894351884) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136904835915977) (lf 7674638246268285353998) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14698111123) (lf 3227993) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 981883680853508148) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441748167) (lf 124804905009178) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974511) (lf 91269531746326) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1597587) (lf 16577781975) (lf 101166076067876) (lf 1597587)) (node (lf 127005338427555) (lf 12080021509) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 9371954898024021098554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825498701911) (lf 11812167728) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9887797105876965343236) (lf 3326221) (lf 118759604551736) (lf 9887797105876965343236)) (node (lf 1062946280693907620) (lf 1144034161180262490) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947084) (lf 136353804124246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474179749) (lf 16846127196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147925139) (lf 3391803) (lf 122059750096976) (lf 12147925139)) (node (lf 12550840499) (lf 8265123224305089069100) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 124804099702798) (lf 123709085556881) (lf 123709085556881)) (node (lf 893027) (lf 675621310113693716) (lf 893027) (lf 893027))) (node (node (lf 14966546575) (lf 3375461) (lf 14966546575) (lf 14966546575)) (node (lf 34638710399003) (lf 8265105214304626065460) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 138001057775648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312604388730732592) (lf 122055857782806) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1171591) (lf 136905641238745) (lf 96768163708966) (lf 1171591)) (node (lf 7046897705) (lf 963872583899070522) (lf 7046897705) (lf 7046897705)) (node (lf 15503777987) (lf 117661435084876) (lf 15503777987) (lf 15503777987)) (node (lf 1827035) (lf 124808529051708) (lf 1827035) (lf 1827035))) (node (node (lf 1187983) (lf 3293463) (lf 972891874627551292) (lf 1187983)) (node (lf 91277957943850287122169870) (lf 15301640197) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 126458870415456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726941383) (lf 792710503452639244) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3825410071) (lf 3490115) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 8412526041208705155118) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 1022421578950361108) (lf 14698569875) (lf 14698569875)) (node (lf 1958115) (lf 91269397528596) (lf 1958115) (lf 1958115))) (node (node (lf 1297089471455625232) (lf 3457387) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 173726931304500) (lf 126455917625396) (lf 173726931304500) (lf 173726931304500)) (node (lf 103972048137830297584074776) (lf 1859616) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974931) (lf 90163980304416) (lf 974931) (lf 974931)))) (node (node (node (lf 1106053) (lf 2089087) (lf 8560118009296671146032) (lf 1106053)) (node (lf 3959775243) (lf 13691297868) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 139651667968076) (lf 14027399367) (lf 14027399367)) (node (lf 53332287299617) (lf 1022425980218163268) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9731956877) (lf 3227941) (lf 7969930293024530235454) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 16107044871) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966939791) (lf 136354877866086) (lf 14966939791) (lf 14966939791)) (node (lf 66528037642341) (lf 114358605185036) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930791) (lf 8265105211006091182126) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400518164) (lf 1022413882503069718) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7315497005) (lf 8117423157731438084116) (lf 7315497005) (lf 7315497005))) (node (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819308721) (lf 1035945568885194806) (lf 12819308721) (lf 12819308721)) (node (lf 52233044189211) (lf 1022438072698765348) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056403) (lf 114354578489376) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121147447) (lf 7231871364596804927524) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 11543830572) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 112162668904506) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555817045) (lf 16845684774) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 5033271307) (lf 3383707) (lf 972878680487854136) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 1026938371845161046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1794251) (lf 1144050653250650196) (lf 1794251) (lf 1794251)) (node (lf 1892579) (lf 15235416144) (lf 1892579) (lf 1892579))) (node (node (lf 12013723795) (lf 3522869) (lf 122058944790596) (lf 12013723795)) (node (lf 16174686381) (lf 9150422824656682041388) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 1022425976460066828) (lf 14027432137) (lf 14027432137)) (node (lf 132506789388457) (lf 882783596854083598) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14832328853) (lf 3391835) (lf 14832328853) (lf 14832328853)) (node (lf 94300641405253634983526424) (lf 8043618184630142189620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881943) (lf 1022435873004388378) (lf 122610110881943) (lf 122610110881943)) (node (lf 16040911023) (lf 101165136543766) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 172037) (lf 66528440295481) (lf 104464611000356) (lf 172037)) (node (lf 1035923583082487942) (lf 1144013269854748677) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687899719) (lf 126456320278586) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195735) (lf 1022431476971077688) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 11610988683) (lf 3260687) (lf 127555697705016) (lf 11610988683)) (node (lf 1062946280693858444) (lf 1117015860944044039) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082829) (lf 8855446081551400173658) (lf 114912724082829) (lf 114912724082829)) (node (lf 9003074085041039229092) (lf 15571116136) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 47832447000599) (lf 3522875) (lf 8560289168072744091736) (lf 47832447000599)) (node (lf 12550824083) (lf 123156845821996) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 1022438071222370318) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1007727) (lf 738671705165398036) (lf 1007727) (lf 1007727))) (node (node (lf 14966841495) (lf 3506533) (lf 14966841495) (lf 14966841495)) (node (lf 94905178124558541550665770) (lf 9150566944242804670516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 108858295500832) (lf 66526426882133) (lf 66526426882133)) (node (lf 132506789224625) (lf 91269800181786) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 57349) (lf 1121531563521933496) (lf 11140562982) (lf 57349)) (node (lf 15637749927) (lf 12482723845) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 8486529206778466173004) (lf 1646665) (lf 1646665)) (node (lf 17114587351) (lf 124809468690492) (lf 17114587351) (lf 17114587351))) (node (node (lf 1433743) (lf 3277083) (lf 990910671452045372) (lf 1433743)) (node (lf 97318524510351) (lf 1144039658604183652) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 136354475212896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870068535266394278) (lf 738667308729532428) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5972893717) (lf 3342661) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 1035923578652377134) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995624981) (lf 1022435872601735188) (lf 51132995624981) (lf 51132995624981)) (node (lf 1859787) (lf 7674674278363839266836) (lf 1859787) (lf 1859787))) (node (node (lf 87650737709102135901454371) (lf 3408241) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705591) (lf 9372026952319524274228) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622509721) (lf 1022413883442593828) (lf 123709622509721) (lf 123709622509721)) (node (lf 679987) (lf 855780690384781344) (lf 679987) (lf 679987)))) (node (node (node (lf 1646727) (lf 14093884496544902529086) (lf 104465416306736) (lf 1646727)) (node (lf 11611234443) (lf 117653516222471) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1026943867054456916) (lf 14564270277) (lf 14564270277)) (node (lf 12986944728738332016672) (lf 1044959921273897028) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 14026940557) (lf 3227943) (lf 8117540274411494113342) (lf 14026940557)) (node (lf 62125695688745) (lf 16643981319) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071978771065159878) (lf 139654083887216) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 66527500738601) (lf 127552744914956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1270064576834265106) (lf 3375445) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638307680295) (lf 123156980039726) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317923927) (lf 1022431474689376278) (lf 65427317923927) (lf 65427317923927)) (node (lf 15906676941) (lf 114359142055956) (lf 15906676941) (lf 15906676941))) (node (node (lf 88255274414891845003001860) (lf 3473785) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1556656) (lf 1144031961552699446) (lf 1556656) (lf 1556656)) (node (lf 50033349713947) (lf 16845668388) (lf 50033349713947) (lf 50033349713947)) (node (lf 1728691) (lf 491552) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1138823) (lf 7986798679) (lf 8560081973902582349860) (lf 1138823)) (node (lf 30239724199971) (lf 981880385338818606) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926090784102505085681668) (lf 1144016568389894202) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890977997) (lf 1022431476434206768) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 9597722763) (lf 3260681) (lf 8117450199120411656248) (lf 9597722763)) (node (lf 97318390292645) (lf 14362001413) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 119861129461846) (lf 1679437) (lf 1679437)) (node (lf 59930430971941) (lf 1022439175700070488) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7748434236364146507923) (lf 3473719) (lf 118760544075846) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 112161729380396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101206729) (lf 1022439170599796748) (lf 15101206729) (lf 15101206729)) (node (lf 136905372803241) (lf 104463134605326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 120956615032972) (lf 3539291) (lf 120956615032972) (lf 120956615032972)) (node (lf 12416622745) (lf 9150503893848021368884) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 15234973722) (lf 118211661586583) (lf 118211661586583)) (node (lf 1974385) (lf 104463671476246) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1220741) (lf 66527500640313) (lf 8117540260117842952228) (lf 1220741)) (node (lf 3288670247) (lf 119855827861558) (lf 3288670247) (lf 3288670247)) (node (lf 12027736550504451858438) (lf 9372062984415078187066) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101321431) (lf 1022439173552586808) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758734477) (lf 3227925) (lf 1044939574134423612) (lf 13758734477)) (node (lf 26941189316623) (lf 15033491552) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 126458467762266) (lf 130306155323589) (lf 130306155323589)) (node (lf 1892455) (lf 78074720927756) (lf 1892455) (lf 1892455))) (node (node (lf 10256777044238889312262) (lf 3277117) (lf 122060555403356) (lf 10256777044238889312262)) (node (lf 33538930286629) (lf 126455380754476) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933443) (lf 1022399588717477908) (lf 5704933443) (lf 5704933443)) (node (lf 811051) (lf 9932374036) (lf 811051) (lf 811051))) (node (node (lf 122058542629014) (lf 3424615) (lf 122058542629014) (lf 122058542629014)) (node (lf 105015911276715) (lf 9371954894725486215220) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 124809065988128) (lf 53332287332425) (lf 53332287332425)) (node (lf 1085498367919390896) (lf 10335256602) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 598023) (lf 1121530463204868280) (lf 108862791794726) (lf 598023)) (node (lf 12416589993) (lf 1144016568860000314) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 8855473095452583051340) (lf 7047028807) (lf 7047028807)) (node (lf 53332690051153) (lf 1007676) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 3288473615) (lf 3277089) (lf 14764703804) (lf 3288473615)) (node (lf 105015240155279) (lf 15435874309) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415695) (lf 9371981942711529554020) (lf 14027415695) (lf 14027415695)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841))) (node (node (lf 10268893333) (lf 3260743) (lf 10268893333) (lf 10268893333)) (node (lf 828761849185206420) (lf 1144009971319881774) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48933972254741) (lf 1044959918052671508) (lf 48933972254741) (lf 48933972254741)) (node (lf 1663147) (lf 855765297222090772) (lf 1663147) (lf 1663147))) (node (node (lf 11476983971) (lf 3506545) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 1008908577555300406) (lf 12819325103) (lf 12819325103)) (node (lf 136904298930329) (lf 137999715631140) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007267) (lf 11811553312) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1646725) (lf 1148555360443678942) (lf 8191291214212866113584) (lf 1646725)) (node (lf 12550758563) (lf 125351037140999) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1035953265466703956) (lf 15638143177) (lf 15638143177)) (node (lf 123709890961617) (lf 1022435875957178438) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1543675923) (lf 3440941) (lf 122058542137406) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 17046683653) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978771065127054) (lf 1022395190134030348) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 108807751488355205487591464) (lf 82472901722126) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1532059) (lf 3490133) (lf 1532059) (lf 1532059)) (node (lf 93696104703966975552176150) (lf 8855473078959908634670) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641470487) (lf 1022439171270885398) (lf 52232641470487) (lf 52232641470487)) (node (lf 7584211047) (lf 122055723565076) (lf 7584211047) (lf 7584211047))) (node (node (lf 99517413499043) (lf 3359103) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 15033172022) (lf 4765294659) (lf 4765294659)) (node (lf 104576584816600607743361050) (lf 1022421580158320678) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121131093) (lf 999903577189629984) (lf 8121131093) (lf 8121131093)))))) (node (node (node (node (node (lf 90119) (lf 16712114405) (lf 13959299104) (lf 90119)) (node (lf 125906229469349) (lf 3506559) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 15435874358) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066907) (lf 1130517866820010022) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1646745) (lf 3162371) (lf 8560280138883256778800) (lf 1646745)) (node (lf 33538124898317) (lf 688133) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107521091) (lf 1080990361923141716) (lf 6107521091) (lf 6107521091)) (node (lf 123709823844560) (lf 16845946950) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 3422773267) (lf 3457327) (lf 7969930296323065118788) (lf 3422773267)) (node (lf 11879702697) (lf 95669054717996) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418129) (lf 1022407284762116108) (lf 62127843418129) (lf 62127843418129)) (node (lf 128108608659625) (lf 7231862345302922264590) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14698111115) (lf 3490135) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 136351119769646) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 1022407285701640218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523735087) (lf 990874387567869974) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1335435) (lf 16712130775) (lf 7969822192339821985828) (lf 1335435)) (node (lf 96218610196643) (lf 1144009971924451374) (lf 96218610196643) (lf 96218610196643)) (node (lf 125907840344261) (lf 119859250413626) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 1044959919931719728) (lf 1826911) (lf 1826911))) (node (node (lf 7453250302387237781643) (lf 3244301) (lf 114361557975096) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 14630821978) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 9150621006130030886998) (lf 51132458639373) (lf 51132458639373)) (node (lf 107598678076771388835266596) (lf 1044959922884509788) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10182981044251920580612) (lf 3277113) (lf 8560262142076933308496) (lf 10182981044251920580612)) (node (lf 3959873587) (lf 8265105209906579554348) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 137998239006734) (lf 123709085556937) (lf 123709085556937)) (node (lf 9150666052579047833768) (lf 120955809267726) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12819062935) (lf 3440993) (lf 12819062935) (lf 12819062935)) (node (lf 16711622809) (lf 12080283700) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 137999849668640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111225344864161882050265136) (lf 118757322850326) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 188423) (lf 13872496543862660726840) (lf 127554355527716) (lf 188423)) (node (lf 7046766629) (lf 1105974) (lf 7046766629) (lf 7046766629)) (node (lf 15503794375) (lf 1117004865827668044) (lf 15503794375) (lf 15503794375)) (node (lf 14967070935) (lf 124807320944700) (lf 14967070935) (lf 14967070935))) (node (node (lf 1215997189231337478) (lf 3211543) (lf 13153894460) (lf 1215997189231337478)) (node (lf 91276186993368266130636814) (lf 1080989263955099748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 8855464099248444571744) (lf 121509793800333) (lf 121509793800333)) (node (lf 108203214782563297027211302) (lf 82472767504396) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1253401) (lf 3359043) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 9372062976718496792620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 1022413882368851988) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 7231862348601457147924) (lf 2056429) (lf 2056429))) (node (node (lf 158336117121048) (lf 3359083) (lf 158336117121048) (lf 158336117121048)) (node (lf 9224227823600260169882) (lf 9371972909123995729972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 127550328954912) (lf 66526963769417) (lf 66526963769417)) (node (lf 958547) (lf 120956614574106) (lf 958547) (lf 958547)))) (node (node (node (lf 598041) (lf 2089211) (lf 122056931524646) (lf 598041)) (node (lf 3959791659) (lf 1035940073541779532) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 9372026965513663807564) (lf 7047094345) (lf 7047094345)) (node (lf 53332555800657) (lf 1044959920871243838) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 3288604689) (lf 3522851) (lf 8117450202418946539582) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1144040758250029158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988943) (lf 139653278580836) (lf 14966988943) (lf 14966988943)) (node (lf 62129454243913) (lf 9395732492) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14564139161) (lf 3457357) (lf 14564139161) (lf 14564139161)) (node (lf 1098979476296204436) (lf 112161863598126) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632852) (lf 137998775877654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194605) (lf 999880487445430292) (lf 7584194605) (lf 7584194605))) (node (node (lf 55528894275619) (lf 3506547) (lf 55528894275619) (lf 55528894275619)) (node (lf 2089151) (lf 123151745450038) (lf 2089151) (lf 2089151)) (node (lf 9150593986187843141784) (lf 1022431475628900388) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023635) (lf 999900278654697504) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 548875) (lf 8523817079) (lf 14898937888) (lf 548875)) (node (lf 8412526037914533249156) (lf 11543085061) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 16643981366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224362949183415074970) (lf 1022439172344627238) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1006739467) (lf 3293443) (lf 855785088431390776) (lf 1006739467)) (node (lf 59927477755949) (lf 139646903238740) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698520779) (lf 1117024657037197396) (lf 14698520779) (lf 14698520779)) (node (lf 811075) (lf 1044959922079203408) (lf 811075) (lf 811075))) (node (node (lf 12013707411) (lf 3375413) (lf 8560262135479863541828) (lf 12013707411)) (node (lf 11879686313) (lf 98967589650476) (lf 11879686313) (lf 11879686313)) (node (lf 12396716465226405969936) (lf 1022418279878557708) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 136904835915945) (lf 96766553096206) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14698111115) (lf 3277145) (lf 14698111115) (lf 14698111115)) (node (lf 11511025036863824265240) (lf 1008905279020384308) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748119) (lf 1022421579353014298) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194287) (lf 96767089967126) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1597603) (lf 1144050661371723990) (lf 855774093315112996) (lf 1597603)) (node (lf 783718705347707014) (lf 12080685108) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026932878448541828) (lf 8486529196882861523002) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69825364451415) (lf 16845766704) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 8191345261806441168952) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 1026943867054456839) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 9372062999808240975958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497435301) (lf 1044959923018727518) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12147957909) (lf 3440955) (lf 127557308317776) (lf 12147957909)) (node (lf 12148170915) (lf 119858310889516) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 1022425976594284558) (lf 132505178579089) (lf 132505178579089)) (node (lf 893003) (lf 6789077440436839301140) (lf 893003) (lf 893003))) (node (node (lf 14966841499) (lf 3391845) (lf 14966841499) (lf 14966841499)) (node (lf 33539064487963) (lf 117659824472116) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777753) (lf 15234203680) (lf 1777753) (lf 1777753)) (node (lf 132507191877809) (lf 127553416003606) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1237127) (lf 136905641107641) (lf 8560118003799113007142) (lf 1237127)) (node (lf 11342766245) (lf 981886982408585274) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 119860458373196) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114587355) (lf 138002668585020) (lf 17114587355) (lf 17114587355))) (node (node (lf 11745239183) (lf 3326231) (lf 990906273405468732) (lf 11745239183)) (node (lf 91277957943850287122137102) (lf 15301910628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 9371981940512506298464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407143297191) (lf 936825693675978764) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893719) (lf 3178821) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 1022425976996937748) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056431) (lf 96766955749396) (lf 2056431) (lf 2056431))) (node (node (lf 1335331) (lf 3506539) (lf 1335331) (lf 1335331)) (node (lf 173726931255340) (lf 9371981916323250487348) (lf 173726931255340) (lf 173726931255340)) (node (lf 103972048137830297449857048) (lf 2056224) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 974899) (lf 11006148640) (lf 974899) (lf 974899)))) (node (node (node (lf 1187975) (lf 69826975096895) (lf 101166881374256) (lf 1187975)) (node (lf 11745468587) (lf 13690830855) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 14362001492) (lf 14564270279) (lf 14564270279)) (node (lf 12986944728738600517712) (lf 1022431477776384068) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11879456911) (lf 3260709) (lf 8117504245614475083838) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 16107233392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 9372063008604333998182) (lf 14966907023) (lf 14966907023)) (node (lf 62129454227529) (lf 118756651761676) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 50031738707979) (lf 3244369) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930775) (lf 117659421818926) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1022418280549646358) (lf 1761367) (lf 1761367)) (node (lf 16175177957) (lf 104463537258516) (lf 16175177957) (lf 16175177957))) (node (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (node (lf 12752191664) (lf 1080981565829988406) (lf 12752191664) (lf 12752191664)) (node (lf 51133398278171) (lf 1022439172210409508) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056371) (lf 118753161871392) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1138821) (lf 8523800679) (lf 91270471270436) (lf 1138821)) (node (lf 30239321546787) (lf 95666571755566) (lf 30239321546787) (lf 30239321546787)) (node (lf 46734412161093) (lf 9371864826031473524794) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555817037) (lf 124806381404208) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1812062219) (lf 3178761) (lf 999900278654730296) (lf 1812062219)) (node (lf 90673421184014633310388236) (lf 1035945571099918422) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663115) (lf 17046683732) (lf 1663115) (lf 1663115)) (node (lf 1859779) (lf 16846028880) (lf 1859779) (lf 1859779))) (node (node (lf 14161207443) (lf 3359031) (lf 127556503011396) (lf 14161207443)) (node (lf 132503030833297) (lf 102266124582956) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206733) (lf 1022431474018287628) (lf 15101206733) (lf 15101206733)) (node (lf 136904835899593) (lf 990869989521588238) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14832328845) (lf 3440987) (lf 14832328845) (lf 14832328845)) (node (lf 11511308765289750265880) (lf 8264979113515059462196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804250415303) (lf 1022438072027676698) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089199) (lf 999881586957058070) (lf 2089199) (lf 2089199)))) (node (node (node (lf 303109) (lf 66528306077785) (lf 107763145932836) (lf 303109)) (node (lf 1035923583015338118) (lf 1144013270325116980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 131953878499386) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321435) (lf 1130517868027969592) (lf 15101321435) (lf 15101321435))) (node (node (lf 13758472331) (lf 3326223) (lf 936853181466918972) (lf 13758472331)) (node (lf 1433647) (lf 15033171973) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 123159932829786) (lf 112713566560397) (lf 112713566560397)) (node (lf 8707908163813707907236) (lf 16846225512) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10256632912558071889926) (lf 3178813) (lf 122060286967896) (lf 10256632912558071889926)) (node (lf 837768498751226002) (lf 9371954890327439704108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728595) (lf 1044959917650018318) (lf 1728595) (lf 1728595)) (node (lf 909387) (lf 828743699054985236) (lf 909387) (lf 909387))) (node (node (lf 14966841487) (lf 3539301) (lf 14966841487) (lf 14966841487)) (node (lf 94905178124558541550665754) (lf 119858847760436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348809) (lf 124807857881120) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085498367919587536) (lf 96767358402586) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 139271) (lf 1121531563521802424) (lf 8191210143922015158310) (lf 139271)) (node (lf 11879653541) (lf 12483338298) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 8855464088253328293964) (lf 4899528773) (lf 4899528773)) (node (lf 2089183) (lf 127558583386172) (lf 2089183) (lf 2089183))) (node (node (lf 1187857) (lf 3178785) (lf 999917870841004092) (lf 1187857)) (node (lf 105015240155303) (lf 1144039658738401380) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 9372063005305799114848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8781695141208057757862) (lf 90169349013516) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3825475609) (lf 3162439) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025317) (lf 1080959575597170734) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 990873288526495764) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859755) (lf 7969822183543728963604) (lf 1859755) (lf 1859755))) (node (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 136351522422836) (lf 69823216705583) (lf 69823216705583)) (node (lf 136903762043081) (lf 1022418281489170468) (lf 136903762043081) (lf 136903762043081)) (node (lf 111830139851395718072385586) (lf 936845484885409824) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1187973) (lf 14093884496544902398014) (lf 107763951239216) (lf 1187973)) (node (lf 11745452195) (lf 117656804573268) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 1035951066443415636) (lf 15638012101) (lf 15638012101)) (node (lf 123710025212121) (lf 15235317828) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 14027202705) (lf 3309863) (lf 8191327250706466537534) (lf 14027202705)) (node (lf 62125695688721) (lf 16644104312) (lf 62125695688721) (lf 62125695688721)) (node (lf 999913480043151502) (lf 139654620758136) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 66528037642313) (lf 7231790287708884205582) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1270064576834265098) (lf 3391829) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638307581975) (lf 9371954891426951331886) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1130517865746268182) (lf 52232775720983) (lf 52232775720983)) (node (lf 15906676909) (lf 8117540251321749930004) (lf 15906676909) (lf 15906676909))) (node (node (lf 88255274414894044026257412) (lf 3187075) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12752191664) (lf 1035947767908483126) (lf 12752191664) (lf 12752191664)) (node (lf 104576584825608357357961290) (lf 1022413883576811558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9224480056518695862450) (lf 936853181466918944) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 1204359) (lf 7986798647) (lf 96768029491236) (lf 1204359)) (node (lf 56628540203047) (lf 11677319173) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 8043744288718243676218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305051) (lf 1130517867491098672) (lf 15101305051) (lf 15101305051))) (node (node (lf 10403029131) (lf 3293449) (lf 107764488110136) (lf 10403029131)) (node (lf 97318390292621) (lf 14362386518) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 8855446079352376918102) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139018789) (lf 1044959922616074328) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1220629) (lf 3522871) (lf 8191345269503022563398) (lf 1220629)) (node (lf 1466419) (lf 1008900880974118956) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 1044959917515800588) (lf 16174948553) (lf 16174948553)) (node (lf 9150666052579048063176) (lf 107761669537806) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14765211796) (lf 3162463) (lf 14765211796) (lf 14765211796)) (node (lf 16711622837) (lf 112162266251316) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 16845586458) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856913489) (lf 107762206408726) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1351813) (lf 13872496543863466164312) (lf 8191327236412815376420) (lf 1351813)) (node (lf 3825541159) (lf 126452897726518) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504384708614) (lf 139650460008506) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101321431) (lf 1044959920468590648) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046280383705464964) (lf 3277077) (lf 12751192124) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 1144037459715145824) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 131956025983066) (lf 114912724033677) (lf 114912724033677)) (node (lf 65427989127239) (lf 6789068428839538032652) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10268893331) (lf 3309885) (lf 127558113624156) (lf 10268893331)) (node (lf 33538930286613) (lf 9371981911925203976236) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 124804502126612) (lf 6107619411) (lf 6107619411)) (node (lf 614443) (lf 6125057704176870785044) (lf 614443) (lf 614443))) (node (node (lf 122058542629006) (lf 3457383) (lf 122058542629006) (lf 122058542629006)) (node (lf 1126004372998078634) (lf 8486529193584326639668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769429) (lf 120952923586592) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085498367650955440) (lf 8117423161029972967450) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 204817) (lf 2056315) (lf 114360350015526) (lf 204817)) (node (lf 15637815465) (lf 1144016568994218042) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 9150621000632472748108) (lf 5436416069) (lf 5436416069)) (node (lf 53332690051105) (lf 2056252) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 5435957263) (lf 3326241) (lf 1044957166320730172) (lf 5435957263)) (node (lf 131403519221903) (lf 15436128358) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966988999) (lf 131956697071716) (lf 14966988999) (lf 14966988999)) (node (lf 62129454243941) (lf 828739301277106188) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12416393367) (lf 3293511) (lf 12416393367) (lf 12416393367)) (node (lf 1098979476296319140) (lf 8264979110216524578862) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327403610133) (lf 15234924564) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224444023323630321834) (lf 882786895388966932) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013854883) (lf 3359091) (lf 12013854883) (lf 12013854883)) (node (lf 1564859) (lf 1116994970222805046) (lf 1564859) (lf 1564859)) (node (lf 1117015867454570696) (lf 855774095798157348) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007251) (lf 101159096746016) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1253521) (lf 1148555360443678910) (lf 114361021104176) (lf 1253521)) (node (lf 12550758539) (lf 125353386082388) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1080989262411497556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1013431976714764496) (lf 1022438074980466758) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1812111379) (lf 3457325) (lf 127556100358206) (lf 1812111379)) (node (lf 11216124826914795094032) (lf 17046741118) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978770662473870) (lf 1022398488668962828) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 108807751488355205353373736) (lf 84671925010446) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1794203) (lf 3359063) (lf 1794203) (lf 1794203)) (node (lf 93696104730988573316399126) (lf 126455514972206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65427317907527) (lf 1044959918186889238) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523751535) (lf 127553281785876) (lf 8523751535) (lf 8523751535))) (node (node (lf 125905692565667) (lf 3383707) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 1144037459110920246) (lf 5570601027) (lf 5570601027)) (node (lf 104576584825607806998102042) (lf 1130507971215212582) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121131061) (lf 12751192096) (lf 8121131061) (lf 8121131061)))))))
set_option maxRecDepth 524288 in
private def p40962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc024803708be0dcc8e64d279b5a349c6b38da71a8236cc11f804501be0dcc01a845f2399354e3f787db06c2393c71b8d771c0e37a46a9834506e62e42944c5d924d54a061ea83d706162d6a93fc7590e9e13d427c81b701aa39ac75bc3d51d0f0f5c5ad4dff809a014c27c47eb94a24a1c3f587e30e9e1f6c3dc87b710aa49fc12e80f71d0e022c8d780530daa37fc5714e87807e010475b8df50d3e39e26ffceb71c2a1b047434d61843e37fa528d2870fd61f8c3a787db1ac2294438887b90f6e1acc42a86b504ba03dc020808b004209741cf831504152946943874f14a24a0412e871d0f714a1e3f1874f0fb61c6c3db928588f2214a940cd61250235843a787bd159e2b4c941c525011529466b087e30fb6215438d8a50a5032b3c569926a94a3397c528928307924a0459c4a5190d629441fc52838fde1f6c5e28361007a2b4c93583f8a5030c541fc4d618fde1f8c3ed927f0e22397c1d388571c8a05941b08d61067e2f1293fc7e30fb6214c0b38854a4fb22944fc88c6a4f714943de4a5392ea159a528ca5314a249aa93cc8eb1131227644e812713a222fa93bc5cf0d9301ac364898ea4e749cc44d5275931a49ce4f5896ea4e30c5c0454ad78eb61d3c8d7808b009a0bba476c9eb11d92b5656a8ad7011549be078808aa4db059c045526b86360c640455269848607c2933d24f0c1e1d7c2a6854b04ea49961388030a2fb05f48be5263866a0ccc9045261926a25144ce525f90ce20a43c8887ea4bb21941ea89a8930727cc4c1525b81ee022a92cc945126926fe4ed89bea29719148a551dd90ca0f548ee525788a21b4a92ac53f0c5217da929c1890785494640b878310e5493e3aa87f10c1d493624a875ea497146427c5145891613328a1c47701150f164359143078a45141998335241923464fb88d0a4932374923c6c900d5450e435875d04fa09fc8a1524591b624964f589249253268c49452438a7e161a920c6cb0e49225644a88faa47f1dc43db523d8efe21ca91dc78f0f7948e64e68740a46f1e2c43e520b90d61fd41998335241618421e1c86b04f20f741e1523584f21d7a919c0d509f548c628b867ea45f1de405e82b0a45b27fc4c9487990c221e2915c78d0f6d48a63c588829353206c43b4893912626a28e5c06b23960e62913c77f103621ca912c5b10b0d178e1c082f107dd177e2ef80870bc5488e43583eb110916ae43583c48b4b16ac3f385a490eb1e1c430881b07b221d2910c86b0785487e3c6875ea43b125c2498030a437218440b878310e91b1e34686c6a4331a543c98451105a1b6a90bc48b23f5485612a824f0d69484e34a8699046148468a78872938f22544e38740a41f18fc342499b9126266a4cac9fb1329483624d920b893200c2904c491091a00c2903c873112322444ca5205a3d2280a901c6970d3200c2900c5450c9218424b3c9db12cd062e19a886b03160f028ffd14713a547f63b391e50f4a24044ff89d2a3f71de48db51f98a7618642fb51f78efe47d64308874a3e71dd43af51f18eee0ab28f7c0c109f147b617987a8a3d724148f4c9f31379479e13482c8a3cb099417982c8a29b45343a04985937e276c4c251e390f6474e8e982c8a3c31d044cc89db1399477e05e82b2a3bb0c9c1da51db84d20c9c1dd51d98a721612439c86110e5475e4c989ff12c5241e4ed8906a3ab218413483d705a221ec8e9c90713b628128e8c22f0f2a08ca8e7c10b026147361cb806b2397249c364c9d111390b6e02886c905b608c21b3c03f049e075c107435d86ba1f841b351c980a2094416b822ea38f054407f8125038e471645d91c393f223620bbc5450c1505d60bb800b02e9470607081c2821f044408787f6877f0cb41df45938b16164c3fb46078236181c2a751bf807a058c04551bd8d9611c48d451bb83ae08328dcc251049e0ab28dbc86b04e61d7a8dac7932367122c3af51b18e4a083c4268360a35301448d451af80a2094c04551ad84920e3a006c00d000209140f851ab93f224228d4c233005e114a8d3c05308e2022a8d2d0110f42401a475c9f911d5468612791a0a347003400081f10ed607d28d0c05103ae08ca8cfc2d7233b01441288234800f003c003800100d610dc44b895793ee255a8cdc8671046465a293c527011546663228680a32f1e641f2887ea32b0e941d3808aa32711ec045519193c627cc497518f87be45fa8b1c8690c6e458a8c6c07f0bc1462e29c85b10b0946263cd84fe831f209c2eb85a2831b06340c78030a30f27fc495518590c20c9c40d83bb22be21d28c1d1690cdd22464488a008e431c843085181889600c28bfc86b22fb09cc1e1517b81aa0baa8adc68b10061dac8ad517590d218848ba5179865a0d928bbc5b10cdd45d60bf864d092a18328b9c6930d6545c646489eb1165454e0bf9152a2df03540df516d873e0d828b5c47510a545a68a389a4a2cf1094018516590d215143239163892a18228b0c8690a8a191c24a8610a2bf2804496c9fb1259457619183b4a2b707bc353515990d60efa8abc387108545564308877140222444ca84830eda45443e885f6a2a712542a28610a2a321843c3826510ea453e3a08a01229b27ec4e4514b90ce0f9c4415149880a11ac403842ca28f27fc4fe51458c1e1fd41e251438c1e1c862a5854d00611c7e38f80890e41) (ReplayFast.packedGroup 6 0x23fa956d0331ed20d0c84c515d84d24572955c709104a2722954c2f105914a9e3c685210f794a9638487890f714a8e29f862f0bf14a8631788729c9f157472752978b1a1fda8f7c3370fed2786432826907a60ed2481ca09243501b648186dd00821acc567868b00da2784508876b0616466c57f9015145e200c0f786a5135a27fc49583f507ba290c52b82670792477280ac03d007e4a5a79fc03d007e45e26e9c347136726cc4ed891293c300ec01f830504de0aba036c9030e1200f4036801b007e01ec510823123de4a64481870915be1e1436e80410d662b3c345803d007e200c521881f043e0c846e990151e7e1b144dd89fb13c21f5c2ab8a88a53f0a5494ec9b113e623f294dc90f068d47be01e803f23de4a665179297873e0d728f7c0410d662b3c0f78a11062a00fc01d82b4a3af1d4c3de5191920e24c28bbd1910fad24064ff8900a2a71a7c75a511584763842703ce0700d5404e0358e0701652ae63c5887e92072a2402086b3159e00fc3c687b90f6e1464536841b206e01043598acf1206202451781ef062a284254fc78d0a421eda528c1ef202527f63c687b893931e2436a4903861a240c57f88230f1621543dc83ed10fd240e3c687b70a02148428c8ab914da240c4068825104e2b7c54f87830c5a21cc4fe89ff134a2a2430d917692070c3402086b3159e1e343db85010a421464429890300f201f42f04993932627fc4d2866e9207240c536876915722184544861b08362724553848323f227368eb84a893930104323911492072ae4313862b0c5a2a9c8a98a9e90bf209c2e988528fd71e3c18587b88d671a4c40387110d650c36186803b007e1fac528875b12061ed415785190e121a2c434886710be21ac5368769154e2bfc52b8adf1422120c13387830e8227344ed89990a42120c55c862b23f22a224dec9db1365240e186803b00821fac38486dd14a221a4433885f0eb21d3c43587bd09a20bc43458aa715fe295c56f8a6d102e1e0c18a830b0ed2120c5088a2104ce0f5c3a089cb139227cc4fd89bd12064a44166843323dd4a563218684915f01144fb88af01854a4e46e81caa5231e0c361528f91be1442946c97113a2237244dc9eb113601aa46fc973038a250c46f528b8a2249ce939806aa4f301ac93c81f0a513057c045528785ae08c2941c5910b320702940c989118b27dc46251c38bba022a8d5c9fb13c21f5a73ccd8306e6385244ec89d00d539ae0e28d239a462322727c5cf024e262c45dc9f91175229645291ab0601173e23085ce9c0f354c44c4d2791b60732519c0fd02710c363f587090e3a1b7452892870e9e0c343de8a331a4d37fe6ff8e0718a6186463c4e078c2a185c6244dff996e313c30d8c729a4f381c1f187e30fb6215c3a7875b10be219c4348dff1a4e393c73c8e6b01e2022c2ec91c30a3218949408dcf0cbe3ab2940c86910ce49fe66c8cb70c5e32828e1c4e71d6546c60e18e87a386229273cce4f0b5e2e2c5b88b7516fe18ac3c1881710f627f44ff897516d21854400853b0ac6106c28c8b669cd71d3c3ad885f10ce21a46ff8d27046a385469d82bd1c5d393e2ee8e378a66022a693c68b009a01445558b0315c60ba42908783102e288c5238abd043e18ac69386c49c0f39ac6ffc3d107ed37a61ec8b629bbb2f847438c1294671fac3a7830d0f7a1c74528869b250e1d6c1cf83a7146637748ca8021041e0ab26eec74f0f7a1d6c07a82b094671a6c109928310d6296c50a8a33079207bc6ee4db3902e207c6094dad86460c9c5c84da79406246e4f9891a9aef200c4f1c9f313c61f5a4c6c9eb1319359e46b8d6193ee22ba6a0c1c5131a348e4f588da861b1fac94387e30fb6348c42b83a70619349e902887a95af205c3c184fb09f2189c219887b240a1b0a186c71d0fc61f6c42b87b50eb21d3c693830d15ae469c16e84f89a4f1c243f187db10ae349c43583ed24d6467452d8ae31446291c1eb8d609a4f219c58183a724d5348e3f5871d0f6a348c94388671606349c66c8d410c4e1c246788869198621ac61f85af0dba294434587590e9e325c29d831b01161764658830b17161e144c2843309f206dc73583d31825261640e8585130a1b0a6a0c86710d2330c3ac874f1d6618a465884f509f6176407791a69a4f4a1c3f5871d10ce348c58187b50eb21d3c2ee808b192e03cc0778d270cee13ea693c86710d2330c3ac84d31d5a18646364d238fd61ed438e8a510d364a1c43487590e9e1e7469386590bba174c6a08d230eb21d3c6ff4d238116035c07980ef1d6619dc26984311d5a3a5c6918d3b1cf200cc252808f08be144c056896d92da354e4fc88a49a83189c6a9862f154635026a9c6271556350604580ef09f5349e3f587b50e3a4a1c43487590e9e21ac6a08cb7184e2aac69386270c5a327427d85d901de022a6a0c7eb0e124a1c6a08ccd1aa61764650862f102e1e0c4358c2b05e2217c18a830b166a2dd413383d723c6087c5fe4d53957a49aa6a0c7eb0e1221ac315874f0eb21ed46ff8d27186a205c3c182f110be21ac18a830b162e2d8c1328d4123c6087c5f04d4190d60f645f04d278fd64a1c759870914a21a6c693830b2339349e38e88510f6a1c2441892811cd64a2493f84ef036a114c017840524d6051c0b287ef2362354c69380e91c8a38546fa8e791b06)) (q (ReplayFast.packedGroup 6 0x4cae4a1806aa65316d42c2532788de11c44295325907e4c8e4d589eca643402480285791f11109e3ba842722e54c7e8d58a00a63b266c4a6528788364a1a98dc5230d094c661308722a62f1fec3708840a62b09cc2d5531385d60bb413b8232a62309e48ac530fa022402441e8fe8921b226448682fea61b1b84933c76924cd4a1e30c928713714c2e500899513714c263118686a60f093411f89f8a60b04ec981c8c511194c06184830701154bfe30b848313b54bf630b92dca5f70f943cc8882a5f31a8c97bc56325eb25f44da52f39056465a968c49525a14bc62dc9136a5df16fc30a866ea5bb120c2fb46418f2e190443e52d18c3e1822959c82b0ca2477a958c25704254a8e12f8722a5230c4c187808aa50f158c4bc8996a4d31ff42df883ea4cf106c351525584d20eea91cc69322e61adc3ed880b04ae1d7c14e820aa3fb097c39351f99306161227bc75109ed479683086c12239478e2028452a3bf1e5c43e51db933617da8eac5b5107d26e624189b895af218456b50138066404a8c2c86924cd457643091e2930b1a344c24a3385e647f2390c8690e4127fe3c391d493f70f548c249f98d1a4b724fbc86125a127ce3f392b093e321948ae49eb808e28ca4f4c68d2521279e3b992b293cb014494349df90c24a8a4edc86324a9276601b926893a31e048f249cf8ef2477a4e1c3d323b526a643089a89373218c8fc46078b16181a351c68b0d45049601a81248d871a3436141f7806e07da0f9c03703e507d601b81f483e300dc0f8441f8072107a20ec0390839108601c8420815f00cc05740b1806602c2055c033015502b601980ac816700cc059413b808e04ea09cc047027104f6023813c826f011c09b40c5808a0312061c0450185031e02280c684470124111422580920892110c049044104a601a8128884700e421141f9806e07e2093c035024d10e602584388877012c21d4437809610da21fc04b087d10f6025843c90ef218443b46c58d1a1b12201c9fb080507564fd81d492ef27ec4bb49af93f626ba4a4c9ff129123864ff88e0935727fc4dc497f93fe25fa48bc9ff122d00564e8801492a727444a948ef93a223ba454c9d11151242e4e8890a916b274445a497193a225c24aec9d112b9222e4f5888a92b727ac4e148f593d623d2464c9eb119122f64f588bc928b27ac4ad489f928a227a48fc945123d24564a2891491cb26ac47249879356261a4bec9ab12f925a64d589689397276c91c48e793b6239a450c9db114127164ed89d8936327cc4f8491193e624424bcc9f312f125564f989b09287250c4aa4991928626424b9c94312e525864a189609347268c4e249419346250249fc9a3127d24364d1890c91ef268c47b48f1934623c2444c9f9111125464fc8950927327e449c488793ee221a4cfc9f7133d23ce4fb88f28faf27a43eb494d93ce1f5a4a5c9e50fad25264ef87d68e83273c3a0494793961d02201c9490805239e4a5840291cb253420148e1928e100a0eac8e103a9238e47281d49143238c0ea489f91ce0752035c8a100d5226644f806a912f2264035488d912e01aa00ac88d0029223e44780149117222c00a488991120052976c41b0ed2200425780a905664bae0f186a6876b21941da43bb90ca0eea1dbc865076d0ee643283b890f7218443d45fb90c617ea2ffc8630bfd17de43185f68bf3218c2fc45fd90c617f2352c68b0d491a9e34586a6862f1dcc18b4ab990ce2ae24e4c69513914afe28c92bea5731dc495c517d90d645f2914c867245148de433923685b7094416d51d180a2474290ac6932429473e01e91cea40321a4900417790d205da1dfc86b077d46ee12791baa37b09548de519790ce465a117c051045d08c6028823084670144119423780a208da229c05308a52206433888090ff219c43f488390ce220a43ec86710f922164338884846b014411a420d807e0832306c8690c19182e434860a878f21ac1e3461190d21842304c8690c11183e434860e83c31a640f0440f8d2e103a36dc6950db505160278144817f00ec05f4131807a04c235ac6930d691ae634986b88db31a5436c46d78d2a1b5a36ac6950da91b4e34a86d2841700fc1054213807e084a107c03f041d084601f8210885701042154429808210a2217c041085d10b6020842c8863010421843c190d60f0235bc6930d6d1aee34986baa57700fc95d46b38ede1aca927c869249d484e0289212a29301048a452e9851a0a2476b4887910e0052973d0690f42417a972c5470a9200c2971cff521a619b486c52e18eae4b82727c1550072393a970c755014e480a96fc1a3033e027c05f52dd8f061b1296dc7dd0fca214a96cc86310ca309a96bc8070e22214a96ac76b03de0a52969c86310c2330a92bc8270f1a1a543849256a5a31e1440b887aa59f1a2c3468cda862f0c5c93d52cd902e206465452cb836e1a12964cf1d057a4162963c8270b4e1f7c42b485d8f0e1e0c5bf485b90b61f6442e52c5a3861a1a961c49701a6029a8e1c5db23854b060b0815f10ad4afe3c6848b09f54af62ec85a4a57701cc010820ea5731e3428c87bca4f71e3493d49358f1a1c6c28f87b6920724d44a28902a56f451c4d652b58d1a1e1440f821f0d894ace18a82b49257054c8e64895912a24aa958c7df0b1e215a955c69525554abe48988ff93b6) (q (ReplayFast.packedGroup 6 0x1efaa73c7710a561eda911c6572445539619088211291535ea6b87a2a417184424d920aa9c7114441685a2a543206495054e19136349aa6fc6ed107d53760c883c0a36b1a548da4635a4b228248fa41778c6a05daa6dd1f50e720ed21a4c9111362278c1a485531085536642094d79362275aa6ac82d0da5534e38087890f6d53462ea8684a99f272c4a554cda6ba10a420285a2a99726f44cc54c9a98a12baa63c6a3095253164b489b4a2d710c423b916aa987096c10954c188ee10c2a5fc321129152f63818858a977104425454b98efe52de3b285030f4552d613383b4a9671b74a58c2f10f4927063bf880f0dda27048fa54af8a2e4512a56c7e906bd527ea4f8a04a3e308248f854ab935e2752a01d403140552a637686a2a94f26bc4f754a5866204b41b054a3825e4a42a50c2b5056207f413a8030a93f27143d2549da3fe21ca975c41125d5526e360913ea72f1ddc9cb49c1a3fe1e8a48fd2b5043e270448f837ea9332cd45908615165d525e38e806d0115525629a80f109fd524e08a8117292150cea198428a923213442487f684430b0c110548f81b6070aa46c34303e1522e0af884f109652260a29487822e04543fb53c189161e6c9e05485886e258445b44d78e861d4426844cf89ae1d2426744cb899612e43af48df81d2237c2865483866609f42d55481824a0e3c49488c09187115c1fe812711861072a3fc6c1044551f60ff87770d6951ee0af8253075146ce21684290eea46caa3cc8c5026d1aa635484bd085551de0708033008e03f444e54758e961d7426954739a82172aa38c355026151be428847d0e4a1aeca2bc85128ae1dbc392546d8cfa1ef227ec961119d13de27b84fca8d71e4444254698cda44daa33c41d28cb250c4565463810a179aa30c0f70a6947968f29138a8bf130c29a545d826e0044110545b8e861d4426953c18ef24f02461c943118551663d09140a8af21443935455812e22baa29c45d113551463a4875d0559513e1cd83eea89b12d4262875ea897091401b8047029a491aa24c15501fa15e409d544783a2017c03088f7125223c411283950dc207d2a22c48b09a5510e2c885e0a88326fc4a5543f81da5022a1ec6ad085950ee141820c823304643fb543981fa049aa12c0fd284950de0ed820ea86b19f42f054338a2e1782a18c24f045d50be092800b015550b642883a8a85723c44555429897610a2a13c0ff024d50964f59423918e22ec0935421801602b2a0fc8f1118150761b981d10449506e20291e30e0610b2a0ac08f282950666a988b0a7b304949ec8138a82f023c06254158186505445848d3820a05cc09c88c911a550566a980aca8270244055817311a2228aa08c7cb0fa6503e8fa915f07694fa624a864d0c21460697293e90b46050c8c0540d84ae083a8a1c0412285502e3568430a813027405f54078916188c9ac54058a8a169aa01c9b11081500640088030ff62e929ffc53f0a7231ca866c8130b7218a42c24fefa1ae43343328feea7fb45dc4f853fb929227b29fcc105026d4fde06e80db1fad4fd604b80c29e0303a406f8f00a7e7232409b53f1806a00e401b8f46a7df119474753ed9cfa382c3608e9ea7d722644d186fea7d34b942d353e7902e486c90289e8a7cb09a416651e388d6478a9f1c9b114054f860e881f0a7bf0a8c1065169a2d219ca9eec5390acd4f6e09293d99176231a9ebc78710f54f564498670a7a7091c92353d187c20f0491087e90ea621fa9e7c76927714f3624184ae92db203c43b40af81ca144c4b680aea2bb1e1c8ae53cb8f2620b422886d2a79307bc40186a4a78f0c844f153c58e7e0eea49fc3cf127e223a9e1c81113c54f06137875ea77f038405953bd83de0d1a9ddc53b0bf14ee620d86a6a76f08241b253b588a233a2441c79711054ece90e875ea763174c9ce53af8a2e4eb6245935f8f264d7a9d5c7752753202c8b9534f900e4d3a9d3c73b0bed4e9610f83788f33208c44043e58f320f929d1c8250db54cfe403933e96fb1e1c5be53a1904a4e629c5c3dd27154e7e18183f4a73b209c9cc539b8b6a161a9ccc809073e215a9cbc2090d694e5690292b4a7271a3440f89e2a7230cb41e0538f84fe48829c6c6dd0da94e2e13c83bea71302f43bc826f06060ac29c3c93b117a04929c2c0e9249349240e15383811202142f453818f2e21fa9bfc12f0115489629c9224a2db20248b6537d8eba0ac29bdc25304694de63998872a6ef01fc29a5375865a0d821f2c3e511094ca629c9328a6e708249b8c7770d754dbe03f85e8a6db123c9ac536b83124d8a9b4c26706460ee29b3c8190b6221dc8b48670a6cb09cc8ac5363891e18843075273a4e6143a9b0c1fd05594d3e412934ea6bf114427a535d881210a29adc8290f2221f2988c3dd26214d663bc80bd09a54d5e40289e2a6ab0e7c42a5353a28e17dc39b887292ff200429c856312f625d44de897f0d4616149a8c6dd08661b4a9a7c70326914d364cd85f8a69706242d553498da61b643a18795267b485499e822ea68f1b742d7883ea68b1e54369534383b6082a9a0c18907894cfe412870310a621542d783a50b0a10cc36986d90e86474499ec1d70d694cee20d856309524ce64b3897aa66f1fec29f85b5250d4cd62ed870d10a54cce4ac8951083d4cc612a822ea65f26542fb532d883a) (ReplayFast.packedGroup 6 0x50ae07a84b5014602fa058c0b128564f82ac4c0ff06860492631c23f18c5561e44c958592520e3aac1c037029e011c23493d2ab03052c0828e6b026d4636041918caaff08ec0e881f4a84b0524a12557d92ba491c0028436aaf7039ca705579838a4714093519381ee464aabbc03908c2491aa14c473285155d604b80c4aae715e46bf55718d4a26be4d789baaadf3a7c3318eaeaadb0294901556b9b2a19b46c955618eae5582ab4c04f0226559e0bd9202aacb19b471c5549aa92375c71883451a91558e06d8d30aac30acca0682b0aabf1e846dc555d9a7e05546de4c7d8dca31f2aadc4a301ca02caaacc33f02a60492aabc14901fa04da631c36d071d311e34a9557188e106c6318c5f8dbe317aaabc6ed0dc2317420d8c86aa8f1a4c34a8e75977e2f0c3728bc09cdf39bc73a845f1d1d4456aa391151be155561a293e0aaa705640a88d54a37346e41195551807e00ec159554fa48e20f44938398aa9b0384aa5c09101555036349869928192f460b285e897972f445e55549aa92352c19e8d42aa930cfc1a18dd8aa8f091c1208dd09cdf119c2318e6ea4f3074493c5543aa86225aaa2c0e101d2345aa17c8bb285d550e45d8128aa83131c217553f8e9a1d5427a553d86aa2a6aa9dce8f0cda3a7a694c049008a34a2a9cd5391c4e08f47085539849609046fb539788de4e5aa9bce8d1b7a37143308db89d1b54dc74486631d1954de33686651d3954d66aa866d1aa154ce0b3846f0bd154c64658138aa5f03fc72749c18ec62702644c5ed1af5311e3498695191e311664086df1911310e6238c450dc2310aa96c1392502172a5e8c6df17a154ae0708091015654a674381c4999751e446b4a9b8d261a6454d4cc7998e33143768cca998f1b843728cc6aa4f461c4874db18d3e36c2a92c14b0271548e02580471ae554863f287f10b52137c2d3551f9d6a3a8c41e8e42aa3b033427d4c25aa3637046128dbcaa37546c336866b1d35546e74586691d11546639f85fcaa2f1a4c34c825b041d4be63b4841b25f1545673b855d1d45544e6d8855d1b7951ee314853f0bf1517e34986970859268e4d18898a72f1a5434b859108a54c9e7518e950cda3732942c4bb248311cc2154311862209843dc4c258cce36e253ac03d14e9308623980f5097e14d2481c3d7120627c2484c8891211307e07a945e95931c6c3db4ab58fca1f7423d9284955f1f943ee9326953709641074a839b56368c1a18d3e94fb3a0474e85791af929d6086809f240528ae3498695010e02143914a298efe203c8fa46d190164e5a367c62f0c563082364cc1f0c5a3092004c04700123bf2358c6c90b951aae3a1874b05d5077e0ef83368b3f0d9ca84835b8eee45ca1abc1610b32051202dc1610b32015623785e48013016c0258f2100aa1664792800906ae3be41ad8f1f2292101402c880b0d561ac4795435b86ae3be40258f2100aa1664792855d15150d5e004804b1e4201542cc8f2500b6012478591cf06b60d64404880b1e123c4c02c8f1f06ae3cac12a924086af20f434f8ac880b31014216400980963c8402a85991e4a167c794856f00b60124785844908e211b423591a11e563c8c78f8f090cc21a7c004855d1df2473c4058685155d0026004805900ba172c2108953131d015602d80491e16012c7908055237a3cac3688f2506ae021c044846b028a3c7c0158113021608cc77f8ef90d9e15745418a75107a16e4789947b0672471c78243578da23c940258f2100923c2c8de8f2b06ae05140ae815f1df23c4c42d883d15062a6c2ae855b0b623c7c7938ab5080a10a432184bb0d090d5e02d804b1e4200b4015810b08a63be436786b1101610b478f855d150629f441e869f1e260d5c78446b180b60124785947b1e2620f45418a2b0aba0d0c78f8f090d6210b2367c04b1e42012478586cf0fb220248a488072a0a3c7c784855d0d3e29f2368c04b1e42012478591bd1e56016c0b0846f028a179408588092292213c4038ef91e3e3c4c1b38f0906861a7c514405b80923c2c0258f211a7634e402d81610b3211bc0a2802d290e1b44229405b80b63c12693c49509f5016e0248f0b00963c8469d8d3900b616742d087f703be349c119823704a2094ca85c3e307ed349e02584511e412a4e0e588d91176049202dcf2500923c2c0258f2115261af436586d12a1a016c79546fb924a349a02dcd391a76521ca8580491e16012c790805700b2017402d95131e2620f45418145010e057477c81cb0aba236c78f895b080a1bec34d842caa27057ca3d81450662045c3fb4a939e4a0124785804b1e42478c78f9513234246f478486b91e561a7c53e8a930b6a2b22a89d1bd2a26057c42d5513828a46f4015885b2a23094c119550f821605740a2550d8d961b44429550b80963c8433686631e46137c79451cf82ba473aa84c1d70415541e128825f0db1433629f90ccaa0b083c1b3825b0da9540e199827d22b14cc636d93310da5540635d825b22e553fe3ba84250d7553f63bc82b2a9531feca5452239046488aa7dc0f301ee13421e2c1890c420f12a7cc7b30f5e1d7aa7bd4f70b551876247861d0c19482e3fa920aa9ef1d7413e827f0e4153d620d94c6a9e70c543dc54f1903647d2a77c48b0a324d7aa76c7890e121edaa75c8b511a953a64f688428f8349ac3dfc7c10e86)))) (q (q (ReplayFast.packedGroup 6 0x514415581930c1d46b6a4f8a2905ea0bdc50291ad120e012402282d0aaef183430487df0a960d7c0fe818ca35b28a450289bd2952280c4d8949f0dda203cb4d883f02b655dc49391acad371bb4b4cd4031451527e3bf876314521bb4a4f569784ca4b52b4ac6e125695a4e13787730ebd501e28b9406ad23200c3769686a9b30fd41f982f1070253643d2568f8ed6200c3769687294e4f22b46c6ed1c6d55c63b186df2ae25a2a71bc3d92d0e4f8c51445318a6238dab45c6df25695a261f183f4a96b0c8c1e494b498fb1bb463e5687870e205442043598d1a0d62a4bc71b292d4606329918095af1a3456b46af90c21abab1bc1512c6d583e235960e816308ec058435182c60d42abec04b2af955e60a89578a86711b4a19548182a65202a45c69529154d9e31693668c6b206c31a564388d2590aa0ac0d92829573608295ccab570384ad556858cbe2202367c14b03891b2636786c8a8ef052ca3b548f82ae523aa37c26128dd247e40f891ea8231ccca08528790024a1a519c7811465471e01a91c6a29f0c9c8a754f18efe53c2b20c03f2c8104a60a98128ac6b11ccb1a561d84ba5872ac4c1532b115a0e06f93f4ad03037c061559788c6565aac5c14f2b15555611d9554aa57052ca9543118ee60c42b3fc151024d51fe120947ea91b0914a46545788fa515aa68c63f29a159f6321931aa83711dca0d5335904a4cd298bc811262d238634788e083ab1a440ea48e38d22238a450c6911141227e348889eacc711d42f248e78d1e239a472c68f11c9100e3478402abc30584b31559f84b65782354c47b0d5112f623984bca81303b4a04542d84c250b2ab0c4772b3d4f8611d93e0a9531d8ca5454d38e8a5582a38c16328e151ae3b794d2a82f0364a0b53df84ae4f7a9fbc0df27ed3c060758f00a60f205c98349f9902e27e24f5c14913d527a640b89e893cb09444f249c390ca270a303c4090c0d0026022800880b311ac02c537388ea517a932c82928d5498e4059372861b1d1c18651bb807e46ea8c2c79b01aa0bba31ac3d50c6a47728a7c26707aa0ed2357c68d229e486a0c3c3310d5d06069049263030216aa0c1c0bd0d26123c8c284d50ebe060c0c3842524c959ee4119236acf31c4c2135677901608244e794ff04ea09c40188331025a0d92b3ac48f0c421832930d261077159ce2fd889110f559c60be83c2acdf11f42f4526d84ba49b2b36c7950dad59ae2158029017d59a612b820aaccf11ec3da966584be1ca2b31c59b028959868d5891906f1580e21496030859597e23280eb1119597623c85e4abc311dcaf0565b8112020c15193df004e02fab2cc82d0db1595e023814f1135595610593a90419594e120869f2ca307440f9564f900e1ad2b26c6530b49519603480610166519420f564b8f1a1eecb24c74909f5591e2e985a4ac8b1e6c27c540b88ee502ab21c24d02b6226ab20d1bb2a12202c213563f8ea61d7427f563d9d0e4702094c343025158ee6a99604a82b129ca0a563989c606eab1bc5612af158d602080f5097e022c011842aac670c04485c90b11b958c641385acac1b03d4b06562f897e57528c9c25f232558b626c875eac5703dc12f87b506391abe1978030897b12f4357842aac5300bc10648af915e0712a18c1d72861589e2029428ac4b1e3424587710ebd588e4158ab8a36f4c548db9621830a0604901561f8fbe1f9c42b49f38b4a209c4f985a2ac3b096415542ed9ac22314061800b026d0b96176875305c9586e3c082ccac3307fc0f0561784d227eab0ac7890da556c622f95b0a8730524a1c5613a48e263c2e656118852575420384f4ac1f10148d9560d897e02fab05c8b327e9582625f8428ab8f571c09b411ba84e114a08cc11b0231581e2529605811e036405656038eea1ad2150c2a10ebd58061fe95ceabff00e422f9246abfb0714a2a88d68033007c00c816508f2022aa94d529015957ee237808aabf300cc07495a78296569aafbc84b109e043aafac04b29c157ce4b9850cabe3127405655ef81225742af6c49d085157ae25188de856b2304494839885570aac3a582b4abd319f42f455e789fa10eaaf2c8cb12ba10daaf1c66d039557863568724a85b059ca1655df87fa10daaeec4770859576e2388452abb3082c1ad820eabaf059c428847d0bc9332e66581c2ab7356e409255d5880a11ac21455d388ea1782ae8c0e5094602b2ad9c091015922060a895b28ca320ac3288880ab9f116421b55cd829639ac09c55cb84c2022aae4c137072e571e49488ccab8b0364a0a55c38e9213faae0c08f01b2030aadfc7112b7b1dbc3dc55bb838649141cb55b9917623640e155b781b64922adac8d9039956ce07e9578ab630ff42c08436ab5f096c8d348af915e235aad6c4a111bd56ae6a98951094e107400780aca8a7012ca2941db83b60cda00bc017003a022aa17cd53285d56a625380acab4f011c92455a5880e10aa1acd1ab13761b1a1a8c13106a20d643fb55a38a46470aad0d1e3284f1e4c36a40a382a2509a050c0a101461d7aacfc6ad085550f623b943cab3b0b0c0625509849e5422acdc8db038556660408089017e00a4214489d806a2272acbc3fd0d8210e2a04c4c52811565626e84e90ebd564e22b83fd086e10744a88958ab231024217558f8ede2a7aac6c2d505be1d7aac5c5790271) (q (ReplayFast.packedGroup 6 0xd72bf6c76313955fae128831cafd31f7434991bb06bd5f9e137924cafcb11cc3dd57e38ed24ee2306c4950c9a1832bf0c041007a3d5abefc47309e95f7601f803d06c95f6e0b59160a7730e0420d87fd12aa25e49dc926703c620f41ae811f0ad95f66228882d0f264cc2b90c45126615c4e9858876a5db259c4de868b0ed25c4c9765207a40e26e295bca29256e5c82bbec1ff2ef95f5e38093caa66f18bc99b57d581aa0b92be9c99b13715f4610f86c6af9f278c9d3c995274d5f363c685190f755f0e43097c2af97358406357c98f0e47d2be3c6ed2952156441f57c581aa0702902d2050d8d536e49794daaf8750443eb89e324b2536e50194daaf83486cb8a8a00a8231cf4a0852358f1e48d2bdfd0d9218e15747b456938f1e5a4abdec4750bd15eee23885a4af731f7c2d657b783124e42bdac64b23bd5ece5dd93c717f95ec6327967582fe59d2bd7c7710a325112bd6c5192f57122c26851b78a32122c9ac4181865a09cc8db89cf03fa0602bd4c47308615d2607e81492e914c0e9818138af4f113c99857a5ae1e1352a5fc815297d5e8e3c886d2af43204c9fd91d4af3f11d4218579d8a0213dab94d72902715e6e3139264933b14ec4ce5799808200fc35d43eb87d65e12bcbc12f03355e5636e93caaf270aac0cc835ca50f14ec943579182c604c2bc7c1bf239e50fc0cd53c38d1a4f0abc6c5b52f174754bc4d7650ac55e1e0f186b6af0b05f49c85783abaa45cabc0c0e704965382bbfc7550fed584e2349612aefb0bc4156520d865e4832bbdc17f2e83187cba056e98c865ba2bbcc1870fed5dde29c9718aeeb125430657738a0219fa451c88711455abe11696aeaee31a7c20f576f88ce5382bb6c5dd0ba60512bb5c32d0b555da6233889aaecf1e6c27d57658dba10448b956e98a2e5ba2bb1c8250da55cf620d973caec35cec2b5575f8fc21fa442c575d8cfe067c2d79732aeb71dd4b27575991da229caa55757907e1544a54575580a2014c36d56f98efa5be21a4c81506420d22ba9c21f13a15d460eb82308d8b1df437288110d8905de30f818902ed5d3e28380e10f521cdc256574d9ace0712ba5c14b11bd54a604880e12a515d269ed8136952703fc0a88a92ae8f00d401c856aae8b1b94408884092d718cc4cf896aae331a34b8c574382d65d0624a86370c1947be016802f23dd5cfe24a9232a5eb4bd4353573d8ad64f34b9dc11f0152066ab9cc41b10021a2c24186190eca26f44b389cb24ce1e7c2545737893612640c3803103fa0d7ab9ad6ad0da94dfe9bf835cae67047c2b35679901659e2b98c0bb2e5f032c07c572d825a0d72b95c0bd28ea48bab94c01511955316a6293ccad871a2cb6157278ac65c964be894cae4715143fb53cd8c324f32b50c02f084a5af28eac7fd23a9182e3cd84950c6e182c13b96a0ada71ff4b6957158ffa5c52926c79b24995c8620d94a8ae3f1e6c27a51d590264752394c087010a1ca2a64c41b299252a2b8ec7fd083652a497a856a8c3b18ec0bf861ca4c3498484d571b882215aa4cec99d21355c6640e89e2a3d70b248f586c4ae2f04cc2d6538d920e271416487a5042a4e32aa8c623017a3d64aa857158d1a2044b6051e18c465aa23e9c8f1111d1f2e29d878104d221943b2909b23c21f2c3e9899cae27098c4e55711821a04c24cec865132e26744f192590e7a0eea1a4c7fd06915bf623a8428a1371864b774f59825e5bf27abd09b1eae3d628f0c61909064782aa8c7790ea6516ca7e95510406149ab87c7490eba0acab86c03f00760aaab85c2150da94e6e409939aae13498c368970788ee10a29dbc80b276d5bae30c96eaa78f20549e35705abaa1adab81c82d13915c0607980bea3c34784b7756ff83fa0aca84dcf590ab6158484d4f579ea615647ab56fd8c465bee05e81a2a647087c99156f98dca1e928b3c80b22cd5bde67996f599be1b8467456f38dda33b27b5c5611ed512de25b84c90ebd5986346881f043e5982b75c80108365bacb77c53b2ddd5bc64de896725d95bbe24185fcadc31864b7054aba9561e92b76c94913595baea6586a6add3122c91956e78e865b963a884cc880f101c21756e388ea10b2b70c8010ec61bb429d841b09061a8ca6585fcadbf1e043d256dd8e065b6e41286d4adb3068c07992dea2cf1dd48b991670d695b5e2038428abe757cc03556d5900e1c0c9a786b50d7211ac202877508515b4e40985b510855b460b28130889f014c2278030ad9f094c11856cd81121792b65c6df19e15a86b508608ad931b9466e4f59a1523d642ae909c8a9f013c02681c0881b10342a756c782fa0f02991c8110efa1b94362932310815b1626784d300824822b61c9ef2d83218c29d91aaad7f190c8b751678402459ab5ec6bb2a02082a919c79b24654cbe950853f0c5e4cbc50056bb862a5ae63b987bcad6f09a419396b5843e24761bc82c9120e2472b59d03505223baaa56c7d929594d861389360ad6326f44e286a505121e92b57c79505ce52cc36a56ad8dba1e92b55c0cd09ed53de0c894f6ad5302f40d0520d8fea0cc490686108c175a9c0c6860b0c1a153424d8030ad4f152c24c8608ad4b123c05e96a38ef21352540c6951502480ab50c7f10ebd5a7e19693148a4f14b4293569d8ec61bb44de89c5295212843d15577aaee1fd4304545186ba) (ReplayFast.packedGroup 6 0x61669e58cbca75f18f49d7579d88665e743d456bf82d65afac2bc17b01a206fac2ac179028606f2baec141025e05a2256d75d0342140425643298d220ca44a45853816e05ec0d044258eea202c8b984250d6a08048b392e5030e04b40bc814302395dce41f87a30b5e5dcac28c0b70922134ac25c7752412612c018584f87c65afaba0c1892e816136c19861f22c9612e21284ccaf1b1ff4bc658338d8a2ff26dac6e5043e28ca21fc43f08a236d2a6ac79529a960b61c396d2ae1720b4b854abb8f1220b438086d28d8b1b141ef8abaaf8f1dd48da5721905a5c826dfc7fd2f8d2db600f8b6c83931a3c34881c91b7d5fde3b987b8af6f184c30654ef8f1253ba55dc6c507ce2aea6ddc773062a1ee4b5d847b26d60fe255dcdbb18565edc55d4dbb98565edcbfb8cd9064e2194c1988310bbe205436283d10ffa5f0c65b97c1194233342da862f07c61e24b8989a930622dd46298a03305a09a43c3877113c64d4459a89fb0d1636ec3ec83c91992471cc0d57f7af6e5fdc55d8c2aaf270824bc94abb864e219440a86c507a21ff455d8ab719b232dc668853b14520f8c5018a0116ea278c49689c330931a3c34894db1b955fdebdb8c2b064e219440a86c507a21ff466c8cb70a765f0466683e316ea611c50189e30d165f5c66457b78d8a0f9cbdb88150d8a1ff46158cd910ca0c9c96c8ca10a720f8c5ba9847140626c44f191d52da61a2c36e838719921b445dd57b7902a1b141f397b71856219419392d91062177c36283d10ffa33646688ca1145214e42da8a031d42278abdbc6c507c60f9c40a87fd106230ac59a8cd916ea2194193826725b21e1cc23940f0bbe32844fd8a0314020f2429c85b523562eec3458dbb1992471c3b7880b30350d261e48348a8a35e4ca284183afee060ab58c6ed2d615aa64d89686a7a31884b5446c58d8a2ff25b6c07102611b163628b6d02fa4f42bd9c25d237d5c1603f831cad7b265429d85fd0e765b029b5c39d073649ac045852f0f792db666c96bd26d62db429d88630ffa20545ba83d9308e39a4bd98a02ad7b59c4362536baf0a1b1264cc44b081d2db664c8cb70d8a540cbdb818922fe48841e083c30e961d4c3ae87e10fd21fd4b5e936b2baa4cc466c87f50c1e184c8b08b6c993332dc362818922c23262979c04f009a06e2731c76f0e024bca5b9d4312e092db63f0831f1062177c40a88611cc62db45b985390d1a5e2a64cc6c50ffa61249698cb3193260cc345978517660e1ca5f89ed2da56126362818907820f0c18f8cd91062177c40a886116ea398e1ec98471406398c650584787b25f22bc5c5b50ffa5e2a8cbc303232d4d268b995d52691604e024837e895b02a425654db82da05bc0e45411b02628a21a4c38707aa0c9c407886529b650441a450e7abaa439ac14c3d5064e1824307862702d660a443b5843aeae28a2c20c2670c6960ee13383c90c6960ce29d853919315e0e501887aa5e75e0c36b482b8ca60354c1d40cb8102032c98946c597fa20ac615983d10ca0c9c1e986c516ea33449798ca13082497cc1e41c9802a0722362c327307a610c3ce86c53065611600a8dcb039323740e3c1c700be0722c21cbfd307a4b64432832727363344650864f24ca610666698358d1a60d2c1fc17f27d160f65fe83d519b160e62289838a47f146491f436986d22102c1dc79b279611448c4963f09ee122c175847b06165182b57c2772d5d60e641686490a8a16b42d186d3306f0504b3758358dca5e82c08c78f0fd60b9412a9312affb52fca74482b90564b64bfe571582be0512a77c76f30214e6e32592289cc71ff473152d982fe45828cbc26f23e120ae96c8c2a8d8b14ec40a87fd24be3334b8a8981137627bca778cd10dca1b1495a8b75232e4bec4158627194216d49cd8373108960ce65a94ef8cae48a296ccbfd102a60cc96c87fd1cd232dcb608a01306a3364be0925d145247d46668cd10e7253bcc17862521f560d632897fd906232842ef97fcb0672ff41938c2aaa3354641dd5831a4ba5f3c501873313c553be66c86270c5e53bc650582f8a765b044f18a01125e49742f683bab05b184c8db8dfe9cc714e42da8e6313c560aeb769266a61b1ff49865829a2be0eeac13c2550469609610f86c4b047203c91e494d929a16bc4be856693bf277c44892a0b0431dfc95057cf90c621cc50197cf14015e863fe85392f41607e34a871f1d694a7694e92d4af1b14e4bc65765936225e43fe856d2eca20fabc5c94912ea27b4bc555278646099c0f783b92a4e0d3291dc30b247560764098a52b03716d429c87fd12f226c4c0d8568a81f0f5c3c38269281d606ebb291d494a71ff429c85b51292294ac0cc16b0341605e4f189970bed5d5e376868b101e21843fe8a05140626f44d8975713c55cee06a879b24661d74175571d90c21a343c194ceadc3194c0de54c98eca120c29d96e12e3a53240b5973ab02b461c4d65813940224b4a5a58118e021ee2c07c31507e960360bf980b8c9a45bac04cd23027947e68fc8a02b00f093492458058c424592c01c753056160063b79172afff05fc30657fd8b6a43e2bfdc7fd0b8a0e3442157f9a7964d1ca7157f78ea648ba363c7830d8d4bae26a92eb13cd5fd61eb97c8a6a3204c2da8539130626c42c2935123a95fce8e7819aafe31884b5257ef825e))) (q (ReplayFast.packedGroup 6 0x4e248f0985f17050d263fe8815093a5c4c3178cab30b64f2c3c9972117061b7401798472e12280cb548bd2839360cc31b83d5064e20543fe8e6315da2ba429d976110ca099c21f834918ca2f4c3118775101662345018a0113c624b43478691077605ac0b7816d002a07242f6819f11ba047c0e3981b1b8618fc655588d902a611cc09d6e91705398e1ea83270c6e5f04c1997611cc61dbcc099881862a4a9ac09d8811679398ec19863707aa0c9cbe0976110620d24c0998ad1cc56196295988c9cc71dbc6308b9f0f121c04bae880b1cc5604e13398330c6e0f5419388150ffa14ecbb0886509061864b89899d0eda18bc0b7816d305e47d4a678a030d1e1a446e589791236071cba388d7118a221ca929812b05f5d74c40885caec362acbb08c791922619459057618c6e0f5440a8831064e21943fe98330a765d84c57868b2d821f5c4a48a0124b225d48fa925d308e1ce431383bb305e62c2bb0c53b10ca120c30c9713133a189c317816b31521a2c20d87691292258c4ba9761095d62de645969516d162ce2908684b1570f5440a832710ca18dcc5598b318f232446418c490a561dc434587fb0ed6616491d862716d24974c5ad1512c2e280c2fa89e2b16762ac31b826707aa2054418832710ca1ff4c19853b315e1a2cb60982f0fae2524500983124b225d4c238627077662c6ba3816b02de05b4c58862330b22bb44a658b198ca5d745b358af98b6337cc56c52b0c46623634186870c7e5b94c4685e4b15718dc1ea881509061db4c558c9119061a2c8a8975d16d162ae3b6848307aa205419388650ffa60cc30c97130a76189c31797c331521a2c20d8949135a258c3538291095d62a65678ad319be3294290870b26bd18de1d586cd18f2324431b8c72ad631fec1ea8a29140224b4502877f0ece5ac2bc9c6191d525b02a51c6d10412498c36e847710820e041ae94a32f25629e40a87fd312d6296432878704d2272a9dcc5bf2772210ac51c65329c562863ff9686b13f20541bc837b108608740a79728908f2054338866f0a161424c4e837906f6211c12095a6b13b0e2c1c49248b1371f442fa989990ca099c3b389caa65b0f545148a05137a280c40a832710ca1a2c3fd949f2d362704a5489e301d60e2c1c4850907fe4cb2c4bc32710ca1854315853b30615ac6b58914eb12b1dac5e054df8ff6537ac49c0e724916246290988f8c861a0ac46c16702ca0fcc0d7819eadcb1dc4295847d08ea5b94a73588b8fa607ca985d30b10f525360cf81c90d02047c4a6443f8eda099c2418aed15d221943fe853b133a5c740b5816f02da33a4321984f17061e1ca67868f0d22221c44488d712b2071c6e1862f087e32aab39c3bb0e721cfcb39535f8a421a141fc92a70f7e1d249af5889965e52d45db5457864e0eec4e18267160d4d7e9af826128ad621ea1f9701092e13ea31bc5210c6d61d630f916530e961e60e89878b10b11a444d5883886627a2c40c7012b1d61fe92c8a091266266c29f862f10f61cdc2ff46378c3e18dac3ec62b25f961ee06a82e8b0f323dc4788223262e07ca415c3e3105561de01b8a2d0d4e1b44566587188a216b291fc78d247d613613398708c6f18dc34146cd8d9a6134c19883130eb187c31d817f30d61a040b2819eb0e761ac0b3868089db13b43af58718efe18d2c37c7490ea21ee2c36c82d0f2a1b5203fc08100fe0ea2c35c6812cba1a0ac26d84d0d9961a614e82a50ebd225644a82988d9b1b34613585b86065a22554c3f923920fca366d83315521b32adbc10d2da11b361ea87fd176e0e1c366985b197e56dc5b8878730762cbcc32c31530c9619e3c486d6b0b728a49f1982c8d9b2edcc2d8cbf0ffa0e1cadb8b7106922cbc3b983150c7e0e1c1ea8327102a611c501891b13620dec1bc9687108604cc10a821f0dba16bc2d28cbd0f721b344e455b7861656dc59798658ee64a9aadbc3d5064e52d41e4892f12220d1c0f78cbb0ede4a9a554d833155232fcadb8c9d0b6a14e440a87fd2eba2dc4c3286dd0a4209a41ea832710c21efc178831530ce6164a7386270f12457410f8cbcb0cf1efc5538c4f2b1e32ec345841b2e4e252430989752db2047c2b4586596e21e1c1ea832710c2510465e878930ca32ec3b7880b28d61c042958e638d6a50c4731586590c21a2c8d58949140226b443d92670c4e616462754418d1a510495a5863863214c438558618baa53460a0812f073a05a2385c63f29a21a142e8926a88931c2c416878908921b4abb9c38107f156de5558aa7102a1ff431f975d16e2611c5028a03136256dc36e977330b3188c2958682aee726f4627958f19764c34c2c575d86165a22adbc63f108220fc1c085af07f21a1418c975d0a612aa6c1983d51452280c4d88a05120e0c9cc21877f10c220543fe8aa9154a32ecbb98c9d0a724754b6989e30df21bdc1c0838b1cd20f8c1fc8dcb16e20bc4adb93e4b05b3274c168bb6b0b70f545148a0313621ff45db83872d0e5d1436e9858aee72aac55383d5102a5dcc311967730a62cbc21287670dba6182bb9c63f1452280c4d88a05138a1dfc40a8c4f0eca616cb4c87a52ee661841c082f12f262cbac30ca29140a27143bf96990f4a0e0417882f307de0f8c5b8585f82d6585ab93c68b08365c9ac2ec77f04ce5d0c4fd56178f0e585ac2dc6dd0dca) (q (ReplayFast.packedGroup 6 0x2a245b4816f02da150429f9677313e0e1c5d349d983ee20540e493891bbe28044968a031362246c50289bf017a0f54193886513b232ec5b88c730d165a542df984313c632f441f8cbf27fe1b744f38c9d28625c0a4ecc327102a0f545688779017a4e2424e81c910ca18acc53967330622a1c5448b69190605ac0b7816d0a8214fcc5b932d18de627c648819b105a0e1c18a8789174e48bc9b0812d04ea5e9a0fbc81503924e246ef8a03136202f430981f713b236865538aab18e659dc2df9157176d27660e498a713b22da20fbc613102a07249c48ddf140224b450183d5064e21946d087310e5a0eec4f185ef197607dc8db8cbe9b43184c40a81c92712377c50289bd0ef202f41ea8da119762dc434581f7314a32fc24092ea9bbf4974c23862b16e1368630980bd271246dc30981c907aa20546d0868b03ee0d245c14da196f22766c0c96169383205441f8939108524fe3c4870122e612ec3dd4939907a19c433780e908ce6272485d7db2c2d23e63bb88690d265f9a478c0e70602223e48581c28e7b26c49dc460b8f1a4eca1dbc4950c2109ae434924c83ef28a450189b11382199ca6f41c983921b1463c41c9864e20541ea81c91452280c48d8ad113622444432860b127209ac0b5816f02da07dc1db83870ffe5a44a08968706f6210c37c86f70d9a14fc31793c730621a3c3488613141e223c0cf88f1023e07cc1a543b783ee182c135816d02de24e4193881507aa07245148a0312362b44502890711fe1dfc1db87c50ff62c8413387673132121c2418c492dd22da43e9821d13a10ede0fb860b04d605b40b78939064e20541ea81c91452280c48d8ad1140a1dfc4328b21150e626c21f89e283ef182c49c83d5039228a450289c50efe21940fb87c50ffe1cf43b28483076d07de141860b04d605b40b7816b12720c9c40a83d5039228a4501891b15a226c4488886503ee0e1cb48968706f6210c37c86f70d9a14fc31793c730621a3c3488613033e047c1a5803731151b360a7952c83ef0a0c305826b02da05bc193881507aa07245148a0312362b44432873d0eca1b34be189e3079e1a2c347869103ee24ec566888a8e7b24e44ec8a8d15122e9cb3b8c488d9b182c13585f50fa224e41ea81c9145228144e2877f10ca0ede4e5826313b21b345d3426b87aa07245148a01125a28144e2877f064e585c1dd82630e6224fc13587fb0ffe0edc366985b169d0edec2d8b7884d724fc19383d5039228a4500892d0776099c135826d0e7a1cc41db96171272182c40a8a0312362b444d8886513c6150c2a0853f1b420e1cb43974506f60de442186f90dee053c11185cb132223e26d0ca29140a26f41e7893b131a222c6d080390dba61da49fc1c9127224fa6d0ca29140626c450289c50efe20543d1883f2d3211941c585ca927f0c9c1ea8a29140224b41dd8267164124e63058327102a0f540e48a291406246c56889b1122228043bf87fd308614ec4ec96c12f861cf4347869113f605bc0b6893f050607dc1c396872ff60decb6986f90272233446388f1111207cc01a834a83ef0a0c348868f079e24ec49c88ed111623640fb8a2d038e08246d0493f8c1607243bf83d51452280419388150ffa5b0439e89fb02da05bc0b586910d1e14ecbe198431406246c56889b112f2281448388ff23c224fc1c394112ff60decb698a0f2e5124fe348868f0e5a1cf43fe893f0fa610fc01b80332e8e28b450f82970c260f8c178819f07de377c0969470927f283c49f47d385e62744b0d87d3052e00cc45196048fa700dc3e9957ea3c328a450088150ffa5b0429d8a0312362b444bc86192e8e10fa568c049008e0dfa49fca13127d2766a5982830c1607244ec816b02de05b45688a8b150e5c246414ad185060f545148a031362246c500877f102a0c9c3fe98430a765b045668ad12f861cec347869123c2222c00a8c5b1276232c30c83cf265e0e1cbfd813906f527661ea8a29140224b440a8327077647c439e89d90ffa5b02a59c60b03920f5440a8327296605bc0b6971316425ac46415713945228043fe98432d822b34568843ea9670f545148a01125a0c9c1dd91f104ce2764c218b38a3e30c9c1ea8a29140224b41dd873d2c2e280c4d8891b102a21941c387ff2d225a1c9e3974506f60de44218b790dba336c2b8821530da3292366c6d1296647c2305c3ab0d9a0724639861f2e262c84305974313b32e9c59083d5145228044968a05137a0c9cb0b83b707762da41e7873104d6465c49d89d91905182e30f83d51452280c4d8969119061ddcba1861f10d22a2454696170c162da2b89c3ab0d9a31cc30f985d03915c261ea8a29140626c450289bd102a0c9c432868b0ff6527cb4d89c12952537c4f180eb07160e24230853f0d61276647687fb293e1bb44ec86a486930c9c43298472c2e28141a48a02a78b4f142ff56a982fe067a731c68b0ed2629231bc3d5064e2194c5a98468693278c2fa98a48393072464881c92ec20d2463c876f31022c821a4c1c90c6e5d841ea881510620c9c1338c790692280449694b507762e9c0b5816f02da5d745b48e631892188c29598592cf2067c343863f025e1792731c1c9150e2a2c31b83d5102a120c3b69151087f1a3c348984486930f54c1791f4839318dcbb083d5064e60ccbe08e6319d207245a0834918ca) (ReplayFast.packedGroup 6 0x32619383d5140224b42428267077605aca5a8a031362075408481c9102a2194064868b0ff65ac44f1924d22de4ffc11598a70a7a31ba115c7fb0d362a9c5558cbf0f1e0c2c3b88c73193a16fc93488430dba1b841c087bb197a14a4297986d237608ac9bf524d940224b41dd816b176e14fc29e8bae81930c9c1ea8a01125a121413383bb02d652d4501891b140a27140ea8109039220548b780c9314e320c5448a8d150e2e9c1f1924d19220fd41f98fff0efe1d9c17883810f521e941bd850b0a121be4ad3524d87c60c2cb3c83ef289e0e74045852f2e610326500892d140626c45538aab311232ec639880b0eea1ff42df926910861b741c084270d6a5294103820122ce482405b827b014e0324bcb808aa2df07540e4916f189e629c624516f864e20541ea8a0312362b445038893140226544d8897903aa07248b791ed314e4bfc63751ed993a17d4639516f864e0f54500892d090a099c1dd816b0a7927661f180d5037124de3e892fc8a7b0f8c329916e890b075408481c9165e629c59041d5839220546d089d907aa04246d08a01125a515c4328327140607543fd88150d16278c29b893683f31c0499e986683ab0f540848da1140224b4a2b816b03aa188430641d587aa04246d08a01125a515c0b58a03136225e450289c50392196441881d504ce52d48b085df23da1e340fc8c5b173e3124626876f10165edcbc641f9864e20541ea8a0312362b445038893136225e46d081c903f21e1c5b785f516d107e61ea81091b4228044969457064e2054501891b15a2281c44989b112f228144df81c910ca121431685f516d214f464592b5043e1b748ae82f103f114f664187010a7917d62dc862d0ffa186c29c9747138114f6500892d140a241c6d0810907aa2da40fc85f505e25754164821530cd12160b58a03136225e450289bf102a2dbc6528baf18de1dbc40587fd0b7e49a430d88430dba5d941c0838b22e61ad408f80ff024a1044aea943106c222e42b198670fea255c242853d249a32a28f6d2eb19561dfc8f68c4ca5d716e4326862d226d47b63b68cab16de140c8f6524dab9e5f428dbc5030eca1ea20eac3d502123684500892d28ae05ac19388151406246c5688a07112626c40e48a0f22c22ca43168b2103aa49a449c96d29b4305fc47cc3e3301507e6641876f18920c9c1ea8a01125a0eec0b58a07112604240e488151b4246dc3dd86130a0207e447c51f1989252e464851e18efe1e8a8dbc3d5190617d46d0876f30521eec24c8473085107560ea8b1c9b43320c2fa876f2fca4d7249bc16b27d123e6500892d140a259c59085f50eda52ea39ec0e1249117d66418b210ede52d48b9880b174d12163e88a07112628140fc89cb0eda2c8429c9161165107e624086110c4e19bc2df85b922c231ba0fbc7651639075630d8b20821304243fd87fd190604243ff87fd0ff207540e488150eee5e6447c89d9140a26fc4e28ba716d21b440fb87870dba312495a8c8b0e0252dc648410983aa21a40e4881530b627640fc81090c421de424796a526da11cca2f842d08125a9cc14826309ca1d7a084c81503920754c2d89d9140a280c4d88a0711260c9c1ea891b15a207e46d085f5137e17ac14188650e7a503cb0b83cf02d624dc8db868b2d2a278c29b81090b7e610c29c883f10861b741c0848518c2319462683152e0650c4a2844858c365f8a084c10911a23124731848502e546de5668c5b1906186c2df89c10c5a4584652473d96f22da45b3861b0ed21cf26d0c8150392276450189b112360f5419383872d0e0de442186dd042a16fc2dc8da1043e322c6418c6f2e065a446484da1870e2de45b79691262e46da4ecd25d308e18b496c8b6e83f3616c0ea81c907aa20541938a03140e246c4d8889315a207e42fa86d124c6202c36e8477008220fc42085bf07022da454681f7294a09a4a51935d2e6e60a22fad85b03aa07245a78a2d174e585c2df816b0bea27049e8890b8c362e7a2fac62d22c22eba0fcca031362072440a8387108616fc2dc8b69121631ba0eac1c903aa1fe43e387fb0ffa1ffc639862b24ba28044ca92fd19061ddcbcc8ba7189207de546967683ab07241ea8815064e17d4c2d8ddf1406246c4d881d516e207dc5db83872d0e0de442186dd043e16e48ab8cbc83ef1b4436e883f0b7e31ca0eac8150392616c6ef8a01125a280c4d8891b122217d434d89d903ee0a0c1ea832710ca18acc539673306205bc0b685370a8214fc6d081d50da2082493186dd08ee010441f88410b5e0e041ae94ad025e2a3463795d5252253342d481b507dd0756193881507aa2b445a78a2d04d2503cc4f83cf071224ec476888b03f207522fac1f70392196431285f4a36f2e0cb818b7e83ab08740ea4da1902a2b441c3968706f60de4421814f0272090446688c71176049c1a58037313e61e22fac9d903ee07241ea8815064e21942fa8cbb189e1a2c3b4985b1bbe2dc45028a03137e246c4d889e32d2a32f46d08815070e5a1c1bd88430dba15c48abd3cb193936865db873d18e517d60e483d5102a0c9c432862b314e4974c188a05140224b4b3985f51892320c7318b6907c643ea4ecc1f7039219646ff41f7839220549c48ddf1406280448d89b1125a07dc4ec8da1064e20541ea8ad127120724432862b314e59ccc188a8d150e))))) (q (q (q (ReplayFast.packedGroup 6 0xec696c83b08e0f1df437287068f8b0f4c5a8472d817a0aaa1d8d2b307611c1ea6b9268876303241d88cc30e5a1b1406487070d161a3467397d719e11c1e40a87fd0a7618542df80c9064e2194b60894913de1c1c9348cf10dc2339c3b786368e5b0324396861918da18fcc2c472d819218fcc2c872d0d161a346738cf10ede20b438089c915761fac5b9472d819220543fe853b0c7e6164636848316062bfc19388652d82278c48c89ef132e17f40b5816f02da1cb43e2876d0ed22d2467394a3062a603cbae8bd929de0f445c58387274a33c23e2c3270ffa14ec43288151292243c4f189652d8227bc064863f30b231b42418b0315fe1f14673876f0c6e16bc3428501095210442ae87d317b20e1cb43834b0dba5e1a3e9c76f10166184a8085308f8b5c9c20d85af09521e3e28086848e5b032457e8b010cb21ff440a832710ca2532357c8430a0b0e1c5ec43b18192330c2b780c9102a0c9c1d886c50b7e1abc28286250d221a3439d8cfb0b7e20543968cf10eea20b430a853b0e0e48b42fe816b0a7a11443c991b52fb2077436d4707902a27b4bca92688d2318542df863381922054193872d0eea18da282c6c50c2a16fc29d87fd102a20c419388651d5244ccb60894913de25d493488432e8e159c2b1838b07120e1c24284631f56058402d85e9224211e402583fd225610dc4ac895712a22234282841e8847267c31943b18846188c30987fd019220541938cf515fe2c0c636876507621a343998cf1105a1a44b5e899d13aa27bc1e883d3171618fc3ca96af30ae6154972844f0b464d1c36946918d221a3c57e8b010cb215bc0b7816d1116236c4d0863f038e18cc6e143b18eca120c064853b0ffa2054193886513c624bc4cb85fd02d60ec42f785f5b09e2e2a2f7c32713c10ec629d886513c6265c2fe816b0762533c29e87811715108e06485ef0846186467a8c6d0f1e03243fe8815064e5b044f7883f0dca1c1a211c7fd0192205419385f519ea31b475484228beb17bc2fa8775019218dc3c7c68d0e0f4ebc67846378a761ff40648815064e2194b60894913de25d441f88430ac61b741c3841127522f622f7c0c90b5e18dc30c85ef18d918de31b85f50ffa032440a832719ea2bfc5818c6d08461a3467885af0c7a4f2c22894e30cfe1c1c38285a526ba148c0458e7102ba15746ab44238eca120c29d88651292278c4b18975132e5bbc31e84228beb0c9c40a80c90bea1cb63fe8cf519ce5b0ca6f46af8ffa1a2cb608cf513de537a2fac865064e205406485f50c6e339c67a94c918d918de2d785ee8beb14ec3fe855919ea339ca54868b2dd917be31e92308b9325244f789752f1249a22e3c7fd0dda5c9c63345418d164feca6f44ad82fe06ea242c0fd27b110ae13483b4884b1b94654442382d612b2201c82d30e10d26668862b197d0a3e202842a83f324b44ca93c483ab0c143dd41c98b7231ba084d0b1214e19ac7f440c987aa20540e4865903aa032492e921b1bbe18ac3168cbd10563272064c1c9102a12140648109314e2da40fc868b0ff61dac31b41f98192072408498a716d20f54500892d090a52d45d3862b0bea280c4c181d50cb22054418832719061dd4405828f0bbe31bc2dc90cd27fe490c21983490f8a100c648842303f2322a211ca03123628144df8815256a087c41c8378869326c440a832710ca20fc42189e30dba0dcc35a94311c110a3e0e48109314e320c0648b690f0e0f54193848504ce280449694b5174e17d424e83bb02d628144df828f0f8a0d242018c9108461b7438092b51915108eb3c880b0eea2a3454484250d6a45cc05b9853040e066c25d812f24d6022c07cc0cd01f1100e06481c90212629c5b48787150e0f54193848504ce2804496862b07762054501891b15a2281c44989b1140a211c2f8989886931f143e3856f19062a1c1938a01125a099c1dd816d02de2054501891b15a228144df85c70b9220dc41d92b506f60de46458139043a231c4a888890846121c201989908662aec648428f83920424c538c8307aa0c9c2428a01125a52d45d38a87151a2a2431585f5102a280c48d8ad1140e224c4d8828f107e270436e861330a61092147c56f07aa28044968485296a072408498a7174e320c40585f50eea03245b48787064e099c5438a8d15120eec0b6816f0c56453c40a8a0312362b4450388931362281448388650b5e53441a4872d0ece0a3c4f18c91059215042f79679043e627c49c926b191624fc38090868693072408498a719060f54193848504ce280449680c916d22a1c1dd816d02de18ac2fa849d296a2054501891b15a226c4502890711fe21941a4868d0fa21a3c3488c8b3062627c3e98669107a32443808dc6821303241938a03136228144df81d5039220544328b7118e61ff493486dd021232ec345969513c632f49ff91568213280c4d881d518e61ff440a81c90b7e210c1c092690dba0f54500892d021262245558aa70bea0c9c2428267077605ac40594a522ce02dc3ba819b30a6047c30997648beb032424281d5039219641ea88151bfe17d431598a716d2455462445f581920c9c1ea8a01125a121413383bb102a280c48d8ad1140e224c4d8897903aa07245b88c4f18e61e1c3b691ed0ffa16fc93485f510861b741c593cb197a087c357837f0136234a115c78d09f1) (q (ReplayFast.packedGroup 6 0xe6c1d846c58ed64f240f78dd28d5f1b84670468fa726251a31bc3f9062a4b7a2a0c3e7273514b629584d3099e516c24695dd29cd10fe24084330cae0f9628c84f48763096c1ae432990ca0c9c40a83b1087e14b431b838706520f942a0890b0d8915064328327102a0ec421f852d0c6e0e1c2a046378b6a14e43fe88310d1d15062968329087e0f941d887fd019220c45ec86590a72184c1938865173e18645db863926b64bec340986b179a2d3c04281652e320f4c134821f046a24bc1dd8fd1238e3d32296c32907ca0ec429686c50c363132296c3b107ca10fc1948baf070e184c4188abb0a8218e49ad92fb30e661ac6548b6f010a087c11a9050865314b436285bf10620ec42ef8ea10c6e0ca2347d6d313de46ac7208ea10c9f059cb6683a88a5b0ca4282c79722950ca621f83b10ffa032440a8831064e219455d85390b6a0ca42ef8ea1235627bc28296d28653196455d8539087e1ff40648815064e21945808afd17b20e1cb6989ef13da187449691ab0652330c3478dcb29b614b22e4c3c9169114b64e196e9171510fe1f283b10ffa2054418832710ca10fc29686c50bbe16fc30d864f1d421724626464f8a5a1b142df88310762177c21f8ea10c6f5ec41f2861507621ff440a832710ca32742e4c539235627bc31b96d28a5b20c41d883e50c2614b421f4541993a1864626452d87ce1914c3983f2887f0f94064843f0d8a185466186132ffd10fe41898750192330c1d883e50c261864636864310626164341986b30e614b40428f5907f20fcc1f1831c87cb0f9429c853b087e0ec440a88310a821b142ef85bf226632743108c4d0b92192c3c585bf102a4d6c97d887d19522dbc3ec8847043e3294830876f242a08d22e4cc4d1956140c3b28707195220a4bda45c7889a4cc22a0c3b1087e0f9429c853b0a6e327431c92d0884b095c1fc43e5887e0ec43fe881510620c9c43284250a820f9435786c50bbe3a842e389e32356294c4d389ef006a210c1c38a3118ce0f9c327922887cb109421f854107621ff440a8831064e219435786c50bbe3a848d58949130227bc4ba8843107e159c1c086dd023e0d742e4879107ca4684830836d07ce43e23c8c03f0dba1e2c3fe8aa3194a5c9c3708c4d195236ec41491bb139117263b785c88d5f109421f878b2295150621f84250f1616fc8a59832884b0ec43fe8831084a1abc36285df0a82171c75087908c9f193cc164791887e1ff440a832710ca278c8d58a53134e27bc01a8843070e2f4c518983513820f9cbcd8bcc8b8f20541938865175e0e1c42189ef1d4246aa2a0c42510620ec435785df0d8a10fc40a832710ca3a842a0894d1955150621286af0d8a10fc3fe8815064e21948d597a114a626044f786dd023e210c1c0835d007e0f942a083e71016171c36883ef06c21d0c3ba96d90fd22214327862487cb1e4441497a30daa10cca1885850c4e0f922a0c7fd2dea60d42a08cda929b1ff42a08ca51016278c8d589490b8e269c4f789750e861dd4421883f0ace31341c086dd0dca047c281835d195219bc103820110521b5431383e5045d24fe37286e117811abe212843f0d5e1a347548ea10cee4d6c97d8b7f07a60f9c73446af90ca0c9c40a843f084a1ff48d589ef108618de1c083e707e5109621f83b10ffa16bc2df85b53066205431b8cab189a1d941f3914b0ef6497c21294d88c6f188c8cc443f81920ec44a6843e8c674ce4257443f876220c44f085b50c66177c750843f01921ff440a88650b6a0c9c49f8c6d2e4e339c3b791ab2f1627bc40586ae8c670ec421f893f13c216d43fe80c9102a0c9c4328c6d2e4e339c319868d1d423aa4678867d28d518ce21f80c90ffa205443283b1127e27842da832718da5c9c673876f0c6e330c30f863293c30324658493f927e20c41d8843f0192278455d8b730cb2177c3b88cfb1986188474c863299f710fc06486290c6e1a3439d8cf10bee1e244cb935112f226c43ec978c927f20c41d8843f13c22aec5b986590bbe24fc3fe80c9102a0c9c4328b0115fa339c661868b13c646ac4d389ef18cf18a44e04b7387622054418832710ca60cc2958623226644ac754900d2dca179407497a114a605440b38161039a119c01a90b11f56236c1c4804711352aee06483b1196127862d785bf306626862959308887f03241d8843f129b14e4658493f8c4244ca348c99513b5172640585c78b7e1ff48d585c8887f20c41d8843f0bbe1b142e385bf1d41171e4328327102a03241d8843f0d8a32c42df87fd23565e8452989ef0dba047c4218381070e1a442e38cf517b2339cc1a880b06ba0d84678978b04021fa43a18aa90da91a4621f86c50b7e20c41d885df019244cc3108691198510febbd843e8c672054193886514a6047cb54443f8cb20ec43fe80c9102a0c9c4328cc319ea2c0457e8cb10a7618cc63684830eca25344d089970bfa24fc0b7816d171609a43c0843f299d26862da87fd102a0c9c43289791362278c2b196d31d42372c20b867d313a141c749493f8a7624fc2fe494d8eca14ec3fe8ea9201a5e4cbd08a5313c6275437c86f702a22594924957b2e9d18ce1d880c9196216d431986231d5124fe0b5984e83075c344348621030524e638086b6908f1b8498694a724d120ee3c998389073020c9b7483781aa46223e9c61b18d9) (ReplayFast.packedGroup 6 0x5d5c6438829082a15440e98a6f189e17dc2fc965f0912041c44353098efe1d8c37689c50f461e9407589bd2952118401c8c49151631cc35884832d3a4cba97ec181101e36fc3ef87d9197e32446329287266e481c2d78cab0f0618fc9da85a2a51f0564074928ea5db2dbc9d78b7e990f321cc1152eb889613d291bc63d25f948ce0ab81cd248a0e3a5f3c26922b92d860648be696b3203cc1193e329bd195637a92728c8b1e4c3c68ce88aab194c975448f8b624f7221fc19709990fae245878d0a561dc427a862300b252ba1f0cb5907aa2d82142c73f05090f3606082f127c90c161f08ab8830320240c08cf7060a0fac61d430590121f7c6078305064e219440487d9079a060467b848f19aa324c6df868b0ff210fc6568655101206048ef8cf6887f14ec41089e3132e10fa247c645246d10feb6089810a761e2c30a86290b6215544ed8585087e31a20c0c80903022e1c24783d9181d123e404848f26b5485e40d887a84d714e413551dd8a76106c30c856a8dfb03f40a493da895f190c27b448f9012303c4048181170e324c6df87f9095e123c65644af864e206c4048181170e1e1c4308c931b7e1a2c3fc87df0a72278c4978a03138621ec0b5862f27d23302247c875064e206c3458a05140224b4b6089c3198205ac9008481091e398c6344181879a060440496711876324c6df868b0ff214642578cc10a76122cb7480d524663354b2286270ca618542198cad103216c42c2898113062654b608a032776276c1d9873710f512be0c083cd0a321e5a135c5b10ac5060613586271b7e20246348769192659c461d8181079a1fe43ef80d5307e330429d84830c5e18ac6568cd50a42303c27b881b064e1144b8e8cec84d720246348dbf1926060457a8af1079a1e743fc87df04d60c16c1f8cc084d7120c30c853b0ed2106c430868b22de26e49438999132e26f44b389cb12f220a425784a90f0615ac123846701ca055437e4181901206045a2826704ca30ecb388b8683030f344048181170e0c143b98c9304d6330439882631b7e0ab415881e3015245dc9178c68a2ef106ca62894c830320241358cc119262bcc57b8269187645dc30a861919aa06046345177901209a461d969f02d60f343b98c9304d6330429d873f0e72098c4308dbf0fba1f6c2fe899925da5894634426b901209ac61d87e104c64d2a135c809079a098c1348b8704ce2d143ee877304d5377e1cc88ef124d27361bf84332e2d20ee430832722ee47721e6c809079a324a351c2f70a0e1ea21e6c83b079a202466086a3249a3352351cdbf101233cc3b183cd1982189c98487df0cb218b465693e90d464d840c88ced187627345029363243527363bf87df0fb226fc4e289e90f4610cc28085ad034a13da41dc8091bbe1f8441d9279187520ee40489cd19aa4c2441d877f1b7e485c63485030c364d8c43c8a05140e26f444988290cde4d849b7c5b119594d8e1ea8c0ea42f377c3ef817f26c5377e1e68809198127361e68809249a330241dc80919e51a8e404883a879b377c9848dbf1012324c6798cd50c561a8c1e68c688d471d8c30a841b090626e428189cc879b4c244048ddf19aa18ac679877f1b7e1d8c64986150a762bd4578880b06721fe490b871f19da1b7c40b92512f9e281450089bd132a1a8c35293bb0bee10540e981070912222c49d90e3075e0f3290bd3091012377c66a862b19e61dfc6df87630ff21f743ec879326fe2e1c9b78c3b242e2d141798265181e206c43a83d922ba281410a89c52e694dbe66a936f19254dfe4048c930ff24e2c61d936f981e4db640d9896a6c31b7436f93cb19d9377e3fc88091b7e4c246ef935b8fc2251c61d4ddf90c21a2c9ad8c9319e6303c29d877f10360f5419389e31292280c4d6887b0c5e32b49d793cb1bbe31a29adc8610d16324c6798c0f19da14ec40d83270dbe2524a2089ad170e20a4b748c68a68f1dfc43c533d84ca0bccb0d53398c464372984c8090fb24c2467b533181d24cb607f932582a256e298ec53b2e794c5e3ef983ea6130f9c9c052fd8ff21f7cbfc41818ef20602975d3cb314660dc2014181aaa20602968c04b00921b1a93cc3df29b9499e3f08946a4bf112c2d6524d8fbe269a8efc7d923bd48f61f38ab8a46b204499289f8a46316542ef4dbf901620246718c830fc2300419489471861323e1948c12990f281450189bd136236fa619c80f2806608a601cc03065230ca63fd1ff23e931f663f8c8f0dc2321a622cc7d188947b637286df19c546666138c1b18624a1c60a49a38e221efa142c285095d1bf64d186fc9b7f203c6df516f9372532c4a6515789ea45562378452a10f209c42c4ea9851a3bc2750c47b2b953a6624a88369d2718b440c923c9ce309340ab92489c83195c3cc4e09864220148d54ddf8dba20a26e9c44509ed372e06a84f885a709440ee82d3045d371e8ea93e3254136ee11d92789aaf232447a945c99f7400c804855d1e79319e414841b29892f0624585190999155643192ff0a7e4c7200ac01511aa05c2081c1030aaa55e25b9c0fd11392aee24189ca94a71a4cc0f4a318fe65fa24f0c86b24692726231977093831dd4b5049a78c3e458a4a6c801279d1b1e40b86c6928f0f7cb63490b8ee25eb2414c80124cd1e5e326973e8f231dac9e44707a34e022c02684f68763))) (q (ReplayFast.packedGroup 6 0x44a29a5c80f0c5618543fe81d3108a53a299bc1d310854ca638d871d01154c5e3a195c2a61b01d403885e0a4971e34029804d0916492a984c07100ea17a297ec07100ea1792977c78d0e92136c3db52ed88de11e427a4cb58e125d8a64fc03f2b5d326e64d862d0c5e32d264dcc9f0c56326a968c04f00a616b24e6c817043e21d41ec8a05140626fc48d89cd0d8d4a36b6e87770e0650c4b27527982fe48027fbc6611fed22be04788aea4cf1384b16524d80a657ea861c07f07dd3d96400861b2e4d0b3e8618f650aba4352163c2cf0e720b1a6ddc7851b7548de12e831c83f318bc29f987f03f20eec500873910f548d62459766a3e311b4229449b820e21a43aa849b2ef11846434977f0c21477e29c88192f85475640b887aa35b052c92451998a764d5a0efc695105a11443c984030fee1b6ca4381dea323125c06984fea1db1a2cbf644b1816e1352255c4b10e5e12aa860c6950d261c927b1c0b9055536fe1ea94f09b770f4c2f7821f23220b221e0c32d07be0f0266bc261075132be12d820c991f0f7c8be4c87813e00c260cc8692e452f9e0e98cd70b6232ba5b0c107007e00f41b14ae18a365472537c17d2ed527d633290ec93df3d8c2b090c087cb122c1f2496f92de2fca4bfcc0b065230da4b7c3291845211e0248dba83031de4bd24107820e477c32b8107820e060464b46c383b20a0232ac3df07e50606083818124ce0fa22fcc77329e515563ae84cc883341dc34f901e87d3323c61f4369883230d2083c7df307e06041b480c9020e0fa43178bf3030217e408383e90c5660cc1b480c91b7e0ce43fc855517c65ba45ad86550f0e09a41eb91ad1815195608383e903020da4064855517c617e431598330c4e19522aac1070bf214ec3138dbf0c3225bc4bf8c0687d306042aa8369908e0da4613938b16e10da642385f9020e0604315862f306629bc1b483e927164bb45b343e987d217e430c8369108e29bc29d81070c4e36fc4b7938b16fd0fa64238a6f020e18bc1f44369908e29bc083862f06d20fa69c58b6e86d317e429d83690c3225fa1b4cdbf03021b843fc83690d8609e41f49185042a48d2361c3691b7e060437085f9101e1a2c3fc883f246a27bc4f696c1228e486c1ba8b5a86d31e0c6df81810dc217e4083862b3066189c407868b0ff21f7c3ec85af0b4610cc36189bb23d226fcb608a0313ea2b84b748b5b101e0da490d4ae1a7162d9a4bfcdbf03021b842fc81070c4e1fe43ef87d912fd29be0c085f9020e18acc19862f0a76189c6df87f90fbe1f645b18c232dd2305430c896f186a1b844bfd30d25f226b42d789ab3106168a4b7c7f90fbe4f2ca7186dd0b5e4be2423c10724ce25bc42383d1184e18bc6118be10f0e06044078dbf23ea281450189bf13625a5491b8c34908f25bc08386270a9e499c613862f108e0fd41f9839d1846295cc31496fa4ce17e40838181306618ac61348478f0e06044078c37030236fc37687630ff25362405cb611831202621986a58f1a13d232ac80b07d50a5614d80e305291826ac288cc820f041c2fc45c581922fa2083c1810fc2041c98b89470b87309c2aac0c917f110660648c06820f06046df87e10c12041c6438554820f1fe46df8181020e127420c86590a76203c40587d9108a26b44ba89d313da5d1c32a91d5107e16bc2e185c51012608c3b1877f0f461e9450286a5048603ac4df850d12de226c9688ae1275e2a82404c1070fbe1f6465596e90c864ebc2d18b83181633a421983d927cd195637696f50f264ebcb748cab17064d443c38a032541106629d880f3066074c30a8b59108a2bb45748975134a27b42b3856325de19c4934841901d2054432a4609820e06046df88090ff218243ce853b093a203cc56983303a621144ba89a50ace158c977867102a21064287c0e903864a342874845a45a4d4a304c1811012184c30a9865306515564a3836b9816032461b4107820e5d740c087e106d62d6c064894716c50dae2fc85550302203c6df868b0ff21f7c3c388470b6a14e41b580c907ae2f8c43d876908364cdc5028a0317f262944bc863b0902158c309860886d717e44238539030216d43c38107101e21846df868b0ff21f843ec897f07b221ec5028a0317ce260c4d889e30b0e4ca41b58433108a1b749339615186925fe5f08be324f24cdc5fc48478bf206046df87e1108e25fc1ec894717c125fe6df81810bf2211c3c3880f0fc225fc6268c23261649e464e497f9b7e06042fc880f0f0e21ec5028be70fc225fc5374be7937e26f4b4a930d17c529be4a38c3492ff17e43f0897f128e30524bfc181101e1e1c43d8a05137a36fcbca8828908f1e1c40780c907ae2f8c5f9887b140a26f498688292f2a301a322c3d717cd17e60c087e10bf115560c087e10aaa17e65f480c9128e306a2aac1813066074c083879d101e36fc40487df0fb24c5c6ff85f90ed2106c9438847197a19144bf8555193917e698b818103a6202c3f08947233210560648be2820f06046df87df020e10542fc81d318ca4a1cc1f8cbe8bf3324420ac107030236fc3fc87df30461d8c3768b59186628140ad89bd0d4a0914c1f81d3138a1bb48f8930883a716fcc194107830236fc3fc8659249a4bf4c1187630efe1bb45ac8c33140a28040ad89bd138a2654a5486a50f461e9401c82452612) (q (ReplayFast.packedGroup 6 0x1a4c34a86e305ce0c2c5b0cb090e3d2d0e71f836d1c212cfe3f287dd10aa215c0b2932885c70b8c6094b098fca1a4c34a87dd275e215251ac6950d32094411940a5807a1a6434b80a5021a00c2357c91d0fca1d143ee86dd0fd621543574a258f722e02486cb7b03de2c22371c6950d32095411942e3967e31ac5128e47123a38c45a187f30fba0b8c6b886e316c20d8408581b1240636bc696808d02ae031606d8c1701891b8e64283e316a10b8e642891d1c621fcc34986950d321f740238373029a37ec119823705c6467c8d0823904aa34b470b835f1cae037451a8bc727ba1b8c4864c858d2a1a646428dfb07c608da642c91d1c620e141b98d71034e06c46c68daf1a5a036caba8c179ac22f3e46b81c29687013c0288b42944b2f3c59f87570e8a1a545128b8b06060ab48d08c16944b1d5c3f985c9262228942d545c9987e17245ec4bcf967e24743f987dd06be2f3c6014c399ad635fc3608d729807300c3ee891d0fe60d7ca7483f8982f1d343ab987a980724743ab874517d60ac43f98b610fba4eca5f5c30317152f3e34a91a10e9a1d5c349869900e60134513820d06060ba259fc6950d320adc11b8e13167e087c34a8ae5056e292c6fe4b3f967e1a5434c82b7046e2b547094b439ae20dcc6fd4b3f923a0fe43ee87e5123a2fac42a885708fa2d0c34a8699056e08dc3f9869325460c54a74835f167e087ca2b8dd0967f1a4c34a8cdd167e55445e74beb856e1a5460b8c0306522faa60bc6950d320adc11b8e1296871a5434c82b7046e384c3f287dd123a1b7442a8b42970b49140e14b43856e1a54601832919092bee1e98ad5986a087c5b243e987d2325a48ec91d1d6a339448e874d0eae1a4c3a2869529ba2e1456a87b90d5e33ac606839f043e2a6c6e882ad16852b565c294dd07021d5c3f9869505e20fb48ac8ad515f633ac6068c391677207c3c283d32d6d2bee12e8b3b02ce0ea43a2891d0e9a1edc0368479160649aa56ac25d1676059c48e874d0fe61a4c3a286950fba0e7cbee86af0f6e0c6c23c926b15f62b525c2cb3b02ce24743a687f30e8a1f745c2825d182e0e7cbee86af0f6e1fac18d8479144e022a60bc7f30eae0fb48ac940d182d2e163a2891d0e9a1ee4a6e8cf497031a4c34a8b81170a1b7c5bd4b3b923a1f943ee88531676544a601ccef1822087c5c44b3b8d321a4c48e87450e9a1ee418c8315041a1fcc3ab83ed22b21f743db87e510a637cc75a8b3b190a396c1488d211806515c1ce96351c31544e3578eb4a967544c73d53cfa96636da357d3cf0d261a5467986af19d54fbe9f7846908ce3a229f7d3ef1d3d4a1634986972509544e74786c11c0952ce6d286c11b912b9e5738eb499cb1a5434c95109807300c6724e6d9cda1a7c6f24c858d261a54a598c8495cf384c3608e849497292c573821f144d53763498695294d52bea898d3ea9471a7c6f54e199d6a39dc34f8df299c336c46e44c4b9c3238825f2cd5f2a5e36725ead52f1b152476625891d073e545c3ab8745055a2f925a1cce116862f525f2c69317c937f63ab87f3295d312e130891d073e545c34986950d3208cc3ab87f307da45646258dd11bfa515c1818ccf98262e2c646c3d3187d1f163e28b9a9897304c6258c6b8d2a33c2625c7f30eae456410f8c178d262e2c5ec8c3f0606528a5f5cc8d043e2faa5f2d4571be5247634a86930e3e09849cd8725010e0ea423e94dd0d3208cc1c0874d0eae1fcc3a287dd2d761ef491d8caf05e20fb41b2932722b22474343862303322d245f28e491bc60a446788c131716087c6844be597ca312c6358329182d247666a8b37199e30b45bb8bff10220c9c1338785043e0f4c48e55518f226054a5a552d88ca144aa8ac47d168d5406130939a968f097c8604b3b8d261a545a38b3aa9d31a4c34c93c69bc7379c68384a31bc5539e6d482891b5d515ea2b8bd8a9bb1a4c34a826129b9537e3a687450f7939266888e4909463932a6ec4770e494ee6349869728be10bc31193b8a9b754546af4a25944a289cb1054d9857a3692118c2550461535e23e90c0a993094490954c58d2a1a6418c830b046152ee3f287dd10ad0c0612480e7060149c63498699007e095c938820ca96f1a5434b859908a538066e8869f1c012d1e5a386e1167d2bee57386e115f552ce64686e1192952beb1085aa9b6336c46d154a98c2e330aa53d6cb19cd528ea2b8b4907923762a43c7f316c21d5c34987450d321f741af94a5195e480c05a82b0a8bb0bcc5c5545799ce07bc5a453dd8d261a549ee545186865202a01c7f30fba0d829fdc03727d30914a7044b18eaa1d1425853d18d321a5c9e853e7868637aa9eecbc70dbe2f3a70ccd470aba38629edcdf31c560a2c69053d984aa484a391c6930d2a020c0408722a79f1a549e753d1831a493a9e7d3cf0dda1b7c67753cf8d261a54b648ce4a7931e8471553c784ae08329e2cdc92abe36a25a1c1ef16854b56191880304ce07bc96a92af068d39ce6f6869f1ce54ee63aa86930e8a1a5c23984d3085d4ed6005967ea767529405a9202a75f215c23e92a2a753044cab653a586420de263dcc7b19a94e6e23d90c0a70303849bfc151038531eec198c7aa4df11e49375361b0663352165d5c505954d6e806912b0cca44f29abd00d226619b489553538e8659229a8c66b0cd2) (ReplayFast.packedGroup 6 0x4452653c007194e0904698883d1cee331c9428dcd1bae38143368d329baf339441e4d3380ca018411c86930d32351468491151536083419c82831a65329e698800700ca018411c883d1cee331c9428dcd0d261a64a9d8d5d2ae62a6c10683390506329c68f8d33a85e56d2698c007107a54f4ab940079d4639dc6639285264e39dc3498697298e331c73b928527de20f4ab58d0f1b9a05641c08e77250a0104349869728be10bc03a84c72a8a34cc44b806b1aa625cc2868e7b1a2e56cc6c980ad2c0a001c6988579275235d2699c035006e00ccae58cfe9a1f3394ac24ca79cee331c34986972a8120f673b8cc70d261a5c6998ca7107a550468f483d9cee331c6998ca70fca1f7442c8dcd250a1a4c34b842f098e346468b8d0f107a19b43118cd49a671d5c34987450d2a1a6411c8d33049a091c1208dd71bf246e41064d3384721a5434c8e3f047e08cc7084ca7994e3734ab68e77198e4a149f78d331b9a03840198e770d260164afa8e829a6739dc66392851a66329c6e680e1006655b49f793112bea38ca699cca71b9a038401987e50fba2164ab68e77198e1a4c34b8e39277235542178059093a39f4a2988a71a654ee641e8cd51cee1a4c34b8623085d38e66538dcd01521f943ee88592ada39dc663928527de4c4471c883d2772335271cd3e71cf9329e6e6956d1cee331c94293ef0d2654ecab29535194e38e49f380591cf94f9e1268dcd01c200cc73b804b28a6229c019889711761a4c34c869728be10bc044849d015a404c0058283024a08349f34ca79b9a39dc66392852a765594a9a80e100661f943ee88592ada4fbc02087f10d2a19b471a883d049a53ccab58e7b0096514c44b88a71176570c2d8948728be34c403a80892752551c2d494b3194d570e3a68755287235d402793a909f155ae9888e76a9e7373473b8cc7250a0384ab594f3262239eaa79c09100661a4c34b9453114e53caab2cdcd01c200ccab68e77198e4a143498697085e016424e81952ad6024405688a72aca514c73e866d1cf55596ae1824d2ac936561258243049237c4a9e8e3e9a6702b4b0280911a6602946ca55cb9a0e54f468755c3849a091c71a953d1bcd4f6634986950dda1b945614ceb809e33aa2e5c4650a1a49d42e54cc79cee1a4c34b95dd1cee4f6466355af81ce03846854d7982b2052c6bc46b18af21ac2663ccc71b99561602580491c0555d60ac88dea75f4ebc73f557399ca4452663d51b0e9a1d1434392db19aa1edc6638eb4aadb0564ab3c1571c71484e11c92132229558e074956298ef31dc3708c7497433354c198ba0aabf1d343aa81b709e9551e34a86990465545e74f95731d052f2e34a954717961f143768bc88d9b041436655138672473aa79d5f1085d537613091be97971a545e59546a98f127421754c58e9a1a4c3a286950e3e2d1c3de54b782f2559aa43c6930d2e156c2178e8b093a131cb028d1696e705245b954198bda160446953dd8e9a1d5427c53c98d261a549e453d988e6517a9e4c7b525454ece34986972bb94ebe74d85791af54e6e29c856aa6cb3ad49e48e94a6231a4c02c4d739d4a39fc2c08d7a94fb29f498885730aee35ca988ce7d0b0235e2922c04f0226300a91dc08f2b82506405551f18eaa1d3427d517b88de52da723c5792b9938c607095cc9b4f1f943f8804f00a616a2696cccd1916185465e4d2b998e3352665c14b020a332a5e7c8c5179d33be23c8bd0998f1a4c34a8cc699d7042c9014cdd836616a2646c65f0d9d029602680a4990f1a5434b91f0990b354caa54c6b8b96074c2e64c038d321a5c01d8c8697d7094416c92129703024407180aa96f71da4a634b61811e02aa5a8c34502492d0e33d85e0962b15bc4f54afb81d20712572c47109e92b560248241112d292e3f987dd06c25032512c455168e39ba48ec29127c10bf60ab80e7111e0bf2486c0db01ce34aa371c74d0e8a531437193d90f711b8e37187450fd648ec12a939a8dc71f943ee8ce50dc621523e2c6e10dbe33ca357cda706fd0efe1c38b1485cf35b40858d4685c70b9c60982e307a224741df821516f61abc5a143bf85c60f44173874d0eae0efc51a917a877f0b9c17183d1123a2dec3578e1085cf1a641df869305ce084460982e30d2a08dc5128dd115aa0eac1e9890d0f89289634c83bf0d260b9c1088c1305c624741b68dd7144a1a545258c1305c60f443ab87f315f6087c1e38ae52c412b5634a8699046e0b9c1df8c1305c60f443ab87f322b2172456a8dfa85cf0b8c1e887f326ca0b9c5a88beb16c92d4634982e318260b9c34a8699046e24741e98b5116862e0418a8b6097030b8c1df8c1305ce24741e98b510d2a1a6411b8b432a2e1d5c3a282ac96a30b9c3a687450dba53cc5c042e785c60f441df82e70eae1d1418182ac944b24345a842e78e9a1d5c34a91a1281a0b9a1dfcc6b0d2a1a6411b875705c60f441df8c13144a0db41b78d6b009e300c5f5cc13191a0b8a512cc850eae0b8c1e883bf0d2a1a646358237123a304c6fc8afb144a2faca744a2598d61a543ab82e307a20efc6098699046e24746fc8afb0e9a1d1466e8a251685337634a8c6b0d3208dc48e8df91496521a642c91d0fe61f741af4c6b85c60f4448e874d0eae1fcc34a87dd18d60b9c8d0835e98d724741858b090d5e294a5bdc74d0eae)))) (q (q (ReplayFast.packedGroup 6 0x427c25190a6951f2bcc5448079007a00fc020807b00fa24349c583a911822a3c7a090230aba15842519027205257a48124a8f80f200ec01f807b075223047694a7590e24e2c52b80c914852976023930494931a2c6bb48138b72204c421495f9f960d147ef487190e2466c57f4885900e4dc2438c88510e2195c97d490d94860ca452b48c1948628bc1c38af291130d1484a488580f601e49c583a907ba0fca438ca49151e2be41948a5c90df200497c46a1807e01043ba86a08e4f1e441e4929c8d435e6435b88070e4d1a2620d915a890b0c0cb86443f80a201343ae875105dd0f1e07797ea876703bc18e428f88d60a3a173d48d283e56220f9c0df2bfd05d640f9440814b4f8cb69409b8ed253d204cc0191b99017e8b28dfe8033018c00380e101b60b9c00c954519fa35cc5f58d1f1a12138c68a83fd0d82017c68080991a06041404d843b09fa549204dc4e31a2a16042738d1c8133001c2718d1507fa02942738cff1a3a1604af389ea80bf038400c82e72a8a35cc68f80db19fa2fac68484e31a2a1b0402f804d2752026202fc0070d261a5401f805f1581026600c80e105ce036c67e8beb1a1255146b98d1f09c6345436087570fe61a546818d110b5630d41d681b11a25017e34f8d0680330b9c074805f01ae001c20886930d2a1a643ee803b27be0064ab18de7009a02745f58e4d2406381407d80990d3e3a3c0ba83b31b2607cc67581b10136354473088c1068a24a48e38c63036638d4a378e8c87671a6434993df1bce001c20887550e8a29d46a89555050610fc05f41f381d200646ba82e7000e1a6434993df1bce026434f8e8f04be558c026803b013a480c06b87f10fe604740f988c511ae071c0958199011611f4a8d41f381d20064003869905ce1a4c9ef8de701321a7c7479563009a00ec04e920301f62fac702805f0d2a1a5c09c81370ade0ddcaed955f1cc105d607480190d320b9c34993df1bce558c5f58e05009a00ec04e920301f6017c47488ef117e026c6ba947902ea0dcc73083ed1c69026e726803b03e50266074869905ce1a4c9ef80191bce558c5f58e05009a00ec04e920301f6393402f87570fe602647309159013623a447788bf02ea35d40f9cceb16a235420bac05f06ee51e204dc1d100c21a4cabf81f3079230c204cc2e707da006407482e72ac62fac7028e4d0d321a4c9ef8de700be01843f986950fba38d41af833d177e55fc4758923071e318c10f8e6105ba2d3202bc05f00c6312a00cc0db1a72138c1738019032e001c0268a750fe2139c922803b013a480c07d8beb1ae61a6434993df01b6017c3f286950b5a015c04d80991a7a356c6a18d451a9e1a7c36085811945026e4868d7a8133017c00386930ac2049c45c89571906001c2088e6d2b2e380202bcd7f1be2375c6ae8e571d0616041a2848480330064026803b013a480c07d82e717d635cc34c869327be015c02f806300c2001c01c87e50e9a1a2427384e3185e0f1c7418d7f1c22366c6f88cf907fa33ac0d881d11aba221473382e310de21c44448125117222fc4ab88d1110e23bc21b809b0132468cabf857b0c5e272c35081750766252a444cd5d0d321a4c9ef8df1068a395a1e3c69905ce1a4c9ef801909ce138c4448beb000e1f943a687570fe61a546c48d871ac63644acb81d103621b044af8885078e363c61a88f705c60f5ca3f48898d320b9c34993df1ae60274026803b240603ec00c84e709c630bc3f987dd0fca1fc43088beb16aa06c44444b55800e1fc43f986930d2a04746b48c3903321a7c6448cb89113035434c82e70d264f7c04e804d0076480c07d84e709c61fcc3ee87e50fe218445f5805f000e10443a68757110a06f41e382e319d622246a78e031bca39b46be88ef117e2d540924d7daafe2d561a28e4a9113013401d809d240603ec1738beb0d321a4c9ef80571c26001c1fe86950d82565c61a8959111237841eb83d516a9222600380390d261a540e8869f111205bc65c4c2f8fe61f743f287f10c220b9c5f58057000e00e43ab86930d2a383c6f78d991afa3a0475781d107fa1a7c3609597197225640d88889078e05bc6174d7388f64f2200cc2e7013a013401d92030fe21fcc099811d01f606644868beb00be018c00384e709c600647078e0307fa1604625d5e5027100663f887f30266047407d82e700be035c6259525026e29f41b9801904ba38f42c08e3298970b9c03188cb118a257446b8c4b1d02197c0e34c4b8266001c1fe84372b2e160453e8eaf08f24f22486c13300be018c00384e709c635cc73f813907fa5792173c0e701d21fc43f9890d2b5e3874026809d0076480c17381331896388c0cb8d6d83320472625c0e72b5e24340748e1d05ce013401d809d240603ec62584e71c49312e32f81c711ae2314a92856f0b02321c70d42e7809a00ec04e920305ce35b49228d8b1cee312c8dcc0a31cf722ec46c81c6989735b492287f30fba1f943f884e70c22013401d809d24060b9c08f8007082215846258e23098619f43124e779ada139c71292450fe61f743f287f10c22196432f8e231c73130c3124dd79a6e139c7574d339aa622ec9da80ac998f039c0e64ca788b2491a41ec45d248d001e73b93731cee4ecc41e8007194e3a7c1208ce51c15329e73b8cc70d261a5caa08ca69a631a4c34c953927be) (q (ReplayFast.packedGroup 6 0x35d61e492d495c3122c5704d6390024772633c76918cd356e3b4917699fb0f2467e4d518ed25baa65ac7fb1969318e0a48c629a9f03fcaac4d4588ae577a320c46f0c810f1e16c83c69a87193474c4c998a8e32626a0c10726e934e608394a486cb041c1b24361820e0d8268ac0471f59344e3ed87dd0fbe1f641a84d0d90025c9a0c1c775030514b63b8852c9a07205cb8e4d018ffe38da67fd45f23651b1640186c499fb200ca934cf98ffe52fa65cc8632e7132d6407969a988f311c0034ca7880a50ca651d6810cca5d32631c0fd0249312e0748ca6985f128c5104bbf829203f42c088b52a612d56181950a96a32aac30a8a8c9187158407e814911852bfe3ec87df0b512bce0ac815710852bae029804f0a8a58c256fc9b9299620a2242c16108de1212279c1d105cd13b627984ec86c7041c1b14acf9a8231aa547c107239d2a263b892ab0d2a0c3495294ed05a6122ca7c4a6d851a2e0252bc01b2329294600d8ea094871604ae64a398a76206c3bf83d52d821f5ca678a0124b221ec2f983ba916b22d44ae80c3001e10da210c3fd08ae1082112c1d12afe1b841124a3788be00e40748157112d10260b28131020e51c423a85e52bae212cb01840906a128be0b284750bd21784427884b10a257dc1a894710a8e580a41bc0e101d23bb236dc01b0f3620b422886db106e4644116921d25ca050c2d640b1852202c2510c0e12b65284622f8467220924e619083870d410d7e083835e921b053c0a690a89183006c3f487f525a232640184895806e4f4a198c10706620d922b6c14f027115962b687c70ac921fe00d808b24da097c42a4871803603dc8c9926d10a9208e3ca96dd2a125b523ccc01b009e4a223b0c0df018d19062cc8357005a114a0bbc36f2aad00fe13388950bdd00f601980e12b4d006e00d8107007a00fc8bc803d003600fc1ae839f15e62434544407da1fe0b0c834407b8eba134203bc2f32d2d006e03b801b15fd01e63f4894680db208c43f401b80362bac0bb8a21145e0f9c32b879924ca290c57988c115be1ffc99140419046190200dc07700f2006c51b803b904648f200dc06d0e8600ec01f89e700ee006c57f8a1124460f2452b401b948601ec0bb801b045e4aac02086b3007600fc4f38a2114222b3c56f821f14a101e65798a2f10e21e2c8a5807b00f20ea43b0807b00f20ea403e85e921320e1c51c81d321b121c603b8afe8ec32d5449c46bb84d236ea350c803277909e680f8c2f1db901de01e803f10e228bc3b086bb04f205dc03b803f00f61a8418e901e8d431a8457987ff04f22bac5df803f0082328c5678777196a1ada350c6bb007a00fc3508c4b1e951a8603b827902ee01ec547831d0d422b3c4018aeb0ec61d8435d8bbf0f0e00ec01f8a43103621d46448a0514ae26f44e28b510d4e1ea476a84a314d9312e54786bb177e00fc19f893907da290c1ec9034951f1d8435d803f203d1d8613c8aeb0ec22efa35dc27915d62efc35d876185e2318a35dc6bb007a00fc94c827915d61aec3b08a110d422b3c3b1803d0082312c4e98a750d3e3dcc1a290c68ec31aec13c8aeb177e1e1c430817700ee00ec020807b050609943b381ef063a2b3c83b8edd1c52201c3b08a8f13aa29b424f914c8d7700ec57986bb1dba5c345088c2f852241ca35dc27915d62efc35d8acf185e527a35dc07704f205dc03d831d15d62efc01f80410eee498c35d86b7145e1fe465ac6dd1c6e290a651c7ff2d1a290a631c2f32e1a28423b0c03f00825e6435c87612d59312e5df914710ea290a61cc34506863b7a617c3d9148509e613c8c2f0076312c61c828b1dcd30e661782791872312e01d803f25d12d5601e803f067a0cfc7a54939807a00fc81683451eb509e601e803f04f228bc438c10706ba45e4521839f14ae0324579427984f230bc1e48b5514ad09e65df8c2f04ca1e744388c4b04f22b3c49c8c6315bd3226191940e98c72bcc4078a2f0f0e290c46083d906425ad2625c871145e30bc0f78c39807e40ca438cbbf185e09943c38871148618d452b4c2f807600fc4f38a10977f05dc5104b738b5e15a25aac03d007605f40cd4b51807600fc13994fc954f20645534af9901e210a560c78919692a9e316887292731dbc01f8041127121c60838f3e90770c845244177ace2295c0bb8a428aaf28144e291e0890b16642f04177890a2be45088a8902ee20043458ac110e2206c01e803f04ce28bc1e481ef10762a9c2ab8f4282ef09e40bb4b4d820e4d5257cc48514222b04438877f307628ba560d01502ed2a9e5088a2f229e60548ad4a8f807e01043ba86ba94eb1dfc3d246a1807e0104442427980822b3c3598aea84df011c5b9417784f205dc01d803f14da2844137877906060aba13ccaf314ea28bc0bb8a6d151200ec0208a8f14ae21ac13c890b00f601f45218aeb2d1e2b3cbe386a0951f0eac4864889903620ea0bbca8915e61ff4438880f093a218403c803d0076010403d8a43121a4e2c51783a9118222240bb8ee11d7e34342ab855d2ff9222603c807d0bd25f84929862482ef2a24579890d2716230403d8079075200f4020807d11123d5c2f28a8f213a18640bb8aa6951f129c858488995122bcc486938b118201ec03c83a9145e2a3c5608af9007a3d6c2ae888895f300f40208f53068a4242560c0410cfa) (ReplayFast.packedGroup 6 0x3d76817908f06863d72936c32f041917fe1cf83f28937120c2ff44998932126a935c6df0f2149961ef9784a4c71e14be8525b8ffa4cda92bc387102a210a929c53b0906106c4a6916f249a26d433089690951430e86180bea49b106c97b894ca3bf201419191dea48b021c9bb523d9f4a128c76352239d8a128c7ba521d81ce16ec2db924895b75d5456d4a4986462922640d401178620146404b7d8f061dfc5be520d84e25862088c60f022204c2905c0e11995482607f9450a4070d7c197822ea3f703f4aac51e9829e116c2bc8c6a83970dbc0e58d231b3147760a785cd250215b28eac80f0c5621ca399c7370e66605a8e1d5d10946519a8d9c10502e546be34988070fed469e55d862b2699468e55d862b2fa5466e3bb964ea3330594ae95195820a15dc09c517181b25d34a0b516387ae4f5a1f8c3f11e83095c1af4bef90362aec4cd862b10c2185429d85f70e6e1cec43d8e0914012aee3158a0710ee18ac5038abb10f12d5e412870315bb201c42a4abb96ae18ac5038a2d268e2b74674896d19e620943bd97551032206c55d4b578c56281c9a38add0f0e206c5ab4add97de3d04503862b10ee26a440c8adc9e8318ac503896d181e18ac50389a897df18ac50389a90c56281c5168c0695bb495c5f94ad787c60fca566c81b180d2aee36d8bee945b1e0c8ea4a1f8d160d1419d96ed0d4d283614795912f3e168a4fbc15b2b0d093e127975093d31494a8e49dda2e257024e0c0a1017d26ee13a80b502f64b0a4d7c47b0a6925de8f184f8922b0bccb6f47d790c62aea363c0bd2e1e4d62246c48d081d19561b98cca8c671dd4435875f23f609fc4e080308ad3120c99744aba08e40e4360901686db00cc01c861909061d94319917885d31dcc18b9095153d033e4d789e880832bc40208af115ba0db4566868d102e1e0c8ca8a9d09560ba436e871910a229045068a870bb617742d78783102e00e401a865514aa0f5406789bb23d225dc501856510f6184c3138f410d05033e50689f9256a08540678a1e85d32a1c29c85db0bba16bc4308807007200d452086c710aa1f9c3eb8a2d0da20ba44ba85650c2615a43e48a0f0fce283432a8a5507aa099c48a8a01125a0eec0b583f307f252b40d083e31c6a095c4d5c0f30639245643d862f22c62a92174d1470caa29541ea887b0c5e0ba23ebca87064220144a4897523451b1e1cf8a2d064220143eb89150d8d12ae5788add06da12ac56647a78c8659f44d58684895712ac42d89f70c86147434244ab8f061b7438b871115d227dc52080330072190c34086850c26140428b8a6b09561d944b2896923d2277495a87a7143e0bc4a8542e9934e2a92067c79b01163a0429180cf05d21d7456b49f7941a27da8cac807141a174c413885f10ae1c5c4fbd67d14ad26de08796d09357147452b463b900e174c413885310ae1c5c38c83a70c764c6c700463b8ba6591cb3e87988c73188c341457b8e22563a1bac38110b50db6578919915ba0db440f8a4086db29041b68801150d0db63b4803700721a9c4da897d06da468c543436d950e1da401c80370d4e00cc6ad8aa50c722bf431d89ad135626dc48a86c710b61b744f4843313f21e0c4da897d228e00e401a8375143e0db44f9887b153a15cc2bd85688d8f00dc01a8381073e4654516437590c226dc48a89ad1356451c4de868d043e0f6495a86c713ee1b741ba885b073e28b231cc0370c72466cb3d8a1f2ae22ba28d1c039006a16bc2e985690a722a728cccadd15e246645354375886600dc01a88030642252c1a5857b07022a742e989f286db00dc01a837507aa0db452a938b145a200c1a55199add2190c8cc804180822bf28ccca1f006e466454e85d3276228b44018a412ae22ba42958684a333287c30e8aa50c5e466450289bf14824ad4b4586dd247e2ba28ccc9f707b229028cac3210695464e42883f8a3230e7c1fc5181806e00e440186a6a2f314ecba35177869a4abc14d4e0786e65d225c0c0e3047a381c5c05167aaaa0d14477914b917e318a59fc33f2901006e00d8b3ea20b006ca5b4ceb803633aa87fc01b24dd42a600d96209bfb006c6fe509d80364f4284ac01b2651126e00d849aa123006c92647c180361f0231bc01b0c6d1c1e00d87068c17006c305470b80361c2a81ac01b309540a600d936a889f006c22750278036459a811c01b2db1149e00d8526a02b006c9064a8180362a027efc01b29ed14c600d85309f97006cabb4f53803659da0c3c01b030d3d0e00d926c9e83006cad14f3f80364d021e2c01b0789063600d818c9dbf006c8c94ed3803655a275fc01b29413a8600d920a9d33006c8c04e8d80364b92740c01b260139de00d92de9cdb006c9704e6780364a42730c01b258938de00d91c29c6b006c9354e3380364872712c01b2411386e00d92028e43006c3904e0f803646ba700c01b234d00c600d80308117006c04546b1829e1ac26f2c02f2bb52f7e773828b20650f861f083d907ae2f7a6ebd8a119f227b26e3c23526f6095442d4dbb828207026cdc01b08f2496a6ccc14d026d364e32c934a9b2311949474d878c7a4d7a625c04b189535f643191989a6703846994c8d81c232320fcc81903f1211e01b8846850b1cc4142480bb066202a6bbc77f1b8d28be9b98a2e8db7194c36d41f3808a07ca393c2670e4d))) (q (ReplayFast.packedGroup 6 0x1d2c03d54bf8cd65dbaa3cc6030c49518ea1b81992769124624880a69f43011c7d054378e8a1d54266526d8e8a1d5426a506da0da0d828e1d5030316470a836d26d06b904763f987f10239371613887209b6f061c1b04bed8d2a37146d58db71aca36949e7858106e62fb277dc0471df53cd65088f3529c140ae04480850bc940760b093c8a03340748159019048e41b29eec16707514f160449462a6fb097c98251eda72e4f728e5c48b2d4547160ab91caa2031d143ab82b2a0630a7c153875e9ec31d143ab82b09eab1d249be4f2f8e86600a62ac6ed0dca31520a9cf2f02a50aa60ec821085430aa41504f39806a3cde0a892489e6b118c22e910092bf257c79a8f37067a3ce2051d37f238a028a7a4cf491eaa3d841a190309e933d5419f833d1e9107de3b381f6a12747b4b798cdaa04b055cadd4f55a04a3d541a29092a23300d401c80331d853b36aec943728f1389e7668e269e5b446422b91089df7012c77d415382a63cb40a68f36a69b1fd49a6501da0564072767c79d0d2a1c7c9e24ecd81ce3b32713cecd01d6038c7674dd5800e0aac6858e171c4e4a446ea54b786de332a2aac74b0aa952ce04b80c2823b047470d51ef8d2e47ba949c0e9008e052caff9292a94b13eca50c4f70926114aa4fc0e92edd284607481c511b6237444d8c4b142151ce01c80e928e51eb607387aca7df4fbc3d6548d979e5492797c1511e5d521e0a5980903854fbe07593eea057092c12182490b3e40aa6b3d1c11ace5702a3fd5d9005e075c08d501d8b3e4072a3cc6990fed167e11c859f20914076122824d203951ce22f94e0a8df0a2459c5469830a00c2628c4a118a13f3602882510115257e4af833f06863f32a33c57728bf15e4845937189de41e294cd16d0fd24e62840c6650cda42025bbcb77253116a69b885a8a8a3039406c8f22a89b00d4aa15441849a46c2a19c0e501d23b42a0fc43f2c89505e0479680a7af03a49eb415382a605440a48f82a81f3bb45b08f22a803556c055808f1e3d4c160269304802f005c05f539b80a2022a8c4d08b0aee3e3a1cac37307293c0e12b825d06b922e69cd88b89db7041c1d088589d9b3b3407080e91db53b3676680e51fad3aee71991889d733aec78180e501be3ae2781cecf01b23c0a75dc0e101d2036c75d5171829645c2797c15702963cba9fbc04d01da022a9ebc0db1e453c3687d866b21e51eb69fb8f011e191eae23993d68e571eb439587aaa7f719ac83f4c7f8efe47849668c7ea7af03d49eb44d38e8e1d6426953ef81ba3c0a9f3c05308d6022a77dc0451df544a61459128a7c7009405f4c17af96235a09dc0fd02751ac602386b08187305c06153d7802e58321b1c6990e8a1fccb2a8362a7a7054407e95b8907b012c41e53d181e24d7a9e4c113028946c6234954ea2e703d429a4a37917628da5e0c77117811fae3bb880722e51aae3f5830b0d552ec60a891b097572eac5d84b15918a2c542f053bd88de16640b085e6a77315e454b43f187360fc29d9c7590e9e13ea759ce971b9e199475944858a024ecc32c8485036213da9dac7450eaa13429d9d00f0cc240229d4c88d27373584ae0504f820e0d4c3fb504b85465c02824d04b2092092c11e904ea093412c824824120d9412e11f824d0492412a9cac1d72391408619f834520414e3ea2680bea717055c9fd537782c242429bac24d2ed14dc60d485a285b30b64974c251045d470e9c780309b2714ec6c951a78a76469a5efc387043e4a221c5c38b06f6053c42142b985725be2393c68d0dca375a2f1c32307921c9c2f186c48027393c2ae800b0026470a5dfc459177d09e613c92e917bd4dae39997cea6bf11cc29a5355809a50fc04e8e25269b103c018520f81e648da8a6c5d3241d27569ca8874926f218c28184830f5227544ca8937229943fe02690fea697076410551dd820a119436681d323b94d0635696292ac14cde02382ed01860004446532980a611c4a6e532382b251ca98dc0f1009a059c528447792c222b216dc1d705b6014423b86ad237661a471295a4a62703f4a9252e5810a5c126e5c5b11d2618b48c14b318f36372a596c79b25c92cae31789b8866f009c19b4b2790da2c945938b2c964b2cac315862d16492cae598862916554c463368fc08e0f5aac383530581de022a980cfe9215a19b485352fb8d5a530a97cc48b0f2613e219bc025066d18ee31e863aa5ef0c8440d97cea5cb03549894175864205d2970c25f06390a3e14797df08614b7e29c972527354a7694e92c694730c9c51c52d58426530c1d2885aa58b460c9a352c3835e0fca957c1af07e90eee13383ba97731dfc9854b278c5e2c9a5d9c1ab07e92eb6291851d01152eae5d6862b0c5a2eaa5d6cbb30c5e2eb25d8cbbd177218a45d84bc7900220145e3529d904e16945af885308a24c6294cd46922591bee12681570df60e624d9c6a11366456a948c29122531a7c59c40838106022418e4c2d9f6e3f045ffc7a11f912f7606a86aa96bf209c5af4b778cca198c8944b5faf76214a5a9cb53185a2ffc1e98b7696a72d4c5af83d917b92d4e1eb83d516a54a3e1e883f4a513206c1bc43758dba0dd2014c029250b00bc140528188ae569a937c089010a17825edc69f08c64faa5cacb9506422f6a2fdc4830c2e17ea8b4c50322d1423e55d899b30f9) (q (ReplayFast.packedGroup 6 0x1014b1f52af8cb64b0c957946108da1154bff8dff09ce06a442cd00d22663c9c7d5912102b2036c0e18579116a23723f1c7db0fc62162957d2af0cb54b0e961865aac3b068c086969ea58706bcc07525587ae49524f3d2c30cb5083e18a877313ce0ac4b0e8271041d5ab60c9961d237d479628d851514ad155e2ab934698ff543c0dc46d9a59a21ca04ac0950126272a255c6d918fe33a425593ee98ff568c8498c7e895733a45a0828909551cae1f983d101ee0bc42808edf1cce3f34740885b0dae3e1c8f2872b0b915a96197812f06be5a5e12b808aa9370bb446b472bad2e28144e290930e5547966748cf329364794334930ead47036c06156a185e62daab4fc1a328e20aaa3e9c7d3192d51060ad9440ad3b2fcc2d88be8ad3703d4a634f85829a3e12b4cd17303455a5e5be8878ad2b020ca3054878af2521a0fdc1fb06bd597e1af94ad0fea126430740a18ebe028436155e98a3e149452b913710b54d5e1948c06a26f1ed41fc43e987d233da20acc15082a31a27c9d6451bfd32567558ea30cd23732524c8651491277e3bf89de98e3140c30d8dca97cf2f9c63885b90b6232527c3d65f21b9199e33393568cb7196c89b490d9f2624347c343a3874657a2b48c7df0fce214ab47d09510a514be297852901155a3612593eaad0f0764b40c2572ca92f6e1238bdaa6a309c40185137a01a44cc331913c8ccf4d448048667200d196e32d91369f8f50fc8998fc71e4e59fe0ac967981b652cab3bc14b018559ce07a89c0a26f403c3349136acdb4bfc4cd8aba8cb7196c32f9008acbf43643348ff4aca305ac0fc4c29985230aa90fc773243d58563a487510f7934ae6958a5299a7001c2088df31c26552470c957e9853585466c4bfb99a630a40648bfaac930f7c0de4d17800e129c2508d16a98b1d343a294c50f6d59160038411017a49b2891c62b0c2a448a9b5d4b522be25b2891c53b26d5223e89191410d82419a180c157111e0c02b18cf6d1ff622047cd562d9dfa0af47c6510388b2117c88145c39982170c661562982ca5ef2b10c47d08f21efaab4c4752ad15866003846308ae3a0ab0ac0c917f929ee9b08c7894c729ec558841b14c528fe3608a3e8c07180c5755609809a014c27b549ba242526c832531f90c2205c98f9250896712cc3de55fb98562dd4b0b8bfcabf31dc4be655f593d21d2493d55e98742022aaf3c44b07c9269642289a4a4b319c44498aba971b0c9c1918b8c945b457c8b1442b9b5a0f5c2159259141228b45669162abcb30dc1ea8c0aabbf185465f4e8f800e10447378dc91d1e347cafc8d7ea9bb2b9c561535b809a5372964c0db199544b6405865da6b61974803865f2259197632e866b201d0aee96482bb057e3c2a3acc7470eb21342aedc0f129d910ee1fe84570875348e6919312aba719940e255cba2c21892ae1c957087556eeae08f0eab7327ac45a88caa843235c46c88c51aa6508409c548d82960414a46541d820a549258cc2f31631240e66c8c2b1776240c666537b9d5642746ff537381b60712651c0e9194510269b98408915f05444574d918cda364211bd37b046d469e30a91a693d31e344f4519582b2465248ac767122947c611d941ca3db47b48f8413b829204ea9a0c25b268156d62399608993308ecb2843e58f1a0f92102c7190409124e2498c98a63b1da498e538d8f024e32438c47910e1077e32981dea0531dc4814422584820892457c0e1115d56ce61a86df186156bea4c82f323fd564e6ff8eaaa8b34014ac99002a68b2d4452b51ffa3fe2da27d0c04b1f411d3e3a7875909fd2d465a88abc8b2b06e42ca81be9efb1f64bdc4b279efa2c9c85950198ac2442a405ccd5101631ea4eecef11ef63c9c7d589dd13d5167e2cf9018a5074a0c97cc65309ed445e46288d726fd442e88b910b20ed46ce04b91b2a3ff2dd430a8b70a04b09248124c3d817a37fa608cf052b8a3b4257dc66b15f52cde24596e709e9212623e88490bc92c9e1a19044964b44b4a2c908a87c32c9c5928b3687a70f848ff8c3d07a630428ffc3e1171131669a2966d237652b262acc5518b1466e8fb91ff14e9455e34b86950eaa1d348ab4f9382ae052c7c94ecb85120a347654237a86208dc197835e92ef4be44bb4c5f84ae317a102c205233524ae01a892aab4b1dfc966949da93a1ea2ad1c7630ece2ce262fd06d042525de245945b12ee133a62ccc5f18b1564622a9248ab1f11f48fe40ff81fe3e02abbc0e10159220e32b83e7110555ce122823f202d2b76b71943d15b955c623a935d2f3e5bf440391eeaadb05440a58f30aad705440ab8f5aaad311e42675565830e0d92ab1c6230bbd557e0b385e0aa9f036c0708ebcaa8f0cbc81a906ca5cf08f49734f35a8f2068a796ca1129c23cd479652859fd23e241b98fd0a2171e84885442d896e4a14216554583ba08baa6cc48b2c894fbe9f7908c9a4b536469255438ef20ac2aa0c14b02ae3e52a9dcfaf1f1e1e847d253efa09a1b0483c47ad8f5a4fbaa9ac855021e0d4243fc0f310fd54c676e8ef50f423bb2a93c66b29c1547603a80710bcd546e7a78f7f0f423dd2a7bc249249153d689590890f4244faa79d0891e9e158483b441988324232a76c4790a695376077887e8e1f1c3c04551a5a34a3f72a65c4950916189208dd4310235531e04f80be80f7) (ReplayFast.packedGroup 6 0x6ea235c42d014212ac0cf81a108d613e486d90d71fe605642f88339025e071c46d89250e5637fc05d880b10620e7c4f79097073208e4124950f011641c44ec80828e570284bba45f1814213e47f990d721b610b423584ab2eea37fc396882289f311ac216819f014212ac264833914f620c41cf84f9201644c48578159038e235c46d88c5124a0e6411f824d2a1e418c89d91bd0e5513e6050842d034211ac25584c914f627bcbba92d3033e04b46ff9499185602dc1338ca119b232dc66888190efe1f8c1d685f110f62814c4c90ed0d1a33246968703204d11ae23584ab014210b4bba81a1017a37fc481446b885a028427c84ab033e5dd40d080bd14f611ac8e781bd07a220ba27cc0a1085a5dd427c4b8d92e254b2486c47109ed10b6255816b085a24343f1880b13df0e7c94c885b07f204bc38d8e34921b05fc255927f095610b426480a121b6435c7f98179038e236c4c684c918f229ec2ac855b218a3d9c09891cf0326058c68a8f971dca425c8f4803301c2590c864941b21bd1cb63ce85191b224342216c42d121a02f40d1812f0ef202f4a2285150a36399c04582030e592436216817f014212ac6ff927f12070ce4805913102b2071c53d88db10620e7c4928b55215e0e6411f824520c650c4821449b8ae6116c2e6446ba262402c0ac82830f3a0c543b9980f210a0f8c9528cc71b8e08f4831442d82fe05ac255846b30b62dd2167c9ef059d0ec65c68b9483f31fec376877f304630cc5028381138a52c41f740c38a7e126a050c0a1095607e40cf950f13b2030c0db8bb916a621ac21640c383f2067ca8780c3014212ac0dc83df12060ec477d84c8876343547f881590761240e0fc819f2a1e06e41ef89d90342030c05084ab121a0fe407983b1099204bc405885b212a4b821d8cff11e2e036c48141f9814206a40d680c302fa06bc0fc84ab02f605e40c983f307ea03cc811849d187a202c1d88a570992115486a8ff12aea433a61ed1e514f52ee627381b709de43bc7df90f51f3643a42bc91dc905f32dc6508c7919b233446298bfd10422ee2061c64d09560284c2d80c3034202f4255882e92073eec78b94b31fe120be66c8b750f0e20ba061c17d035e06a40d68b5321ea3fec7cd8f1b02b2071c06d80c311ae002c04788c51dd2562c0c980bd21d258c47b6855d21cd20be65b8ca119b215a462941f99de23eac8068f272a9e20ba050c0a1033e07e443583df085b251c0c587e90fea0d441f941f9814206840cf86270956543c32689d91bfe202c05b80bd085a33644058c2b16a64b4c8ff878704d232dc6508cd117fa2064ad7832722c645740fc8a05042a087c2f88ccd21da1e4cb6e8cc89047208c66c442d8f1a57a45e087710f6e0c3449a87110859208e2648b3518563344c268bfc89f330f40d040a189f202840b584ab02fa05fc6ff97af0fc72cd46158267185633646688bfd0efe27ea27cc0a1034613e4097817f035e37fc95791cb09164d642398e6689f305f40b584ab02fe616c8ff846b98562eec66c832307ae3cea050c09f095605f40c98ef702fe06b40bc8c3d014237fc40583b1873e45b41d89546814312ac61e84c91bfe29ec05094d908d627bc63c446b80b2208c8f140a194f637fc05d84c923fe31e44f789030f26122c27c846b0142506c52b87e29e7732dc0fc8ca089933cec5dd40a1a836132402c80a12c9d3cee59a83c918553bee1cf880a93df27bc2ac855b1ebd3bde0c9817d0956139c07a817f035e06a426f8efb1e7630846ff851507ea31e49b08f4723ca3bdc0b496969e8f0fd428a93611ed647940b48e8116a53ceeaf4880a9def4d842ac855b23ca3bdc7a38f711e763d5c06d845b27153dae7b590e4998f331c0739632a07f443489a869f207d44461518c5e9f8b036c07e8fa9867e4c927bcc14f1ef13e461769337111a22cc00193f29f0f00049244f83849a514a7bcc15b1f053ab60ab814b1f2120be047967689a7036c19f932c895712ac269950f033d12ae255865a8e573f148988fa91db6447a272c039249112ae26984ab0372139c33344db81d2332a255c66707c60f7c1e8862709a606840cf84df09b6139407a8ead30a612fc26280bd0a32145425583ed063a4b94b1582570d6e1cac69c96a5269a0d7a255c5150a32068405e84c5097e03d4280819f07f2058c8f28a51237e383c1cd82590dae3e1c35b882f09561722756d7ff09ca137c0db84d3034237fc7bc8ead1f8e4b0ca304fc78f660c54b394f79affe134c6ff81a109be06dc7bc92c322e53de6269819f07f2058c0d080f514a25ffc2728dff2fee3f1c8064edb820a562a4f3c51f0a4a46fa4bbd2e5026121660af93c889a7134c32d43b1a2da0ec43f48eda89a7134c33381ad0352137c899912108b6216226ac5792b71134e0d681af09aa279c7bc945b28ea133c269960f12ed3de60d1851b0a2a0fd4bd983f299f754249a5918493cf199c0c981a909be1464610849d13ce19a467d932128b1279e7d3911d1ef2230c88844d58cb61354bff89e70ccd58760a581c284ef09dc3cd82ea93cf06b40d481af2d36137c0d183f501ee37fc4f3825d237e4b0e22a885889ab135433352afac3a0fba26ad2af09aa03dc05e81a30a2a5ab44f34f55ac7a4efa26ac0bd034604343bc922f1eaa587413a827109aa0fbc01881af0356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc20d8a94955f1f943ee8857155e1f9434987450d2a1f744298ab51ae64a9c98c4be59cfa001a557c7e50fba215c5f28aaf032a1a1a557ce2117ca19641cf87e50fba214ca9e81631d121a5434c91cf026202646b280fb2a2244947278da5039a342c46b83ed118a06e49be8aaf1ad204dc6b5823b06ee37826b5ce032b16382a6b4cd69047635aa727c0070072225ca708d531b723614af78d049c432f940cc86869c3b18fca874da59b4608ec6d24d8b9be608ec7094d0b800e00e40e694e111b237446a98d0b1c3a30bc6c54d4b9b5e05647284be58cb22f9473240139d1220c40038e511c9a34440098d4a9b7b393c6ac4d8f9b7a34fca978d8497cb1a1c0cb88310cb2001c5f28ea29af3001c7288d4b2a5e36326a3d1331062001c01c924729c2263c6de8d8f0b9d2f560038dd11c422f546a34d659af235920adc15b2ace36f2697c04b008a34ba744c00708be11847445133aaa65572692c831000e3a6c7458d590026346a3d6c00700721eb46928d292aa65382732c0071d46118441880071d463a546af80131a41363e0038411295d353641880071cca3534a978d8e9d4b3a9474586651b8144c66d18daf1a0a4a446e451279bba3adc6f441d58e9a1d140ea415b82b605646d54d659b7a053c6b251258092011c6b54de79c0a08ec6f34dd1848608f46e84c7799aa60cc63b4ab38bbe028254bc6c1152d2ac666a8ab10dc22aca88fce1927b62ce2884c74d0e8a44243dc511d80ea01cc86048f79b4a359404c80070072548c44c88f7279e47c26b7cd6f1b5605346b24d6f8296055c6b7510f814e33aa884d5010f79441e879866d21f143d618c852ea1df05340ab8f8889671dc4259875ea1db041c3f494888e270c6c3a9874b1c6a1c4c3db8473300117162e28c1a974b2e947e1460b804e007401282750c150ea6043808907513e1612a95449cfb115c2308e7c9ef300bc2144415882a31b2756cf791d5a3e147f250e9a69647cc10950e7a8d2470a5fdcbfb19e54396120883c9023205440850df848a09348234f7fa16a3dfc1a19046a1b7294caa48bcaa1af553c6198ed096332c645b24d259a4a36a286ac78705993fce41c872c9fdf1d2c8eb4f578d02196c4054c0997163d5c5b14c05901e206c60248119022302266bc16319ad3fb67f78fed1fe543469c193dc8fb300c4746925e8b4f1f643ef85a6a19f2df490d88172409301640b8c0499bb33742d14d97800e35646cb952f1d3543262cb92969fb319847ec5021a19240848938463220d4006232845f2001432623290c89ef305647bc50c988be119c887502188c211a48844f5188ca143493a90848e1f17642eb808a8e1b1c343874f45a0423d1419e8f50a18b096c10550af8cda477284bcb6916b60ca45b1497f92fe3242842c4650b993fb633186611fd941c60f7876b0535418e31691691d25410e2dc92569fe743443368ff291c7266c471500ba30649422f1c5e32aa13fee3ff925696475a845914427900e1c5c21341918c9a06427efc68d0f0a1f5a383cbad0e0d0d6610f83d90f061a3419088191fbe46ac1ac89190b020dfa40ec81d104230225f8c81917e13fc6410883a9fbf1e1c1ec832127265e0a750d62b10b506460c88ea11fbd1e563ca976297e3206c5f84fc78efe3eea2f1c3d10bc53efe346931e9f772064317930a9f3732b47cbc96f18dd3dc684996f69d6f3adc6674f6d9b664b3467844478f26111c3869762880f07049e481be851f101c1474f6b82be52225f8c80f17e13d9e5c880c917ad17162e28c929ebf2194191880527f93d5e5ad80c9170d3d1e0648b129e7714e45244f1b87b2466a78bc90b23c60f9277dc7932db53bde3f488569dd31dac0f7923f25721b74178929f0f213b965018a01274e35f276ad0d91f3215dc8704ec19002026a1bac3752cc12f7606a8bdd30213aa6280973a9c97209440394bc899b1d242664e4787c65f126e3c0df2be528b6410832713c527c61eb8a2d13e137168b1915f24a936460a88bda9ae322bc7734d35abf6336242cc1bf10b207023a8c74d190e13fa3a4c7490ea21eda68ac10706c2331e3f4885485cb1e848924227844e0b9261ec7df0fce215261cd2ef045530ceaa780d91e092f0e003841127692ee6aef8c90839307242df936e976b3d8482782aa839307246494b9d9d8230e476a472d8e5a2e725d2d3111f611cb65bb872c973b2ddc80448a581c6092445247138e2a1c4c04541d983b24f1a5cac47326b927be04880971d7927665e18bb5174a2b7c5ce48a5851a2294536490d93b22434b2549d98f1a13ecb2587092941124613d8490935f2a3430d8a70920714643c695bd248120be86e8ea92111208e07b87b5135d1f8e3a587530f751cb68078661200d04960aa81248e57412c15180272cd117c65d385b1175d12ae3d78fc688d746cca7593f4885b21a424a8dc5243d04ae07990311381028621680a1000e10446fe84ab220a067c0d0812b08d650dc2588c871c3633ac0968099099239446d78e4b1ae2391c6c6412b800e00e434a869901723e4c05a8dc11d36386c675801902b211840958d7b159e569c2bc82391cfe08cc7008d3089573254050446b9bfe50fc6e08e9b1b2e34d400c8159296510b684e80a1885a0284235819f2a1e5922235c17d085b10b425580a108d65dd493f44f9aa1e) (ReplayFast.packedGroup 6 0x298e1cf84e514c62fac0038411286e2db49bd4beb80262144003841109ca54f401c86950d321a5c32c85d322aa343ca88950f222a373404c8c411e592ad633e95ca94c713940098851135f54f40cc8859a202180a272c39f0e8a004c146825d10a2059c003803908221d54a0684e510b253eca1b909108f2339468796190f3244546018dcc90b31394146902309ca0a34a0687dd0026097442881671062001c3f28693220203cc8488d0f2c32216423c8ce510e21e6488a8dcd01322ad4a308a630f3a26bc5f54ab58cb2309242cc01309ca47b40269105033d1396146940d04ba004c4288167000e00e420887550e8a1394a7d90911a1e586442c8ab508f2130c67287990e464454601c0991806492255ac013051a09740b3800708221d543a294fb212221443a687b716620c7242cc28d09ca503405e91008c07001c3498e5b1d6a34849488df289cb1394009828d04ba059c42c847901ee19f4aaf80170c052166272828d0e8a004c428874d0f6e33941f682ef10b2180c9868d1690b30a341f6801302ce1f943ee85d30bb619dc9ad885885df1d343ab943f05de483a272c28d002621443a685f909ca2a6e23c867d28c113963f2828d281a44040cb87f30fba1fc427286250c9a1842171ce5b1abe0d146f9428d87f20e7c009828d000e1044171943708f249b407a8a9b16da295a54dc01310a20b8c54d8ab5051a001c208943724da03d423c8c9b2abe45949a24c9b8026214467295390d2a1a5c32c85d322aa343cb0c8a779b9a2e046af42e387f21d5c3a2828d05c6130c158801310a23382171c28d000e10443f982e314ee518c1b04a7785c60a345e1801310a229dc05e8a2a94ef001c20887f328c60d92171c3f9051a001c20894631536004c428936529be0a345e186930c46188405b80bb032e0fd417183a50e1e29dc56342e3a61a04741f381b505c6326c7584ab58eae1d14156800708221a4c7298e231d4e37b4739946e8ea3001c01c8ab48c07189468b860303350a3600987e50e9a1d143ee828d195e1ee442a953d0ea2337423c9173055d1d4614687e50fba32bc42a8013000e00e434a86970cb2174c8aa96191a1e3394a9c8dcd003253840a5950f1b010a363a280130e9a337423c8caf0f720a34b4c828d00261f943ee8caf10aa059c3a28cdd0eaa1d5c2e9867b033e068cb4d82ad0ea2096487f428d995e004c3f287dd10aa337423c87450e9a1ee43ab867d22e6342a144c289051a341a68bc6990d2e18940c6819a99bb32bc3f287dd10aa1d143ab8cdd1a170ac4670ca2b055d33760098caf0fca1f7442a8cdd073e2a6a66ec7450eae0ab4a1f91ec995f464c0094c4182963602612c099000e00e4a708c0382a2052c69e4beb800e00e46f68d591b223a9a5ead53d055d2e06003803900320544a704ab5a4922abe0a881571a912a460588a37800e373474a8df31abe36747218245146e5622157c7570e8a0abc00384110d26447a53bc00722a637ca272c0130ba619dc8ab4013802652ea0cec4e5000d02c66978beb2b09004e009816314ee067405881a094a3368c67094e7167102c60ce8013016203d49278163155e1f943ee8853156a32541308a5126521e646d38a9116a24eba58dc10b0fca1fc4027950f1cda138c66e419d802602c40cc953d0fca1a4c34a87dd10a62ad46b98261263233940718e2b033a384c6e889e70092001c01c804f00a635945f292491b0a34147658b8085170e7c264419d800e00e47288d8d1a9634446ec8e171bf611841458049170102c6009953d02c62abc00384110d261a5434c8697033a0434b8883392a222c6ca1b8c250326298c84e80311bfe02347458ded1a36394c70684a301612c6e009819503391c8e88080070d2644c20cec00708221d543a2819d09a2004ca9e8aaf264e44043918db91b4634146d784a305222c6a391c19d002654f488087570fe616ac9938e89155e001c01c8019073e33942648dfb1a963764024823b29c106760098aaf000e10440cc9437249e564a036cea70cd23a7a009c19d192a01b40098aaf03461a4c3f287dd10a61a5455a93191ae64ae4391419d833a3732258c0070d2634446ec91291cad067634987e50fba214c0098d73003201b40cb9133000e00e43ab87450d320ac46578e2b19ca384c6e88ed3009254846438be5249101b60368c950026066c0ce8d7325b5067626180f50eae0e7c54d83a5074e1d141568ab5002d038e00c8da901c63412036c01322662abc4188bd500da365c0ce80f5249e006400384110d2a37fc6968b510962047470d815f19ca29446988c030286321a601c0070072343c5f293ed0ab249da036c06d03352f564188d8f000d01b60098aaf000e1a4c07a84c314c62ad452b4013955e001c2088e89002650dc612806d0e46349468b8c410ab215846aa4723800e1a4c531909d1062300c07d8dff1b7a3a6a036c013249e001c2089437155e20c46ff8d9680272abc03680132a6e51e40cb8bc280270e7c00384110eaa1a4c3a2819709a2004ca698a6321521322036caaf10621d343ab87f30e460e7c1f685ab264e01b46a68d7916a60c0c2644a2b800e10443a2869904b25952391ca9529be3a2441887e50fba214c993826114561c8c9cc8ce51c022a6c6878bd51a8d2a5600c8db901d636a253bc39f2e212986003869314c2)) (q (ReplayFast.packedGroup 6 0x4c3498695055a1c7a058c74d0e8a1ef40098d2b1d623a543328dcc815f02bc23882ef016206640ca8d7310b2503469c83a881630bbc05784711ae61a6434a83f313ca0a3452584df2c3202c40da851285df02bc2388d73135e02bc23882af1ae6137cb0c80b1188a35cc349869927be180c371911505de3732238cdfd015e029c00384110b3e11c42728199032a518c391940d29d204bc69c8e670c4a39b400980070822191c27785df08fd1c8e05380af1bfa167c272819908e22162272c4711496500c272451381321d4447b447180261d343f986930d2a545438f8b47264e1e74b5d86e308e21c8ca7480b103320d7c26485128e47004c3f98a4b06c255245d0459f9bfa02bc053859f135e1d343a287b70d261a6430193df1889180e75a8013000e10443f986930d2a38641b282e31ce9167e00987e50d261a54a8a871f264e0fb455c880a8a2736bc00c859e89cb004c3a68745146d0abe07b84791e85067623e8bd0815f02bc0538013000e10443ab87450d320664158819d17a2022423e9655055d06760ce83f88753139c736419d814e02bc0cc818d0752038c349953d023a37546ca84df1a1e2f940ca8199033a2c6c6b243a996121d143a687bb0eae0ac4349953d1baa139414487450e9a1eec993936516650ab6a809136823b1d5c3a282ad000e10443498a50816b1fcc34986990f5a0842057c3f9075202bc05380130a2628ac7b080b5032e48c408e45138e8a1d5c15686030e8a1d343dc851326ca11e460f4513802633cc3f983650d261a5467482e3127e3ad21d4c0a7002602bc23e938321810bbe89980070072006492440af8e9a1d14057818d80261a54349871f22121d343a291370f7902be3dc8c40814f029c057818d1ae619f432c87550eae1a5434c8199032a0bbc0ad83f313ca0a346e683a9190e138c887952087532f940588c2485df35cc45240af814e06346b98745153e02ba0c6c013031a0bbc88483f885df004c34986950e3e06645ea83f8831b029c3a292a7015f19f462040a7815e2f0c3a680a70026001c34987450d2a0634a8a87b71d6a3a546908c4709462faa0c6c0af0e9a029c00987570d261d1434a946d0e3e0ac467083f8815f066405387450e9a004c3f986930d3202bc9ef951506ca1edc86d80a70e9a1d1405786930d324f7c3f98365002654543db8e5b01e6001c2088a250cb209741f68167212202c4311818d273e3394177418d9be61d343a287b70026484c6af834517022f2c6e440af814e1d143a686770cb2004c00384110d261a5434c946d0e3e39bc1fc8623032e02bca1f95111a6234a453b40af816a04748bd953e814f188c74486590026001c3498695075231f40ca818d0a2622940538db91a0a1c8c6c28dc9094653a40488c55050602ba053c5130032029a452d53d10b1144e0098b4708e202c434a86930e9a1c7cb5d94e90dc61e743428e890cb2387404c8d651c9e369400c80070822393c28981cd1bc6236411d8d531a1236246178e048b3f3a2400384111c92352c28940a782b63a2432c8685014e28d414691251c9d063663e81950752188c32c80130d262eac562818d1a0a36bc6c28ecf1b5222946d5418d82b61d5c3a282b1152a3a240e688d91aa606342cf8a312092393c0248d091bee29b46c4459f8e8a1d343dd8013000e104434986950fba473c2cf8f711d1d2b165d586932a7a37546ca87450e9a1eec54a86590d0a4d9470e8e8900261a4c6b28e8f1c9e311c5624c7d87523116882819a9883004c003841129b6300e4ec8a529757004c3a686930e8a1a543de871e946f1edc86d49d980261a4c34a8c4517550ea6311861f0332065c1d447ad94560d821d4c6930d2a1a6434286270f5a4f7c1d4943f13b20fcc4f28d29146d276632c943f0d261a649ef91331d1233946948007007237346c58c0287531fcc349869927be0d9407980130e9a1a5405a96bb061e047438f83a92a92547c5e589d88753004c1d48798984b001c01c8c03803253823d6c68507ea300ca1f80130d2a1a4c3a687450f7a1c7c5848a2b26ca3a2432c86992d125b3c5c192130f59300e05a81b5023913965e18013000e104434986951c92139472b8beb98aa315a289cbeb1b4a073446e89710a26379a5f5c007007201aca7089730a2636e25d5c0130d261a5463e40a78eaa1d5c67581b3014d2c26009874d0d261d1434a87bd0e3e4d94a8f8cf294fb29f45304a6394c63952548cba7173e106c5e246c98ab23a8a358c5590d610f865d583e107921b22531c0070d263abc68e92911bdd23deb0c828d1ade36ac47b8da289cb001c6ec869f1cad0a36146824d048237e2146ce3f047e38420c6c0071c9a34446178d8c803709148e24013851a1f943ee84e510aa35cc00d8013009a47b200dc28d0fca1f7427288551ae6004c23e8b0914c6063400d8007082250dc9bd418d8fe60d841af816524e1006e14687e50fba139442a8d7316121d14009800708221d540c694fb09a2006ca4b8161016e065c08e418d851a503453187e50fba139442a8d7300261a5434c869717d617640b2862522aa06345484beb851a1f943ee84e510aa004c23e8e351611298e14687e50fba139442a801308fa2c242ee8e3489cb0a3400987e50fba059c428825d09ca54f453180f719ca21c4848800708221a4c34a8e1929b9) (q (ReplayFast.packedGroup 6 0x26da319c0070c6512de00384b689db001c2764745800e61a239ac00724cd1cce0038c188e47001c4f0471f800e4f02371c0072d251b2600396248d63001cac64119800e046234cc0072b290d4600383508d2f001cafb4695800e53e2349c0072925132e00384ca8c8f001ca48410f800e043a2c9c0070b251846003875e8c07001c3fb45a787360e74298459f87360e745d6452b92d61442289c74b0ea61eda272c97f19e512c624a971e88ff540c873436986d233c2238c3d91bb90ea64078840872b1f8477b438b8c5a4bc21b1c3ab1d6d0bf661c84f685df240c3df42e38cb22f9a05ac3210169072e0a581ca814f185405342ad815230ca06cc0d9247501b60a6806c803f175c00f428d8cfa33ba144c80f102107ae40c881c83b30a740ec41d590024c720e6c815071506363b2893682b7169c94e411d9006287a071c159159d02be05797ce816b0f645ef40b1806e2f6a057c7350e65029e40092528133092417e408d81ce4092036c23f0729007e2d38b5e803320049264013848a4822003c0130d2a00640288053223a001c9e78ae2800f0064009911d00e201cc03a80a7011a001c20886930e8a1a5434c8099156201b4334801f2c8a59542f48013223a014c02880070d261a546f593ed0d3e2b0a00fc06d0032004c34a80a70d26026455880e30c36007a036c019014e004c0c6806d0ade547204cc019002644740278d7f009a34dc0a58051011a3a9c02996190132010c0038039282a347c698924880db004c88e80532c32013c04c80510086023400380391af6383473f8ea7029609041fe86c12b86223200cc0a7011a004c00384110d261d1434c806d016a02bca1b84792c8a2f4400c93830bd234fc058965502ce15846e483631b622a0c5d14019811a02bc00384112c8a01b4a1b8479093a02d405380130e8a1a6400c93830bd21b74b2a816706c655245e08bca803300640098007270617a405881611aba35fc2b0968511863abc9cb8e82816b02346e0801900da029c009800708221a4c34a85df10724e0c2b780b11d4e31dc05a808b212211e473f8e8b1d4a012c1fe92311af6052c0ad94370239056e0258007011a3a9c23180390d2a1a642518d451a36255c44682331a610476003808d1d4e118c6e0801908221d3434987450d32056c3dd81cd2caa596c08e828303aa346ca9e94c9051a404a0e6c00708c6023401c84111ce637b420f82472655047604686932cb6068a05ac007011a02c4753846300721a5434c814702ca059c0b08d591c7635ec07e824d14ba0dcc1198e0c8163004ca6b406d811a029c00986950d2601b464a8c7680db02c404680a7000e00e43498ea71b923a7c00c806d08c215640ac8c7514f242747c9949929c21a4c34c823903d608346f840b1811a004c00384110d261a5438f8bc1015f02349bd80a7823a02c4053874d00a61d54026867b09fd029e009911d00a6013c32c80070d26369c053852b016a2984a8b801f08362b4a00fc01f003a004c3498a81150a1b8453f40a7831a0234009911d00a60144027800708221f943a680af014e49b469881cd13b24f642ac93ed15b50736b0c8099000e00e474f8d7f0d623a0a0c6cda7002644740298051009e023434a8ea71c1a39fc9d78a9681c7004c349869514d2299c3708a64816b014c0278013223a369c530951700a21a545348a6701c616d49f640b1831a047405880b50e8a1d343dc82af08f238d40b28a4b146a0bba0c6c0130d2a1a4c38f874501625454953415b80261a543498c5518ae1f1462e411d823a1d343a287b7016b004c05a8a52823b02c400995151755038e00986930d2a310a05ac0130d261a547b840b1811a1a1c290800701621b240098c028163023475540af809e014c009911d1b4e2984a8b8693015e029a046c08d0162004c03880750bd202346d38013223a014c028804f0d2a3a8c6c08ae727723a12058c08d00a6013c00987e50fe2188c05892d125fa29f2058c6230026023488e8053009e01d434986770cf253146d380a714c2545c057d3d9188e2b2a053cda700264474029804f0d261a5454c8ac715b21f14a8b408d815e02c404680a70026038c6778d730026047405a825d13cd047600982ad1a55038e058819908e102d6a8f82ad19a9023605a80b1015e029c0098007007210443f287f10eae1fcc34987450d321a5c3ee80e3032a0ac4308847119de063408e953d2caa08448dd83ef02b608e419c812d0c4a00c4736849d011a138cb0c85a32b0a225c0d883a91136354c46d80ad17da07343318d18823b1d5c3a282b100261a4c08e8dd514c612c41448b3905c63354c198b1e88e31fcc3ee87f1015e1f9405881950c22029c5e186248753001c01c8eaf1c7a46c474e42e3800e55bc33194a2816b0664058c0b5015e02c417183a905c6001c01c8dcd1abe3ad4690801902a2118c42c940d29d20ce4141942f15aa339470943a994962162177c0070072373475a8e1319a60064557846311d62b52171c0130e9a1d546b98ae5168d0ab67588dcd0cc63a8a05ac7f30fba1fc405787e5032e18440538e39014e02bc05882ad0d261a649ef80b50e9a1d143db42ad8d261a649ef80b50d261a649ef8602816b1fcc1b280132a2a35cca9b82e3174102c605780a70e9a1d1405882ad0f72180c05a8f6101ea130ca768c40855b) (ReplayFast.packedGroup 6 0x29b60d681a521163e3c2bb814e94d3420c8448a6103263d3c2ad866911023e3c532c1a707e9298684490830cd2056476e80e1038a235c6b08a6114ca3b74530908314cf0564844866901c2071446b8d6109ce56ea532c6812b76236c4c681a51f1e47a4531c4e320f129868418159211219a407081c511b2354c83f868708ca581c0718f0f035a06948c44a5da6fe294e58a88d694a3270480f4a4ba11a085412095a1107a41e2118d5e104611c560b3867710a259ba371c45926e110c626f90788463163c301415f897e11ccb6b84bf08e610c471780f5097e11cc52587ad04e20a8480f90730dc65fdc141869b29de1c54118904d193223a46b0815f22864fdc0278f0f1f1e459c7a781931fba3edc06d93f482bf38bc07a84bf08e6292c71782a1203e41ccbfb828314a23d3c8b38f8f02be44da528d7f702c644da525c7510ede59aa51ccf0127e928de32f9372946b097c13083f894635144a079451280128ae33690aa944b199433190a2943f3bcc76886631ddd279e3c992190c224854aa249e5842a087c90c8cec92b319dc238482f8f6a1a1a3c2c63d0ba662ca38ec81f0f0914b65698a8d15562b7c53844f5934213d491f871d249602ec71b44f5a47e1c44311852c81d7163c2c685470a9215142c587ed0bae209c2ec935b0ba615bc27a875d091633fc6ff86252256422489091131f563e8488180eb1a8a00e44ac89611aa620bc11c806b029205347bd90b107425b42417c5d90bae4fdc417955b1de12786252952893b3018c0e249c1a342075c8e89762936f04141bb81368f0b1e1410f91ea935f3c2c1b98efc92ff11c4340483984a220e249bcc27165e0f245db412781fa1584093491f88e219fa481c3f307f20f4495448f78f3a0f0a24cc54509324802452c5b10c2a136a42cccfb2a12095cbea44db9336224c4c3947b0ce219bc26d924290830534ae3839283bb0cbc0ee4839a862480a40ec819254218bc29f91f89023041c413839f273221542ec909484eb09d49a847f98a2e57523fbc0df1169053e0a780fd13d6156ca1147cb8ba2175471a47a788fa1d24976478f8f1a13ea3bbc1ab07e51c163df95d707f11a3e1fc88512a7518ee3c694a48b3f2fe46608329184d148e71992eb006113e640d8787103911c63fb81fc86eb5fcc0de41fd8a0a033a0adc68d0d1d033e1e180cf0c3e330c61392d30b86187c5fc83d502b607f4193863f0f4e204442d92c70f9632f20adc61f0c46313c639861302b607f64818b7082b732745fc83270a72206c32187a70d0a216c28088410dba2edc4028359197a2294725873b305632ea067c15b0c2633d41e195e51922302c4bf8cf30c46319430f92d3126e2e0c3c380cf1f7632aa0eec1fd06bd056e49b84f90786187c96986230c26449c238863f02b614ec0ee8be3082a2d9c9d8914d173e148c402837518c107763098623078613e4893861f08e2056c29d92d309061d9431d8c090b3e1c145c88be1181e2014191941104d228a495b8d03162628146008c070eee20b43c997d924324e340ee977c8e0b14ec31f878f04d236b47b38329100a340c51c8ced0d16114490c93cb19c6593412a81410e0a1c1a3c7cc3b17321c9c680979506d1167e1e186130c46187c96984f9224e11c40ad87650c7618fca68878f181e203c2cf478f8c26188c30f83c309f211c4a6892d3224e056c3b2863b0c7e206c2cfc1070eca1a1441c859f0a3a2eb41fc94cd04be0bc412b93cb0d72424c8cd463b890614ec9d8863b16b62e445f08805064609a468188588c7723dc067d3b1104e14ec31f863b0f4e204442d89f310ae1b7421987f90f1e033c1ba8cda91ef4ec45a788050c761e9c5bc885b0dba1e3a0adcbe916d2306c2e283270c7e18ec3d3881102b6216c64587cb82661b7448f4471a24e1dfc3e5853b08e22f8c20a8c15189a206c193862f10f63b9432188f7173d11c63e5853b224e1dfc969876508e23f1c4d78bf318462dbc5d78269100a0dd451c8ca90d161e9c7258ca488e330247cd84711f8d26be2ff93a110820f4496686850c4e4c2a3e5cc4917d22da46378c1b103614fc31792dd1122458a27cc3c3126e30fc609832707d2188c63687650906325c29d8b0115fa187c9698659199e2e2c3c08269135e32c441084f917b220143e59849299d13e62ff929910824b2c321819509f126be9d88bd9100a0dd44088cf092d7201c381877726910f060be964907be463c1e0978e927f543c1b047f18fe22e2249bc3e30c8659f4be286850a3a2b5cb4483070f31240e3d38ad691ef210434243c390d605f44a383df231e0f0c1f983f50fd21fd419a920f06a2066a452c6dd0e063b0465d48398fd2167ca5683f910720d821bac32106ea05d242cc811180d1e3e241841b15be2dec313878e90830e7c94c919110b604bc76f4839825e095c5d6481d87b24c2a408d14d0c7a148e291851d08a2295c4f9480b9d420fe23fbc52125291fce7188edc8fe32dac5b2832916b9033e5d38bc5179a033c414460b87da4562003c0070c1512ce00384b28fcb001c87447dd800e43b23e2c00721911ef60038f6a8257001c095442d800e10b23ddc007209d12ae00384aa8f73001c81847b7800e59ca3d6c007243d1d7e00395348eaf001ca4442a1800e0a823aac007271d0b6e00382da8ea3001c4e0474d800e)))) (q (q (ReplayFast.packedGroup 6 0x202110c92906720e3a0a7c04b0072115ca70408184720214040808920de383c12c8261209a42347ee82210446053c188907908ee127429a84c720ee10642184535a7de41fc074901f006e413402481031c5e42249fd94e1029605640a88f8f21063d3c0858a2f1a261064b7386b90dae331223bd07f01d209841118259203e00dc0408089010a383c82680490472040c717847721124feca70814b02b205447c790831e9e042c5178d1320ee106435c8c5088ef08e40cb8fb708ee05440cc8f4e88ef03a401b8049112e22344758d612d063c3ca1f819905063d3caaa9072862341bc13082210446096480f8037010202240428e0f209a01247ee814f20fe03a411c831102065384332866d2116420c2c8955e8623052c0ac81511f1e420c7a7810b06ad053e837825904c208840af841920ee088c7ee908d010202240428e0f209a040c0a78535093a0c4483c843187fa4cccacb4311a0de0984110815f04b2022404081031fba053c29a84c50d6e307c84484190446407c01b80851c1e4134024823909be138c8458f0f0cbe036ca70967502a232cc7a785ed05df064c7db414f84b2098420c90770446407c01b808101120214707904d0092423411c81030f3a4ae43c68311298e053ca1f8fb71e1e4fd4459894512b6226cacb86ff0296056483c88311f1e4ef4841415f820630843c6815e84474234081846708c6117483f907720f2308420282ee844341bc7ee8259203e00dc0408089010a383c826804904c2423476e8221044611dc84581b71e1e173c233845d086241fa2e7c0e104724ea223bd06f1fba3b740708259203e00dc0408089010a383c826804904c2423411c8857210611dc231845d20ee41e4202810304c2096404280890bd2213cb014477847241bc130808101120214707904d0092096480f80371fba3b7407082212492088e7ee8067029605640a88f8f21063d3c0d3810b1f6e543c1ab856f20f24fbc1118477087908867ee8edd01c2096480f8037010202240428e0f209a07440248261211a08e40818e2f20ea0884787883d1f1e06cc0d2908b1f6e215c84185cf11ea05447a78a2f0832088c45388ed2a2655fa2e7c46708ba173a47ac0e1209a0124924485782b211a433194e0907b08e40408089010a383c1308259203e41340e880371fba3b7483a82211e1e0384846814b06ee20f48419583119604f44db85771f6e06b4845483d82963b740708261211a020404480851c1e413412c8239020620f47a78a53038520f680f80370092040c7178a2f20ee118c44b88eb04f2594a111cedd04f25532110c0e1209a0124846808f0586567445988f50442088c1bb86bd27de3e3c320908302b262123f9cd4520f11b364138857229227ca2e7ca6320fd040e2e78103210605647ee41038b9e040c7c78e2f1fba055c0a8906f1e9e042c33c85cf1fba040c7c781511e9e042c0a381448cf3166c307c58f06a1173e0818f8f0b9e29947db45cf9fba19642be8f0f02063e3c2c1c1b107e915f606d95fc829f038406d8edd287e3c3a081c103029e41fc33e90830cf2422c2bb8fdd0cb229dc0ca81990fe63eda0a7c14f0206066476e814f1fba03a40a581030cb2071446b88d9118a354c2c195d1015a41dc24e95d520f2173c8458a430af9173e08181950cee3edc76d90828b07040c048857d832a3eda0a7cfdd01d2040c309814b0cb238b47148f4f01fa053c76e81c52af2235c46c8d61118a22eca92955718c614e44108321100a25244ba95c11e1e013423885af0ac6117caf5414f9e9e03f47ee80e90206184c32c8e2d1c52053c84186772116183c3678a9311ae573452195812af235842be858320f20c84402846f129225d42b1929304720e0c837816727ee173a307c60f0205053e7ee8501020619642d78685029e183e0cb8fb6829f03a436788d72b9a35842bc814f20f1173e9fa8f0e829f13bc51c8f0e820742247ee86cd020619ec2e7908320ee18f426f860f20f23d3c2bc814e8207040c34345cf80721b347ee814b008e422432c867b21061564230883d1e1e036c44081c5264653847a788d911b615e411c8a69131a41e476e85cf00a611b407a8193237e3edc83783892b0120f627386cd9fba052c02390890cb2422c34086830d9a299c78780f1107a41dc01c8a351e9e05940c990ff1dba08e40708c8d094e538446c846308ae354c8469079277e327c13c4a35829639ec093483d94ce3c3c51a8659107a29de0e38d231e9d28d62c08a62907b299c787814b211205940c990ff1dba08e401980e1191a23743fc9079107a28d48464a678296422451b88d71ac22464525d5c11db92466844814b146e235c46280db03263d3cb4289eb29e61604b17907882073f740a590890cb238b4714907f0d0603a457d88d711b223744628d531176299c7db81ad1e1e581c76e81931e9e41cc01a80fd0206220463189eb2aae5564a79833b0ade208483795d708ea38240b389190bca0fd442583d114960de2533c16b14cd29b60db83f494cf623c366cfdd1f6e422433d908b0cb217b43668a4308d641e42718f0e8d9b04140a580db1e1e138c83c85812832003c02b460f88e642243348a671dba12fc0c98fb709be41e422d85790d9a313430c935d2dae183c64e4a6988c21564ad54a61a112420c53081931e9e29b478780db14d1) (q (ReplayFast.packedGroup 6 0x740278efd0296014c79080511e1601c403980370476005c78f80b316da3be48b382b5050622fc3d58c4b1e4502ce0288f0b003a013c77e8ebd0522459c188401780a23c2c11d8037009e3bf40a580531e42002422b80171d7a553c1489013112e459c2538d531df23c9caa681951dfd005e00b8ef9003a2db200bc0511e1608ec01b804f1dfa052c0298f2100e201bc039807522ce0ad414188bf002e312c24e820d1e4500760298f2100a23c2c0278efd00e201bc039807501663be40e8954f01ce4f5c040801d1e12459c14187ab04b6005a106c4c3041900760298f21009e3bf4038801d00e60a8c82587ab04b712742618f1f041b230c79341d18672013c77e80b31df2318c45f8953115222ec01a814b02763c4c0298f2100a23c2c038806f004601cc03a800921ca3cac0e88f09069e096c44b943d1e3e0ff4106869b276e108420f82ef093a3c8c00b84a31d7908360288f0b047a020409d8f1300a63c840108073041a4f7c1418ebd146204a4b3388511e49096e0298f210046115c1bb41d18672013c77e80b31df2318c45f88ef006a052c0298f2100a23c2c0388073001208ec0e8891d03ea312c9238ebd0d363c8c22b96351e3d02ce19c804f1dfa052c09d8f1300a63c840288f0b004601d41aa8f0904b60ab475e8291123a211c4768457114e3c7caf680b2855b096c0288f0b02763c4c1aa8f09047600dc0278efd0296014c79080230012066479382ad1e4656d49408f1e855b1164a93425baa9e039c0c9808102763c4c1f692f2827701440278efd135e0d0c1cb825b02763be212dc3970686014402789af1e1608fc77e814d04b6064c7828eff0c12507212dcebd00660d0c0298f2100460ab423b845d08ae3cac78f943d2bba3c2434d825a88ef0e5c028804f135e3c2c11f8efd029a0024ac34397872e3be419f8f18872f0ce45b64343809e3bf40298f2100e201d42b785790b023c947948b43009e3bf40298f210af23c942b78051135e3c2c11f814d00e201d41a189270bca20c41cb4377a87a3c7a1a1c0531e423c8c028804f135e282c77e8f0b047e05346258f0486232db477c425b80a23c2c11d804f1dfa05344d7825b1df22db419c957f11d6248c1c7425b868604ee37e813a825311ec11c8129047a08ec78980811e1203dc3cc8efd0af2096c2ae855b1e3e3c9c25d940a84b711ec07b8799284a3bf2094c45b1e0a05441568033001208fc9238897117e354c47581290aba3c7c12d8f09068655fc092869b001657c4a60425b84b61ab4a05943d093a00bca1d9012825300241568f0502a200cc44b89511aa6491c45f8129113a51346998f0900160ce424e825b01560a0c9a082131e3e1a6c21042ef8aba15847928f2702ce214433e966e856b0d1463140b18cb20ff401c804b048e01ac4b089431392140c05895cf106209862b785de84472a3c0cd41cb867e0ad48fd415fa90a4fd2081c8cf118a264446b89d918d502061118f0f039641fc27180812106183c7c782231e1e09847db81ad211615dc7ee866302be3b74070810308ee41e2130c2231e1e072c83f8fdd02be3b7407080812106183c7c7814b020a138c83c8bcf2b15072e04090830c1e3e3c1118f0f1fba040c0e58fb7215e0c44a2f41cb8102420c2328fdd0cda057c76e80e10c1e3e3c1118f0f020606b4845857701c5057e130808121063f743078f8f02960bbc46288d70396088c78782ef119625740af84e30fe641da177c60f1f1e3f744f5941d05de3d3a130c60f1f1e0204841822328ce3c3a0e5d07f01d2578a040cfdd04463c3c0e5808120fe199444640818c1e3e3c1118f0f010209820e5c60f1f1e088c7878081039641fc130d0ff02ca059c7a7906f04c205dc83a84e313d606dc83c8581211509863078f8f1e9e03f483788c71176556483941cb9fba183c7c7814b01d2215c7a782610c1e3e3c42b8f4f01fa3f7407482231e1e1b3c0d59075039641bc0b383772116052c081858120f207142378a528d9f0ddc845860f1f1e215c7a780351fba03a40a5804702063edc3678a432b9a236c83c856f08de557c83793750caa42348de904c86ef183c7c788571e9e3f74074814b008e088c7878081020606b40db86e31f6e41d454986cf296e5604ae6833911ba41bc1bb856f27ba50b48c68167209a4234848889514a1215e1118f0f10ae2236536908a90af088c787885717663eda42bc1651fba183c7c7814b0206215c76e8e312a5215bc251919920ed215e3078f8f04463c3c7ee808101da4fdc848847520f241dc2c095b109fa507241ec57301c5183e11185831e1d088e7ee82231f6e0fd40d38f8f029606bc845860f01b6040c41e8195032e3d3c76e80fd011e328c83f847910ae059c52e4857a0e63f7406d8fa920dd20f68398fdd04463edc1fa81a71f1e052c0d7908b0c1e036c0819089146e235c46c88c5117620f448c819320fe3d3c5df91fb262641e4837856f08de557a41ecfdd04463edc1fa81af2116069c7c7814b211228dc46b8d6114951bfe5e789ea8c1f088c7db8fdd14c2065c76e808f21060564b5142239fba088c7c785cf829659e2111c5cf1fba38bc085822302b2055c841906f2bc2183cb8a45cf9e9e3f7429ac1512cf111de22d80e288630dcc20cc14b27f10c462bb866123b909867359312844759e47ee4081aee6) (ReplayFast.packedGroup 6 0x7f600b81fc819f005c0674471802e11c223fc01708fd0abe00b82ae8e27005c3894721802e43d2387c01715651c3600b870c8e17005c3874707802e1f620c8c01703211bf600b97b28dd7005cb4740a1802e0282297c0170a5d1b9e00b965e8dc7005cb6246db802e36da367c01710fd1a3e00b95648cff005c8e14679802e3aea32bc01717590ba600b82e88c67005c3194647802e366a308c0170db5183e00b88708bab005c84a43c5802e0f122e7c0170f81060e00b81828b4b005c385455d802e40d22a7c017205114c600b90268a4f005c293452d802e405224bc0170a61124600b8fca88ef005c7a94187802e061a21fc0171e85108600b8f3e8807005c76f43a3802e3afa1cbc01722850d0e00b8e9885c3005c74642c5802e3a02161c0171ccd0b0600b8e60857b005c71b42bb802e38d2158c0171c6509b600b8e248433005c390420d802e46fa018c0170061022e00b808a833b005c52b418da10241ea061d08120f901f65128a2b214901d603a90f70cda43c203ac66313e9014e7d38f890cda3e92028d2ff0a06264a027cfdb06863f5a026cf0d1ffd008e3bf949c802f005c02983e30c86153a00bc053002e145c011807510320144026804f144629c43c3849110f628044ca8643056206ec555816b0185014602880230c4e0634317807d02d605f42a78a4d07c628ecb0b8a1a831b189c011804d009e06341cb81bb0a9e05ac1f183a2831b189c1584053831a014c555418d80ea11dc55e8053002e008c2808b51151a372c577924b14e2291c1ea91a280eb014455140718c56269433740538c9a0ac2028c07100a6013c03a86530b4a0634170818d157a014c02786530b4a16bc01180170a022aac315819d00a22b8c5a8900a833b0634029804f0ca64c242d2418d80a6013c32980232c8e0e5c5238a5b01922bda03ec04d009e06ea039d18310e501463c9805300a24e8a037d05506e64262021c7690419008e4418b02802f0b04577804d009e005c037802300863e247d293d70ec2358446b81c3038e55b4aa081590cb20fb47d3953b0d1e0672021c06f0046013400b8053009e010c25792f907c6286c986932080874f5c60b961c804701bcb04804d002e01440398023035e3f442e78fb4804701cc026801700a6014402782bd01020fb40219005200e4a147f48459047e05340114043809a005c029804327ae052c0e196a311ae0004176821906e649248508459214d01ce026801700a60144021804f1f4a3e347d1962d01be116404083ed1f123e54aa0823f1f0e5a8a037c04d002e0144027806f084201f47ce82c31f1901be16284032c12189c0268017058201bc029805100e6289c1cb84af0c9a1e0415d8a5f157e2ab40408269031a0c74ae28a73017a3bac1618ed880fb1dfc0268017009e0e5c979816b00fa09b452d407d809a014421083f300a64be42578397002e01c403a843f14b6179c42883d71df601f48758a3f20b110fe026801700a6014421f82c307ae41748308579149910fe029804d1ffe43ac87c93d7290d10863bf82c5009a005c027839714324bcc0b58a1704db0f544fd8f9d1ffe09b40a596a28807195cb0442c580a60134a0f42c1880601340299609045610fc51182c10922195c58142c1809a014c11584951556218c21f8a230902492c538878d2c12189c00b80511cd2416416282c12d7628543b6874113361082248c3d708ef0e5c52d442d84ca3f7a201c053009a100c31384f68807100c1f38b028807100c1e8924b009a014c115849515ee25b45008995084329c455589b91519100e9258053009a0bf411586dd0e22125429643a3949e28f4b0b8a1c872f0f7c0be92f286ef1bac3738cf285c32bac2f442b1809a013c25641f98ec607e212ac81f24c5077e0d095b7034503ae1bb80eb080605849e5966f105a1e4cbaa93cb08fa486412a80eb080605840458709109a0ab4b55851b21fe45aca4a874f0926125c3498647062200c419981de81d74f2c23e921904aa20b43c9975525b20b84b37808b055a21442c787f50fda1f7c2b780eb01ee146c87f80f5262e58fc15891bb1bfe18941af874d13b90b862c787f5105a1e4c96c92bd02ce0b849d6887d0c4a251c89642e1a57a4f2c89b87ed0fbe4f2c90c87930e524914245877509fe184417089e681d71f7c07584f686ef4f2c23e921904aa20b43c997550baa1c1a1a7d43f0356066a1a1c6651fb10c4608381870c050bbe0138187074607ea114d7d92432114422382292736050495e42ad88a24d3a12dcc3717a60f245a04237843e08dc82b423b900a5dda003c77310d2001c216420d8a76120c99d41d1864e206c6e2413b83fa19fa094d1071ffd02ce05b84908047011c06f8f90804311bc33b9442803b042c33c8144802f3c6478280531e420144785804f1dfa0084039814b003a005c784820b25760a0c34d80b31d7a553c5b68ef90346008c78f83fd0276090411e94651e56020424e84a31e4604a4411867d1e4904ee0298f211e3e115c141804f1dfa052c09d8f1300e201d4004901328ee128c2ae8f231e4a0bbc33e87eb0bd1008e0298f2100a23c2c00486ad1e56090422e9013093a008a059c01d002e3c2403980210416014478580bd0546020411e80e70622013c77e814b00a63c84004803500463c7c22b92488047008c03a8428802f))) (q (ReplayFast.packedGroup 6 0x218c9e59763196210cc4108e091302029c66c8629231503964aa8ff10f225e5465840cf97b2325c67a8cf70a761a2c43186ed1bae304a053c62307ba0fd41f9830706120e9c29382c080ef2f6467a8077002a026e3118517311d01de04d83ab192e1a6c5e38015093a17245a483230a761a2c43180a7230e2524a5a807711fa24443508371182501de0539187296a14ec345832310c6252413381ef0ec641c403b8295042622ac4a083db29ca207c6588cf110562e2a053c26703de1d8c19189ad11f6243c8c08791052a0d3458086ef0de2048c147409b802a1de41d58c970a761a2c4318bd906464e245c582690136336430a80a7120e26fc067816b01ca24bc4998d7d13364eeca3d862719620fa46d982b319e103969c48b8b1386304a067ccd919ea2f6405e869b178e1a2c0cd811f019e194c658848f12ea539460940cf817a066c8e7938917161e0434d837503760f4406083e918260b34b4582f119e248bc1558f2f104a09c4a8240a7992e336430a801527122f6419180bd0ef214ec34d8bc7126225ec4cc80a70336047c8e7848f0ad6159c65884110b5e194cbd596392c99029e0b583632a31026ea03801480870164bb14015802a07540218c8f183900565ec880318da186429d841b0136075405380cf0ac609cc2418863002a1bb441980e4802b04645ec853b18da1864401841b0136075405380cf0ad604848bc87690906010c36e868b10c633c45808c1319ee1e4c9e58321104a1b4c658843329ca3fc441089ad12c6265c4a5894d279a426c47381e70122005208cc53b18da18645ec809b03aa029c139848310c61b7c6d980e581ca5bc43b98cf481cb200c345894b0642304a067c2730c32106c3b484830a761b74401868b10c625ec4ba89bd12ce5bc4916894d279a1d0c3b9909b03c602a40b582ab262a45fca41831f0fd225248e486d519e21b7c40f8c0c814f010c61f4093890e1224443404398da010c4ba89630136029c34f8bd903da1a7401b832303aa0a0c4018483192e14ec30c93cd1ac605542b184a901ca0d142348b01112e354caa580ab01264982021cc9717b2026c0ea80a718da120c916869f03ce1a7401b83230506200c34588630a7618644dc909b129205b40b780cf0afe15d447080430ac625ec4b393cd01ca552c58088a2819f2f6404d81d5014e31b4916909b02de05b419188030d16218c29d89490c32120c34f81e70d3a00dc14180cf0086158c233897b12ce4f34072954b1602229c4a2888b11c21afc21e40cf97b2026c19180a70d3a1a7c636922d1372200c34588630a76252440686270c32120c34d85eb0b5e20cc08c84a912ca25e46b1811f068a32c467b8a0d019e189416740cf8f0a033c4a141198b5e189c28086610d0a3362053cc6d064a0a6c39f873117b20c8c0ea82830136200c64b868b10c614ec20d8619014e35444a68d5b22de252408c89b50aea20cc4b4897d09520554072889d21090a6e14d853b192d0a6e5ec832310061a2c431832505362522192c9ad18da253464b429b98da026c345886309061da44e38c9708361864053894d1ab645bc00c89b508d215d44b484a901ca1e7c295428f84ce0f2419181ef0ed614ec401889b114e0a3c109829b11fa23ec4888a49230e0d1ca5a883506e224aa109c21301590a3e13383c9064607bc3b5880319fa45dc0b780ac84270f2404884890bf907565a48c6d17b2325c0f786190d1235444da816b12d225f40ea409b98da084c5ec88030d16218c2418c970a760db420d861918ce2b7c414886f135a26d4916897d2136358c0488121013615cc2ba88e512920c8c1928b010029026e64b861917b2200c241809b0a02084c3ce853b10de16bc56f8627051e04ec0e9428f8a762b7c30c886f1006120c04d850308ca20a44da897d02aa173421189888427325c6368bd9105226d44be8c670c3214ec401815515be21bc241809b0cc21194072803304262c04945421397b220a463389ad245a426c30c853b15be21bc24188030136198423280e50426552c45689730a21084e431868b0a76120c20d876918ce2b7c5ec88030c32026c41489ad136a21bc232866112fa48b484d80911ac604844a988d503da08e4313869b0506084c4ac89c70ef60a3c81b4959a136099c0b8495381ca25c428841558a76186420d8d6302aa158a4a1c6190d021a0c2d78501008517f629d8267064633f41dc8931126626f44cd915b0ac217f23fdc7fd0ffe1fec5d1492785e63c6a0c2c27f030a488248fcabb0c2a4f5248cc63f11eb03ac3a748ef8a7e18bc7df48cf84e25bfa2e3c7930b8d22fe8a38dbe8233200497a8562821f043c08c819a9153476c55d489d990a262a03ec07d1fca3f8c3308fe6911b17e423d96ba856748649e58611045250c47c280b9056521fe087813090fb20944b5485f900e209499a8b5710be5b549a783a52baa51fa24cc17f093121c648d928890af1efc343831b06320af2408c719040e593a3f9c51f01151fb631e80ea827b052c735813c81d7114407547eb863617523ecc1610c8d1f2e1e489f08f8355eca4f87a88f570c9c1da4311821e5e4200bc01706210bbe00b82ee800f005c003413b802e04ea3ccc01712b11d8600b891e8e9f005c4bf4499802e12623a0c017102109d600b82748a47005c29145a7802e169a394c0170f95) (q (ReplayFast.packedGroup 6 0x29e00795d52195003e7fa801d21b205640d990e10cc60c1c2b7845b18d626244c589571aa6351421b90c707f6003c05390d308e610a47fa849d097e55dc77340a78ade007486c845b1fea056418381b321c2198c635898912ae10f421b83fb1a8a431c4c7897100d703a405385110a1a1ba424e970721c500762cc90cb0b1e166c0b083070ade3fd40d990e1059e0b3406386650cbe434c86e84790bd203c400e8457218e12ec312817f076d007602581611fea0074871885108064264a7b8080803b11e402581611fea397c0359099003a0abc7b4808104963cda078c0e102ee3b9a035c24d00963fd403594f712c241cc21e80f71f9a1b0482a40c7860e31e4c198cd50bae3fd419290d3034a3ef42be8f1901e206c406380e720e6053e21f83f2818f0c9486981611fea069418385992196166c2c782cf18f260cc7de857d1e3243fc11c80f119aa012c06394e1029e437422e90c721c612ec2ea93d0834b0c948698ff5034a3c6406d80c721ba06540cb8d711ed10c962b78599069a432a167ce5f006a00dc1678f68860f3fd41928f6902a206cc18386850b32432c86986590ade0d3622c8ff50366438409188df11ae12744ab96012b9e431c1fd96fc864b0c1c86981b30d0a166486584590096163c2cd8ff501d21a0c32c8e5f02160d448e7819921321eec77382cd206600cc9f4430783660c1c184c6810a4207f2183cff5057e196433e90dd018f05842cc90cb0ade031c166c1611fea397c0ab8151213200747b442bf81ce038406d90731dce3c6428b82cc818f3fd40d990e1038a235c46e8d61133e18c42f68fbd034e069485f8f19116a031c22e82bf21c6100c839430181d2119407142e389c63c6216fc6c117ed0b6e24e963a836706cc0d48fbd1fea3c6416d85351ed10b6e329950e83db426412281ed20650b3e81987bb239d0a861668081287e13a472f84dd054240cc12184e32196139c8708ff501ce0b7c16790c705b619640a7814b0b063e6216dd5db05b6436216fc0811fea039c27390e109d20a0c3ce97f70ee64a9c16d90d926360c0484c42db8cc6116c41e42cf81da139c9af82cf05ab07f434042cf81da4d7c32c82cd01023fd4073847309ce438427190cb0cfa0b3c0c981651f7a022c2148a43005a3e6409881b1289d0b3e5d9819e859b50fc72f82ca82ef397c07480e701b6434c8398f1902ee50fc165c29f054e1a620bbc0db1e3203a486984c321ba197c27390e08133047c84c81571cbe0ce49568099217e05dc46288d72c3a470406b80e901ce036c77390d320e63c64151809f05be0b543aa4099856e055c04c905506e608fc6ab88db2c3a036c0d58f1881330adca8482d7050602620ebc1d72a1250c48e48283056e026604c808085673fd484c8157006a226c46d81612c3a3e620f6d0991cbe08fc124824d20aa41cc0f690e285530aa433d90d308ce116487190cb0b22575a154c1670bc217a42c8885121961174871401b806e11d47fa829b1cbe011c15982a921a646640b286590cee179486e883105963ef408684090262426419c801a8597052c023803713c2538477382390486022c079907285530acc86984751fea052c023803705360aa4aaf95d70cee438c86e824700ed0aa67b481e305510ace0f184751fea0a6c33d91992abe3da4154d099255a512c8a5429b81d2036c86984e71e310a5e22d846121961014863428f81d21164af9427d873610941af4273893a4d02137ccbd0c32322a109c79d2489083e12580e704dd07b6a1e802d05b5079e07a84bf080a12f427084d905421d420eac825105a17920c5c649280905beac584fd0af210ea0aac25f072d048e07495d2824311e4a1a411996ae1c0c1cf885e819f194c22886112d5608a2053c0e92af901de07494be80b3062c23f40158d36005403b80590c860faa02cc01500ee14642458c97014e1dc429d869b178e1a2c43180cf10d605f439186c904fa039408c97ab082201641f2822b036e251c33f819b063e1fa42e3811f0ad625d47b6894882331a6c00a8077019e039424585190232131c02c83e5045606dc0be819f0142062cb684119802a01dc06787710a3245140cc8119128e033c00a807709161dc434d80e510d61b2413e872302fa1f843f487f5066a0ef423f848d0b8e110427781b90eae19043de8085028e4b0400a80770a321a6c067886b0d92323c154879d093a1c948108bd91e92143c4af4119819e005403b869b01ca21ac3648c8f055205f41f281190fc21fa419a83bd08fe06f422684410eae19043de81212ebe31ec171903f0c5232c2090c0850d364b043924119928e033a072c86b0d9209f413f817d0a321e343b8865305c20f942918059066a050c8a28d6d1215033e00a807701ca1a6c06785c881cb2f6461f801500ee1a6c0678b4904ce3ba2067c0bd062a083c1fc40a78c2a336203bc0a700ee323c61f40a79692029c067945d19e9033e0678bd916921dac053869b192e005424e8cf517161e040728cf1294e52ac93540e58ed633d43c0826503de039447e890513ae0a5c48a86dd1df6085416540e58a76218c0728c12814f01dc61f886b17b2325c29d869b178e005434588630e3e033c67a8b4918260c840538cf124d636ccb7640a790d61c7c5a4853b0d16218c05386dd0f2226b4a7286111961029e3cd853b0d16) (ReplayFast.packedGroup 6 0x3ca468f9880830244070803300d6003c7cc810521b2052c0238c7914f654a4a958e312b0207142b885b30082235ca7090c711a2127c209817302e2221c2fb8267064e085c0f288e280d7003c7cc90d9029619a463c855926c2431c02081032839010686c800f1f3215bc2bc801d219500b600d90d9003e3fd4016819521ba19a40c98ee701c2003c7cc814b038a05fc0d688d91bfe0b6c78c402d832a3fd405386590036007c0078f9902961a1c2738f19038a235c6b081932b823b9a00dc0e3218e11d400f806b0cee437433d90d31fea029c32c8165001e3e640a58e5f00da3ef4ae681c50ade236c2f289251062010400d95d7109a42640f6874d06720e6200dcff502ca01ac00f867b21a619dc86e80e3218e010423a80a70cb2003c7cc95cd0ade17940a581c511ba011c72f90e308ce2254819811715ba30f4016801b0261010623a80a70cb2003c7cc95cd0ade1794418814b008e21240ea884b21c601040f6807680db038c8638475003e01ac33d90d31fea029c33b8165001e3e640a580471cbe064c08686071dce077c019833901f610242f2909903da20c400d884903aa52b487191a108ce415444c892900d9006e23a81650bca041c0078f991cbe1d7c3dd941b2066432c22c801a81f7007c33d90d30cee43740c98ee7094a3fd405386590ade04f2071c01f00d619ec869867721ba3fd432c84a108be003cba58f9880d705940078f991fea052c03580e3032a06647de8ee701c238c40e2856f11b246640908d53218e30bc86940e380d631e49b08165003e003c7cc8ff50296011c72f90dd01c6434c07480fb0fbe1f9c2c585e123321154237847d218e432c871885500720ff425081172066091c99589c881f701ac63c93611cbe03ec84c869710960d4207dc0e321a643740358165001e3e647fa814b008e03ec2f0919908de11f486390cb21c600e4250824d051d03ee7fa80e321a603a486e806b001e3e642b795cd1f7a064c77384a5027901ae7fa806b21ba19ac86980e3803e059423c86530bc101ae7fa80f102ca007c0078f990296011c72f8021219601ac2f091990bbe048422a847d218e434c8718039016240cc08b9807213101ae7fa800f1f3206547de814b0ade507446381991aa63b9c0488a2111a612742f58624803f3fd40078f9921c2007c32c86650cbe198c86990dd21b211e40ca81650bc23ef42b7941d0332231c7738d531442127455a401f801e3fd487080e300d6397c63c983319aa03ec86e81130ade007c8b28dff093a614c09e80d701d2036c0bb82e321a505de38588271efa16b43a6854705de0b8209ec00f1f32052c0e295cd28423ef40c98ee6822703ec86e8165001e3e640a585e12332115423c90c72b5a434a07dc00f1f32052c02381951f7a0664773803301c238c40e28a432b0215bc46d88dd219603ec09e889a81c73fd4053806b02ca003c7cc90e10296071446b88d9118a354c071856f0b02432c0899581026e3ef40058195032643743418ee72b52329c863411380d6038c2b790e1001e3e642c090cb02263fd40a580a7038a237402380fb29c204f60b2800f1f32011c72f805500de438c1268895213240cc08bc69728e1044e0b280390066431c7738ca703321a0a07dc16500de438c2318467218e329c869406f801e3e64aeb91bd00dd038e0078f991fea052c05381c511b6249446c8d5311ae231403581651cbe573409e95251f7a03ec001800b002206540c990dd0d063b9cad484792842431c24e96fd02622e54b53833901c610242f2909903da20c41cc40e3893a5754865979f0d365bf401788d911d6236c00785ad0ba620b413780e328a607d4871959f2065038e11c821b04664152035c74f001e3b5486c8ff521c2003c7cc814b0602040c869856d283a002c7de8195032643747738c8d01c22364a1080e31aa612742538469052e02ac86390e32ac2208c13c400f836601ac089800f022e1a1463c4117801e06cc184811300d631e2007c11300d6003c7fa950f203a3da48dc8fbc8227003c7fa81b302264382035c00f1fea06cc870806b0227199432f866321a6437486c8161024101ae0078ff500d643640b08113231a49bc2f0937708ea11e423e90cb218e434c871804b007240740a282cd1f7a00ac508857d0496090478c907305b24152089c06b21b23fd4053811300b611bc0b0800f1fea397ca87901d028a19047b48fbd005a009408a81170d26075477d8a93235e522c00b83672559044e7fa80a700d643640b0800f2196012c08990d308b2543c80e8145059a3da47de802d038a237c01a857d11ae237424e94e11e32255c4b896fd0472144486383fd094610e477386e927ee11f4871411380d6436433e806b21b2003ca87901d033d029e07482bf21a501ae0d985af0e9e3fd40ac85af001e06cc870983314f6543c7b497bf0ab6437400e90cb08b615cc24d8989131e255c4b8843d086e0feca14806b21a500768f191492836543477d400f814e431c00790d3036643847fa801d21b2198c074856f08c20c1c071400f803a43647fa81590ade0c1c0d990e10cc6029c863846118d6263446d800f2196138c9b98f18814f003c865859d0b4206cc8708ff5003a436433183070ade397c053849d018e434c25f84bb0342068c0898c7926c20d4436640c782b203a42e598331ea1))))) (q (q (q (ReplayFast.packedGroup 6 0x31cb0f983e805302641f983df00d60c6c18c80b1011a0c2c18a80e3036e1934312830d15121dc428c86c9091624d4115802908a503c64d78f1281c70264035831b063202c4046830b062a03c408980c786360c641f9878d29964bb40458165018e44dc28c8c3d307e1892063d4cb07be0c543c7834f018e038a089c80b0e5903c604c83f307be0c5418d83190162132400740e395123c5a063c78d061a0c2c18a831b01c64aac06384cb016e48fc1f28de50501031e3c683150956621a035c31b0132031c1f9806b03be03c431b819f0eee06bc95f40f186360c540b296d101e24f8a035c09906360c6406380b1011a0c3418a810701f605948cc82bb0fd601ac84880f10d6630f43af8749295a596c0d08777045503ee83687111a2903c63b88319057601ac23a96e71591038e974919d004e2a2405f40c786360c6404c80b1011a0282058c2bd08e220bc42d409986320c6c04c80b1057a11c416040b181320c6c0ce83a707da023418a80c70162038ca6380bf287e00940a281b881c71c6c289830d0d91031e0ce871b0a261d241d3839f061a04c434b802b004a043436480a10c4a193410c40b183460c6c0ce871b0132144c18686c90c4a029e0bf819a81330c6c28f819c811b0c3418c831506361e143a088270e1602340ce83a70e361bacb4880990f661ebc297846d0f6e063c57f91cf1e6a066a04cc82706360c64385808d074e1bac3f0830b033a11248ce871b2d220fb496b83150e824b543c2856f0a2645640f08099014e2e9409492e30b9201b41d68de8814f20c45a9828b216e3fac85c902f20a642f40ac80e9006e091c0249612813316a4221817902f600c2046c31b06321c2c42d85d50ca60504963406f99ce0054661406d96262f841e48b9080d7100c323885a80bf0da467640419e8a3d72016c35d1e064444104831c80433d1c58b401f8b3e31ca00ec7810efa2dfa00dc0bd05561b1c0c084730585003e0078f9900363da40a480fd003e436400e8ff5014e03c414d8ed50206549200ec01f003a4b8c0108f19003e43640078f9900363da4020802d09aa432a016c01d003e436426f802c8083007400f90d900363da40078f990b6e16f4a124021803e436400e8021005b43843318ff48043007400f84e725c5007600f90d9001e3e6400d8f6901fa052401a8e5d1cb20074010855f0aa600b4865845b008222f4464898d2cae0494a2485cd0642375c67c8389048e4a6a020c01b1ed2003c7cc814911b607147fa402d803a006c00f80212f7e43647b4855b21ba575425d90d3093a3fd431180c68043003c7cc801b284a3da200ecff5003a003c7cc801b11023da200ec01f21b2003c7cc8579219615bc00d97bf0b6a008400e8cd48043007c86c800f1f3215e4865801b1ed25efc2ad93392ba9007e0078f9900363da407e81491cba396400f86591fea029c0109579038a235c46c88c5117627acaab8c630ade14e440283210706539484c890f2bae0d1c12390e28043007c7fa80a70cb2003c7cc801b1ed203f40a48035008e0714a7088d70042231486989eb0cf619f487090dd0b0258dc86587f9218d008600f8ff5014e19640078f9900363da40a4845908ce432c87181c511ae23144f595570ade01ba00fc01f21a6003c7cc801b1ed20084044845508ea11bc23e804113d615bc2ef802d003e3fd487190cb218e434c0078f9900363da40a48035008e017c82a89c12066091c0588f2c80bf00d402382411e6d0106869801b1ed2231446b802d26fe3fd2016c0e91fe9008600f90d3001e3e6400d8f6902923fd4074802d1f7a008486e8afb11ae23144f5856f00d500860168fbd003e434c7fa80e9032e3b9c02f8041003e434c0078f9900363da407e8149006a011c0b3955f0e2a0aa4010856f21c6432c09c88cb248e1fdc11c824b1e324c14839405f803e434c0078f9900363da40a490e10cca048c45788d71e3223140d589eb2aae42fc2b7836f00bd00b67fa801b1ed2007c86980e9001e3e6407e8149005a15bc88b8138805b3fd400f90d301d2003c7cc955f1996003c7cc8ff500363da486980e9213252dc85f837320aa4cb419c81d72559007e0078f9900363da40a4801f1f7a00b47fa819b09860a84b3c8f1880bf557c84c402d803e006c0cf401f803e15bc00d8f69001e3e647fa942500be00b47738197097e43742b090c6805b003c7cc801b1ed203f4016405f803e15bc0078f9900363da407e81490272231446b8ff500be4e04773405f832e017c86e401f803e3fd414d847900d7557c020d099001e3e6400d8f6901fa4c94b0e92ad0132235c462955706e650c482a401f803e065c77390e10082432cb1390c7032e3b9c7fa80e108f2006c7b4800f1f32397c09085df24de557c418909900d6438c037808d2e92532c270808106724ab43a287e5104501ae84c801b1ed2003c7cc804708c6093415940419fea003c7cc801b1ed203f42c0802daa4a231446b9380803f43840078f9921ba00b48658581003d00b686e801b1ed2003c7cc8ff50346197c016888101b60b8a016c01b1ed21584b1790c6803f43847fa865f1941006e00f800f1f323fd400d90d9005a3ef40208659014e57342bc90cb0f32137c34340419fea007c313801b005a3ef403590dd03323b9c02090d925c6003c7cc806d0af2137c865406d81c2) (q (ReplayFast.packedGroup 6 0x43f40d48f9c85830c14007425d910633da016c79d05061d9c04083f3001e4b941ef830517ae34e412e802d036a069c0a282c10e9e0d5c257850103c20684a1584ff0ef61ea44e98901181e2e1c4f2826512050b0612e800f05061e741f983df060a2f5c972808319aa17a4396865b2d2a03dcb1584c3098212ec24e81fb0726287cb408c1102b20a44820402d8102097400782830f3a0fcc1ef830517ae20e4972808311060b0466a85e91d5a00b41c9872d00a64c040d78ba513de041442092852d4626ba1c9d69501ee127418e8c110472553c0e188db124a0e647898d671dc500b6079802d032606640dd86530e1d0b06040825d001e1e741f983df060a2f5c41c83d10cb20b04079802d0326190c0dd42c1857e0b049428c0e8583071caa0954f11b61bec4928399072608fc4d78f8d1db228cc8b842bf9fd23c4c7718281aa82359a12ec00f05061e741f983df060a2f5c69c92e50106220c0db81ab036203bc98281fb04ae0974a5687ef0a5a0a0416085e505aa0afc66a86250e5a130434c4305879230ea03cc07906090d6e301835b26861ae220ec02907c603545ee87090d55104e01495be881314e4624440187c62cb2113c2c5044e09ea1fed8510ab90346c2a985701a10feea87836103020584baf43eb8fa6336207ac0f508f206721f0c6fd062a39da1eec1650c8d0f6e0228dc687b311f40b3808a877b194c32d43b9986e0c9c60543ad90d219243de439790d221fa1bac0e928a90dc61b88bd683a72f5c1b792b303a50dc61b7888303a50dbe5cc886d17ae3d9c0e9cb9b17260ca45d4418d99da4d5c61a4031889a00c2061c80f03a5013e02780c30cc60632028c6150b6218a4028436dab46625458643679302260c4ca8a0313b61cdc55343658eda10b21b1c04b008e16221accf111e0e0cf478a435182c21d5a0eac539100207520fac81703e90aa6432868d102e340c7df89e3055108767498a070a7e20643bf862b100a185497b88a481271e1c13281ef0ed61a2c430832110360f6443d8bef140a280c50489bd0fae272c48d883b23021e448ad840115a2150c231841d129e024c10e889e869b0f548a7915f13510d1e430914726f22522116d0b31f7217b485840d1b0da5354116844e816705ec06880b283c7078c238432b854626aa192c36b19e907ee04582b303f50c2619187ff13c50c1e3c086a286033d643bc80bd0a4e233c37142fd88ca595a177cd390a610bae6ef81f085d30a8c12b942b135612ac34a87b3097e5a1a171c4c5096a02f4358831c85430a7c15382a30f6a11ec8b98c21236a0a8216dc31d0d9250fa118c2312a1d0b660a88bcf2aad030e0618fda859f18543fe880f0c56045c29d8d93063e21141c0836112ea5cca166c0c91801006629c80188583034c38341fb865e07ea13dc1430f3619e417585990b4209ec1a14181830224fa14dc5d30e9d07663b6915080770b0401d82b1252a0b3415882c103b23fbc19685ab00764a544358a7b0e5a0a6ca3c42c183b2588401d832d05623fbc2d587bf2c2a041c43582c106c2575c2c987c50d490b060b2966f02ca06542f285930d050766160812f05b20fcc160832d06be00ec158810703b216ac0d58233059d0b6618d803b05820ac419686fd0c160fb4289939108fa0b3e0ca8687059b199c53d42c1865a041c1b083650c160e740ecc71303b10afe34080a085670e741cd808a85631494196827d0fe60e740978d4084bb09747a0423d849608f483441d38a7618ac30a884513da25d43fe81d30652364c93481170ace0934191832b29010aa649785f307710a868fe888525450a0606a80d305010a6e3c684b2852f05f40d0428fa07a0d147bb428582c65c4213cc77108ea11f4266426f99b252a4636426d803e1864123c5c507d108ce0b282bb08fa0c64323831b21220bf2115c3e7245101d603a8ff91fee3ff210cc2c507dd085e9c383ca83fb184c0fe802907f107f63c283a7074a07f424b95d7252907f61d3849710ad078e33b967b0b5e13d40f1861f03fa330c64b8c6d250e15ec67341fd8c3e078c33e86770bb617742d784f50f0a15ec10b93ff0b9e1b7438481fd0c76086464541fd8dba1c2431d81fd04334df43c189852c2a202210bcc9d189a31bc9438ca483c7085c33e86770c26176c2ee85af09ea1e1430f857b05d2078c64e8ca5189a31bc594853b0d16200420d886f00321da42b186dd03de25ec2898baf12ce29bc9e6828518462fcc148888883c7218430985af0c5e4ffc40c8c73189e32ec5978d0d10de006418f86dd03c607bc3df8749176e27a421f835e842f19dcb3d867d0c26176c2ee85af09ea1e1464b8c6d196214e42bd8ce710de1b742e741fd997a336c9438c6083eb1b7c8cd41ed8b622064315918b103a260439b869083cb0bd417b924683c319f40fe41d78c020862035d4c12f521efa01dd191005300ec0358028818f03f459f40b18fc2331a04cd127199d02361b881eb259a2fd2035c31b06320264058806b011a031a0eac8651459052606d8880824f052409341b381ce02020d2c02f0b8d063e33288ae83031fbc3ee41778ff63202075c0eb29c505c643683e0827b1af4867413990c20d62092c53b1dc9045e4319122822709b431940fb85622302071c4f53159031e18a831901f60c6c0638625247e04bc2ea40c78c9a) (ReplayFast.packedGroup 6 0x64c0cb8f5b216250e409382b50cbe4d8484f902d03ce1a0a04bc0db0386235c46285812d46002ca92401780ee0fb47f48fb9002e3e540d88f1301b6025c08196a327ea55ac4598d610216543c4a288d706ae15bc0e390a10cb23514b14909e82070fb47dc80171f2a06c47898fe92cfe42b200bc3ed1f723fa40a58017036e59e4789401787da3fa40a581331f7201dc1f183df01623b8c72290b30376040c08488d7118a50742b785812142138c27884eb214e1ee4332814f1356005c9e2410987da02c47718e451fd2071c091865f214e42c426184ab1535040e8598fe9029642b43a791950cc615dc08140b187da3fa407080a9001e0f9c1ef83e300ee04240a381c7214e235c46c8d611aa602c41418291205a095c0ac81a5002e053c5fd41a585060fb43ce83b3057d05660d894171e25051e1f683e3001e3fa40708109038e23646a980b1052240b412b828307be03dc0a7831c821301dc1f183ed1fd2038408490a702b20c640d281472165069632c865f0cc642c4856828d0fb23d6cab58f9504c21bfa0acc0f70cb2051c859865f0cc642c4856828d08f253b4ab5849d1eaa0a0c97285e8828f06dc0d781b51e263ee4aa0967882133fa423f81b7036a0a04789407787da3fa41f1800f005201dc77180e10212071c0e1814702b255acaa090ad2a1e069c2cd81b5044611fc30790a682133fa477180e111ae23646b08d5301620a0c14892e5010640b412b93052b823c4a058d54b01563ee404781ab1e2501de01483ed1fd20f8c1ef800f054240b401b82890472097c128830f0162216c61e90b520a209f402481090992174c4d38937034a3d6c0c981992a1e08b485895410cf601dc85341a5838e236445d8345238e0ad47dc81a71f2904260078289061e0f7c1f6825f016209f403683e70b92206c11c808907c600a4150902d1fd20bc432c81eb052604240cb8199183e3ee40d28f5b2662429a084cfe9021242c4280865f0046096a144c3e3005203cc4d58283057a07ac14442bd857a190c3a7428980520f8c4d5828307da0a848168fe9038e23644758289067220e49f090508543095c195428987da3fa41f183df001e0f9c26480bd054640b41448f5b068a471c5cb8b4b177a585c5c7428983260664858827f8c1a37fa0f5c3ed1fd207ac853810901d211fc0cb81b7036a3ee478983751f2907ae32c802907da39141f181eb04eb0fb442d82a1101507ae079847929da307c05e9175293242c20d2c19b033e3dfc4af8c1f2ad63d24074866508ce070c59388dd036e002479c88951e9504ae3ae87530e9612fc0954191a4924e1441b8e97054e0a7c2764177a4de08d2089c6df199102be13a9542811b0f7c01483f480fb0f04309967102fa21ac4a3926507be01e43f0831f0fd20ccc19a92210cfe1d4c13f8191034a12241608a7b0c4a177c28c811302ee07acb2480750f7a01f404682890c5214fc05741eba4ca05dc0c88947063e189c144853f03d602be057806e851305dc656828900de045c637440f8256430a160c17d07820f7c4a387e9066619fc910827f091259c40d281910eba0cd43fa831f0fc201e493282c12c9206e4277840f25a648843a986130c4a31cc08984c70336047c64e8cc1259e6072160c17d07820f7c4a387e9066619fc910827f05821226b70814106865ef4249447fa16619947f443c18f32188c1e0447b903620645f94473896e5c02238d1390cc6450222bcfe9201251048084451a0ce0124859900f20ce3bcc0ab823f00661cf2227c78d0a3e1e9c396444d81aa4b92225d83d185511260a081bc888703dc7f9444198462ca41e48bae887f30d45e683c9167910f638593dc887733c46098b8b167630fa21cc62b24b107160ac81c5171a23720e4c1c914f510de4d08471204510b632b9294872b0e5423e80b088171e4c5e643598c4a077a0e9c51f1ba505ee0cd84c3033d054e0a9805f18120fa460283d702f5054e0a98c3482f75f24502890721aa0b1c132821f1625054e5b18b1709ca30ec04c8db517c104ee11f923280b71724064806c802f053c321813b25ca020c2f287ed2b1e16bc441863906b20f441f6919f001e016c00b80ef01a64c1412b81531a7207eca56870682a7074c2e4806d180a2df48fa8a0313623fec1828b44802f190c34184af276606ec00485970b1a112caea817b032e065400b91191d72054c03680f1250a5a8c0e3808f11b63bd477193751dd9016e0d8805b095d0d66321813b25ca020c2f2928301de48dc1f9414f80520c64216835914f60c6c3c686430ec21e9c0a74359885a0c6c014878d0f3a0fb421b92950c861694c2c87a7310e5844045814702ca0d3c0cd84f726a613ec31d8eb902f62a7c20587010db6530c1b8895f1e92070c46b88d911ba358445d89710a22117c1ac96a32b82002c7708b9d2ab23b0a21bc02914f510b6014852114f50dd6b0e837511ad109628a923483ab1a2c0ea44238f264a321cdc36721990e4e01488070d661c4496b89a308ea2154299819c858321ac4a387e10fd21ef41f941a98c5618b464e418f8fa21f34908402d968a00b41798b86805b0a0c01681a9031e1e74040923724ca01fa0d4c3ed0101063e141802d11060f4c00782c117ae0e6c1ce879d0102020c91b920f260a03dc7ff90f32d663bac78e835511723dbc0cd818f18c6))) (q (ReplayFast.packedGroup 6 0x118c82f905b097e5662086c83106e655fc34d86f32cca3eba084c083065a06c49be810906e655fc3798fae821320c483486f709c904060ab81c311ba091401b92492896012400481b11f1903161f697ee80ef0b74004803d002e0044122803702ae0fb41ae924908aa04bc162403d818a0b7400b800f00220cf400283e707da0f7c01e8839078e1724014836e807b03140d882dd03560384074801700220914007833d000a01dcb1581011dea3b1c76c8ec906e600f203bc1571f4a3f0403b905e82030314002943f05ba45d404e81b707be03a406b8017001e004419e83e707da0bc4a0484e32c56583428b84e90a2a146435b86d7089a0404b96835f03f61fd49aa41018b9201b449b84c906da206c315888f00462f22062c0db002e003c008833d000a0fb486b93d71a760f8cb158f2b02063c2c0628efd01e2381ca238ef9119a064c20c8efe818b001469d83e30206069c08080c4820750ac12882d30d2a26aa080c15d002503160da8f29034e3bfc00283e32c560f7ca158d3b001e0314009819902223c9c2f68936818b00141f6972d295a0d745a6818107ce0bc40cc8f5706ae08ccb2c8152807b10c4a2388cc802705ec0cf84ab03c2020c60f400d91d6354c19e8291001a02aa008c013202e005cab98157000a003c1f683df00223e2c1b9806d06720d74084838f032606ac492954f2b35004600b81570021004e1ef82d707da20e410a8013002e055c002800f07ce0f4417885c900da206c01e8029012e016c5b187872f9209948e94097860a2f5a01ec251042a0bc41e389ab063a3c2476b80f7011e0a1c81d80c519464572009c005001e0f9c1f680130756025c12882d724064ba402d802b168a00a408183c713563d2caa78bb10079025e80b801702ae0014589837300223e2a009c005002e0fb404b901716260dcc7c58157034e06c47d996790025025e1f6825105ae480c10a801702ae001400783e707a22c4c974802b02023d2c081810d290606ac04b8012821b0efc5854103805225da080c33f042e2c1458880fd020221d440d86ae800b0f7c002409781b6025a009c00f1e120cf41e5893b11da004c9f081cf15523c2a058c00f1f9e0cf41e5893b11da004c9f081cf15523f4204bc19303863a1c01e4013867a09140f84011834e06c47d996791e110016181830f0506005c00783ed002600147c48fcf029a0cf41228097071e248449188c511d607c40088d98812f4a1490180b0807b3c245b08ed6800b00f400b8157002600140d5800906260c0c1878283001e0f9c1f681af012e00dc19e82450206480c09380f1025e036cac8808a8207005c00781030245025e0ab8f8b1e12411406d80972c3a40e446b810d202e0dcc176410d821a480c11a86cb2da2216c0ca8f56807b004c00281ab0506005c00783ed06ba00f40818f8b1e123f147a5403d82ae00f419e8245071e248449188c511d607c400894811b323cc201ecf8b1e123d2c06d82d88027069c002c31306060c3c14183ed00260ce4b96835f295a480c1ae87f5025e022c01e8145036206d40028fb11f9e3f4478293e111d23584b4190070fb211b42d1400587ce0c0c009803d036200241f6972d06ba04bc0a2856f036a0d7c187831301160e5422a8017240655cc0ab8131249200e401b8005206e3ecc784815f27ce40e2098d54f27ae06643ec8f56807b0c0c009801707da0c3c901957306720a0c01e8f891f9e4a140a68126807b0c3c189801307da0d74097808b08aa0c0c00b92032ae60d7c3f783390506055c0848037024e00f40248373108e4e1439e8fa51d8e036c153829f0d3203c201ec0170506004c19c83ed061e0c0c901957307ce055c084812706260d74097808b08aa3e3401e8ed9053e0d741af89cf025e066404586e720ca0e541368c1518920ca46344127871e248449188c511d607c49f080111b323e32084c1572ae63e2c7d9901700ef0dcc304843080270c0c1878283002e003c1f6801300ee02c40ab81031bea3e2c7d98047020a0dcc80b82d3155208d4017802b0d7a042419f83831e9604c4b6889cf010e41042149037007211840b793850e7a40e481d8ed7054e1cd2084c3ed155200ac017830f060608d41698105062a0c4c00b800f06e2273c41882bd2daa10bc81b80390212018486f932d2c3a1b2c3868f4b11ae40e40b288c52b164102084c105008e055c1cc81cb124224947a588c511b604c4b689525038e523c922904116ee16dc0c88f088207005c0ab831506260c0c1878283001e0fb419e824506e220c415e83991246249447588db03e24f848e081c3039e036c0748aa920be3b640788e1504ea0b8ca7640b1801e3e247e79285029a0cf41228aa906e2073c41882ea80ef005c1f681b1239e01dc7d88fcf1e7a0b9c27981cf23923f4203bc00f02ae040c19e824506e220c41cc8923117623ac05881f1039e2aa2009c017001e01dc0d891cf0026048c081cfb31e12134c7a54077801e005c08481231bea3e2c7d980770206482c0748ed7059640ea091c33d172104267c48fb11f9e0534082833d048a5724418837082073e2c6658fb2816307c49f080112ab23d32009cf3d1f62004c7e740779f9e3e2c78492c91f65005e1f68fe9001e02c47718077002e06ac0d781a71e2642ccaa08f9501b6070c46c88bb012e42848598e451fd2) (q (ReplayFast.packedGroup 6 0x3e240d59305036e3e047d68d4f1e6205947d3874f0cc604bc264402787c650c4002401387c60014a188017004e08fc126806100260f8c008800520d23b64b15905f006e3c2cb0e808f11b2354cae880ad04e6416a01bc017004e08fc1f1824d20d258ac82f806900260044002825707da03bc18e81b707be1144332814e804f004c1f18011002e43bc0028257001e009c9728083063a4c1406b803d2c3a236c4928037071d00f6877837328623b646b38f0a804f004c02383e30022005c877800504ae003c18d802706e650c476c803301c2587439e88d908aa22ec04591fb1e9a0594830846508d2417cb159068804f004c008801721de009c86b803d170a0e3a01ec00f006f0ce40624027800a005c00781ab004e0e3c19c9669290601b2013c921124a231446d841923823b22009c3e30022005c877800504ae003c1f6800d004e03bc0d5831d1f62041400983df1b3201b411088cc802708fc00991bb1fa1009e0028017004e08fca188fd0804f3b4401990d7004e401c782808f008e001400b800f018e3cf401b9011007a116422f900520061014a1e403d8066225cac38d530672574497d9002806f401c7688f05011e435c0198005002e0fb436e846726ea4734ac388a7261e0ce4b0295d1046659a424e900301063de2013c047000a095c00b800f07da03dcb15831d202209340638f3d046640249878469239900461f18037000a005c00783ed05420044013803d286203c40298e7900c5014e06d802900a60dcc82f961d11b2236c45d91fb1e9a08cc94a90610cda2adc66a838905f9014e00490ef1f1a3e9411f805d00a619ac1198fab1e62065c19f932d1f0101767d2876f28e63e7c356922a807b00141508011004e00a401b8017001e00f477e8d8301b6018ca35824f1f1a08fc02e923306720cfc3958f310466268453d405d9f4a014c33582331f563cc40cb833f01fe5202008c2a1036e50fc00883df0a323acc0a7403d800a0a8401b8017004e00f404f819300ba58ac031960d0fb6600202ed0ef27ae0b64b0e949b1df100f6150805d00c64f5c665803d05b208cc799403da7ae332c7e082a10f3a00f419c8fc3174a1cac24e81c480c758ac174405d9a764b246cf403da7ae51ac665824f1f6a2e9409d402780520fb49588c5f278e08cc013904b134206640978a7b0e42199a01bc01721de00141f68dcf1f1200341f182a1002200f4782803703263ec40828d99119a24a402e92b123760ce47e8823f071d017600b8d99119600141f680132b924c3c356962b200607cc8034037800a0a8400b800f07da00da01ecdcf000a005c00783ed0542004411980379e7a444407e8b3f0027093411f90111fa21c04127401181e6095c16d809d07be1b0a006d3952509001600b800f07ce0fb400280111b9e3f3c19e8245007a018c033800d1da201dc79e803700263e2407e9481250a094416b92e905a608d408189ab004e1e24803847308be400a01bc01107da0f9c00b803d00c6019c0068ed100ba003c7e7833d006e373c804845708ca118422d90072006401409584050d521cd2009c01700220fb403b83e7000a00f40318067001a3b4407984551b9e05840d382c50116004c12f900708ce404203bc01107da0f9c00b8005007a018c033800d1da203cc22a8dcf016201dc942825105ae4ba4169823502063f344d580270f12401c0b28473200101de002800f00ee03161ef806c80ef00441f683e7002e00f40318067001a3b44079845506be0cbc55480b1250a01dc097825f011502c600883ed07ce005c01e806300ce003476880f300ba11540078fcf067a00dca87815d0116097c808845708ba1664802400d9f9e0914007833d05220034491838f073220c405883ab01920fa201ec017001e00447e7833d07da00f41af832f15523f440629285034e06c47d880df1da2435c14897591239037e01e83ed295a003c00b800500223f3c1ae835f065e2aa40629285036a0f8c0d38fb103623c1406f8b4d2022543c7e8832d07ce042418c810d0b324014a8386c100bd043698782d519aa066432d410981e600f41f6800500220d741af832f1552031494281b507c606c40ae950f1356074c04540df82ba097c2019007090a037cb4188b1116e00344b98ed10a2204063ce89aa818b00441f6803d06be0cbc5548fd100921fd41ae972d002e3f3c122800f067a00dc0028b13025e0a4476880f300ee097c2018e0102aa022c803935508fa3c1480480df13ed01de008800f07da00141af835d1f9e2c4c1488ed103263ec40cc900d0dce04bc1978aa91fa252b400b8245067a40445a68077071e0e44877930f036206d40c082330b320f8c80789ab200a541c2f682de80ef248449188f311d60894607403d802e003c0088fcf067a00145878017001e00447e7833d07ce2f645c8881b05223b44079800507a20f7c1f18b99169e5fd47b38a050052241c972825b010626acba98fcd04be10fc20596da8023005c0078011067a01dc01e824502ae070c46d8925073220c41ef837080ef00f4008801707da0d7c1ae832f155201dc0808455025e0aea03bc3ed06be0cbc554803d002e0044122800f067a055c00280c500ee020c0e188d911b623ac0068925071e0e64418810102120444abf810d0d361bcc0d396651f9259e479541119db226ac12f906908ce) (ReplayFast.packedGroup 6 0x48ea778010822b125c0084111ad760042086d5bf0021042e18b8010821349ec0084103a572004207fc30d002103de388801081e71c2400840f18f620042075c78d002103a63c4801081cb1dbc00840e38e36004206fc5250021036e28f801081b3148400840d78f7e0042069c2e52235031e3ff8b4e8187030c046c08d0785031600583df07e9030e0be83c310d6002c1ef9391231e01f40c29221033e0a5c1f7874b0ea61d742078cd72bf101fe8be978507e601fc91b83f480b70eac02d40b182c60e5a055c76303e9029e2df82ce813f18540f640598ca6016204ec00b1b0d025e3b28306811f11e413c40798c0a075a03bc63f053501a64348dfe80cf1dfc90d8a05138a241c1648731058e030415b879d2f3a04f2031c4830f0e21e450089950bee1f443e681d880c3002c382405d86b63b3202cc6110451015e3ba820107f9014e0ce802a8083194c075403d800a4642015c02b07f100a640c8f3a8023014c1f38cf5181601041e883e317061e1c90b8a03123628144df8a01078630dc0148cbf03a205b401e8cd11576266c1928cf310360ee4008856f19222ee429d85f70e76121cb60880119be0ab4674821f256a09544ff837f08ba015c0af405380a633cc1e18c37007a33440148cbf0022324432880c319e9014e2ff8bd31c8233d41e1803d19a200a465f8c0b2bca2fbc648403d802218f401e4041805201041a4888319e90106313803d8a0a33d4008829b19e60f0c1b54029a5b2004660583c31956220c67a8c3707aa0044632802919a259b465f8325007a281450189bf130618b4679882115d22bb464892252316075409a843319be350c9a78b8319d2087c32292b5086a27fc06e968c807b33d4668862d24ba30da014c01118ca220c61b8cf5077232ac648802907aa5dec01e9651197d00f6bbd984f197e13e45c1403383aa280a014c62f2ef632fa008c883064a33cc67a8cab002233444108c370c3a32fc31780291406260c29f8865077200cc66f933f192233a411d8bd3006f464400285fe8067280c61b81d5192100a68b198128023220c67a8cab093a0c946798c370772004464888210c5a0f5443b8a071126280c4c1891b140a26fc5748aed0b620754912918b26ce19bc66f8135086603a422c934f19d249cc983821b06f100468ba8bb88017220c005400d85de41b2005c029001a0044311800b0bbe146453d800502520044014807d06160262015c00507e5009e0ca8c7e8017003428c8029002201f43118a7b062a0c2c00286532bce0f9495f8eb3088a034c36482bb0d8611240ca868f00160dc4a9980990081005e6138b71126e32245db4013831a322a008c011001a0c541858029000a038c53d80170bbe1c3c433878b0a820fcc009800f0cce153c01381c9126e1ed41b881a305d20a3ca4c86150792306a00bc005001a00a40718a7b002e0fcc013c3190636004c1064017801a601400296230052038c53d80110616067c0b585c3048e02648d383e8802714a413c86668023003418a8029000a540c03c9785128e016407196690fc253fc072870e801b005c0088029001a29ec01386490025009e00b8029001a009a00bc017001a0c5400281bf037a50fc0d0819b0c4a057408592d90289005e0088029001a29ec0bf80138c4a00aa008c0110a3e0aea008c7af0f6600141f9800d062a0c6c043816307c218944348751014d003618c800d0022005a006c00507e60c6418d9295001a059c848874900261e6435240138e5200141f983150052408cc3980130465005e00b849680270c54009402b862a408c333865d0466004ea1f8012804f177c013870f0c9a1892013c02914f60c6c002822b07e6192c31286670a3e0f8200bc00507e60c540b18436802706b40d04011800a0abc1f9400d86320c6c00283d907e5002e7f680750012172402d8de900d9002604b8b44800b004c083800d0016069c00282a300220504161814304ae066c0d0835300121f642cd84750ba208c439987590c49004e0058005001a0a8c0d397f28023543c0cd400d801600141f6801102c2004c0c0800d0289004e005800504ae00443ec81b10b324be2008c00b036a1d3c0d383df000a003c008800909921cb48e7819b02f61caa004c00b036a1d3c0d8800907be001412b801707ce0fb419c8361025e543c9ce8f5714f60664221872d143e435c04584030066115422b8e7108e1004600581b5034e0f8c1ef80050fde1fa43fa811503b61eec0cd82a100c61cb40a7400d805659a2005c013000a004415183030506005c87783ed001a435c0058ed101b23c12005c2a30506587446b800b1d7a0bb41b98036801723646a988d7118a02ac005808f1b3250c4078400d8026001400882a30606095c00b800f03560034030802701c220dc76481b728623b641b98431018e231476288d707ba287c0e34027800a0044151800d28660a741528dcf0d32401a006c1ab0026001400882a306060a0c00b83ed004e00347688fb1020a552c93e8d98804f009c7648655006f50c476c4027ac3a23646a988d7118a02acaa6800b1b320dcca188fb48027001400882a30506005c8778f891d8e03840e188d91aa602acaa6808f1f0206ac77e4011802e004c0138f8d047e01247c480111d8e038401990ef000a095c00781c30e7a236422a88bb07be00dc6b38efc806f)))) (q (q (ReplayFast.packedGroup 6 0x40640f34135801e23dc264411b83aa2cd208ccb1306522d12085c53b0c5618544544109a2ea029a055c14b2f01010e64187630efe29d43d480ab0dba140464597ab0f26010a037c0c316c50146028810900de4b6432c862507790426441805101f601bc32c800f006e172401583a5104e10f4427942d01720c4c155835910d21514ab8805c80f31b74760405191060fa403c8109110632c4028817f1826208461f832700de196443280a707d6325c2d885391a1a339c0f0983f0c9a02645c581cb0fce152c0858cf108761c7435d83810dba17241fd803d0379042e223934f0e06046cb6a4079910601bc32c8cb100a20fa4085817f1826208461f832710ca029c1f58c970b6214e4306983f092a26ec68687df0fea01e4673947d241a21f4c13410b910632c4028817f00de19640f04109910632c4028817f00de30fc32c826903c22e2a028c0a700de220c6618051192d01be4418cd900de1e045c5984f02d6220c66c806f2ef6330c3be8cf10e72029c64b83e92136266465c811919cd01be4418cd900de220c053816b02f20fa461f8c13064e5dec6618077006e32c45ec88210c8607c47238c97013220144ce406f910633644418c3f18260c9c053977b1986120c4328765192e0fa429d803717b201bc402811919e2056c13485f481f7220c1f440a7814e220c63640f781b2035a072c0eb02c9038e0be886b2ce2251c64783df2c92520c3f087e9066a061491081bf02da03ec3a981610a45037600580eb028e042c0c8815f033a055205ad25d1406246c50289bf01920f5440d89d5043e09541bf89ff0c8a0de422e813501ba09240e793ea814f2f8c07280b5021200dc3bf8b9f014e485c5018a01123624b40718b672ce23054a5a985b1639029e05a80a718a6189cbbd829b189e18bc62640e397c6029c62980b5006e038c01583a5074e50b421640e9870200aa071c037173e039440d802b07024e9410a821f042d02d60538be301ca29ac4368c69082a323cb388b1d16ce1e1c05a8a2903ee0bcc1098a051406241c4e2891b13624cf43d480e324ca2e7a071c6f90dee0c843ff81cd07b502d643680110829029e5f180e5103621b40718c69082a323cb388b670f0e21d45028a03120e26fc4e289b101ee002c05a8b9f033e31240539269189e1b740c4815d2ed502d65f18875140626c448d881b0ffe02d4c509043070e03a436e8c4d2e164e9207bc1f7163a31a432c8b67304a0bcc4e88c610f52020410a8501000a050404192190bce04a2071c65917c603940718037189e03dc5cf410982a6314c0788109173d054e0d3812a821319640718c4f17c6039407bcbef1891039606183d51829038e10d800b01e22e7c07180e501ee06b2078c00b2321038e62d800b10d2038c06b816f02b21b7411081531639038e005822301c603c408480528447037c06d819d187a60fa110c5e30186305210dd2d9006e2e7c626822118c2086c6244221904a088c40387030442214a111cc531d26280c01b8b9f17c6218462d84091fe108862d78c53006e2e7c4308c49044231841118c4d0c5a206474985391406260c8ec843317c64d3c7f88c5a84472e7c624880518a61dfc96c8dff189e14ec31592f717c5088601b8b9f189220146298817043631345f18321022e4b64627421b902e1a3462988611d2614e45008e0917c5086622393cb0bc1085e77d8c608427206c4934211986232d461f41c790e649445664193807606b4072821082db1d5c3de814107dd05362ed884f10961b3c0ef41318b92003a089c6dd0da2424a079c0f3038e04c202fc113199900761e9802d19ee170c02f8af1181e00745c38c3b15ea36cca7889d5043e585c1348327140a280c36e86e92126064c0b68635120e246c36882c906fe4a245eb82f7029a0d044779302841b002c06b4201a12e2e1a0f1cfc103c6020205acbe3016a31820fec613084209ba0fdcc83183629245d341f587c608620e9c1d3039507ce3ad8bb483e35db43a741ed82fe1892024c049008e3e320f5cbcd0dbe2f120f3d51b01ad078e5ff80d6813f140459a8b210a062c743cb923529b22cbc3298433013e2ca20f0c0d50f361934693983f092a4804109854d028a06ea0edc12f0a4d00f6002803d0101076641286dd284d00f61ef83e307ce00f401b8c0883af14ec2de850900e100f61ef82f3162e00f41798b1307c600140649191005900f61f3803d07be0f8c00280810fe200b458c8b2305e60ca458941d5b0822ff20e9c02d18120bcc01041cf8c5a53c4501891b140a26fc40d89d5043e09543d0837f0af24b120e5d45d169107260198dbe838f137c06b40c5903216c41b39242814b0294c104011818a004203fc79d00fd0716227801080fb01f4008403b80760042005c00b002106de3ce923683630e4c00841af883a00420d6c9fd002106ae3ce82d4834f078c00841a583fa00420cfc2b10021023e047801080d701ac00841938f3a0dda0c8c88d0021001e0038010830313d4008406180c200420bdc5a7002105be7f7801082cb104c0084163921a00420b0c79d27a1057e2fc801082bb1f8c0084159ac2a00420aad1370021054e3d68010829f57d40084147ad7200420a1c79d29d905063ce92e481071e74041413daeba004209dd86f002104c6560801082576244008409d813a0042093d7030021) (q (ReplayFast.packedGroup 6 0xc9c02488010d16278c50193611b7e06ba026cbfd25b232844418c790092017c036805d04ce01341d583390992200c345853911123362036c04d1669017e4418a7b177603c463c92d900ba012466c8ca103922ff2026c06d009a29ec1cf81dd009231e496c805d0d3645d45aa80a700f2023c937822f03b2017a047c05d009a01b463c9175014e29ec03c86dd020e214c41280490d36017a03cc883009220a44d68cd9117e2ff2026c04d00db01b406e8a7a80db220c96c805d10ca01243458c7900f22004036861319b232845dd853910320c8c4a496a9014225d408f8b7280db012463c87631106012403c92d900ba33646508bbb00da2064c2d8c8916e901e6208841b2fe2029a036c88325b2017443280490d1633646508bbb103214e4191811d25bd01a6240800b02b204ec280807880bb29ec0468c2a80ab0e7c10486d1040a0d7438b812f01160b0c7b1404991063364664804900aa11dc368919714f621f436e8bfd16ea2754666405591062cd4024810719b22ff440d92651856112c614826719aa03c41cf877f0ece47dc4fd8a0502d6241c01e83ef05e2466c36e805507f606e4060933d01aa2dd202ad0870b2a17642eb80c1058a4cf45ba404d81e229ea024ca7b11063364024877f009a030c4418cd91856132408d404d910601341c08bbb17fa0c840248cd9191e616c615844b16ea108c6df8ccd1406087c438404d91062eec5fe832119b201243bf8ab7191e2d54615844b16ea34d46df8269140a280c48389bf1236108c666821f13aa09548f3928905a20bdc1c28f832c1501260728a7a800f05fc3268006808f037c0668162808b036c06f82b28073040c05340358c265cacad74033803e3e6c04c8fba801f003c1f940258056003e00781672bae009400795d7041a00cc00780ff109e212c0b395d708f2048415785e10102196408a81a50742094c12c913f222640343de874d00924fc4231956d2f0100ce425800f02ce11d42f0818103625e7a012d65d0419003e0b395d70066048400785df20560154ab180a70cee19640b3966327ba0ce401a950f203a05140cd80250662412c8d281e3238e546a01ac659006a06f400291a52a7602040f18b2501ce290c0694035832a065c01a90071f4a3dd441b93d2806b141c01a923d2446128c07e93251da100d68018f7327a63e7a007c8f7109e212c0b380330242003c33b8153006a03e4066819703764ecc1a84035800a03bc203400f873e0e94427884b02ce00cc09095d72abe11d400780350c4202f43bc807b0eb2043c26894fd081a017201ac84f109600cc31288690f7a00d40f680050c9a06f201ac3f502ce00cc090884b109e189443487bd2bae54ec02391a5073e02c4a8d8151006a557c22a83e3043205dc04092e73125003eaaf847508aa46341cf83a5109e212c0b380330242575c01c862510d202c43de800f2a3601140f684ad069e06f2022d53b01fa011c8d28151006a442c31288690bd6029ca3c8601185a180c02e8337017e54c4713873d09464cb4a0981e905f2406a007c033007218940fb80a702ce0e948c690910242220caeb82f1036e1e541cf800f0516172428195a50c4e12c201cd55f08ea059c1d2918d21220e7c427884b0066048430988832bae1884213803909ae1d64bb1887f033605ac007806d0b9205c449b9227259a277c5018c6f175e308c6d692cf1af900e6310839f0c26220c0cb8199097200e48d283f5001e546c61683d100da17240b8893703664cb49a3881b01460cec092403982ce0e948488b31036d00ce441803900660e7c47b8045009a557cab480bd02610136026877f00660e9401c81672bae01148c6955f011e424423a8479084e55a4b7381550cba02f4bb182f10c4e568c36c8a05138a56cc53a404d80660e7c01c83ab008a557c047847508f255a40aa80bd000a013400783d500d901161cf81530176077a019c0391106059caeb83810b5e177cb2e80550bca11d432793ab008a03ec01980ab019230040348b5881570844b74809880d3189c59b4033808a30ec656864f0072059c2f2965d08ea011407d8bf10efe575c9d585df11061a0c3138873048e303c0198ce2808b193c01c81672cba179423a8555065a182c0aa403982ce00e4b2e988f0bbd00e61cf803901ea077a01cc135073e0e94427884b02b6029caeb94f500d21a0c0a985db0072442cbcf96fd005e01143a38e972c9e129410580b92a6101169ae88f723dd00e6aeb91a5094e1284a9880ed1e4600e474b87bd0e9a54ec0a481e68073128479180450072469420b85612a363874188953b1d2202ac70f4069abae31e4aaf806908ea1d340a34135873e213c425815b1106059c002814d026a0c0c0ae90fb1bfe01a43a696a882bb030c5a9415b814e220caeb86590a06177c8c6955f0286212c427839f08aa1974313815b05e244ac05385030eca1f4c30d802310362fa20adc65d014e140c32c91a529ea4fec897861b1bfe01a41d6874d2a76083c0f34155abae53d488591a502ce127426780bb02aa196433585df24de3a5c425884f073e42443de874d223654ec46181e682ab02ecb9595d7007246940b3808f0c72054c02a85e508aa020406980e700960fd40da953b0296538411e82430496590482341538bb60672047d5d70bbe557c4259569011e02f45a68134828f) (ReplayFast.packedGroup 6 0x21c40b8c0680b3194c3c98ae100b1021e30a862b0012049408b8b9110020e7c00e8c0107de06fc2248775084e20449824085813601243d583b50f9e36b402b8653003a42ea03dc00d00661dfc004876500f6012403b8643004a1d3a03fc5eb27fe14ec637407b8906218431591a3211e2da460d8269031d00ce0618098806318ac5f0806f162e30c40498b98803b00244138005073e00f469c80bd0ef20e8caa1819b0a8e07ca006c00d001200cc1d383e330b60074b74802d001e392c0178825010a012431580b301aa1dfc1f780a105e2009c0b4906d027e01ec40d92270046281428089c529b25abc018407b97e62fa410e8b9080b7184c050402f8bd600ba006c00900660e9c0428087003a00b4b7480490c56616c2f5800d005f1d9ca4c805a801b1dfc01686d9140a271447f840105e24b3424596e901aa1e6cc2d83e300461404a6c91a908a6478c8c2802f04c61d2c03d85550152009c006405b8efe1cbc3b3932f1651003617880b32ce21dfc01187a5013e1b7414c9239001a56cc1e481ea8067007401696e9009218ac06a985b07c659c43bf800900660bc41628447084e145436c95a329b2281423789c50f4a028430980490c561dfc36c8a07259a56cc02b83d50251015e5f9969d09b500ce1f18009006602242238b2c806700740198009033a542a019c0bb0a365cba016c0d50f360f8c3298dbb03822b842128227011500763bf8009014e007403b86110a7a01240b5862b0bf622440e3401d814e120cc2d81f72ce21dfc01680490c2e4cbc00e8c2304ce2ca2016c0d507c6002432181ab0bba101a00ec48310c218ac30b818f265e423c5f983d51845002602b8c0f0012015c03f8c3b020e0f546df8327140224b400e802d168a0f8cb5f83ba803b041c004807f00ae5dec3bf8c93280e616c05380331232007202bc07f020e044c02b87670041015e03f81070b8a002403f805706e25dec00f810710c214ec02d8be1070e1c9c052818d123225ba02dc00900fe044c068977b003e14ec02b83710ffe041c02d8dad04ce0aa40c680b7019223d44b740c9816e041c0648a451482015c6d6800900fe5dec00f853b06e21ffc40786590efe21846bb80a50c5e608437b86f9071a0d1c50189d306121f046e140b78c86002202bc113001201fcbbd801f020e203c3bf803d01fe03443b380570c4e1e6431f920703f23e6c0538d77014a614c36e838105de02da068c119162d015e004807f01fe1ff408981070efe04bc0988a05140627144d8805702361ea428087610b5e03a457c4057825e04c450089951406260c50289c5001201fc07f86e5031a1b74bbd801f0a76044c01e8107101e03447cd85b5014a18bc59585850702029c219862300ae3162098c00900fe03fc372818d0dba044c01e977b003e041c5149821013203444b7412f801201fc07f87fd2ef6007c083880f1aee25bc09789d713a626c48a3883f075228a42d7838101321d84a68851d03e904be03f8113007a041c3bf8a750f460bc4754811a8227002403f977b003e041c3bf812f01fe190ca03985b014e080404c80330eca28a447a8a0501ea044c4df89c51fbe0ae44fc412f820e01fc2e2800900fe0dc4bbd801f020e218429d812f12de18fc0998be10e4e04c2099c00900fe04bc4b78371020e36b40998a2930b60262099c63f2ef6007c29d87ff10c2280c9e1813191ea0632097c00900fe0dc4bbd801f020e203c3bf80a50c5e60841c3920717c2029c6d680f10249029605281068013041c03f8009025e0f441f9838107a2012404c80ff1b26603400f412f8012041c5148a031362203c03f802b0702496c2e2400980fe01240838c3b192600245c3802b07ae0e046078dbf10360c9c501891b25120dec10f813319da04bc0538c71234632b4660882d093243440c5412f820e1dfc03f8c3b00122e1c01683d7181e585c0b58dbf140a241c015838110360c9c501891b06f604cc0978005192601248ba80bd003e0aac0cd8bef06aa2f5a097c3f5079a06e2004c3e307e6303c03f8c3b30b62d14133810707aa36fc500892d0f560f8c083807f18760f547ff838110360c9c6df8a0312360dec0a59289140a2714c2d8b450ece2bc457a877f00120fd41ce82f1058a1ea48cd845504824e12083c0fb00ff59c41ef807e816f0b3461840579a72041c3ba80b70dba4784280805730a20d7ca7f8186816f1dd408385310d6a02dcc28820703b6068a096c61301e209fa07ed77b184d03c605e86130342068c00d82850055006e309812f01e23d64b7d801b025a080c18040f1806e323c07880fd014d04be07886131bfe5bec097801b06aa00aa078d77b0262184c8b280f082631254309839f0c9a1242019c8830065048644181fc803b220c00e411d9106072a08dc88303a50456441843a821f220ca2b405b9106016a07fc883048d03f6441826c802b220c00a40f591060da2078c8830e1d026644180988143220c05040ef91061722076c8831b65034e4418b008183220c67340bf91062bf205cc883192d02c64418c128157220c5c5408f910632c203cc883187d01b64418cf080bf220c5a4405d9106330a026c88317b1012602e804d196e31e44418bfd064e013496980490d16200429d805f00da206c4f18a0310ea2dd2036c88319b1017e4418bfd19b2206c02692d30a76))) (q (ReplayFast.packedGroup 6 0x14405c880500f20c8c07882050156219440380b1251a01b434680ed2cc205d44a48f5f067e1b744ba971b2bb1005e1f783d10002030c03c80ab04d21e044328051093a034c05f805f023a1d9c01e80b101de1eac01f8e591fa641ac498809501c202b40ab89c5114e24549ba87a880070f8c06a865300060702006c39f2a15000e13b827a8003009c0bf800122c2000a000c0270002616c8ba80a70eca05fc00b801b0cb21dfc40c862d18e2008c5458a8716d20bd40969063243a01ca001c0270002616c8ba80a70eca0024647817f002e006c3bf8c2318de2dbc30d83d708f65fd45028a07138a224c3d180890dba189c1db80252d21000601391750002009c00d8009014e000c47b8c23307e1f7c3f3802510a61b74a5c89d3228e36fc5f94003a5b2009a000c027005a1dfc006801b002e009c47b8e931406260c5038893140a27143d1862d1032008c125802f05f60004014817f11f22da2000c62d103216c429c92250cea0d8c0a5961d006a235c000800314aa2314468817304ce27ec09b402f80522c1c6d080268053006c7498a071126280c4c18a05138a18b440c80170efe00a417982f705ea284c507802f0f462c8401ac5b1244a462c33a845d235900be013802da2ea07da014c01b1d2628144e280270efe46dc0844027802e006c00680270352327440c803516e200a4597876705e6008a014c035006600345b88bf90036009c64e8e931406246c50289c5103206a400b8009191e309c19381d10052029ca5c8097005e1b7465e8efb042a00b44ff4029803600340788028806b616c00683e3004e327440c801b0352005c597876700460bc41fa4027801a2fe40048827003619643bf8653004e029c0718c271b7e28144e294b9236e1b7417893cb197a00bc5b883e301aa1e6cc2b973b04ee032c0a18342805f36fc500892d1406246c50289c5120e0c9c1ea881b001a1dfc04b89c304d2087c168802d88d60dfa013c653001a2fe40048827005a01645b88033197a275410f86dd0dbe019c65d82f32eb62cbc0ff8c8f1376015417083b11399005e00d800d0012140428180a7004e005c329802d019e2dc465e8bf90066275410f87a100cd005e006802717f2009c006801701860f5461340178036009c0068c9d1d26280c4c18a05120e20640d48aa5002e140c053850b0a0219643bf8c7327fe003c91283e307be00145b88c2704d227ec235804b27ca00d49b340278036140c08440178036140c05391750036140c0538501001a002400b8653005a033c5b88cbd004e013c3d089d517f1009e002803300e9005e00d800d193a3a4c50388931406260c4bc8a05120e20640d48503014e122c552850118e64ffc2d8918b08662cc45b88017165e323c05e877901e2309cbd5867104d20f5c208804b04d61f246e24017801a2dc400d8c9d1d2628144e288190cb20a0c48a86dd004e030c00b402780120e7c01e975f01420fbc1f8916d004e050404193048053372c639401b80920034bbd8c730136002403b801b075600dc4308bb7193a0c8c5fc83d51b7e477c5018937005208ec65d887d197900765b887cb165d006e47b80fd001b030c0068033001201ec053809b009218ac9a38a05120e00745b48be918360c9c00d88270ca6016464589cd2ea6087c2a385491642019c178809280370034019801d18362fa4193881b00f6029c04d80490c564d1c500892d16d217bc5438a8b14062184004807f18de006c19c83c9107607ec590842301e202d4645401b803a00340198c6f16d2306c03d80a7013601243159347140224b45f489c302d617bc134881b150e2a2c50289c51576224c0048ba7005e015c2858509003610e42dd805b050602f43bc8055079e010c0f2893c80b700245d3839f150e2a2c01e8b211fc2510448a401b806617ac309801b2b5e016c0d0803d1faa49bc0804057809218ac33986750b5e016a017c07f009218ac9a38a05138a241c55d89870bd61dfc0258057003656bc01787a880af18ac9a38a05138a2aec449877f265e1cbc2ab87a90cde11a407382f50b764922025c50b0a1219b42c3814b00ca569a00ec00d006601ec053809b009218ac9a38a05120e185408591a70e7e05ac0258be100de295452c881b17de075c5cc8057003a308c0628dcb02964e14032d67905ea586a00ec06f0012194c02c801d046e30d202bc09b00924d9c6118653003a3ff2025c0a7013601240068033234e05ac085872f0e7e18543159347140224b4501891b140a241c55d88930efe002404280870112142c284804b123e4d9c2d7969d16de4db45f788010be232941cf80551c962ca4ba98ca88097469c1d7816b0216121c30a853b157625f431580a70cda012c02b8065038623644a8808b023e066c99680bd07922fbc589408b8ace1594400841e80af19b430a853b12fa3ce4045856702ae052c3e1837b00ad012e025881d1541022e0e188dd1e7257fc2b24089a68e28144e2877f0aae19cc3d4866f1b96092c23485c1153a2a84c494087813601240068033234e18ac55d9347140224b430a810b0e7e05ac04283af0012194c02c808726da2fbc400808901322f3466d801d0eea109c4088449011502663298033268e281448390fd0012209c002801d169e2734ba985470a922c3c049c0bd015d022605d80cd0a3603e400281be810f) (q (ReplayFast.packedGroup 5 0x14fc2b4807107a210cc42287870a020fdc4f6815916620e040638812802f030c7cb40158002001403e8013995a30ec9b1966c801b00040038049000a06a4005800d198203740d780f3011a24dc5b8842b184d0036000800b0206029c0248007000a06a4006928f2cd9003e00081af0065003600080eb00160014004ccad01ba06bc086808d17e61104594834d0061001e96c80010092001c00485df001a193401580450e590036007837080130004005810301d6001401b810d0be22ebc548806b004a18b4326910c800f001c004800d07a205fcc058032801b05fc47c8001001e002c000817f000a0124100800d0246004c31691611f35004e00280131876303c40d87ca802700144308049101e1ffc9b5896d17c230c45028a03070e0c840f7876b107626f4488891b1362210c1a5837b0d4e15448219424801b0804009817f000a0124c1f864d22c2177c2e28f9b0a6e0e2c4028139181d0026000817f0016012432681c522c2011c02940078002001402480070016005c589881b0012005459c800d1641005e00080dd000f00140038b45001e0082003c001000d005600080e4801b000459485b10a722c4c190800510c23d9401c4009800249e48b2980501ca184c0538b2100d22ce2002c001000a039406180fa800b000400280dd01f6323c002c0050012000401d80fa801300dc002c0e90002001400580c10012035c06f80db00a50026058804d0642017c36e800d0d890016004808f021e0304002800d818603ba002c0010162097440a804d070e200c190805f0ed61a2c06980bf127226cc3628913121e1b7437a86e111fe245c8c3806d024e08541be8379018600cc03c8005056e21941338d75020a2524838829511420bfc1ff80911211002608780c1001a0022007c00100fa1082006c01500ba03bcba083c50092048405c80a70b620062004c0010182043c00a805d009a017c005800d0012219403c81891bb6520c8628192801b14e405c40098162200c190868b29ca243c07486a0800b013403c805f01de4da2000c009006e23dc000800500ba45d4028400580020054006800505e2002400080c101860144213800f07e60e041d382c50229003e000800d000a00240608807104a1c0c9e5800f10a5003600b80010186014400480c10eea0034b2787192daa1002006c001002e002400d800d0099006e00b8001018601449c4833907c6216200bc0010182030c0288009084e005c1cf819d0176006c08e80ef20e5006e019800101860144060801b245d005e00080c1018601441f783d1002e48bc05e801b830602e43a982710556017429d80010182002402a804d0186) (ReplayFast.packedGroup 4 0x38003000200141fc817b252a027403040058002000c0958001000a000c0d3801106e1001e000800a800b00040018005001603da002c0030002036419c9295285a00aa001c0c3000e01240018005006e007a002c0050012327440c81a901862edc00f80010186309c00280dd035e0072004c0010186002c329814f038a00240298cc0801320c400f40038002002c08180a701860014024862b0012194c001814f038a00cc55d908f2346266c29b87c70f9a1f542fd804100262174007800d23aa0dc407a8201140a280c040900f06ca26fc48889b101ce2bcc47880a3260e090c1a54013856600aa007c0010016000c002862b0206029c07580c3211e14dc3e6804110ba21ec5028a01137e24b40068c3b17ae2e1c67694b5181e2d1495a86dd02bd003600080050c56002c08180a7211e1f3400185370082217443d8a052346120c07580c301ba04340188b691cc6320a004c00100920014315800b0206029c075801700260034b368008801b000400b800b0206029c009800d0092185c002862b001e005489e40138186001402480370025005e000800b0206029c0248617000a18ac07580c31062005c09e802b00660804022966d00c6044459440178002001440780490016040c05386170c56005c2dc966d0736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40962 : (runProg 6 (evenMask 217) (s40962,get4 s40962 0) p40962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h79 h91 h94 h96 h103 h106 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40962 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2954 57),(R Z7463 u80 80),(R u1 Z4 1)⟩,⟨Z899,Z3882,Z899,Z899⟩,⟨(R u1 Z1677 1),(R (R (R Z5497 u62 62) u91 91) u126 126),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2322,Z6418,Z2322,Z2322⟩⟩,⟨⟨(R u68 Z169 68),(R Z3260 u128 128),Z7679,(R u68 Z169 68)⟩,⟨Z1070,(R Z4572 u106 106),Z1070,Z1070⟩,⟨Z1871,(R Z5776 u106 106),Z1871,Z1871⟩,⟨(R (R Z2503 u80 80) u128 128),Z6642,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z3536,Z7797,(R u1 Z395 1)⟩,⟨(R Z1208 u32 32),(R (R Z4731 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨Z2693,(R Z6934 u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z631 78),Z3718,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨Z2207,(R (R Z6230 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u53 Z2810 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z3015 57),Z7513,(R u65 Z26 65)⟩,⟨Z938,(R (R Z4246 u62 62) u126 126),Z938,Z938⟩,⟨Z1736,Z5552,Z1736,Z1736⟩,⟨(R u78 Z2383 78),Z6474,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3359,(R (R Z7717 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1108,(R (R Z4615 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1935,(R (R Z5800 u62 62) u126 126),Z1935,Z1935⟩,⟨Z2580,(R (R Z6685 u64 64) u128 128),Z2580,Z2580⟩⟩,⟨⟨Z450,Z3581,(R (R Z7829 u64 64) u128 128),Z450⟩,⟨(R u57 Z1239 57),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2064 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2714,(R (R Z7021 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z3753,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1435,(R Z5375 u106 106),Z1435,Z1435⟩,⟨Z2235,(R Z6293 u80 80),Z2235,Z2235⟩,⟨Z2878,Z7274,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3074 u64 64),(R (R Z7560 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1792 103),(R Z5665 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u103 Z2435 103),(R (R Z6529 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨Z281,Z3418,(R Z7743 u94 94),Z281⟩,⟨Z1141,Z4674,Z1141,Z1141⟩,⟨Z1964,(R (R Z5835 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2623,(R Z6738 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R u79 Z526 79),Z3611,(R (R Z7852 u64 64) u128 128),(R u79 Z526 79)⟩,⟨Z1301,(R (R Z5188 u62 62) u126 126),Z1301,Z1301⟩,⟨(R u57 Z2100 57),(R Z6112 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2736 53),Z7084,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z3792,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R Z1496 u94 94),Z5404,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2255,(R Z6334 u80 80),Z2255,Z2255⟩,⟨(R Z2911 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u57 (R u53 Z3116 53) 57),(R (R Z7626 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),Z4480,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R (R Z5700 u62 62) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2459,Z6578,Z2459,Z2459⟩⟩,⟨⟨(R u4 Z345 4),Z3479,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 Z345 4)⟩,⟨Z1167,(R (R Z4703 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u103 Z2009 103),Z5859,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2668,Z6831,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z581 68),Z3651,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1337 u94 94),Z5232,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2154,(R (R Z6168 u64 64) u128 128),Z2154,Z2154⟩,⟨Z2753,(R Z7131 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z859,Z3835,Z859,Z859⟩,⟨(R u96 Z1583 96),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2290 u106 106),Z6366,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2934 121),(R Z7435 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2976 121),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u1 Z11 1)⟩,⟨Z908,Z3886,Z908,Z908⟩,⟨(R u65 Z1694 65),(R Z5502 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2342,Z6429,Z2342,Z2342⟩⟩,⟨⟨(R u68 Z173 68),Z3319,(R (R Z7684 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1087,(R (R (R Z4582 u62 62) u106 106) u126 126),Z1087,Z1087⟩,⟨(R u53 Z1891 53),(R Z5780 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2507,Z6654,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z405 1),Z3546,Z7806,(R u1 Z405 1)⟩,⟨(R u96 Z1216 96),Z5072,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2047,Z5978,Z2047,Z2047⟩,⟨Z2697,(R (R Z6958 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u78 Z635 78),Z3725,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1403,Z5311,Z1403,Z1403⟩,⟨Z2215,Z6242,Z2215,Z2215⟩,⟨(R u117 Z2833 117),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3036 121),Z7518,(R u65 Z30 65)⟩,⟨Z947,Z4291,Z947,Z947⟩,⟨(R Z1760 u106 106),Z5568,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2402,(R (R Z6489 u64 64) u128 128),Z2402,Z2402⟩⟩,⟨⟨Z228,Z3376,Z7723,Z228⟩,⟨Z1121,(R (R Z4643 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1945,(R (R Z5809 u62 62) u126 126),Z1945,Z1945⟩,⟨Z2598,(R (R Z6697 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R Z466 u14 14),Z3586,(R (R Z7836 u64 64) u128 128),(R Z466 u14 14)⟩,⟨(R u57 Z1250 57),(R (R Z5163 u62 62) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2068,Z6050,Z2068,Z2068⟩,⟨Z2718,(R (R Z7035 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u79 Z744 79),Z3762,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1444 u91 91),(R Z5381 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2239,(R Z6302 u80 80),Z2239,Z2239⟩,⟨(R Z2883 u64 64),Z7287,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3086,Z7567,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z4366 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,(R (R (R Z5670 u62 62) u106 106) u126 126),Z1799,Z1799⟩,⟨(R u79 Z2440 79),(R Z6538 u94 94),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨Z310,Z3425,(R Z7751 u94 94),Z310⟩,⟨Z1151,Z4683,Z1151,Z1151⟩,⟨Z1969,(R (R Z5841 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2646,(R (R Z6778 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z548 4),Z3623,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1311,(R (R Z5192 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2740 117),Z7089,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3803,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1505,Z5408,Z1505,Z1505⟩,⟨Z2261,(R Z6342 u80 80),Z2261,Z2261⟩,⟨(R u57 Z2918 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u121 (R u117 Z3148 117) 121),(R (R Z7632 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4504,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R (R Z5705 u62 62) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2467,(R (R Z6597 u64 64) u128 128),Z2467,Z2467⟩⟩,⟨⟨(R u4 Z352 4),Z3488,Z7778,(R u4 Z352 4)⟩,⟨Z1178,(R (R Z4713 u62 62) u126 126),Z1178,Z1178⟩,⟨(R u103 Z2013 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2673,Z6852,Z2673,Z2673⟩⟩,⟨⟨(R Z595 u80 80),Z3677,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1342,(R (R (R Z5275 u62 62) u106 106) u126 126),Z1342,Z1342⟩,⟨Z2160,Z6178,Z2160,Z2160⟩,⟨(R u53 Z2759 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z875,Z3841,Z875,Z875⟩,⟨(R u79 Z1593 79),(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2294 u106 106),Z6380,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2938 121),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3001 57),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u1 Z15 1)⟩,⟨Z915,(R (R Z4182 u62 62) u126 126),Z915,Z915⟩,⟨Z1712,(R Z5507 u91 91),Z1712,Z1712⟩,⟨Z2347,Z6442,Z2347,Z2347⟩⟩,⟨⟨(R u1 Z180 1),Z3331,(R Z7689 u94 94),(R u1 Z180 1)⟩,⟨Z1093,Z4596,Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6668,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3566,(R (R Z7811 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1221,Z5087,Z1221,Z1221⟩,⟨(R Z2055 u39 39),(R Z5990 u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2703,Z6984,Z2703,Z2703⟩⟩,⟨⟨(R u79 Z641 79),Z3732,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1416 u32 32),(R (R (R Z5325 u62 62) u91 91) u126 126),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2220,Z6266,Z2220,Z2220⟩,⟨(R u117 Z2843 117),Z7243,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3052,(R Z7525 u94 94),(R u65 Z34 65)⟩,⟨Z966,(R (R Z4307 u62 62) u126 126),Z966,Z966⟩,⟨(R Z1764 u106 106),(R (R Z5575 u62 62) u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6494 u94 94),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩⟩,⟨⟨(R Z253 u14 14),Z3384,(R (R Z7729 u64 64) u128 128),(R Z253 u14 14)⟩,⟨(R Z1126 u94 94),Z4652,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1950,(R (R Z5816 u62 62) u126 126),Z1950,Z1950⟩,⟨Z2606,(R (R Z6706 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R Z490 u106 106),Z3594,Z7843,(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),Z5171,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,Z6078,Z2073,Z2073⟩,⟨(R u53 Z2725 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z748 79),Z3778,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1455,Z5389,Z1455,Z1455⟩,⟨Z2243,(R Z6318 u80 80),Z2243,Z2243⟩,⟨Z2897,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3098,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4398,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1808 103),Z5687,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2444 103),(R Z6550 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u79 Z321 79),Z3441,(R Z7756 u94 94),(R u79 Z321 79)⟩,⟨Z1155,(R (R Z4687 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1973,(R (R Z5848 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2659,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z557 4),Z3633,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1317,Z5207,Z1317,Z1317⟩,⟨Z2138,Z6146,Z2138,Z2138⟩,⟨(R u117 Z2744 117),Z7119,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z814 1),Z3823,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,Z5412,Z1553,Z1553⟩,⟨Z2273,Z6350,Z2273,Z2273⟩,⟨(R u57 Z2926 57),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3231,(R Z7649 u94 94),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R (R Z4508 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R Z5760 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2477 u64 64),Z6613,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z3495,Z7784,(R u68 Z367 68)⟩,⟨Z1182,(R (R Z4721 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u103 Z2022 103),(R (R Z5868 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2679,(R (R Z6880 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3692,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1348,(R (R Z5290 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2193,(R Z6194 u94 94),Z2193,Z2193⟩,⟨(R u117 Z2782 117),Z7145,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z885,Z3860,Z885,Z885⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5478 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2304,Z6394,Z2304,Z2304⟩,⟨(R u121 Z2942 121),(R (R Z7449 u80 80) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3011 57),Z7501,(R u65 Z21 65)⟩,⟨Z922,Z4200,Z922,Z922⟩,⟨Z1726,(R Z5544 u106 106),Z1726,Z1726⟩,⟨Z2353,Z6462,Z2353,Z2353⟩⟩,⟨⟨(R u1 Z192 1),Z3352,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u1 Z192 1)⟩,⟨Z1100,Z4608,Z1100,Z1100⟩,⟨(R u117 Z1914 117),Z5789,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6673,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3574,Z7821,(R u65 Z430 65)⟩,⟨(R u96 Z1226 96),Z5114,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2059 103),Z6010,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2707,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u78 Z696 78),Z3738,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1420 u32 32),(R (R Z5338 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2224,Z6282,Z2224,Z2224⟩,⟨(R u117 Z2847 117),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3067,(R (R Z7551 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z4330 u91 91) u106 106),Z970,Z970⟩,⟨(R Z1788 u39 39),Z5583,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2430,Z6514,Z2430,Z2430⟩⟩,⟨⟨(R u78 Z268 78),Z3412,(R Z7736 u94 94),(R u78 Z268 78)⟩,⟨Z1130,(R (R Z4666 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1959,Z5823,Z1959,Z1959⟩,⟨Z2610,(R Z6716 u80 80),Z2610,Z2610⟩⟩,⟨⟨(R Z515 u15 15),Z3599,(R (R Z7848 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1288,(R (R Z5181 u62 62) u126 126),Z1288,Z1288⟩,⟨(R u57 Z2086 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2729 53),(R (R Z7072 u80 80) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z3784,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1472,Z5396,Z1472,Z1472⟩,⟨Z2248,(R Z6326 u80 80),Z2248,Z2248⟩,⟨(R Z2907 u128 128),(R (R Z7352 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3102,(R (R Z7604 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R Z4415 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5695,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2454,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2454,Z2454⟩⟩,⟨⟨(R u4 Z335 4),Z3470,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z335 4)⟩,⟨Z1161,Z4696,Z1161,Z1161⟩,⟨(R u103 Z2004 103),(R (R Z5852 u62 62) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2663,(R (R Z6817 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z564 4),Z3644,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,(R Z5219 u91 91),Z1330,Z1330⟩,⟨Z2147,Z6154,Z2147,Z2147⟩,⟨(R u117 Z2749 117),Z7124,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z843 65),Z3829,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,(R (R Z5417 u62 62) u126 126),Z1571,Z1571⟩,⟨Z2278,(R Z6362 u94 94),Z2278,Z2278⟩,⟨(R u121 Z2930 121),(R Z7429 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3235 u64 64),(R (R Z7672 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z4563 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2482,(R (R Z6628 u64 64) u128 128),Z2482,Z2482⟩⟩,⟨⟨(R Z384 u80 80),Z3506,(R (R Z7790 u64 64) u128 128),(R Z384 u80 80)⟩,⟨Z1195,Z4726,Z1195,Z1195⟩,⟨(R u103 Z2026 103),Z5947,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2684,(R (R Z6900 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3710,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1363,(R (R Z5301 u62 62) u126 126),Z1363,Z1363⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u117 Z2789 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z890,Z3868,Z890,Z890⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R (R Z5486 u62 62) u91 91) u126 126),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2318,Z6406,Z2318,Z2318⟩,⟨Z2946,(R Z7456 u80 80),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2955 57),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u1 Z5 1)⟩,⟨Z901,Z3883,Z901,Z901⟩,⟨Z1680,(R Z5498 u91 91),Z1680,Z1680⟩,⟨Z2325,Z6422,Z2325,Z2325⟩⟩,⟨⟨(R u68 Z170 68),(R Z3261 u128 128),(R (R Z7681 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1076,(R Z4579 u106 106),Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6646,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z3538,Z7799,(R u1 Z396 1)⟩,⟨(R u96 Z1210 96),(R (R Z4732 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨Z2694,(R Z6940 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z632 78),Z3719,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1396,(R (R Z5308 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2208,(R (R Z6232 u64 64) u128 128),Z2208,Z2208⟩,⟨(R u53 Z2817 53),(R Z7191 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3026 121),Z7514,(R u65 Z27 65)⟩,⟨Z940,(R (R Z4248 u62 62) u126 126),Z940,Z940⟩,⟨Z1738,(R (R Z5557 u62 62) u126 126),Z1738,Z1738⟩,⟨(R u78 Z2389 78),Z6478,(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R u65 Z208 65),Z3372,Z7718,(R u65 Z208 65)⟩,⟨Z1114,(R (R Z4616 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1937,Z5802,Z1937,Z1937⟩,⟨Z2581,(R (R Z6686 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z456,Z3582,(R (R Z7831 u64 64) u128 128),Z456⟩,⟨(R u57 Z1242 57),(R Z5156 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2065 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2715,(R (R Z7026 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z3756,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1436,(R Z5376 u106 106),Z1436,Z1436⟩,⟨Z2236,(R Z6294 u80 80),Z2236,Z2236⟩,⟨(R Z2880 u64 64),(R (R Z7277 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R Z3075 u64 64),Z7561,Z88⟩,⟨(R u4 Z982 4),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1793,(R Z5666 u106 106),Z1793,Z1793⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z6530 u64 64) u128 128),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3420,(R Z7744 u94 94),(R (R Z303 u15 15) u39 39)⟩,⟨Z1146,Z4676,Z1146,Z1146⟩,⟨Z1965,(R (R Z5837 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2634,Z6740,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z532 79),Z3613,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1302,Z5189,Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z6114,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2737 117),(R Z7085 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3795,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1497 u94 94),Z5405,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2256,(R Z6337 u80 80),Z2256,Z2256⟩,⟨(R u57 Z2914 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u57 (R u53 Z3122 53) 57),Z7627,(R u4 Z154 4)⟩,⟨Z1023,Z4488,Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z5702,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2461,Z6581,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z346 4),Z3483,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z346 4)⟩,⟨Z1172,(R (R Z4704 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u103 Z2010 103),(R (R Z5860 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2669,(R (R Z6838 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z586 68),Z3671,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,(R (R Z5233 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2157,Z6170,Z2157,Z2157⟩,⟨(R u53 Z2754 53),(R Z7132 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z864,Z3837,Z864,Z864⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2291 u106 106),Z6370,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2935 121),(R Z7438 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2981 121),(R Z7483 u80 80),(R u1 Z12 1)⟩,⟨Z911,(R Z3914 u91 91),Z911,Z911⟩,⟨(R u65 Z1698 65),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2344,Z6430,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z174 68),Z3321,(R (R Z7686 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1088,(R (R (R Z4583 u62 62) u106 106) u126 126),Z1088,Z1088⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6658,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3548,(R (R Z7807 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),Z5074,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨Z2698,(R (R Z6970 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u79 Z637 79),Z3726,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1404,(R (R Z5312 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2216,Z6246,Z2216,Z2216⟩,⟨(R u117 Z2834 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3037 121),Z7520,(R u65 Z31 65)⟩,⟨Z950,Z4303,Z950,Z950⟩,⟨Z1761,(R (R Z5570 u62 62) u126 126),Z1761,Z1761⟩,⟨Z2404,(R (R Z6490 u64 64) u128 128),Z2404,Z2404⟩⟩,⟨⟨(R Z249 u14 14),Z3378,Z7724,(R Z249 u14 14)⟩,⟨(R Z1123 u94 94),(R (R Z4644 u62 62) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1946,(R (R Z5812 u62 62) u126 126),Z1946,Z1946⟩,⟨Z2600,(R (R Z6698 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u78 Z467 78),Z3589,(R (R Z7839 u64 64) u128 128),(R u78 Z467 78)⟩,⟨(R u57 Z1254 57),Z5164,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2070,Z6054,Z2070,Z2070⟩,⟨(R u53 Z2721 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z745 79),Z3763,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1447,Z5382,Z1447,Z1447⟩,⟨Z2240,(R Z6306 u80 80),Z2240,Z2240⟩,⟨(R Z2884 u64 64),(R (R Z7289 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3088,Z7576,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z4368 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1802 103),(R Z5671 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u103 Z2441 103),(R Z6542 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u79 Z315 79),Z3427,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u79 Z315 79)⟩,⟨Z1152,Z4684,Z1152,Z1152⟩,⟨Z1970,Z5843,Z1970,Z1970⟩,⟨Z2649,(R Z6779 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z551 4),Z3627,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1312,Z5201,Z1312,Z1312⟩,⟨(R u121 Z2126 121),(R Z6130 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2741 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3805,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5409,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2264,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2264,Z2264⟩,⟨(R u57 Z2920 57),(R Z7400 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 (R u117 Z3149 117) 121),(R Z7633 u94 94),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),(R (R Z4505 u62 62) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),Z5706,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2469,(R (R Z6600 u64 64) u128 128),Z2469,Z2469⟩⟩,⟨⟨(R u4 Z353 4),Z3489,(R (R Z7781 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1179,(R (R Z4714 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u103 Z2016 103),Z5865,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2674,(R (R Z6855 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,⟨Z1344,(R Z5276 u106 106),Z1344,Z1344⟩,⟨Z2161,Z6182,Z2161,Z2161⟩,⟨(R u53 Z2760 53),Z7140,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z877,Z3854,Z877,Z877⟩,⟨(R u79 Z1595 79),(R (R Z5472 u91 91) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2295,Z6382,Z2295,Z2295⟩,⟨(R u121 Z2939 121),(R (R Z7444 u80 80) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3002 57),(R Z7491 u94 94),(R u1 Z16 1)⟩,⟨Z916,(R (R Z4183 u62 62) u126 126),Z916,Z916⟩,⟨Z1717,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1717,Z1717⟩,⟨Z2348,(R (R Z6446 u64 64) u128 128),Z2348,Z2348⟩⟩,⟨⟨(R u1 Z181 1),Z3337,(R Z7691 u94 94),(R u1 Z181 1)⟩,⟨Z1094,Z4599,Z1094,Z1094⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3568,(R (R Z7814 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2056,Z5994,Z2056,Z2056⟩,⟨Z2704,(R (R Z6991 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z683 78),Z3733,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1417 u32 32),(R Z5326 u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2221,Z6270,Z2221,Z2221⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7244,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3060,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4308 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R (R Z2426 u15 15) u39 39),Z6506,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩⟩,⟨⟨(R Z254 u14 14),Z3385,(R (R Z7731 u64 64) u128 128),(R Z254 u14 14)⟩,⟨(R Z1127 u94 94),Z4656,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1952,Z5817,Z1952,Z1952⟩,⟨Z2607,(R (R Z6708 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨Z493,Z3595,(R (R Z7845 u64 64) u128 128),Z493⟩,⟨(R u121 Z1279 121),Z5174,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z6082,Z2076,Z2076⟩,⟨(R u53 Z2726 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z749 79),Z3780,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1459,Z5390,Z1459,Z1459⟩,⟨Z2244,(R Z6320 u80 80),Z2244,Z2244⟩,⟨Z2901,(R (R Z7319 u64 64) u128 128),Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3099 u128 128),(R Z7588 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z4400,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R (R Z5691 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6554 u94 94),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3445,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1156,(R (R Z4688 u62 62) u126 126),Z1156,Z1156⟩,⟨Z1974,Z5849,Z1974,Z1974⟩,⟨Z2660,Z6795,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z560 4),Z3637,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1322,(R Z5215 u91 91),Z1322,Z1322⟩,⟨Z2140,Z6148,Z2140,Z2140⟩,⟨(R u117 Z2745 117),Z7120,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z819 1),Z3826,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1564,(R (R Z5413 u62 62) u126 126),Z1564,Z1564⟩,⟨Z2274,Z6351,Z2274,Z2274⟩,⟨(R u57 Z2927 57),(R (R Z7424 u80 80) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3232 u64 64),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4512,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2478 u64 64),Z6614,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3498,(R (R Z7786 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1186,(R (R Z4722 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2023 103),(R (R Z5869 u62 62) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2680,(R (R Z6882 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3696,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1349,Z5293,Z1349,Z1349⟩,⟨Z2194,Z6206,Z2194,Z2194⟩,⟨(R u117 Z2783 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z887,Z3861,Z887,Z887⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R (R Z5479 u62 62) u91 91) u126 126),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2310,(R (R Z6398 u64 64) u128 128),Z2310,Z2310⟩,⟨(R u121 Z2943 121),(R (R Z7450 u80 80) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3012 57),Z7506,(R u65 Z22 65)⟩,⟨Z926,Z4220,Z926,Z926⟩,⟨Z1729,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1729,Z1729⟩,⟨Z2359,Z6466,Z2359,Z2359⟩⟩,⟨⟨(R u1 Z193 1),Z3353,Z7707,(R u1 Z193 1)⟩,⟨Z1101,Z4611,Z1101,Z1101⟩,⟨(R u117 Z1917 117),Z5792,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2560,Z6674,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z431 65),Z3575,(R (R Z7822 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),Z5131,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2060 103),Z6014,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2709,Z7005,Z2709,Z2709⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z3739,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u96 Z1431 96),Z5339,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2225,Z6286,Z2225,Z2225⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7261,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3068,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z4336 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R (R Z5584 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u79 Z2431 79),Z6518,(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u78 Z269 78),Z3413,(R Z7738 u94 94),(R u78 Z269 78)⟩,⟨Z1134,(R (R Z4667 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1961,(R (R Z5826 u62 62) u126 126),Z1961,Z1961⟩,⟨Z2611,Z6725,Z2611,Z2611⟩⟩,⟨⟨Z517,Z3601,Z7849,Z517⟩,⟨Z1294,Z5182,Z1294,Z1294⟩,⟨(R u57 Z2089 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2731 53),(R Z7074 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z3786,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1473,(R (R Z5401 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2249,(R Z6329 u80 80),Z2249,Z2249⟩,⟨Z2908,(R Z7358 u94 94),Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3103 u128 128),(R (R Z7611 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R (R Z4416 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),(R (R Z5696 u62 62) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2455,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2455,Z2455⟩⟩,⟨⟨(R u4 Z339 4),Z3471,(R Z7763 u94 94),(R u4 Z339 4)⟩,⟨Z1162,Z4700,Z1162,Z1162⟩,⟨(R u103 Z2005 103),(R (R Z5855 u62 62) u126 126),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2665,Z6823,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z566 4),Z3645,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1334,(R (R (R Z5220 u62 62) u91 91) u126 126),Z1334,Z1334⟩,⟨Z2149,Z6158,Z2149,Z2149⟩,⟨(R u117 Z2750 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z845 65),Z3830,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5423 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2285,(R Z6363 u94 94),Z2285,Z2285⟩,⟨(R u121 Z2931 121),(R Z7431 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3237,Z7673,(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z4564 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R Z5773 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2485,Z6630,Z2485,Z2485⟩⟩,⟨⟨Z387,Z3527,(R (R Z7793 u64 64) u128 128),Z387⟩,⟨Z1198,Z4728,Z1198,Z1198⟩,⟨(R u103 Z2027 103),(R (R Z5950 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2690,Z6910,Z2690,Z2690⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3712,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1364,Z5302,Z1364,Z1364⟩,⟨Z2200,Z6218,Z2200,Z2200⟩,⟨Z2806,(R (R Z7169 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z892,Z3875,Z892,Z892⟩,⟨Z1659,(R Z5490 u91 91),Z1659,Z1659⟩,⟨Z2319,(R Z6410 u94 94),Z2319,Z2319⟩,⟨(R u57 Z2948 57),(R Z7457 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2956 57),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u1 Z7 1)⟩,⟨Z903,Z3884,Z903,Z903⟩,⟨(R u65 Z1689 65),(R Z5500 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2328,Z6426,Z2328,Z2328⟩⟩,⟨⟨(R u68 Z171 68),Z3263,Z7682,(R u68 Z171 68)⟩,⟨Z1082,(R Z4580 u106 106),Z1082,Z1082⟩,⟨(R u53 Z1881 53),(R Z5778 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6650 u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3539,Z7801,(R u1 Z398 1)⟩,⟨Z1212,Z5057,Z1212,Z1212⟩,⟨Z2045,(R Z5970 u80 80),Z2045,Z2045⟩,⟨Z2695,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u78 Z633 78),Z3721,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1397,Z5309,Z1397,Z1397⟩,⟨Z2210,(R Z6234 u80 80),Z2210,Z2210⟩,⟨(R u53 Z2819 53),(R Z7197 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3027 121),Z7516,(R u65 Z28 65)⟩,⟨Z941,Z4250,Z941,Z941⟩,⟨Z1744,Z5559,Z1744,Z1744⟩,⟨(R (R Z2395 u106 106) u126 126),Z6482,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z212 65),Z3373,Z7720,(R u65 Z212 65)⟩,⟨Z1115,(R (R Z4641 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1939,(R (R Z5805 u62 62) u126 126),Z1939,Z1939⟩,⟨Z2582,Z6690,Z2582,Z2582⟩⟩,⟨⟨(R Z461 u14 14),Z3583,(R (R Z7832 u64 64) u128 128),(R Z461 u14 14)⟩,⟨(R u57 Z1244 57),Z5157,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2066 103),(R Z6042 u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2716,(R (R Z7030 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u79 Z742 79),Z3758,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1438 96),(R Z5379 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2237,(R Z6298 u80 80),Z2237,Z2237⟩,⟨(R Z2881 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3076,(R (R Z7565 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1796 103),(R Z5667 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u79 Z2437 79),(R (R Z6532 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R Z304 u39 39),Z3422,(R Z7745 u94 94),(R Z304 u39 39)⟩,⟨Z1148,Z4679,Z1148,Z1148⟩,⟨Z1966,Z5838,Z1966,Z1966⟩,⟨Z2635,(R (R Z6747 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R Z543 u91 91),Z3620,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1305,(R (R Z5190 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2738 117),Z7086,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3799,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1498 u94 94),(R (R Z5406 u62 62) u126 126),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2258,(R Z6338 u80 80),Z2258,Z2258⟩,⟨(R u57 Z2916 57),Z7392,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u57 (R u53 Z3123 53) 57),(R (R Z7629 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),Z4492,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),(R (R Z5703 u62 62) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2463,Z6582,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z347 4),Z3485,Z7771,(R u4 Z347 4)⟩,⟨Z1176,Z4706,Z1176,Z1176⟩,⟨(R u103 Z2011 103),Z5861,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2671,(R Z6845 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z587 68),Z3674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1339 u94 94),Z5234,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2158,(R Z6174 u80 80),Z2158,Z2158⟩,⟨(R u53 Z2756 53),(R Z7133 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z865,Z3839,Z865,Z865⟩,⟨(R u96 Z1588 96),(R Z5453 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2292 u106 106),Z6374,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2936 121),(R Z7439 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2999,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u1 Z13 1)⟩,⟨Z913,(R (R Z3966 u62 62) u126 126),Z913,Z913⟩,⟨(R u65 Z1703 65),(R Z5505 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2345,Z6434,Z2345,Z2345⟩⟩,⟨⟨Z175,Z3323,(R (R Z7687 u64 64) u128 128),Z175⟩,⟨Z1090,(R (R (R Z4584 u62 62) u106 106) u126 126),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R Z5782 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6662,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3550,Z7809,(R u65 Z418 65)⟩,⟨Z1218,Z5084,Z1218,Z1218⟩,⟨(R Z2052 u39 39),Z5985,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2700,Z6976,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z638 79),Z3727,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1410,(R Z5319 u91 91),Z1410,Z1410⟩,⟨Z2217,(R Z6254 u94 94),Z2217,Z2217⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7226 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3039 121),(R (R Z7521 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z956,(R (R Z4305 u62 62) u126 126),Z956,Z956⟩,⟨(R Z1762 u106 106),Z5571,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2407,(R (R Z6491 u64 64) u128 128),Z2407,Z2407⟩⟩,⟨⟨(R Z250 u14 14),Z3380,(R (R Z7726 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R Z1124 u94 94),Z4648,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1948,(R (R Z5814 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2602,(R (R Z6700 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u78 Z472 78),Z3591,(R (R Z7841 u64 64) u128 128),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),Z5165,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,(R Z6062 u94 94),Z2071,Z2071⟩,⟨(R u53 Z2722 53),(R Z7038 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z746 79),Z3775,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1450,Z5383,Z1450,Z1450⟩,⟨Z2241,(R Z6308 u80 80),Z2241,Z2241⟩,⟨(R Z2885 u64 64),(R (R Z7291 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3092,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z4388,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1803 103),(R (R Z5678 u62 62) u126 126),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6546 u94 94),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3428,(R Z7754 u94 94),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1153,(R (R Z4685 u62 62) u126 126),Z1153,Z1153⟩,⟨Z1971,(R (R Z5845 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2656,(R Z6781 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u4 Z554 4),Z3629,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,Z5202,Z1313,Z1313⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2742 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3806,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5410 u62 62) u126 126),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2267,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2267,Z2267⟩,⟨(R u57 Z2921 57),(R (R Z7401 u80 80) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3211,Z7641,(R u68 Z159 68)⟩,⟨(R u53 Z1043 53),(R (R Z4506 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),(R (R Z5707 u62 62) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2472,Z6602,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z361 68),Z3491,Z7782,(R u68 Z361 68)⟩,⟨Z1180,(R (R Z4715 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u103 Z2018 103),(R (R Z5866 u62 62) u126 126),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2677,(R (R Z6873 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨Z1346,Z5278,Z1346,Z1346⟩,⟨Z2162,Z6186,Z2162,Z2162⟩,⟨(R u53 Z2763 53),Z7141,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z879,Z3858,Z879,Z879⟩,⟨(R u96 Z1637 96),(R Z5476 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2299,Z6386,Z2299,Z2299⟩,⟨(R u121 Z2940 121),(R (R Z7447 u80 80) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3003 57),Z7493,(R u1 Z18 1)⟩,⟨Z917,(R (R Z4184 u62 62) u126 126),Z917,Z917⟩,⟨Z1720,(R (R Z5530 u62 62) u126 126),Z1720,Z1720⟩,⟨Z2349,(R (R Z6448 u64 64) u128 128),Z2349,Z2349⟩⟩,⟨⟨(R u1 Z182 1),Z3341,(R Z7692 u94 94),(R u1 Z182 1)⟩,⟨Z1098,Z4600,Z1098,Z1098⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5787 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3570,(R (R Z7816 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1223 96),Z5112,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2057 103),Z6002,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2705,(R Z6993 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z685 78),Z3735,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1418,Z5332,Z1418,Z1418⟩,⟨Z2222,Z6274,Z2222,Z2222⟩,⟨(R u117 Z2845 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3061,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),Z4309,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1773,(R (R Z5579 u62 62) u126 126),Z1773,Z1773⟩,⟨Z2428,Z6510,Z2428,Z2428⟩⟩,⟨⟨(R u78 Z262 78),Z3386,(R (R Z7732 u64 64) u128 128),(R u78 Z262 78)⟩,⟨(R Z1128 u94 94),Z4663,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1954,Z5819,Z1954,Z1954⟩,⟨Z2608,(R (R Z6710 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨Z503,Z3596,Z7846,Z503⟩,⟨(R u121 Z1280 121),(R (R Z5176 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z6086,Z2082,Z2082⟩,⟨(R u53 Z2727 53),(R Z7068 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u79 Z750 79),Z3782,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1469,Z5394,Z1469,Z1469⟩,⟨Z2245,(R Z6321 u80 80),Z2245,Z2245⟩,⟨Z2904,(R (R Z7331 u64 64) u128 128),Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z3100 u128 128),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z143 4)⟩,⟨(R u68 Z1006 68),(R (R Z4413 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R u79 Z2446 79),(R Z6558 u94 94),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3446,(R Z7759 u94 94),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1158,Z4690,Z1158,Z1158⟩,⟨Z1975,(R (R Z5850 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2661,(R Z6796 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z561 4),Z3641,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,(R Z5217 u91 91),Z1328,Z1328⟩,⟨Z2143,Z6150,Z2143,Z2143⟩,⟨(R u117 Z2747 117),Z7122,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z833,Z3827,Z833,Z833⟩,⟨Z1566,Z5414,Z1566,Z1566⟩,⟨Z2275,Z6354,Z2275,Z2275⟩,⟨(R u57 Z2928 57),(R Z7425 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3233 u64 64),(R (R Z7659 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z4555 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R Z5768 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2479 u64 64),Z6622,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3501,Z7787,(R u68 Z373 68)⟩,⟨Z1189,(R (R Z4723 u62 62) u126 126),Z1189,Z1189⟩,⟨(R u103 Z2024 103),(R (R Z5871 u62 62) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2681,(R (R Z6883 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3707,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1352,(R (R Z5296 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2195,Z6210,Z2195,Z2195⟩,⟨(R u117 Z2785 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z888,Z3862,Z888,Z888⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5480 u91 91),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2313,(R (R Z6400 u64 64) u128 128),Z2313,Z2313⟩,⟨(R u121 Z2944 121),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z3013 57),Z7510,(R u65 Z24 65)⟩,⟨Z928,Z4224,Z928,Z928⟩,⟨Z1734,(R Z5550 u106 106),Z1734,Z1734⟩,⟨Z2376,Z6470,Z2376,Z2376⟩⟩,⟨⟨(R u65 Z202 65),Z3355,Z7708,(R u65 Z202 65)⟩,⟨Z1103,(R (R Z4613 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1924,(R (R Z5794 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2573,Z6678,Z2573,Z2573⟩⟩,⟨⟨Z436,Z3577,(R (R Z7826 u64 64) u128 128),Z436⟩,⟨Z1231,(R (R Z5136 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u103 Z2061 103),Z6018,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2710,(R (R Z7008 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3741,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1432 96),Z5360,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2230,(R (R Z6290 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2859,(R (R Z7264 u64 64) u128 128),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3072,Z7557,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z4340 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1790 u39 39),Z5585,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u103 Z2432 103),Z6522,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u78 Z274 78),Z3415,(R Z7739 u94 94),(R u78 Z274 78)⟩,⟨Z1135,(R (R Z4668 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1962,(R (R Z5830 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2613,(R (R Z6730 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R Z518 u15 15),Z3602,(R (R Z7850 u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1299,(R (R Z5185 u62 62) u126 126),Z1299,Z1299⟩,⟨(R u57 Z2091 57),Z6102,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2732 53),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z3787,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1484,Z5402,Z1484,Z1484⟩,⟨Z2253,(R Z6330 u80 80),Z2253,Z2253⟩,⟨(R Z2909 u128 128),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3104 u128 128),(R (R Z7617 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4418,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z5698,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2456,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2456,Z2456⟩⟩,⟨⟨(R u4 Z340 4),Z3472,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u4 Z340 4)⟩,⟨Z1163,(R (R Z4701 u62 62) u126 126),Z1163,Z1163⟩,⟨(R u103 Z2007 103),Z5856,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2666,(R (R Z6828 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z574 68),Z3647,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1335 u94 94),(R Z5221 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2151,Z6162,Z2151,Z2151⟩,⟨(R u117 Z2751 117),(R Z7128 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z849 65),Z3831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),(R Z5424 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2287,(R Z6364 u94 94),Z2287,Z2287⟩,⟨(R u121 Z2932 121),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3258 u128 128),Z7675,(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4567 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R Z5774 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2491,Z6634,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z389 1),Z3530,(R (R Z7795 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R (R Z4729 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2028 103),Z5954,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2691,(R (R Z6916 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3713,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1365,Z5303,Z1365,Z1365⟩,⟨Z2202,Z6222,Z2202,Z2202⟩,⟨(R u53 Z2807 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z895,Z3880,Z895,Z895⟩,⟨(R u1 Z1663 1),(R (R (R Z5492 u62 62) u91 91) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2320,Z6414,Z2320,Z2320⟩,⟨(R u57 Z2949 57),(R Z7458 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2974 121),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u1 Z8 1)⟩,⟨Z905,Z3885,Z905,Z905⟩,⟨(R u65 Z1692 65),(R (R (R Z5501 u62 62) u91 91) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2334,Z6428,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z172 68),Z3317,Z7683,(R u68 Z172 68)⟩,⟨Z1084,(R (R (R Z4581 u62 62) u106 106) u126 126),Z1084,Z1084⟩,⟨(R u53 Z1888 53),(R Z5779 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6652 u64 64) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z3540,Z7803,(R u1 Z404 1)⟩,⟨(R u96 Z1213 96),(R (R Z5071 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2046,Z5974,Z2046,Z2046⟩,⟨Z2696,Z6951,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z634 78),Z3722,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1398,(R (R Z5310 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2212,Z6238,Z2212,Z2212⟩,⟨(R u53 Z2821 53),(R Z7198 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z3028 121),Z7517,(R u65 Z29 65)⟩,⟨Z944,Z4252,Z944,Z944⟩,⟨Z1750,(R (R Z5564 u62 62) u126 126),Z1750,Z1750⟩,⟨Z2401,Z6486,Z2401,Z2401⟩⟩,⟨⟨Z225,Z3375,(R (R Z7722 u64 64) u128 128),Z225⟩,⟨Z1118,(R (R Z4642 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1942,Z5808,Z1942,Z1942⟩,⟨Z2585,Z6694,Z2585,Z2585⟩⟩,⟨⟨(R Z462 u14 14),Z3585,Z7835,(R Z462 u14 14)⟩,⟨(R u57 Z1248 57),Z5158,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,(R Z6044 u80 80),Z2067,Z2067⟩,⟨Z2717,(R (R Z7033 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u79 Z743 79),Z3760,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1439 96),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2238,(R Z6300 u80 80),Z2238,Z2238⟩,⟨Z2882,(R (R Z7286 u64 64) u128 128),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3077 u64 64),(R (R Z7566 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1797 103),(R Z5669 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u103 Z2438 103),(R Z6534 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3424,(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R Z306 u15 15) u39 39)⟩,⟨Z1150,Z4680,Z1150,Z1150⟩,⟨Z1968,Z5839,Z1968,Z1968⟩,⟨Z2639,(R (R Z6763 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z546,Z3621,Z546,Z546⟩,⟨Z1310,Z5191,Z1310,Z1310⟩,⟨(R u121 Z2123 121),Z6122,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2739 117),Z7087,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3801,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1499,Z5407,Z1499,Z1499⟩,⟨Z2259,(R Z6341 u80 80),Z2259,Z2259⟩,⟨(R u57 Z2917 57),(R (R Z7394 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u121 (R u117 Z3142 117) 121),(R (R Z7631 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),Z4496,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),Z5704,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2465,Z6594,Z2465,Z2465⟩⟩,⟨⟨(R u4 Z351 4),Z3486,Z7772,(R u4 Z351 4)⟩,⟨Z1177,Z4708,Z1177,Z1177⟩,⟨(R u103 Z2012 103),(R (R Z5862 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2672,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z592 68),Z3675,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1340 u94 94),(R (R Z5256 u62 62) u126 126),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2159,(R Z6176 u80 80),Z2159,Z2159⟩,⟨(R u53 Z2757 53),(R Z7134 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z873,Z3840,Z873,Z873⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5466 u91 91) u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2293,Z6378,Z2293,Z2293⟩,⟨(R u121 Z2937 121),(R Z7441 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3000 57),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u1 Z14 1)⟩,⟨Z914,(R (R Z4181 u62 62) u126 126),Z914,Z914⟩,⟨Z1706,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1706,Z1706⟩,⟨Z2346,Z6438,Z2346,Z2346⟩⟩,⟨⟨(R u1 Z176 1),Z3325,(R Z7688 u94 94),(R u1 Z176 1)⟩,⟨Z1091,(R Z4586 u106 106),Z1091,Z1091⟩,⟨(R u117 Z1905 117),(R Z5783 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6666,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3563,Z7810,(R u65 Z421 65)⟩,⟨(R u96 Z1219 96),(R (R Z5086 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2053 u39 39),Z5986,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2701,(R (R Z6981 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u79 Z640 79),Z3729,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1415 u32 32),(R Z5320 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2219,Z6258,Z2219,Z2219⟩,⟨(R u117 Z2836 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3050 u91 91),(R Z7522 u94 94),(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R (R Z4306 u62 62) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1763 u106 106),Z5572,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2413,(R (R Z6492 u64 64) u128 128),Z2413,Z2413⟩⟩,⟨⟨Z251,Z3382,Z7727,Z251⟩,⟨Z1125,Z4651,Z1125,Z1125⟩,⟨Z1949,Z5815,Z1949,Z1949⟩,⟨Z2605,Z6702,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z478 78),Z3593,(R (R Z7842 u64 64) u128 128),(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),(R (R Z5170 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,Z6074,Z2072,Z2072⟩,⟨(R u53 Z2724 53),Z7042,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z747 79),Z3776,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1453,(R (R Z5388 u62 62) u126 126),Z1453,Z1453⟩,⟨Z2242,(R (R Z6310 u80 80) u94 94),Z2242,Z2242⟩,⟨Z2895,(R (R Z7292 u64 64) u128 128),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3094,Z7586,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z4392,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,(R (R Z5685 u62 62) u126 126),Z1805,Z1805⟩,⟨(R u79 Z2443 79),(R Z6548 u94 94),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u103 Z317 103),Z3430,(R Z7755 u94 94),(R u103 Z317 103)⟩,⟨Z1154,(R (R Z4686 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1972,Z5846,Z1972,Z1972⟩,⟨Z2658,(R Z6787 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z555 4),Z3632,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1316,(R (R Z5206 u62 62) u126 126),Z1316,Z1316⟩,⟨(R Z2131 u106 106),Z6142,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2743 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z811,Z3808,Z811,Z811⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5411,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2268,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2268,Z2268⟩,⟨(R u57 Z2922 57),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3230,(R (R Z7642 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R (R Z4507 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2475 u64 64),Z6606,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3493,Z7783,(R u68 Z366 68)⟩,⟨Z1181,(R (R Z4716 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u103 Z2021 103),Z5867,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2678,(R (R Z6877 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z619,Z3691,Z619,Z619⟩,⟨Z1347,(R (R Z5283 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨(R u117 Z2780 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z882,Z3859,Z882,Z882⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5477 u91 91),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2302,Z6390,Z2302,Z2302⟩,⟨(R u121 Z2941 121),(R (R Z7448 u80 80) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3010 57),(R (R Z7500 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z919,(R Z4196 u91 91),Z919,Z919⟩,⟨Z1723,Z5531,Z1723,Z1723⟩,⟨Z2350,(R Z6454 u94 94),Z2350,Z2350⟩⟩,⟨⟨(R u1 Z186 1),Z3351,(R Z7694 u94 94),(R u1 Z186 1)⟩,⟨Z1099,Z4604,Z1099,Z1099⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3572,(R (R Z7817 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5113 u62 62) u126 126),Z1224,Z1224⟩,⟨(R u103 Z2058 103),Z6006,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2706,(R Z6997 u94 94),Z2706,Z2706⟩⟩,⟨⟨(R u78 Z687 78),Z3737,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1419 u32 32),Z5333,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2223,Z6278,Z2223,Z2223⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7254 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3066,(R (R Z7545 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),Z4310,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1787 u39 39),(R (R Z5582 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2429 103),Z6512,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u78 Z263 78),Z3390,(R Z7735 u94 94),(R u78 Z263 78)⟩,⟨Z1129,(R (R Z4665 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1957,(R (R Z5821 u62 62) u126 126),Z1957,Z1957⟩,⟨Z2609,(R (R Z6712 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R Z514 u15 15),Z3598,(R (R Z7847 u64 64) u128 128),(R Z514 u15 15)⟩,⟨(R Z1282 u91 91),Z5177,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u53 Z2728 53),(R Z7071 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z751 79),Z3783,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1470,(R (R Z5395 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2247,(R Z6322 u80 80),Z2247,Z2247⟩,⟨(R Z2906 u128 128),(R (R Z7342 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3101 u128 128),Z7602,(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R Z4414 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5694,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6562 u94 94),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩⟩,⟨⟨Z334,Z3469,(R Z7760 u94 94),Z334⟩,⟨Z1160,Z4692,Z1160,Z1160⟩,⟨Z1976,Z5851,Z1976,Z1976⟩,⟨Z2662,(R (R Z6805 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z563 4),Z3642,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1329,(R Z5218 u91 91),Z1329,Z1329⟩,⟨Z2145,Z6153,Z2145,Z2145⟩,⟨(R u117 Z2748 117),Z7123,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z840 65),Z3828,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R (R Z5415 u62 62) u126 126),Z1568,Z1568⟩,⟨Z2276,Z6358,Z2276,Z2276⟩,⟨(R u57 Z2929 57),(R Z7428 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3234 u64 64),(R (R Z7666 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R Z4556 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R Z5769 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2481,(R (R Z6626 u64 64) u128 128),Z2481,Z2481⟩⟩,⟨⟨(R u68 Z379 68),Z3505,Z7788,(R u68 Z379 68)⟩,⟨Z1192,(R (R Z4724 u62 62) u126 126),Z1192,Z1192⟩,⟨(R u103 Z2025 103),(R (R Z5872 u62 62) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2683,Z6893,Z2683,Z2683⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3708,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1358,Z5297,Z1358,Z1358⟩,⟨Z2196,Z6212,Z2196,Z2196⟩,⟨(R u117 Z2786 117),Z7163,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z889,Z3866,Z889,Z889⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5483 u91 91),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2316,Z6402,Z2316,Z2316⟩,⟨(R u121 Z2945 121),(R Z7455 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3014 57),(R (R Z7511 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z935,(R (R Z4245 u62 62) u126 126),Z935,Z935⟩,⟨Z1735,Z5551,Z1735,Z1735⟩,⟨(R u78 Z2378 78),Z6472,(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R u65 Z206 65),Z3357,(R (R Z7711 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1105,(R (R Z4614 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1931,Z5798,Z1931,Z1931⟩,⟨Z2576,Z6682,Z2576,Z2576⟩⟩,⟨⟨Z440,Z3579,Z7827,Z440⟩,⟨Z1235,(R Z5150 u106 106),Z1235,Z1235⟩,⟨(R u103 Z2062 103),Z6022,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2713,(R (R Z7015 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z3750,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u96 Z1433 96),(R (R Z5361 u62 62) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2233,(R (R Z6292 u64 64) u128 128),Z2233,Z2233⟩,⟨Z2865,(R (R Z7271 u64 64) u128 128),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3073 u64 64),Z7558,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z4352 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1791 u39 39),(R (R Z5586 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u79 Z2434 79),Z6526,(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨Z277,Z3417,(R (R (R Z7740 u64 64) u94 94) u128 128),Z277⟩,⟨Z1137,Z4672,Z1137,Z1137⟩,⟨Z1963,(R (R Z5833 u62 62) u126 126),Z1963,Z1963⟩,⟨Z2621,Z6737,Z2621,Z2621⟩⟩,⟨⟨(R u79 Z520 79),Z3603,(R (R Z7851 u64 64) u128 128),(R u79 Z520 79)⟩,⟨Z1300,Z5186,Z1300,Z1300⟩,⟨(R u57 Z2095 57),(R Z6110 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2735 53),Z7082,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z3789,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R Z1495 u94 94),Z5403,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2254,(R Z6333 u80 80),Z2254,Z2254⟩,⟨(R Z2910 u128 128),Z7366,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3105,(R (R Z7622 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z4420,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z5699,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2458,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2458,Z2458⟩⟩,⟨⟨(R u4 Z341 4),Z3475,(R Z7766 u94 94),(R u4 Z341 4)⟩,⟨Z1165,(R (R Z4702 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u103 Z2008 103),(R (R Z5858 u62 62) u126 126),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2667,(R Z6829 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z580 68),Z3649,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1336 u94 94),Z5228,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2152,(R (R Z6166 u64 64) u128 128),Z2152,Z2152⟩,⟨(R u117 Z2752 117),(R Z7129 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z851 65),Z3833,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5428 u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R Z2289 u106 106),Z6365,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2933 121),(R (R Z7434 u80 80) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3259 u128 128),(R (R Z7677 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z4568 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1865,(R Z5775 u106 106),Z1865,Z1865⟩,⟨(R Z2502 u80 80),Z6638,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u1 Z392 1),Z3531,(R (R Z7796 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1207 u32 32),(R (R Z4730 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2029 103),Z5958,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2692,(R (R Z6931 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3716,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1367,(R (R Z5305 u62 62) u126 126),Z1367,Z1367⟩,⟨Z2206,Z6226,Z2206,Z2206⟩,⟨(R u53 Z2808 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z897,Z3881,Z897,Z897⟩,⟨(R u1 Z1668 1),(R Z5493 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2321,Z6416,Z2321,Z2321⟩,⟨(R u57 Z2950 57),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40962 ok40962)
