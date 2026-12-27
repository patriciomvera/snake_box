import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s29344 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 981880382318559260) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1022408384273760268) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971941) (lf 7010483405318030360596) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877965000844) (lf 1144013273075974190) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 44535388921925) (lf 16845635616) (lf 44535388921925) (lf 44535388921925)) (node (lf 893003) (lf 127553416003606) (lf 893003) (lf 893003))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 927843783457488954) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 5682263784414951669772) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 14765293604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 981886983751221386) (lf 1117004866700378188) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 1117018059967332436) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043081) (lf 990874390923231246) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023655) (lf 15571058792) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 918836583665713180) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 1044959917650018318) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 101165002326036) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3227993) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 9298167915131978907694) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1022435873809694758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 7231970438291049119770) (lf 1958059) (lf 1958059))) (node (node (lf 83418980840616371656237060) (lf 131950321729564) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 9298167921729048674362) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 6936669403027247153164) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 118759067680816) (lf 811091) (lf 811091))) (node (node (lf 2214813719) (lf 136347495596039) (lf 2214813719) (lf 2214813719)) (node (lf 12685107381) (lf 1144040763551432790) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241050) (lf 87970459942926) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1121531563521933528))) (node (node (node (lf 122887) (lf 3244337) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 981897974504865820) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 972858891627593748) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 990910675210141716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837190414786694) (lf 3391845) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1369155862660448272) (lf 8855355988668131672116) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 131405666967695) (lf 16845865020) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974509) (lf 6789140497428692369440) (lf 1974509) (lf 1974509))) (node (node (lf 2214797333) (lf 1116988374025961518) (lf 2214797333) (lf 2214797333)) (node (lf 16577257623) (lf 9150593979034708475980) (lf 16577257623) (lf 16577257623)) (node (lf 5839052823) (lf 96766418878476) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 118759872987196) (lf 1859763) (lf 1859763))) (node (node (lf 4228046863) (lf 139653010202720) (lf 4228046863) (lf 4228046863)) (node (lf 12819325103) (lf 1144052858447954010) (lf 12819325103) (lf 12819325103)) (node (lf 6510272591) (lf 7674701296663068655630) (lf 6510272591) (lf 6510272591)) (lf 1711436586065756220))) (node (node (node (lf 1646727) (lf 3473723) (lf 1646727) (lf 1646727)) (node (lf 12685025451) (lf 1117015860944044060) (lf 12685025451) (lf 12685025451)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 7305631311597431685142) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940559) (lf 3457393) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 8855446060660679245876) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 1044959922616074328) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 107762877497376) (lf 16175194319) (lf 16175194319))) (node (node (lf 7969822190145161576596) (lf 139650057412660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 8486511193479468286030) (lf 16711622837) (lf 16711622837)) (node (lf 48934106603593) (lf 5903624714399380570126) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712114357) (lf 118760409858116) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476967587) (lf 139654083772421) (lf 11476967587) (lf 11476967587)) (node (lf 104465954111648) (lf 9150666049822886068324) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890896033) (lf 6789077440436839301140) (lf 123709890896033) (lf 123709890896033)) (lf 3195139)))) (node (node (node (node (lf 155659) (lf 3162383) (lf 155659) (lf 155659)) (node (lf 10847144907794660253702) (lf 1080959575597105180) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840344261) (lf 1022431474018287628) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 87970862596116) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3211601) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349415) (lf 8265069182209072152622) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386380) (lf 1022420480512458788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 7010483408616565243930) (lf 811083) (lf 811083))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 1144027567532654650) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 7231790286609372577804) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 101166210285606) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15944730714125) (lf 1026933973664432206) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1117024657037197396) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570696) (lf 6789095451536813932558) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528440164409))) (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 1008908577555300380) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 1022405086275698708) (lf 127008023109831) (lf 127008023109831)) (node (lf 108202919607636519910162470) (lf 8560136008302017871892) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 13758505101) (lf 3391835) (lf 13758505101) (lf 13758505101)) (node (lf 131404458745999) (lf 1144039661355434030) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 1022435874480783408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 990896381961420826) (lf 2056363) (lf 2056363))) (node (node (lf 98966046916740) (lf 17045880837) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 1144039662160740410) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 7969687071156861091852) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 103366441533496) (lf 2023669) (lf 2023669))) (node (node (lf 2214780943) (lf 17046757460) (lf 2214780943) (lf 2214780943)) (node (lf 16980091067) (lf 8412724223781565628506) (lf 16980091067) (lf 16980091067)) (node (lf 123709890977997) (lf 7674593210272011567118) (lf 123709890977997) (lf 123709890977997)) (lf 1121531562716496056))) (node (node (node (lf 1171591) (lf 3375413) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 1117005965339246620) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 16845537300) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 14765162516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731791) (lf 3539301) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849705) (lf 8855364995867386429492) (lf 132503030849705) (lf 132503030849705)) (node (lf 1071971074416656526) (lf 16845881406) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980484301) (lf 7674638256163890004000) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972959257) (lf 98964972666932) (lf 5972959257) (lf 5972959257)) (node (lf 1107986675349635222) (lf 1144040762880344140) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441649815) (lf 103363488743436) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 7969885257028256448574) (lf 8389599349) (lf 8389599349))) (node (node (lf 1318945) (lf 1080989263820882020) (lf 1318945) (lf 1318945)) (node (lf 12819341473) (lf 1144039664710877280) (lf 12819341473) (lf 12819341473)) (node (lf 745559) (lf 104463134605326) (lf 745559) (lf 745559)) (lf 139104664395965))) (node (node (node (lf 1646725) (lf 3350935) (lf 1646725) (lf 1646725)) (node (lf 12685025445) (lf 1080989262411497500) (lf 12685025445) (lf 12685025445)) (node (lf 6107521035) (lf 1022431474957811738) (lf 6107521035) (lf 6107521035)) (node (lf 132506789388457) (lf 87970996813846) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 9150611980239078457396) (lf 1482931) (lf 1482931)) (node (lf 114912858317001) (lf 1859804) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911023) (lf 114359947362336) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437539397643) (lf 102263507550266) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622825) (lf 1144037464479629390) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882073) (lf 7010429358823966933006) (lf 66526426882073) (lf 66526426882073)) (node (lf 1135043461982748852) (lf 114362497499206) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1351717) (lf 139654620815480) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 1144050660095754340) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709823844512) (lf 5903651739295679725588) (lf 123709823844512) (lf 123709823844512)) (lf 3326211)))) (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 918833285130780700) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 666610816820346894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 6789149498030877360148) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3375445) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 139649654358062) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 1044959919126413348) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 7969714100451206758426) (lf 1958125) (lf 1958125))) (node (node (lf 46731190509587) (lf 95666571690012) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 1144031965579231290) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 8559955859918876213260) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 14765309990) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 33537319477269) (lf 139651802243150) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224218816401005428890) (lf 8265123247394833252438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9150593986187843141784) (lf 84671925010446) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 13872496543863466033208))) (node (node (node (lf 106501) (lf 3309861) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 1135009369000722460) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 1022418280415428628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 104463537258516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723237347941498886) (lf 3539291) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 1144052855495163950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747535) (lf 1022420481854636088) (lf 7449747535) (lf 7449747535)) (node (lf 8389533805) (lf 108861986488346) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268893331) (lf 918829990421299246) (lf 10268893331) (lf 10268893331)) (node (lf 12819308695) (lf 1144052856300470330) (lf 12819308695) (lf 12819308695)) (node (lf 12544308436063486623764) (lf 6936696424625011425292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 118759604551736) (lf 2007219) (lf 2007219))) (node (node (lf 270351) (lf 139652339114070) (lf 270351) (lf 270351)) (node (lf 1564735) (lf 9298167939321234718810) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520908) (lf 8560081961807954444302) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1007675))) (node (node (node (lf 335889) (lf 3178809) (lf 335889) (lf 335889)) (node (lf 1532075) (lf 17046339612) (lf 1532075) (lf 1532075)) (node (lf 15638012103) (lf 1022431474689376278) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 6789095455934860443670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 1450153) (lf 1116991671688134708) (lf 1450153) (lf 1450153)) (node (lf 44535523156041) (lf 1022431477910601798) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 101165807632416) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393367) (lf 1026919680013271092) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 139651801841742) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270019068102) (lf 107761535320076) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566565) (lf 14765506622) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756950164750401552) (lf 139653278654564) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090993) (lf 9150666047623862812768) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 107761669537806) (lf 1843297) (lf 1843297)) (lf 1139548161054572732))) (node (node (node (lf 1384601) (lf 3227973) (lf 1384601) (lf 1384601)) (node (lf 15906349233) (lf 1117019159478976540) (lf 15906349233) (lf 15906349233)) (node (lf 13758980235) (lf 1044959918455324698) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 103364159832086) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 1144046258827952180) (lf 1532083) (lf 1532083)) (node (lf 123709085573321) (lf 5903597691702104670220) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762097385646) (lf 91270471270436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6107389979) (lf 139650459451399) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 1144046260572782670) (lf 16711622825) (lf 16711622825)) (node (lf 66526426865689) (lf 8559955861018387841038) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114800375) (lf 127556637229126) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773348927599102173188) (lf 139654889250940) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13624729795) (lf 1144050660229972070) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 7305604288900155785236) (lf 827491) (lf 827491)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1008905279020367900) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1022425976594284558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 96766955749396) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 42333143932939) (lf 3539285) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524510351) (lf 1144034163797213230) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 1022421580158320678) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 91269800181786) (lf 1941675) (lf 1941675))) (node (node (lf 46732801187861) (lf 8926167068) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1144034164602519610) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 7010438364923710062604) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 104465416306736) (lf 958547) (lf 958547))) (node (node (lf 10478020867438799962132) (lf 119855693643860) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860085) (lf 8855446079352376918102) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388194831515674) (lf 7010483402019495477262) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 136905641238745))) (node (node (node (lf 1155205) (lf 3162411) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 1035940071326973980) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 936830092997951508) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 107762072190996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198697611) (lf 3473761) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688745) (lf 1144016572013559860) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858300615) (lf 1022435875017654328) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 118757591285786) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 981880385204600878) (lf 1253401) (lf 1253401)) (node (lf 12819259543) (lf 139651667624012) (lf 12819259543) (lf 12819259543)) (node (lf 5973401671) (lf 8560009903114404757516) (lf 5973401671) (lf 5973401671)) (node (lf 2023603) (lf 8560172059089269456956) (lf 2023603) (lf 2023603))) (node (node (lf 221207) (lf 139652607549530) (lf 221207) (lf 221207)) (node (lf 17114325179) (lf 9150621008329054142554) (lf 17114325179) (lf 17114325179)) (node (lf 138553499295948) (lf 8560136005003482988558) (lf 138553499295948) (lf 138553499295948)) (lf 2056379))) (node (node (node (lf 1106053) (lf 3309881) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 1008926169741606940) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 16845553686) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 6493974572352735019030) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 3539307) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1144031965176578100) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192783) (lf 16845946950) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 104464342564896) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 1116991672560844852) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 8855401038958056620110) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270018969750) (lf 118756651761676) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7852564533) (lf 108864805060676) (lf 7852564533) (lf 7852564533))) (node (node (lf 2617548835) (lf 139653412855910) (lf 2617548835) (lf 2617548835)) (node (lf 855787295642878112) (lf 1144050659827318880) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332287299617) (lf 118756785979406) (lf 53332287299617) (lf 53332287299617)) (lf 1148555360443678910))) (node (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 15906349197) (lf 139654620708892) (lf 15906349197) (lf 15906349197)) (node (lf 14698504387) (lf 1022418281220735008) (lf 14698504387) (lf 14698504387)) (node (lf 9150634525732254580904) (lf 8560172038198548529174) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 7896125300132025040954) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 7674485122781442850828) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 103365099356196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119857170497674) (lf 112159112200268) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178124558541550665754) (lf 139652607197268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 6789077437138304417806) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 127557308317776) (lf 17114783975) (lf 17114783975))) (node (node (lf 15369314469) (lf 918829986595848220) (lf 15369314469) (lf 15369314469)) (node (lf 55530505150531) (lf 1144052860461219960) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892579) (lf 84672327663636) (lf 1892579) (lf 1892579)) (lf 3260681))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 1008901980485435420) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 1022418279878557708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 7674566191972782178324) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877562298508) (lf 1144016571610906670) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 44535388921869) (lf 1022408385884373028) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 6493974574551758274586) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 7896134307331279798330) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 5903624713299868942348) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 127554355527716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236565) (lf 139651668025420) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648923) (lf 139653278367828) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043033) (lf 82472901722126) (lf 136903762043033) (lf 136903762043033)) (lf 2023639))) (node (node (node (lf 1204363) (lf 3211553) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 927843783054671900) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 15234875406) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 7010609506107596963860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797112474236461060) (lf 3277145) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131403519221903) (lf 1144037462332145710) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1044959919260631078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 990895282449776666) (lf 1859787) (lf 1859787))) (node (node (lf 810731505810817156) (lf 136348368306204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 1144037463137452090) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 14765391920) (lf 811059) (lf 811059))) (node (node (lf 2214813711) (lf 17046339589) (lf 2214813711) (lf 2214813711)) (node (lf 1548475) (lf 1144046261109653590) (lf 1548475) (lf 1548475)) (node (lf 1126020867820175514) (lf 7674584203072756809742) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1121531563521933496))) (node (node (node (lf 188423) (lf 3309873) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1008919572671741980) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 120956211978260) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841))) (node (node (lf 927837190347636870) (lf 3424613) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1450159) (lf 9150503893848021368884) (lf 1450159) (lf 1450159)) (node (lf 1071971074416656582) (lf 936853182742134846) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980484325) (lf 6936714450018637217824) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410069) (lf 1135002772535476270) (lf 3825410069) (lf 3825410069)) (node (lf 855785096216887446) (lf 1144037464345411660) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511405016791359471638) (lf 101164465455116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 14765490236) (lf 1728691) (lf 1728691))) (node (node (lf 188431) (lf 139653009899527) (lf 188431) (lf 188431)) (node (lf 17114325179) (lf 8486529217773582450784) (lf 17114325179) (lf 17114325179)) (node (lf 794711) (lf 7969849201842958352398) (lf 794711) (lf 794711)) (lf 1711436586065690684))) (node (node (node (lf 1187973) (lf 3506491) (lf 1187973) (lf 1187973)) (node (lf 11879669901) (lf 1135030259721961500) (lf 11879669901) (lf 11879669901)) (node (lf 5302231115) (lf 1022418280818081818) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 7674566193072293806102) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 9150593965840568942644) (lf 3959840803) (lf 3959840803)) (node (lf 101553310987325458780586000) (lf 15235481688) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194287) (lf 7674737335355692335136) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 139650056749063) (lf 1269787) (lf 1269787)) (node (lf 1515689) (lf 8855446074954330406990) (lf 1515689) (lf 1515689)) (node (lf 66526426882133) (lf 6124985643284297842702) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 14765555780) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 139654083944560) (lf 12013838499) (lf 12013838499)) (node (lf 103366442483872) (lf 9298240002412830916708) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709622460577) (lf 7010438369321756573716) (lf 123709622460577) (lf 123709622460577)) (lf 3227907)))) (node (node (node (node (lf 286731) (lf 3178773) (lf 286731) (lf 286731)) (node (lf 11342766243) (lf 1116988373152940060) (lf 11342766243) (lf 11342766243)) (node (lf 918844288368394372) (lf 1022435872064864268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134706081112293) (lf 7010501419716539875348) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 8855364992568851546158) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124496039062568972) (lf 1022421580024102948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 7231844337501482516506) (lf 811051) (lf 811051))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 1116994970223018042) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966672) (lf 7674512144379207122956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587536) (lf 103365233573926) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 33537051025429) (lf 1035941172919189582) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029098) (lf 139654083772500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905540248) (lf 6936669404126758780942) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 66527500640313))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1026922976333217820) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 1022407285298987028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214755541699262988326) (lf 103364025614356) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918813498284261508) (lf 3440987) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 1144040760867078190) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 1044959919931719728) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 104463939911706) (lf 1663147) (lf 1663147))) (node (node (lf 98966248267908) (lf 17046741020) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819308723) (lf 1144040761672384570) (lf 12819308723) (lf 12819308723)) (node (lf 48933972254741) (lf 990876589812301836) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 104465953177656) (lf 2056437) (lf 2056437))) (node (node (lf 4228128791) (lf 981902375437156438) (lf 4228128791) (lf 4228128791)) (node (lf 1548469) (lf 8486511200076538052698) (lf 1548469) (lf 1548469)) (node (lf 139103322218715) (lf 8560036925811680657422) (lf 139103322218715) (lf 139103322218715)) (lf 1121530463204868280))) (node (node (node (lf 1237127) (lf 3424565) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 139651801792540) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13490512069) (lf 1022407285433204758) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 127553281785876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473615) (lf 3359079) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 9150512901047276126260) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416623758) (lf 1044942873944719428) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2072813) (lf 96767761055776) (lf 2072813) (lf 2072813))) (node (node (lf 5973155865) (lf 98961684070407) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287171734) (lf 1144046260438564940) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804250415255) (lf 990896381021896716) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 108864402407486) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214830105) (lf 1117018060839911524) (lf 2214830105) (lf 2214830105)) (node (lf 12819308721) (lf 8855473106447699329120) (lf 12819308721) (lf 12819308721)) (node (lf 745551) (lf 7305793436785970806798) (lf 745551) (lf 745551)) (lf 139104127525053))) (node (node (node (lf 1253521) (lf 3547567) (lf 1253521) (lf 1253521)) (node (lf 11879620749) (lf 1117018059967332380) (lf 11879620749) (lf 11879620749)) (node (lf 13893214411) (lf 1130517866014703642) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 90170020102166) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14027071633) (lf 3473779) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 1144039661758087220) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 2056412) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 118757993938976) (lf 17114718415) (lf 17114718415))) (node (node (lf 50031738724379) (lf 1080966174076698682) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 9150611994532729618510) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 7674512145478718750734) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147495) (lf 8560262136579375169606) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894275619) (lf 139654620708871) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 1144052859119042660) (lf 13356277955) (lf 13356277955)) (node (lf 123709823778976) (lf 6493947549655459119124) (lf 123709823778976) (lf 123709823778976)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 927840484519739420) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878649892996) (lf 1022398488803180558) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134706081079461) (lf 7010510426915794632724) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 8265105211006091182126) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 15235055652) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 990879889286758426) (lf 1941731) (lf 1941731))) (node (node (lf 46732801122323) (lf 98959536390151) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 8265123232001670463546) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 81373255860236) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 127554489745446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 33537319477261) (lf 139651801792519) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227823600260169882) (lf 1144034166481567830) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454455960) (lf 6493974567954688507918) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 113643491687329514818043960))) (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 139650459451420) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 1022420479438716948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 7969876226739257507860) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 96216999387275) (lf 3277151) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 7600896326860307644468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 1022421581366280248) (lf 5436465167) (lf 5436465167)) (node (lf 7584194637) (lf 990906277566218266) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429659287) (lf 95666437783598) (lf 14429659287) (lf 14429659287)) (node (lf 16577454265) (lf 1144027568740614220) (lf 16577454265) (lf 16577454265)) (node (lf 12544308434414017740820) (lf 7010483400919983849484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 14765457464) (lf 2056439) (lf 2056439))) (node (node (lf 516129) (lf 139652338728967) (lf 516129) (lf 516129)) (node (lf 4228341807) (lf 1144037465284935770) (lf 4228341807) (lf 4228341807)) (node (lf 123160135155916) (lf 96766553096206) (lf 123160135155916) (lf 123160135155916)) (lf 2072827))) (node (node (node (lf 335897) (lf 3211577) (lf 335897) (lf 335897)) (node (lf 1400971) (lf 981902372551442460) (lf 1400971) (lf 1400971)) (node (lf 14027399365) (lf 1022435872735952918) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 6936669408524805292054) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 139650057011252) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412365) (lf 1022435875957178438) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 7010609512704666730528) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 1026919677798285319) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423310975000) (lf 8265105228598277226574) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 972895731106496662) (lf 990906276626694156) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566549) (lf 127556100358206) (lf 8389566549) (lf 8389566549))) (node (node (lf 15100813465) (lf 1080990363332509798) (lf 15100813465) (lf 15100813465)) (node (lf 12685090977) (lf 9298240000213807661152) (lf 12685090977) (lf 12685090977)) (node (lf 6510288977) (lf 108861181181966) (lf 6510288977) (lf 6510288977)) (lf 1139548160517701820))) (node (node (node (lf 1646745) (lf 3162439) (lf 1646745) (lf 1646745)) (node (lf 15906250893) (lf 139653412601884) (lf 15906250893) (lf 15906250893)) (node (lf 13893198019) (lf 15234973722) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052579048063176) (lf 990896381692985366) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 9298276004821570879540) (lf 1466531) (lf 1466531)) (node (lf 132506252353743) (lf 6493893502061884063756) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 990888686051000356) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868947) (lf 139650460082234) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 1144050658619359310) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 81373390077966) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 8560262142076933308496) (lf 16712130791) (lf 16712130791))) (node (node (lf 12148056227) (lf 139654889177095) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 1144052859253260390) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 7674539170375017906196) (lf 843875) (lf 843875)) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1080962874132037660) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 936826794463068174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 7010591491709087449108) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 8412724199592309817390) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 1022425978204897318) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 96767358402586) (lf 1958115) (lf 1958115))) (node (node (lf 83417800140907063963435012) (lf 117656670355484) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 8486511182484352008250) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586579) (lf 7674521151578461880332) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 107763951239216) (lf 974947) (lf 974947))) (node (node (lf 10478020867438799962124) (lf 126452763508820) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570860061) (lf 9298167937122211463254) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 7674566188674247294990) (lf 121510733439131) (lf 121510733439131)) (lf 136905641238713))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 1080976068271767580) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1022431474555158548) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 8560181044298291658772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 783705509597364358) (lf 3490145) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688721) (lf 7600977391653600460852) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858300559) (lf 1044959920468590648) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 1044956070164627482) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 1008901982968873006) (lf 1677910037) (lf 1677910037)) (node (lf 12013854871) (lf 8855401037858544992332) (lf 12013854871) (lf 12013854871)) (node (lf 7986683991) (lf 87970325725196) (lf 7986683991) (lf 7986683991)) (node (lf 2056403) (lf 107764756545596) (lf 2056403) (lf 2056403))) (node (node (lf 4228079631) (lf 139652607197191) (lf 4228079631) (lf 4228079631)) (node (lf 1564847) (lf 1144040763819868250) (lf 1564847) (lf 1564847)) (node (lf 6510305367) (lf 103363622961166) (lf 6510305367) (lf 6510305367)) (lf 2072701))) (node (node (node (lf 1187975) (lf 3359035) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 139652607197212) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 1130491477735243802) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 6789122477532624715798) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 16174686377) (lf 8265123228703135580212) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 1022435876628267088) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 7305793446681575456800) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 1116991671687872519) (lf 12416458905) (lf 12416458905)) (node (lf 1515701) (lf 9298122896727891165262) (lf 1515701) (lf 1515701)) (node (lf 1108003719927611542) (lf 14765096972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 7969930296323065118788) (lf 7852433461) (lf 7852433461))) (node (node (lf 2885984291) (lf 139653412601863) (lf 2885984291) (lf 2885984291)) (node (lf 104466222612656) (lf 1144052858850607200) (lf 104466222612656) (lf 104466222612656)) (node (lf 1585320401054597152) (lf 14765113358) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 140204511772862))) (node (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 846773498378748044) (lf 139654889177116) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14698504331) (lf 1130507970812559392) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579047833768) (lf 107762206408726) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8855355991966666555450) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 7969633027961332547596) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 104464611000356) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 119859250946194) (lf 963882479369502796) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124558541550600218) (lf 1117015860944044116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 6936651389728249266190) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783959) (lf 1044956074325377112) (lf 17114783959) (lf 17114783959))) (node (node (lf 125906229469349) (lf 927837185984806940) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042021443) (lf 1022398488668962828) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 6051252713483388846100) (lf 1859779) (lf 1859779)) (lf 3293449))))) (node (node (node (node (node (lf 90119) (lf 3260685) (lf 90119) (lf 90119)) (node (lf 10846892702916925472774) (lf 1026916379263352860) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681079912863791333380) (lf 1022420478901846028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 7969714097152671875092) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877964951692) (lf 7896125293534955274286) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 6789122479731647971354) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 8265069188806141919290) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 6936642381429482881036) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856721) (lf 990888686185218086) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888236557) (lf 139651668041804) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 1117019159478976596) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930377) (lf 5903651735997144842254) (lf 136904298930377) (lf 136904298930377)) (lf 2039929))) (node (node (node (lf 1335435) (lf 3244321) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 102260219002908) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 16845488142) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 7231970434992514236436) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731940491) (lf 3293529) (lf 9731940491) (lf 9731940491)) (node (lf 105015105904783) (lf 9150611976940543574062) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 16845684774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 8560136011600552755226) (lf 1859755) (lf 1859755))) (node (node (lf 83572884127876) (lf 136347495137287) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 9150611983537613340730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 7305604284502109274124) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 127555160834096) (lf 679987) (lf 679987))) (node (node (lf 4228128795) (lf 17046741076) (lf 4228128795) (lf 4228128795)) (node (lf 16980091067) (lf 1144050659156230230) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 8560027918612425900046) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1121531563521802424))) (node (node (node (lf 319495) (lf 3195187) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1035941170838618140) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 1044959918052671508) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 118757188632596) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 3457381) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 1144026467618357300) (lf 16174686383) (lf 16174686383)) (node (lf 936862535504150670) (lf 972881979761164350) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906676941) (lf 90170691190816) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893717) (lf 139649654759470) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270054) (lf 9298185946023162839116) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441748119) (lf 7010609501709550452748) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 127555966140476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 516119) (lf 139653010219104) (lf 516119) (lf 516119)) (node (lf 12819341497) (lf 8855464099248444571744) (lf 12819341497) (lf 12819341497)) (node (lf 794703) (lf 990896381156114446) (lf 794703) (lf 794703)) (lf 14020088513050675347516))) (node (node (node (lf 1253509) (lf 3522875) (lf 1253509) (lf 1253509)) (node (lf 12684976293) (lf 139653009899548) (lf 12684976293) (lf 12684976293)) (node (lf 6107537483) (lf 1130507970409906202) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803301) (lf 7969714098252183502870) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 9298167918430513791028) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461298454544) (lf 16846094424) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 8560181050895361425440) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959660571) (lf 139650057429044) (lf 3959660571) (lf 3959660571)) (node (lf 1515673) (lf 9150593980134220103758) (lf 1515673) (lf 1515673)) (node (lf 66526963769431) (lf 6493920524759159963662) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 127556503011396) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476983971) (lf 139654083772423) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1144046262049177700) (lf 1597507) (lf 1597507)) (node (lf 123709823844560) (lf 7674521155976508391444) (lf 123709823844560) (lf 123709823844560)) (lf 3260675)))) (node (node (node (node (lf 548875) (lf 3195157) (lf 548875) (lf 548875)) (node (lf 11745435815) (lf 1135002771930857500) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 1044959917515800588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644037) (lf 90169885884436) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624270987) (lf 3260753) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 1144027566727348270) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531337228) (lf 936838889090973732) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 7305631313796454940698) (lf 614443) (lf 614443))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 139650459664442) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 7969660049559096819724) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587504) (lf 104464745218086) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537051025421) (lf 1080977169192976462) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 139654620708948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867454570648) (lf 7010456380421731205134) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 13872496543863466164312))) (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 1080966172666970140) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 1022408384810631188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 7969849205141493235732) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5301723147) (lf 3473755) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959783715651750) (lf 1144046258425298990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 15235153968) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023323630321834) (lf 8560172040397571784730) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 17045880839) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 1144046259230605370) (lf 12416606359) (lf 12416606359)) (node (lf 12544308436063486623812) (lf 84671790792716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007267) (lf 107764488110136) (lf 2007267) (lf 2007267))) (node (node (lf 270359) (lf 1080981567239487574) (lf 270359) (lf 270359)) (node (lf 16980091061) (lf 8855446081551400173658) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 91268994875406) (lf 139103053766861) (lf 139103053766861)) (lf 1024123))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 1433771) (lf 123151745450012) (lf 1433771) (lf 1433771)) (node (lf 14027399367) (lf 1022408384944848918) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 5903651740395191353366) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957263) (lf 3408231) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 1144027567130001460) (lf 16174686383) (lf 16174686383)) (node (lf 1071970524325265550) (lf 15235317828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1941709) (lf 6936804522011184791584) (lf 1941709) (lf 1941709))) (node (node (lf 10268893333) (lf 963869285229969460) (lf 10268893333) (lf 10268893333)) (node (lf 1107989973884518550) (lf 1144050658485141580) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 118211661586583) (lf 104463000387596) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 114361960628286) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214830097) (lf 1117018059967332359) (lf 2214830097) (lf 2214830097)) (node (lf 12819308705) (lf 9298194964217533874272) (lf 12819308705) (lf 12819308705)) (node (lf 712783) (lf 7674728318260832927758) (lf 712783) (lf 712783)) (lf 1139548161054703836))) (node (node (node (lf 1384593) (lf 3359043) (lf 1384593) (lf 1384593)) (node (lf 15906250917) (lf 139653278367772) (lf 15906250917) (lf 15906250917)) (node (lf 13758980291) (lf 1022435873004388378) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 96767089967126) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 15571116136) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718383) (lf 14765260832) (lf 17114718383) (lf 17114718383))) (node (node (lf 6107127827) (lf 139650459451397) (lf 6107127827) (lf 6107127827)) (node (lf 136901614280873) (lf 1144039663502917710) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769429) (lf 7969660050658608447502) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 118760544075846) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894308389) (lf 139654620831864) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 1144046262183395430) (lf 13624713411) (lf 13624713411)) (node (lf 123709555343520) (lf 6936669407425293664276) (lf 123709555343520) (lf 123709555343520)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 963869282075574300) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1022401787338113038) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 91269397528596) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 1144031964773924910) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 1022413883576811558) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 87971265249306) (lf 2056429) (lf 2056429))) (node (node (lf 29139004497941) (lf 102258473926661) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 9150566947541339553850) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 5682272791614206427148) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 101166881374256) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 33537050976269) (lf 139651802259534) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 8412724221582542372950) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 6789122473134578204686) (lf 1794139) (lf 1794139)) (lf 13872496542763149099064))) (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 927853678659469340) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1022421578950361108) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 990899680093700116) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 113809185431691) (lf 3318163) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959233624260750) (lf 8264979113515059462196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302181903) (lf 1022425979412856888) (lf 5302181903) (lf 5302181903)) (node (lf 8389501029) (lf 114359544709146) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 963865986695086126) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 1080976068271833164) (lf 12416508055) (lf 12416508055)) (node (lf 12544308436063486509076) (lf 7674566187574735667212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 104466221613116) (lf 2023651) (lf 2023651))) (node (node (lf 1812127759) (lf 139652339130454) (lf 1812127759) (lf 1812127759)) (node (lf 1564859) (lf 9150612001129799385178) (lf 1564859) (lf 1564859)) (node (lf 138553499295962) (lf 8560117990604973473806) (lf 138553499295962) (lf 138553499295962)) (lf 2089211))) (node (node (node (lf 598057) (lf 3227961) (lf 598057) (lf 598057)) (node (lf 11745452195) (lf 1008923970718318620) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 1044959918186889238) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 990876590483390486) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 1450129) (lf 8265105214304626065460) (lf 1450129) (lf 1450129)) (node (lf 62127843434573) (lf 1044959921408114758) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 8560136014899087638560) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 1035926879268028468) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 8412679181188222074958) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270019068054) (lf 114358605185036) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389566517) (lf 7674737355146901635140) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813457) (lf 1117019160351539302) (lf 15100813457) (lf 15100813457)) (node (lf 12685025441) (lf 1144046261780742240) (lf 12685025441) (lf 12685025441)) (node (lf 6510288929) (lf 7969930266636251168782) (lf 6510288929) (lf 6510288929)) (lf 9335178535360133824700))) (node (node (node (lf 1646761) (lf 3211591) (lf 1646761) (lf 1646761)) (node (lf 12684927117) (lf 1117024657037197340) (lf 12684927117) (lf 12684927117)) (node (lf 14698537163) (lf 16845586458) (lf 14698537163) (lf 14698537163)) (node (lf 9150666052579048063144) (lf 104463671476246) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 1144050656874528820) (lf 1466515) (lf 1466515)) (node (lf 123709085573265) (lf 7010402336126691033100) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913489) (lf 7010591500505180471332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073868939) (lf 927853682350473292) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 1144052857642647630) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 5903633721598635327502) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 118761215164496) (lf 16712130775) (lf 16712130775))) (node (node (lf 125906229436579) (lf 810743593928343580) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 1144050660901060720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 7969687075554907602964) (lf 811075) (lf 811075)) (lf 3211529)))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1116991671687872540) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1022431474152505358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 7969822183543728963604) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887580933094851559428) (lf 3178841) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318524477583) (lf 8855446057362144362542) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 936839988602601510) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056431) (lf 990893083426488346) (lf 2056431) (lf 2056431))) (node (node (lf 83418980732527781374738436) (lf 119855693643804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460773) (lf 8855446063959214129210) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 82472767504396) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 108863462883376) (lf 974931) (lf 974931))) (node (node (lf 10478020865789331144716) (lf 131950321729620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570810909) (lf 1144037465016500310) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733373595) (lf 7969714093854136991758) (lf 121510733373595) (lf 121510733373595)) (lf 136905641107641))) (node (node (node (lf 1351813) (lf 3522863) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 139651667558428) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 972858890016981012) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394310) (lf 990906277163565076) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927820697673220230) (lf 3514795) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1369121227842846736) (lf 7896125296833490157620) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 131405666967751) (lf 15235219512) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 14765211674) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797335) (lf 1035923580733145134) (lf 2214797335) (lf 2214797335)) (node (lf 12819161239) (lf 1144031966787190860) (lf 12819161239) (lf 12819161239)) (node (lf 5973401623) (lf 91268860657676) (lf 5973401623) (lf 5973401623)) (node (lf 2056371) (lf 108864268189756) (lf 2056371) (lf 2056371))) (node (node (lf 221199) (lf 139652607565914) (lf 221199) (lf 221199)) (node (lf 2089151) (lf 1144046261378089050) (lf 2089151) (lf 2089151)) (node (lf 6510305359) (lf 7231979438893234110478) (lf 6510305359) (lf 6510305359)) (lf 1711436586065756268))) (node (node (node (lf 1253511) (lf 3391803) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 1035951066443415580) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 1022407285701640218) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 6936696430122569564182) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715087) (lf 3408241) (lf 10805715087) (lf 10805715087)) (node (lf 16174686353) (lf 9150566944242804670516) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 1044959922079203408) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 7674728328156437577760) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 1116991672695062580) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 1144031966921408590) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 127552744914956) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 8560226106682844512324) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422855203) (lf 139653412872294) (lf 3422855203) (lf 3422855203)) (node (lf 104466222612640) (lf 9298194966416557129828) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890961617) (lf 127552879132686) (lf 123709890961617) (lf 123709890961617)) (lf 1148555360443678910))) (node (node (node (lf 1812045835) (lf 3375437) (lf 1812045835) (lf 1812045835)) (node (lf 1062952877965000868) (lf 8264952088618760306734) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8043708269824413548682) (lf 1044959918857977888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052578913616040) (lf 114359276273686) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 9150503897146556252218) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556881) (lf 990869992742436876) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 8560181053094384680996) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119859250946186) (lf 981896877879017548) (lf 119859250946186) (lf 119859250946186)) (node (lf 94905178115550791936065562) (lf 139653009899604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930391) (lf 7305586271203111387150) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089207) (lf 14765719640) (lf 2089207) (lf 2089207))) (node (node (lf 15369412773) (lf 95663149137948) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 1022399588180606988) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 6789122476433113088020) (lf 1859747) (lf 1859747)) (lf 3326217))))) (node (node (node (node (node (lf 548871) (lf 3293453) (lf 548871) (lf 548871)) (node (lf 10847144904496058220550) (lf 1035923578652311580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840311491) (lf 1022425976460066828) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 8560009907512451268628) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1144026467215704110) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386436) (lf 1022418281489170468) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909355) (lf 6936696432321592819738) (lf 909355) (lf 909355))) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 9150512904345811009594) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 7010429357724455305228) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057660081) (lf 96768163708966) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537319477275) (lf 113258623828046) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911276699) (lf 139653412601940) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 6493947546356924235790) (lf 136904298930329) (lf 136904298930329)) (lf 66528440295513))) (node (node (node (lf 1597579) (lf 3293473) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 981886979388424220) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 1022401787740766228) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 990895282047123476) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472331) (lf 3359067) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 9298185929530488422446) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 1022418282294476848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 103364428267546) (lf 2056395) (lf 2056395))) (node (node (lf 810731505810817156) (lf 138547391594524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 9298185936127558189114) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 981902380672499858) (lf 7674539165976971395084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 7010609525898806263864) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270363) (lf 17046339591) (lf 270363) (lf 270363)) (node (lf 12685107381) (lf 1144052858179518550) (lf 12685107381) (lf 12685107381)) (node (lf 1126020317460381850) (lf 90169483231246) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9187586568371679461560))) (node (node (node (lf 581639) (lf 3309875) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 1080977167783411740) (lf 3959775267) (lf 3959775267)) (node (lf 7047094345) (lf 15234924564) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1044956069761974292) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140973581) (lf 3506533) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 8265069185507607035956) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 1044959920871243838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941733) (lf 91270202834976) (lf 1941733) (lf 1941733))) (node (node (lf 3825475609) (lf 918833288956182580) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270038) (lf 1144039663368699980) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804250415303) (lf 8560136003903971360780) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 7674737351848366751806) (lf 2007157) (lf 2007157))) (node (node (lf 516111) (lf 1035953267547095140) (lf 516111) (lf 516111)) (node (lf 12819341489) (lf 9150612004428334268512) (lf 12819341489) (lf 12819341489)) (node (lf 6107619407) (lf 8560145012202737745934) (lf 6107619407) (lf 6107619407)) (lf 139104664527069))) (node (node (node (lf 1384581) (lf 3309885) (lf 1384581) (lf 1384581)) (node (lf 12684976269) (lf 1035953265466703900) (lf 12684976269) (lf 12684976269)) (node (lf 6107553867) (lf 1022425977399590938) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 990879889018322966) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (node (lf 11289668610479358230546) (lf 1144037462734798900) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 101553901350691461164236816) (lf 127558584336488) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 108862389141536) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107144219) (lf 918836587491065914) (lf 6107144219) (lf 6107144219)) (node (lf 2039993) (lf 9298167932724164952142) (lf 2039993) (lf 2039993)) (node (lf 66526426882121) (lf 6936642382528994508814) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443547829) (lf 8560226107782356140102) (lf 16443547829) (lf 16443547829))) (node (node (lf 8338730055520019054755) (lf 139654083960944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 9298276031209849946212) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 82473304375316) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293443)))) (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 139649654046748) (lf 15503532199) (lf 15503532199)) (node (lf 1026930679425286276) (lf 15234859020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 6494001592850987663380) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476885643) (lf 3342673) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 1135002771931168814) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1022435873675477028) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 7674566195271317061658) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 29139004465171) (lf 95666437472284) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 8265105217603160948794) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609772716176) (lf 990873291277369356) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 8560172046994641551398) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888187405) (lf 1080977169327194190) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 139654889177172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117012018962432152) (lf 990876589946519566) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 13872496543863466164280))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1116994970222805020) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1022413882368851988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 990896381558767636) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5301985295) (lf 3490139) (lf 5301985295) (lf 5301985295)) (node (lf 8781442908838841073806) (lf 1144050656471875630) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 16845766704) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 107762474844186) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777027746147745798) (lf 17046757404) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 1144050657277182010) (lf 12819308711) (lf 12819308711)) (node (lf 12544182333624451366932) (lf 6493974566855176880140) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 114361557975096) (lf 2007251) (lf 2007251))) (node (node (lf 4228128783) (lf 1117010363385823237) (lf 4228128783) (lf 4228128783)) (node (lf 2072765) (lf 9150593986731289870426) (lf 2072765) (lf 2072765)) (node (lf 139103322218701) (lf 7674638246268285353998) (lf 139103322218701) (lf 139103322218701)) (lf 1007707))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 1400995) (lf 136347495596060) (lf 1400995) (lf 1400995)) (node (lf 14564270279) (lf 1022425977131155478) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 6493947550754970746902) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849681) (lf 1026919677798547508) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 13154345028) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 7969822190140798730272) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 981883683739484212) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 1144052857508429900) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 8560172032700990390284) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 118760007204926) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830173) (lf 139653278638180) (lf 6509830173) (lf 6509830173)) (node (lf 12819243169) (lf 1144040764222521440) (lf 12819243169) (lf 12819243169)) (node (lf 1576312652178309198) (lf 8560172033800502018062) (lf 1576312652178309198) (lf 1576312652178309198)) (lf 1139548161054703804))) (node (node (node (lf 1646737) (lf 3195205) (lf 1646737) (lf 1646737)) (node (lf 12685025421) (lf 1080990361923141660) (lf 12685025421) (lf 12685025421)) (node (lf 14698520779) (lf 138003474497562) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803273) (lf 101165136543766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 1144040761269731380) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 16846225512) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040714415) (lf 127554087092256) (lf 16040714415) (lf 16040714415))) (node (node (lf 6107127819) (lf 139650460065850) (lf 6107127819) (lf 6107127819)) (node (lf 136901614280857) (lf 1144040763014561870) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865737) (lf 990873291411587086) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798679) (lf 14765572166) (lf 7986798679) (lf 7986798679))) (node (node (lf 10773132748219717271556) (lf 139654889177093) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 9298276032309361573990) (lf 14161584323) (lf 14161584323)) (node (lf 1013430876934635680) (lf 7010456383720266088468) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 981883680853491740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1022408384407977998) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 7010555462912068419604) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 15944059559947) (lf 3490133) (lf 15944059559947) (lf 15944059559947)) (node (lf 91277957943849737030778894) (lf 8265123225404600696878) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960662733) (lf 1022418281623388198) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 90170288537626) (lf 1941707) (lf 1941707))) (node (node (lf 46731190542357) (lf 112159112134684) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 9298140900131284402234) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107619411) (lf 5903633720499123699724) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 103365904662576) (lf 958563) (lf 958563))) (node (node (lf 10477894764999764770828) (lf 117656670355540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 33539064504349) (lf 8486511197877514797142) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107586587) (lf 6936696425724523053070) (lf 6107586587) (lf 6107586587)) (lf 136905775456473))) (node (node (node (lf 565253) (lf 3309863) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 1008918473160097820) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 1022425976996937748) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 8560172037099036901396) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198713999) (lf 3408225) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 9150422829054728552500) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 936849884207251512) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 990910675612794906) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 963865986829303854) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405079) (lf 1117004865827668044) (lf 16577405079) (lf 16577405079)) (node (lf 1761367) (lf 7969714092754625363980) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7969876248729490063420) (lf 2023635) (lf 2023635))) (node (node (lf 4228079639) (lf 1026940570734198874) (lf 4228079639) (lf 4228079639)) (node (lf 12819325103) (lf 1144039664308224090) (lf 12819325103) (lf 12819325103)) (node (lf 138553297944780) (lf 101164599672846) (lf 138553297944780) (lf 138553297944780)) (lf 2056411))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 139652338728988) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 15234940950) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 84672461881366) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 3506539) (lf 5436088337) (lf 5436088337)) (node (lf 1974449) (lf 9150548929844295155764) (lf 1974449) (lf 1974449)) (node (lf 44535523155985) (lf 15235334214) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927759) (lf 103364830920736) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 1080962875541815348) (lf 12416393365) (lf 12416393365)) (node (lf 1405189058262794264) (lf 8486466157483194499150) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076770979996205891734) (lf 990910674673270796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 8560181070686570725444) (lf 7852564565) (lf 7852564565))) (node (node (lf 123156108083344) (lf 139653412601861) (lf 123156108083344) (lf 123156108083344)) (node (lf 12416589985) (lf 9298276029010826690656) (lf 12416589985) (lf 12416589985)) (node (lf 6510223393) (lf 114358739402766) (lf 6510223393) (lf 6510223393)) (lf 140204511772910))) (node (node (node (lf 7379454317793767374980) (lf 3227975) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906349221) (lf 139654083772444) (lf 15906349221) (lf 15906349221)) (node (lf 13893197963) (lf 1022407286104293408) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 7305793441184017317910) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 12550824099) (lf 1144052855897817140) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 7305550241306580729868) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 7010609514903689986084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102264984453258) (lf 927853682484691020) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665770) (lf 139652338729044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048106303450790821912) (lf 6493929531958414721038) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2040055) (lf 14765654096) (lf 2040055) (lf 2040055))) (node (node (lf 12148088997) (lf 837765192095219740) (lf 12148088997) (lf 12148088997)) (node (lf 1613893) (lf 1144052859924349040) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 990876590349172756) (lf 1876195) (lf 1876195)) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 139650056749084) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 1022435872199081998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 990893083023835156) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 9150593962542034059310) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1022431475763118118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 101165404979226) (lf 1958091) (lf 1958091))) (node (node (lf 83418980840614172431630340) (lf 126452763508764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 9150593969139103825978) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134467) (lf 5903651734897633214476) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 114361021104176) (lf 974899) (lf 974899))) (node (node (lf 10478020867438799912972) (lf 136348368306260) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1423205656064114716) (lf 1144039664039788630) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1126020867820241098) (lf 990879888481452046) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 136904835801273))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 1022435872601735188) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 114359142055956) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842263877932630150) (lf 3375461) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124826914795094032) (lf 8265060178308352278580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858267791) (lf 1044959920737026108) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177933) (lf 127553684439066) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 1080959577006932014) (lf 3825410071) (lf 3825410071)) (node (lf 16577454231) (lf 1144034165810479180) (lf 16577454231) (lf 16577454231)) (node (lf 48934106488855) (lf 7674638245168773726220) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 114361826410556) (lf 1859795) (lf 1859795))) (node (node (lf 516123) (lf 139653009899525) (lf 516123) (lf 516123)) (node (lf 17114325167) (lf 1144050659424665690) (lf 17114325167) (lf 17114325167)) (node (lf 794715) (lf 7305766415188206534670) (lf 794715) (lf 794715)) (lf 14020088513050675347516))) (node (node (node (lf 1384583) (lf 3440955) (lf 1384583) (lf 1384583)) (node (lf 11879669925) (lf 1080987063388209180) (lf 11879669925) (lf 11879669925)) (node (lf 8560262142083443769540) (lf 1022408385213284378) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 7010483406417541988374) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879456911) (lf 3441009) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 1144034164199866420) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 15235416144) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 8560172043696106668064) (lf 17114734831) (lf 17114734831))) (node (node (lf 14564139161) (lf 139650056749061) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 1144034165944696910) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 5682263785514463297550) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114405) (lf 8560262135479863541828) (lf 16712114405) (lf 16712114405))) (node (node (lf 11208532131) (lf 1135039056419192944) (lf 11208532131) (lf 11208532131)) (node (lf 104466222547104) (lf 1144040764490956900) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890961569) (lf 5903633724897170210836) (lf 123709890961569) (lf 123709890961569)) (lf 3162371))) (node (node (node (lf 2885787659) (lf 3457357) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280492531852) (lf 9150395804158429397038) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1679437) (lf 15235022880) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 14765178902) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834773) (lf 1144026468021010490) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178579089) (lf 78074720927756) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 118758262374436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 981886983751221386) (lf 1080976069681348684) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 1035953265466703956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509721) (lf 7969669057857863204878) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 127557845188696) (lf 16577781975) (lf 16577781975))) (node (node (lf 8412526037914533249156) (lf 963865983540641820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 1022407284762116108) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 6936696429023057936404) (lf 1876069) (lf 1876069)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p29344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c0eb509b807200f41e783c90509426616683bb212f0d9c1f05095807200f4162824d04fd419e3b09066a1270b5c1b383e1077a27c2848c6a10e213ec67d88726a0cf00ec01e82e920cd423e10d8ca2a0c7015c83180a2a11b00fc7b2508b8dc213cc385508986ce0ed41a2508789da1c2a842c2d721051f6636f87d8a10700e401e870d0d4209fa840c6dd0c7d41c63ba857d0f4141ae37182cd0e1933961b387770f45185e2fb875f0cca185a157c2af007200f483586a919ca1c2413f48c591c62312672c69d19c9419e1b383268fef23bc3fb8056a0bb13947dbd05d00ad0abe34e82af19cb0b5c3884ca586520d2262cc7510d6a17c4193832503d20e5430387bf126f230c47b890485370a6c10b45c1a0e617043d2481591f62052473c58700ed17060ad90708b63240c4738726855f41ac83385b10e661cac2e087a50e1219c47db8ce5195e1cec39986a90d3a012c024804d009e31646128ca5055e33642ab828f0a7e24da83fc89f101b23f440645b18a0613fc2d8506390021fd242ac82503a116c63db85b08b831edc2e0850320c517063cf86710b82215483d45c18f6e16c427685c110ab013402587330e7a0d222e0c0770b061ed42e088550b7616f45ae485596d2171c5ce45c18f6e1ed45d987b70f6a2e4c2e08b5e90832154420507d885e133283dc58720f3140c03b5077809601341a648e991ee23a439348a191de2282404c8fb101141d61b387a4900323f4400507382ba41c60748076a0df0ec41a2506d809601341a4506b8e561ccc1b387a2a0d30b5c38650678e661a74395866f0e1611643d0506581d601da831c4ff0b6316c46755061912214c23fcc0570ff2228a82ed05d0fed417e450905d91de222a416c8ef1059416e4e789d100ed4166070807682fb057c03b417b82fa008c0bd42dd85ba0b6c03b5057858a415637182b0a0a714741f9842aa0a30d341a2810102a204da821c7b70b46168434f904290cb219443588b0a09f1ed43bc86e50fb140ae81587d8913723dc44d4887917a221a826c0ed00ed412e4358864a05f40bc57a504985860ab2468c8e311a140be34a8691205d411e7d388fea08b1bec15b82aca0871cdc3ee5041a00e1ab245bc903116d220e4868882a07f037c05e503d84ae401281dc4170c4940e635e87cea06f11ac24f503588ae01da819c7f900ad40c6412885591de215242cc8b510b140be3be87d6a05b18dc33c502b8e720e2a814c6e30e21235646a868ea04f1b7c3eb50258d8211d480d47c38f5a1f0a807c77b0fad0be63dc874305ee0be480785a68fd71fac4805023a01a1ab2453c90d114d3e36037807303ad22ee2148f828fdb1fb445d458d8f723e322c4c58900e61632810c7830ab5407e3dc83c30ce940763dc877b07861f6a2acc7b907861f722a9c5590e6e154a80dc6e10d5911ce23b8473005d4066214877f0c82133426182a701c202ea316c5f30c59405e2fc86e708521dfc320501588d63f4a809c75315a1234e2fc85fd042d1fc63f888d30d1d1f163e2868f11fe243446948af8fda22ba454c903115140460488173201f11e40174f998f720bc47cc500d88e211b4017500b805605e2804c6450c4d401e2fd85fd005d40161da838f8f720e3a801c90710ff238c43f50018b5e1b243e94ffb876a3fea7ffc6fb1ffb240448188dc9fa71b347e94ffb85e23fb63dc82511fd93fe64298358907b02bc14b47ef8fde20f2467c8f7119d3fd63758ff49fef0ebc7dc4ff58b962b2a7f9c68f115a238c46a4ff185ae09f27f7c6b10f7b1eb43de4fed87460e2a7f5c8a7121a23fa41dc8e310753fa606180c1004601ac09b4fe786ae015c42b87f991b61fe27f2c2f50e8a04141a34fe387d610b214fc04d0c620a7c10b4329807a08bc0ef81fe86430c8439883289fc314742d04fdf81fe03f43a242eb85d60e2a7eec783026d3f6e17483469fb300ec3b0812a9f071e047c14fd78e721d0c2a84fd58076055c03b46398bf218e43564ee5809e0fc4235842a9dc70134126824f042d3b76118822f04f93b6e76d8439086e3b7276dcee3087e3b6a76fcfd51dca10dc76f4fd5887a110c76d4fd38f7209443564fd188d61ab2091c0fb02453f3e07d815702453f3612686cd08de1ab27e5c04f08a201da7e4ceef0dee3ba27e3c0ab0d9a09f27e2c38102ed20ae1e683d71e31001647e882a80030034002800100ae10643f9887391f621ca7e1c7b50ee23ef27e0c4f900ed3efe3f888ff0f893ef637683bf0fb13eee128828304fa0e4404180e501553ee63d986c30ec61f3a1b8c3711f6f0dcc03b4fb588b601da7d9cfb30f8a23fc3f8885b11ca0ddc34587269f6719fc341872706ee3ec647488f710bd3ebe07c81289f2b1edc7ca4fad80d6162a7d5c8810d1e1fb446b4fa98dde13327c5c51d0f6e3e2c2d3847908593e9e486885a8a170bcc1b1820b06891416282806f0a153e167c285a69f4b1ee4128838f87460e3a7d1c6cb075e0a027d0c5f70c2d3e7e3c187449f3b1edc23785a49f370bc43a24f99876a0e2a3e8c7b30fa13e5e3db851d1f2b11d42cf4f938f6e3e2a7c8c7b905e20e2a42ec90310b93e3e17083769f1b0bc412b838a9f1711d428e85a69f130fac225875f081d3e1e3d7817106f53e162918525005d3e0e2fc86e9042a190233ac77d0fb919ce33980750ce9) (ReplayFast.packedGroup 6 0x418e3a6856d0f1941463fa8843058140ee06e8076a05714742cf5019847a3fa63af86769f8f100430245658aca1e327e2c7711f7f1bac3eb4fbb81be0302262c69f09893ece1f5842e9f1f158c3c64f8b8dce40627c2c04721a53486018906298b31eb462c490d8f723eea481c7ad1f650236024808c91fb17dc85f48fb803a41f247bc2f51f7d23d6280907a91df41dc82848ed8f6e3e12475c0391f8d23963b7903a91c71ed481548e1809e3e2a46dc737216523660c88d2091af1ec47c748d58d8242da14dc04d0535232e17890889187012c7f4412b807204aa460c0831f8918ae2f9862a8c5317cc314437b8f620dea302c5f10c09046e019811a8c4b17cc31241ef806a07ba202c0370809100e01b8402814300c4050409d8062027204fc031013d028e01880a2825f010c097411f8066047a058c0410161081e0228206840b01141024121806604820f8c03503e108260228208823b00cc08e441b808e106a20ec047083910660238418883f011c20f46278be6189a45ec903118120e6486883887d324341f4488d921a232a3f2c8db0fc920be46d882e900b236c402487991b6223243bc8db10f11f8e47787e290e323bc438481991de2062407c8ef101d21ae4778876909f21ac427482190d6208244bc8bd112d220645e8880903f22f440f48b591c62352449c8e311c1223e47b88f4909723dc425487b91ee224a437c8f7118521a6434888e90db21a443d42e7916a0b9a433c8b510cd210e45a8842906f22d441b4831916a20c23fdc8fd0ff51f8647e87e0908f23f4437424b91f6092a3efc8fb0fbd20ce47d88328e4f23b4393484591d61c9a41cc8e50e4d1a3e46c868e8ffb235c34743e990da0fa2173c84705cd1fee42282e6849720e412540578ffa015a3fac7fb00ad1fce3fa80568fd31fcc02b40138fd2004a3f2c7e500251f9e3f380128fc71f8c00947e18fc2004a86cc4010d6e1d5c2458095050607a430450098da217cc80443778f620dda1bfc7b106fd0de63d8837886fb1ec41be45998f5e1662303c5f10c0d18262f886088973013c25c50c78092431a85ec6c1217942ae2fd90aa8fb31ed43ec503f809240fa840c5f921014216276908490b71afc42d50a78d7e429a157c7b3055d414e0279052a0af093482b50398f6640e2813c7b5204d403e3da900e9fbb012c7ee429f84620a7a7f1c04f1fc540063d990009fc31edc7f042eb8f720baa7e7c03b1f9d048e01d81229f7b1ed47de4217809a085a217c04f085d10ce0278432885b013c216442b809e10aa218c04f08611f6e3da87da8faf1ed43eb47dd8f6a1f7233ac7b50ce9168e3db85a28b431edc2d043938f720e4a2d3c7b70b4d167e3db859e8b4b1edc2d240ab807202aa0f3c5fd03cd0fd62fd83f4825300ec09441258076049205fc049017d030e02480c28c8317e43204faf80763eba09bc04b026d030602480c08177012405d40bd809202f2093c03b024d435e01d812a8c3317dc30c461d8bee187231fc5f90c7d18f62fc863c83ff00f40ff440d807e1032205c03f0815104601f8410881f00fc2074413807e104a1c5c7b907150e363dc838c87231ee41c8461b8bee186a30fc5f70c3d1f563d987d48fa71ecc3e947cf8f661f3a3e6c7b30f99432e02490ca962f1eb458b50c38f5a430a30bc6bb0c2d234e02688d29f1300fc7c447df8fbe004a869c0d921a5435606c8fe6a1a710e482e408d8176022c04686aca1a3015c08d880d0fe9433e6ee81a31d7d3c967928f210f163c52866c42f0bf60fcc3a2451f8a3e148401750cb81c212ec86344b989720fc421650c98e5a1cd43d050c7811a02f258bc7af0f622c5a862c75f0cca1e82861c7af17811eae3d590c1809e154a85fc5fd0d4a07fc13f50bd85b213da786cdc9051e3c32833c13320cd42ee3ba85550e5e1e9283ec02708ee41f23d5c7750aa615541f9842c8f531ea439487aaa1731e6c3cc8160a15b239c2f750ab889e11541fa48e78b0a239a695c183031e34aa84ac15302a21e92842c6e108d61322833c5830aa53efe83b80290202085c1a643698eee41dc1a6834520a204cc1b4807692771ddc33883690f4524067498e67036a367a42dc6e109da1c4227bc6e109ee1c423dfc7ad10b5016684a9067055e42b48558961055e421485c90ad215600fc30b89cf0d6a1d543d68039007a019c02c82d704fe1ddc1b3909d0d423b8c1f08711068a072426787310f4a15742f1893b0f7e22de2ed88b71201016602c8fbf076642ac4b74fbfa15601647df50ada10a42b485cc039007a0e5485bc2d7050942d60a18fe6a15b016485650b38e5e15143d250ada15a0ef44b050ad87620ef47dfc03f0c2e3efc4e7405980b2019c00c80690036019485650b18ea21ad4857c7ad0f7d42b63bb836705e20ed4844834711a6085c32d86dd0e161ea431e85490b1613cc21550ab8ee21f62854cef91c560c1c79450a7807200fc27d84a8a14b0d3c19047c18f5a1f027c7c2451f1d428e13086aca143382469d81891d29427e37084f30e21427632d909b8dba1c32849c143045a3f9a442c8e3110934c66908d3103123a1a690c183031e34827dfc6b50eaa1eb44b78945048a0b841bb885b9f7e216a842d09521260d9c3bb806700b2421432d8019042e426c1a287310f4a01940318039007a0b5c13f86a10e22)) (q (ReplayFast.packedGroup 6 0x27fc3ba9027141d4a3e87f89f924fe16ac500928f252219ae502928d13fe15f43358a0e8f570fbc20583eb0aa119ae3ba87a10cae19ac3d28fc50fb60cc43d5528d8b8e4a32948d2790c0a1914940d281140d4a3e23288c71102121c26a928d93f63f14507528b918a22b2944c3d70f494a1e941848aa50b181424392839102231a940d145141d49fe36587cca4fb115c209527b8f6a1df490a5279a4f228143ab89fca4f349ec93c89f4a4f749ec50686c324f6465c506527b8ea627f293cc75b13f949de3649196a4eb1e043a2527384fa0a0c16a80aaa06f13ac81b5271917a2372937c64b0c0e49ac3c7526d8c961812935c8bd11e545068a088f8a4d30e6c3e152678eee0d847ed52658eaa0e6485752638c463e02930c7530f79497e92c8153026e151419c9256a4bb19c402c8076a4b7141428780e109994966081810524af1e643cb8744a4ab3f7c91d51d3885e10ac77291d2a4a704140818744a4a3020406d80ab23f602ec912c46b0dde4892927c6e90559493601280dd042202ea925c17722ea02ea924c1530a9204da923c0f1023d4916348869f094545ee33b917b0cf912a625486970941490e24e84910d59490617b825b072148fe08d923d86a6204e42c8812a47705540924fd1881e102c3628fd0a47300c406987e8a46f1a6435584a4a46b00a40128176a467116c28792318e0a1c0435644cb8bba1c42262c4c5099548be37287dca45b03b4287522b8932143a914c0e70a19489e348869f09494896366918aa44701d4036850c880b191420252218f3e19ea7ffc6b11ffd487e21e87f6a43b1df43ed463f8f021ba410a863e86971a5c355827c86870d2c39c8342a437222c40cc819025d397e0e18e5ea433041c3a2521781e2047290ac2e90e89484e0f181fea42317742c5520f8c1e07fa906c6110cf9002608d80090139482e29b858aa41303ec0924337866e0cb43a2520786761d12902c611081d480e3c18554a403124c20551ff810602aa8fec2f5005d02c603d80b0a3f7020406d80bca3f31d0439a8348a3ef02148fac0e7015547ce11a81fe9fff3ffc3de51f188e6474a81ac03f206947be28e8554a3db1d5c3ac874b15a123c641c88f0a3d724dc30251e98196032476451e781ae03346c951e58f0219028f1c44519b944ee3aa913aa3c31d0c2aa4fb388963eca8efc40f094547760ec81eea3b71ee41788f9ea3b3056486b503b82ba162c03781d6856340ec15851d781ba03028eac6e7042619028e9c6e70d5947460448178a39f1e0410a88eea39b212c18651cb82320c328e4c7490f81471e17883b50719471635087dca3871adc8c351c1900a20428dfc465091546f608c8532a3771d743d051b98d960ea43e751b78eee45da8dac215069946ce35c87c2a363040409b510786c2441a8d7c2451f0d46b636587cea3571b2c8d4c3af0f9d469e34c8f98a34b1b9c3bf84290c79468e08c8a76a3430e6446b510785d2441a820c7530f81238e1dc83a52082238c3e7519f86ce46763ae87a4a3371dac474519981d2075a8cbc765075a1f3a8cac2f3042d464e341837ca3230934140518f849a0ac28c6c7670e89462e12686aca31305c41be518788021822560cac109a62b228c2c3830e891fbe23986ac8d1f02bc23182970fde1a3a8c1c57d22f146061cd8a76a2ff13ac23591478dce451a8bec7710fb545ee3b98640a2eb0edc8ba51798eea45da893c755224d45de3b0836b0f4945d612b82eaa2e70e743aa87c097131d243a98b88a2e320e447f516f8d560a028b6c0e3094545ae036807103ad238e348869911c5410639487310fba1a841c5438982ea05cc1c4904090832104160516980d6143a8b3c16506f145961c0817a84ef09dc356513f873a44fa8b1c80d0fe545860fe915f8d8e187a8aec6c5081d456e170837ca2b31bbc35651578a2614b28aac2510715454e3f587bca2a31ad43a887bca29f022c061514d84a20baa85bc46f216d452e27585a90bd545262428909103e066a8a3c42909850bae1d082ea87df0fbc20551458ef21b943eb5111876e44428a1c86b111545064628604a27f04640cc513d8c8615743c6513b82320e7429990af2273225c4845137873244d6857904706f144ce200852d090e225643f8894a263059486f50ff8b5e43fa897c45d0c7944b6320863d046619f2895c1a11ce91086039851d1f2610842bd85510aa644a60808fdca24f0e7485751258ea6439a891c6c30ec61f32890c8e50f1a2234478511f88ba3db288ec8d111c9440e3619102a237022405d51198fd623ca3e2c4630f89445e28e85a6a22b1d2c323878ea227210c3fa511184ae0e2a887c08901850afe3fa8843057d44363238fc78d6e3f1a885cfeb215d4426200855f0a261d5c29651078ec20c92882c12f102a1fa2881c7631f4144063ba80710b061ea47f487a4a1ff1b243e650fd811240fa87dc089017943e60808176a1ef0ebc80050f589d611ac26150f38ee21f5a878c2cb058e01da877c3bf0dda19d2876c60521d714b4874c897118d439e35c87bca1cb1b242d687cca1bf091486f50e3874a3ee2870c4750b56167a86fc39b215e4376823837aa1b7038406050d38dd6403a85fc0eb03ad42de2d4859e8f8b1eb4122839b0f8942ce1148fe6a1131d743d1507d847a19da83dc2d505a201da83bc87b1155) (ReplayFast.packedGroup 6 0xd1c644c14d01f20492619cc8918660c0c6154c89860a0c1c64452cf90ae0d521a0c3e706814b3624c80aa9907089c1108c82a597033c06b8c08a5931fdc3f98803001320340044ca389361042602cca3180a063c6194ca38322328a18cc319256d4b1e66e85d919c14b1604080be9947064c5fd4c95992a32ac10e8ca2992b08ac1108c94a587175c2ea8cdaa58322d4430837ca57f33b4533c5f70bf2299a95ec15521ad4aee1bc92b983322e1640f886294e32e043228b84868314e41a04a6981f604a2533ca7114d219243258a66a56f17dc2fe89eaa56b4ad45e1864b17954ad632386491789313e0238043189d4ace6768ce30f1632f2537c45d0cf129a62fb85f914de191c53452b186fa1a342cc4c298e6a1d0461452af8bee17f411c81fea55b08e413f50ed8d6e1004876522b85b21c42488c5f70bf6103a47ec06300da039c07688fc921f243c4888076a40f124c8a1c453081941b6169823f0e1929d639a874120d929c62fb85f914d629d43228a70a05b055c86b405f8bee17e4030805f0ced31e6073922a98ef444c15e4c29826a0d22611c0e70a0d27ae11b81fe939b31e463b8307185126862fb85f912b701cc038867692a703b428647f988a2254a18fc043063e360a31dc7f90ae90d0622285d3095a106419dd14309c50c7e0228dad008e374c19d83351b6e0d043b087671296376431d84510896377418f8dd08c771d9c3b080451b5a011c6e986151ba2254c6ee831f8f1618ec4d08da70a560c7c6b9494b82a615241f9c44f0b1d0d060228dad066a36dc19d80471ba63ebc6b983f31bb2054c2a4844f0b1e3e243af87991ba20ca41a08ddc87e73ebc6b980451b5a0cd46db833b008e374c4a5852b1ba2112c1f9494b808a36b44a583071b4e0ca4307875f1bba1e2c4d043f39f5e35cc19d80471ba63e241f586150c1a0fcc6ee4953846640b231dc78b0c06273230ac3eb081d0fce19d80451b5a0cd46db878b1342256c29583071ba2369c30a840e8683369c183860312a50cee0228dad008e374c61283f302a61524227858f00960d0419d83350f4618dc866454f88ea13221f9c0451b5a011c6e98c2518460fcc2a6854f240d0fce6ec80451b5a011c6e983f30c6e18ec6ee833d066a413c6db878b13d50fce0228dad008e374c6128c2307e60cf41a083351fca04da1f9c073085e0fcc1a092068c7718dc31d87a09fbb3f7490352ab85e21e041a352a985ee096c1c552a78c3e08e47d052a58d9a0a0a936c74b24d94a8e07280ed094545b6075916ca543038c2524a0981ba446a2acc7070e061ab21c6c38d14121564507529f88de16a42d142f98e860be294ac6ab04b6097447652818e260f5c3d4527986e201dc33887a893ff100494244b98afa1dd44ff85030a020dc43d287a90e5e196c25c855093ff1a7c34b85ed0e221c2c0e989fea37311ac2769146a23b1d748dc501f8dba196c3854a018eee0d1a4ffc66f05b91c5616e87138e2a1a4438949fb8d7e13ec38548e58be623922acc6df203d0e3650783c3071a1564500851d13fe1cdc50787dd0dd617344fd4a0d829e04da2acd11d071a1cdc2ac438d941a27fc1c68a01141e49e42e392a2a4f31df450751218f7a44643c6511d941a27fc50786eb0b8e27ea80ec77b0fb5283680e8a0e941718943c684150aba15424fcd2950df115662ac8a0e871b0e3450189f90b8627fa503c6d30be61924890438d941e0f0c5078a07071a45f45054a078d9e1b443ee8779140d0e364fc89ff141e0e344fd89fd8dd619d21c6c675071a283435892790dca281c2f9864913fa1ef27c5c88d11fd27f688e890693f327e4507877b12221b3c36886d30fba281c4fd85f908ea3e4c0ba8f8a93f3283c3bd89f9245e169a4fcc2f1141e1dec48789110f7205cc0ba90070e8a4a7c85b89f9254a27f2917c69f0fad281648388930df127f6507838d141a4a044fd84630d621dec93c87bd13fa241c43f8893090e1be42008a050ebe282c324922f140d4a06358927925024a82952ca0f216e27e43bd84d5254727ec3758558a53f283c3bd929f1f7e27ea950c6f91ffa1ef294fc5c514050be62d3847b05f14a7628e8550a53710a43bf855090ab1fdc42a52998eee27d2940c643234a281c324864514161d7c502526b8c961e32917c3c3245d469e109802e9f37196c67249f58f723e6a0fec76703fa24361d58322908b085c1a2483f88ea130a3e3c0d1057a0274400883e8cd749ac3c6438d875e21144fb89f5108a27dc3358763140a27f41d7900113f2100435b873124f21f1c2d58a010a2a11944868609117e229c2cc8163071a0f0c507490d921e07a448649f5a34e1f4a422d2970cd61d944fa82e10f621d8c50289fd075e40044fc84010d6e1d7450592810be249e43e385ab140214542328839117e1814325884514114a5e1d786cb0fa54a5644788de908b190c93c85f10d6e10043238845140e21fc36e8487099e1c2a949c6dd0e1519ae3358a09141e4a463be9026a51f15fc2f6528d8dbe403a335c66b141643fc4fc92790d660ebc7dc87d1140a16ac32589fd1402100428a84650c0a231c4408897090e14b426a856313f627fc8698a0ea5031dac940466ba1fe27e44fe927f0b56280494684010cd54a3687f89f924fe16ac500928d0d6e19aa946d27f0b5628049478a09251a))) (q (q (ReplayFast.packedGroup 6 0x158c7bd540b855a0aac37790faa813054c09b524f842a493a8dac7812369501e3248bdea80b14542cc540385024c748c75401a65e3e8422892a6a347468c57853ff855a40fc15a52a7a54e19ec7d053fd8b1e054c0af8342a7f7085c1a145b18f5e14542d84a078e9a281a17cd29505f20e4a9fcc2f1207a14740ba852311de084401753f78eca46aa9dcc5af27714fd611f84510cf94fce16b93f18d821c429f7c151026d4fb688780c327d7022c1c853e984aa08440f353e78d6a1d4430353e588f600ba9f1c52308f2167a7e0c4fd1f814f8637084c8a7af1b04128827ca4834f5c92052c18f624b02822c6e90c7e08543219044a7bf09447c853dd849a4f6e36086aca7b3147485b53d7804a00a40bc53d58daa2e2a9e9c6910e521f7259ac6b70d5e2cd29e8c025049e49ca83cc50120f1411e932904723414f3e170839722cd4f361a783da96ff192c5bf468f8db61a3a9dbc23d276d206609d8818a4bb19bc92e51f18bf247c21c4c7b907110036069800c840f08841034003808e000a91fc143247d433602790cca6cf01ac90451578ea6455a93ac8d324e944060399100a0cb012c832490d86b6243297bc14325ed028606880a0a31b17dc8c6522188f24d9a836c6c120d9445611f92208beb1dac88a43e98bea0fa29d6c4550b1d4cf611c933ca60311449d6520f8472483a188c23706210cce0a68332a41b08e4906526d88ae4c028eec21b23b923f634988fca3d31abc9364cb18d2632c2472c6d711c947563c091d48163031c05851e7819a47a24fbc0d923cd0a6e118829a91971ddc465412b82aa04aa1c6c38d13ed4ed606d93b4a7970554904431f80820c7a30ac44b0c294b1606d92c4a793115448851618ece4582157c695055d3f8e2258fe285db0bbc176507f828a41fa8c8c2c523214f1e825890b0f814f163b89026a78721941be53c185d20d6c0fe53bf8cca1d7c67253bd89321c429ddc45d0b2505f611d817c8c33102c30c840ea7731b243ea53b785ba19ea99ec45726794ed604091fb27671bbc05d53b1a1f64ebe377911aa34f01348d353ad8c6e10b29d5c69709914ea62be8552a74f1b0438753a5824a435c0fb9316a747037c88d53a1804a0a7c981539f8d421aac266539d81ce12648ff539b8d221a8413e53998eea156a7dac23d1f694e5e048808f0d590bb6176802ea72b1b8423593938d7e1ab29c8c8ed02e600ba9c7c6b908ca121a832c14f20c94e3635f846b210a4e2e14c938981be02329c3c463090d2436174890ca70b1d7487f53838e5e1cdc3d248db8aa61dd446d8550a703113421642b385662d742e58b92856717342e48b5e85570acc35082aaa6ff17cc36887f0a6fb1cbc3ea537b815e35a29bcc65b0f514dde366849ea6eb053c09b85250b3d4dce1de87daa6e3457425244a1894212943628614a6df0bc41da9360a6db17ec2fb8073081d4dae06e90faa6d31cdc1a34fdb86b63f6a9b3c0270056148c0bb85a4a6cb1cc41a35363815e375a503c76f0ac6281a9b0c367068d4d7e3589264a6bb094c04953118dba18f290bc13b242d003698884ad00194d6e81988a30af13b962628fb3265e3b9437384c8a6b3102c99783ed098548660849218a6af01ec063809e8c331b1430c532787ce4c9a9aac1d904094d4e01b843f20654d462278076a69f011c42a534d889a12fc215534b883e21b402b52cd81ce4b329a4c7050cf94bb618392eca68f177c9a2c15d0b250a1622e933e84f709ec34c8284a6870bec1a953418056481299fc15d25f949d6014821705ea49d299ec6110cf14cee22b840ea6731144217533781c64cd624d80aaa667057c3cf845d0b1d4cc607180aaa31b0ba48c6532f87d6112c205532d81a6121404f532b80fa027a994c77b25f50036445888910d62004006932788721062992c23f00ed4c8e9298136a6430ce419f8744a63f113c21548239046074298ec08101b602aa199c0f9026d0cae199832b0e894c6e11c8fcaa63302440bb400d801a027a900c0fb2401487e023921ea62f005c00f8076a62b005400e8076a6174c2c09253139fbe0492988c439095a138a004c8010011204e4098120a61f01ac0378592a61b0fb42064127824e4c2e7ec8fdea6131dd43b9842e86230c440ff5307847e19e2982c4f511cd4c0e04280870d5920660788818a6031844206520588ae4812915c6c124554bfe0a991b0a5fb00e40718076897712ec26086ac880710dc1f384190806211c43a52fb8dd61f7297cc749215d0a8e35d908a85330a6415186aca5ef03cc183811aa5eb01c403986370cf5483622b920ca5e7183c19452f1808a188e3fa885906a5081e022843d0c461fd441b8206a5df01bc036840f005a07fa83fc11d20fe15d2976c22506a54bae218843300de009c05f520182b204927d6c06f1f5921de10b80250175000e43b9033000610627dac0ed1f693406229920091b3236468081871a094ba63b2876303fd3b7676e829b068d4b96044900699631a949724c339866321c658830918614b9e0648c1ca3531b2c39691a8a5cb0a0c8f98280a5c70d8495b4b7f8c922dfa847c3050286046a641cc83211e3242970c149028230fa96fc81102394b7606d92db810202ea96cc03d00720a0a967d0330f164b3a96bc07d013947ce2fb85fd23e54b560ac8592a5a7115420752d1864a) (ReplayFast.packedGroup 6 0xe6c3e08fdb1912413c0fa4a898766437a0fac2e90efa0d6c1a28201120a223c48388d125f643bc0fa8b95256a3e3a501c64b178507d63b381f5064d230e3c2858905d21df497d8a5f148629541ad8fdb140e158c1a28a5d042a280c46194f88d170ba43be92fb0f6a14748779287231a413c3ec835b1fb61a4434f8345026a40ac88b85b9286205dc0128083042e01d491191de83ef0b843a688ab116222bc43d884b209614c4186837d0f121a2c39341f383e62ec45908a6302d616d43c281f70b122e6c2b1817b1d6d07de5d893290b962d9a0f9c77d0fb21d340fb890510f607cc5448b13156a28a428a81190a62158c587932929812a268278b170efa1f640f98a890e9a07dc48388d1120a2e4497d8515111e1d345638bab16c208045cb919b069e0b7c1a24a89a6521d340fb88ff21de2a22563c74d29d214545b0947b23360b845704a89951253ec3588ac729dd07de3de81f70d622c720fbc7bd0f821ac41cd8a5e83e70ba43be835b068a3f6c64490ef07560c840fb81f3209e085aa80c39b0f8153fe237902aa9fb09ec36381fe95272b54a768a92a9f72b8454e83b3278d53e61d980af1b854f1e1cc93c697572d8c2e38b9897231d345898bad17222eac56d86b10a261db42f9926585c245c4932524f849a0b0c9274ac79f4e172c56394f787664682a7ac90522a153ce35788b4a9e32f4c5b38b9b140e2f325cbc74d0f2251b45cb51899f4e46225b0c5cb16c153be5898a9715b653b61d99046a9d32eb4a3d8baaa35f0ecc8d74abfa9d22afa8fec2f323f953ae7a08f450f163ca2a74cae109aa2b1aa6dc45309855336a668b1c972b2d4c5cb94db1729539e2dc8f96a8771edc28e87830eca4852943c77b0fb907ee43f88c50be21adca1d90d883eb07ec0fa821686971adc20086bd0f661b8c162918b049a11841a5828103d202549439186a4fb49f420984530e1553962009440a9c739247be852b1ec5538675e81831c911f562d687d4a1031e0484054df815e3582a6dc76b0dae536aa6ec7b70dc63f32a6dc6470c4d53665d985cb16d14f1e9e388d6a9af36ec0d88ed6a9ab3d0479d852b1c554f7637193dca9a711542c954d1a71a216aa67d39728cd53365878b05140e2c6aa65ceed1c92063c6ad54c98eca4392a63cdbb038639c2a4ec4ed293953161c286aca9872b542e68ac695132a5c2e58a88a9832c4c2e58b04a97f13b4a5ec46b094552ee2298412a56305c4a1048a9840251ea42ec8a910ba4ac268fc1951a3d22e645c85daa88b4eec22e9444a9731b9431e48f18eda23c47c7518b8d9646a48c550a58a621e5408690a4a96f11542094fab9f564e1a45cc89311710dfe0b8837ea96b1b0c30f54b38ada1d34a29864b295a231438e88f90f1952c601f803d0c3d52be22b87aaa95b1d3420090eb28a552ae06e808ca87b144ca1e54a9849a463c9ff91fb2949529e9ff8211202152960ef827ea94716a4a50c46f0949042e09a85210215466e2f9919aa93f21ec3a987ad0be23f1c20088e90f0e14b2a4ec46b0dc21afc26190850c2a128c05380a90175510647f88a728421454482887b120e21fca2091be881f129420784a6a93711249ad549982d61662a4bc17102ca296a8f7c57d0eea47baa4ac137068d524e2009386a92304644b0548f8dde1322a46c1430a61522e23188b48f8b1ae436d87c4a9131b6c45a54798f1a1054a3c54879f4e229c28a816b28b151e62ae9478a90b01340278640a9071aac13f54238da2508aa40c465091151fe0b1903c8c5b14e4316547d83be085aa3dc6d10c921dac31354798ef64a72a3bc4dd019e1bf4a3ac685091151ce3628fa0a8e303cc08d546f806600dc299546d8c921dac3c7543f8be650fa7efcfdf02514fa617993e8a8d711d42d1546989aa4e1aa33d21902ed519687486088deb10043ab85f108ca1acc462887f116a3f1c37a8486a8c71dac3125461a50646faa2fc51d0e89517636b87f0a8b7229ca104f8f8e9a3e3aa2cc5990d1a0dea3c8c74d0f21515e36993c2a8ab1a341be5453880247a2a28c08302fd513e10a8344a89b05aca10544b8f0208541a453f58c7e4fd47c154498dde130a7c7c76d1f1d511e039944580e219f29e1c4d50df149c6369864b0d5e100426a91e924e21be2713d02d1c4d3a769e194209c3f3a745348e1ea887105425b5441831214caa1fc76f11d13fce100834f06890dfe28a86d5048a1ec435994211fe61c6c391837ea87b158c298543b848622d21bfc7b1115622c4474904b0d160dfaa1cc45508153fce2328ff2a86f1a5c3558282a86b00f401c827aa86715c4a075431804e00ac0bb440f89f2103aa17c45708152d1635986af168950b6275942b88d612927f9cff328413e162b18ba69ccb39940e18d9c9ccf12b47c24d9f9b3e070c7334d7b835a06c46bd5429a852396c0e18d94a85306b40d88d78a84f377c0e18d60a84b055c90454238c921bea5f7c64b17dd4a2e3ab84012516508628a941ca83f231443f90d8a4df1abc9374d118322064c688541d88ca1662a0dd303015550669ec8178a82f20e445f528ba5161822a0ac6910d3e127a1f6c3ed0821504e3ab86af0c96145420084650c0a4a2c2cc458d87821632805c027201550460158128a81f015c43484e28f231db42b18790a81b013c213802ea25f163c1f9912e9ef7)) (q (ReplayFast.packedGroup 6 0x4fdc56f51718efe45c29e6c3eb08194bae360906a8fdf1b843f752b58d72522a943c2d724d71b0484f522388ea169a8f4c69f094d477e3a5926a9577136c55d4fb18f663ec28edc24d280547363a586b70c0d46e636082d704f64e6c13e91f727e5463e377918ea31b093437182c5055944f627d913ca30f05aca0e51718852156a843c6e10d7e421a8a9ce2b1c12061c0c98df923fe344a8a6c6970d3e1c3289ec6bf1b85097e12f826d0d59445e0c68d3aa21b13ec38944078d8a4034203802ea1bb0c846448554880f101c24f50d9873654040b290dca0db16e42cf506182ce5082814c62f0ab53f7e08683209faf09143df4fb18dde462a56acad50f993e8637094d09f0f1b0438647bf8f7e0dda1e1c74d08020f0a7a4c74d28792ea62f8917122a12e660ad81d696274734482434b88de16b41a58ad58e5e167a54bc237273641b252ac51d0b4e3f8423785b891e3454c47948dd88b6141a335c24516c50f0e325866b23d107de3a6910c812f025c0fb83b5077a2c8a0fbc097243a0f0a04bc097152e07dc42e88f1077a2372478c09710ba07dc54b921d11bb1ebc5ce8ae70eda1a2242eca55243a29920fbca97012e23c442e83bd03ed217654b809711e240740fbc16b0a2a1ebc57382e1072e1a2442e81f70ed623742e5944d0b322f3c5b48b430d02118434291a5228e46e432184cf0df22f520fbc16b0a2a1ebc08c81f691e323c452ac3bd14c923c63c187db14c90c3616b885a83e705540eb4097812e1f541e14097861a2ea42f8874d0f622e6404b83b1077a29945ce8ae7279e144c3b682e11f61025e5cc87b1061a07cc5d4864b0bfe17c437980970f0a295456a8119072e0b844788b9d075e2c4a478c74d11e12b563c2858915aa2b9c2b18f7f209e19ca52ac7b10e9a286452a82e111e3144c4784b99861a07cc5d4864b0d5e025c3a682e90eca0d6c1d68325064632240f48607117e231444688f917320ef47c78b9c97330d6c7ed83430efa1e040ef822f1732085a5d6c5f90ce633b2186c30d17560f0a186c097061a2eb45d58a6515ce04641cb83af02ca2f167158a691d4d2eb68d4943a97532ea43ea8bc897571e0c9b94ba99fee025a58ec08326612b6e170830e94b30ed48a647d5877a4872186c30d03e61f545d4864b14b21bcc04b8785075e2a5c56d8119072e2ecc589c3bd209e19cc714902d257a0f7254bd3f7012d1f565d980970d861d8c2fb8a590f66238c1de877d1f7a2c4c8cb8a9715b604640bd816507663f7c6f741fb88c607ea1a5c6c90fa90c367fd8b1283e72f1404b8bad03e60c345ea88e316390c3694883c283e7025c3a6830d03e62f52186d291075e1af48cb8ae705c229941cb8119175616b45a182d706962ec455188bf119209147d3884f06ee0c341d893cc978b025c1d78bc49b870b348144b85970a06720f9c3bd03e52f2e3b68bca975b2ecc9488bac998b3fec58e4bd38a3a476a5e2cbc5012d2f369cb817697971d342898563107241825e2cfb917924a445e24bc3826a00ba5d8c6b7230e3f1c0f4864327361c325d5c6bd0fa52e6e174835b06892e66100821528f62f3a5cbd389098d2d8e36d84630fe107ce3c2877d21de40747df87d9209e07cc2c48b9916c62f2c1d98563082e02bc7a492eb1b852e460b88f8710c6412c457890b17212e562339488972342bc340940483e72a8c3ec8a9c812f07cc04b8bda8d13145408c874d05c205ac1cb81f70b321a343448fb106f92d867cb949d0b71025e04b83b516c12d9e350828096c31d340f9809707622c8c53283bb0736540455188ff048a05947d3837a963704645494b178d763e82587c6c104fd08461088344960b1d0c8fe84790b4d2a4e482887b0a61270e20383f4937f4f8c9f2859e91d308449ff47e1a34a44f494d409783e6025c1e1cffb164504462379116812f07cc3d6874d0f0a0f0c2c48b9d14ca0e6c3e089051212207c3a685130ac621ec2988117138626fc44787911f1e08b4296844302320d4c42b903310a62b9c088816511d20734171819b012e1f849e083fb17910f0e3a681f314ca0e6c3e08909103e23fc7d38905109605941e18ae705c24f3c08c83b303320c3455181c9069e0b0c1f043c383e61d341e18a6507361f04483887f118a1e0c28e87b706b60eac8c68fdb1e862f2464481330b721ad454983210d9a07a49f386090c960fdc5ea82d707b245b40eb4ae18d820a02563c5f328b92a4e34b84610d5611bc86c8b4291d31db42b185130e9a223ca1f88e91f1e2f3c6628643076618fc55143c39ff60f0a503c1b303310f0e2da81f3164605eca4b8ebc83e707cc1e1921c8d1701c41b1949483e70ef40f941f5a1ba1f020f9c77d0e9a07cc97d81f50fb22f4c345904f29e11a2e3be92fb16ce1b4c5318b2121de4a1c345904f15421a7c5728bcd048a445c1cb82e10ed619240b1837d10c2217c468888f28f218920fac77d0e9a07d45038ab514520e7408c87d90f822c74483890511a221ec4478a93287a2c3a549c77d25f62c14369904f16361daca3d864928da0804312878d069e0d1420a855d1fad281e3be92fb03ea40743ec8a0721de1d341cd87c1120a21eca6194fb02321ac4a1e8a92940f297c5218a55140e413c52e48c385c209141be41f58efa07cc97d868b03ea1f6482794cc83eb1df43a692911186) (ReplayFast.packedGroup 6 0x43ec6ed42e38b8a2d7a0b4c169091a0bac7fd876d0ac64544482888f1f1e477c3218b2d13f6170c04b4169891a0bacaac879105f61ad43d685130eda158c3a3954b22a22ea4483890505ca0b8c462887b113614b47a4946f0a860fec0a1954510a21f7c0b48a88aa973e3c327876d0f221eb4289954b17522414172887b247e3d22aacc2eb2a3b54744795119a2324be286cd14514b22bfc3b28b4f0e8e3e2c54382450766436451e5557a2ea18fca935555839a026c0cd55538ae2045c29a5551872a42c2aa7c56322ad5536397943d09e655228abc401224a44e48ab5545a74e0d4aaa1d453126f24dc892544187560c829e1c64b27854f86396872b24494e9e327822527cd1f9e2b6809685cf0b9c3f349fb8dba27ea818c4230985405639787290aa12c9e0a381d120620d4a41ec47527c118a63b387611f160eec593448daa861d8441e94412a9a242440f8907118a18a4aa18761107a551417586b50e8e1cb4370848d09da405459782d707564e9c32186050c0e0fdc0f4919f012a29e41cd835b064204340e7819e891b18a4370954d120e21fc46295430ec255145c682eb0d6a2d3420091c31f8e07a432182d707564e9c46a84cf012a1232aa6d5430ec255145c682eb2a971ad49305283a506530aa20c5c516e52e565b1887c907b1d84aa18b8d05d620f45a684012a8a2f6431486b50e8e1b0416b83ab1762427c463886f16e622044828a7908c6122c857839b012a5104597483d8ec2550c41e87612a862f64314913d155e0bacaa286b50e8e2e52a20c25105012ec636082d707562ec283bc4010d6a46fca2090af031a0654a1090772a7d55262149171228e475409a8472aa8f4544482887b120e21fc28a8401271e174c296553b88021adca9d55458ec21d945fc9543a52218a25b0d3d916c1550633c8712aa7f14542008532aa7b1b049cd8710aa77134c7d55461880251848e1482f905e215aa9ccffb162954de2dc8f76aa5f137424680d10df92f86357840117c24492a34c6e708ea1d9c3b0872f0e5210a48a3929b08b244b2a1ec6e70ece1d843978729253610a42bd912c8c5354bc31452a581da14225f1c7291f7d2f868019468974b0eac13d46298ec218a441ecffb165d18a63b0876517f220f43b082eb17ea1abc3b28bf90e8e18a45578b95876644c453c46298ec21d1c1758b8d0eca2fe43578f8b17e219145b58b4d0da227b44f4872f0e5242bc48388c511a218149f383f703d20eec7ed8b9b27d2080480486290ede10545d28135201a0fd401782590756029c9524b6b9f8e24dc8574aa58c8a50f2535c7ad0be22e544839150907b0e6c53c42eb8e622f8c3b0876717d20ef4394835b068a08049488be11ff60bac97d8b25120e2dac41d86d31f7a2a941d9824510790bae3b08be30ece3fec5928b8105d652fc535437b87660dea7f9c905111e241c468876b0e8e1cc439486271fe61e3a3f0c7470e5e1f82a9ac72f216d54ce1e0858d062e54c27c5c35b077654c25f1cf8b228a2f8a890c46f0b4d3e2e89083b105d61d9c3a383b507762ca47c58aa89fd750847f59124aa631cc4394944ea2431d9c8908ffb165144863b38a6d17c60bac3a3872906ea44845cd90d9042a09145545121a2422ca28c6d1b512963e0a890c3b3173608545544be39ff654bc3b38b2905d61d9ca97874717c629b412283b321b13e2e12290d914d92f9e88c912497c71d9c5f1952f15512f8e87783bb05d61d9c3b087470e522f7c5cd8201164e1f645f24b278dc6463436082c5041a1c34388845b0cf10c7639884f30dc2153c7c98423011204040bb802f2552096c18e81e6954f1dac358864922411f66358947b1f161ef2175c7670ec21d945f38beb0e520ef43ec8be31f7a413c3ee8aa717ba19cc350864905d63d4c1d98b26aa5f1ca49b94b7f8da61b545464a7196fe29c2a96c6490c8a2f9aa95c6650e25465e2be9196aa53022487c55278faa2caaa92c44f085d548e3be8fbeaa4302240bb4ae185ae2b82992c45b2649547e1b387770f4954763f59150aa37100471c5519875e40e2478c74d0d6223c47c755178a3a4382a8ac75d0f99544e3ce85450e8954467908e190a563c6aa87cee11dd614ac70451418bea191c8a0550d82aa048aa85cfc7080251829f2c55d0a564f928acc25722b151d6a3a86f8aa0324dc8a854f18d7e53c254bc46511690b4e1698a96975b17dc5d654bf8ea654027e6c7b71f994f8627993e0a49f0eec92751c38eae470a8cfc6bf297d462e3d9918a9f8f1d5c7e34b458d622d1288ac45d2229465e3bb919e86231af48cb41e383c60c42978c03525e1542632186470c7a2fcaa83c06d0cf948be35b94c295ab16aca8387cd15aa1ca491755078d221a5c3eb87370b3d54163949026aa07116428346758fb619d439486910f9d52e63bc94b8a9f713ec25284a9244e11b499d89faa9f311bc36485ad15a953c627d8710a8bb01cca2e54ef8eca43faa3bc0d528ed225644a848aa9d324b442a4543808e010c2a15403a8064542a66c6c32961530e2009478a983171452554958caa186aa45cf8d268d500e3239402a913147423a8f97253617748a34fab88c63eaaa3cc4d3270d5176035850893f31b4432489f8a87f1b4c26c86f8a87b1b4437c543b8c9629b2a01d11920c527e64fc9062a7cb121c26785ec95bf)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc2a7867902ea01b405d43a7956210045ba80af1ba20e9c9f64391999e223434f86cf0dc21b7437185a716ea2fcc558910f08c61dac3138ac70526374218dc0850eca123407b82eb169e3f1c46288f91f1e2e9c2d288bf0d6e2cc41c8831a8b4b1d9c30a94b720290e463d886e10dba1b8c5ba8bf31562118c1228ac686370c6c396872b27b60bac3b28085169e10045988a7b02ca3d8c2ce8eae86371d94246874705d603dc0428b4f05ca025c7e388c511f23e3c5d384010ece1cbc39486990d421aac93e831b178240ac2d3808f04a205dc08085551cf6177c0d68ee086371a6404286a10ece1d94246874705d603dc5a782e5012e49f47e388bf114e1004396872b0b9650849588b75037a2cc484f8dd104ae4e22172cfc7118a23e42b690630e3a43b2042c765010a0b941fb8bb106360e442768b750b4a123224fc16506f90e463b2831b091a021417283f71762025c1c886ab0d7e1cb439584a324a217148428b748637123404282e507ee2ec43f3809705d60e4435586bf01ee1d1c35a8fdf24c224243f6831b099e13b442842e581ee0bac3a382e50d6a47ac93042e5891a0b9404b808507221d9c3b2824d0b862e9c2e28b6116e90b9604283910d561a8435f84fb0b52129413194f0810b03dc17587650e8e02145e086b5179e1d940428bc107221aac35086bf01ee1234175874707ee0b947ef84fb25261c42172c3f705ca025c1718267233d0b9635586bf09f60c6a042c3910d561afc07b848d05d61d1c04282e50c7e13ec5cb8f2d07ee0c6e24f831b09452e5e3b28a898b962dd2172c08507221aac35093e109da1afc3b3872d0e560b943888615172d02163b385cb010a4f84a4e4a0b8c7e1232042c51507221aac35f80f7091a0bac3b2874716ea1ad47ef915109f6241c4828909118a21ec447881f27ce18147c781e907ee2d742518095010a292c0b38a0b0ed62dbc8528a4b13221cbc394855d0a5615542a8819d026a50341cd92411611282e24687470e5e1ca43c6878f0aba0d3c86e43918d7e03dc24682eb0e8e1cc4397872d0e561ca49ca83ab1fd62a248688b5f22a2241c48288ff11a2223c4538f8f16ba0e44a0284610d0a1ab436e88830ed6282a1c8c16302e20e4458450d195120eac7f5873121a20e442e58a5b16320e6c0b28ea6a1a33fac834cffb02f52a263b28a891fd70eac396872b272a03dc24682eb0eca1d1ca9a80971fbe17145ba4fdf8fce025c35a9261120e2414462887b111e4f9c831879503d21c741a78fdf0a613cb635a8bcfaa0218125d8c6bf09f6193a544c72d0e564e545ba89378b962f02441cb6f0b962eea327c46f0b52127a18dc6a10d7e09bc9de42e5a33e09bc42d4169926e3f1a07bc48d05d6192c327874705f60c6c0b48b4b0c8e2fb45c580f7177a1ad432191252a9e241c5d1887f234a2dc4a6182e5012d193e44185cb05d605a43a3848d0636220c32790d905f603dc3218b51234a29ae2e48b7681ef1ad428a8401224a3fac483890529ca231443f887b293e4e3c8df953f0a5a03dc069807d028a046c40889d7900a0272327c64f0c8e193417d8b4913b6275c5c384010a2a1ad48928feb120e2414a7288c510fe21eca4f938f237e54fc29680f701a60514868488382d20bac18d86b5091a191c3b2888316922eec5c38a6b179e1f9c9309157120e2e8443f94c329ce2dba535c2eb091a191c4418a6b250e2dba535c31b05d61234323816911062d245c382e5177527ee1d9913091071b7432185bb8d8241a20b4cbb105d61234323864b0c8605a44418bed177a2f542de8b71234a16ec5d1488382d22ec4175848d0c8e190c4418bbb179e16f48438b6e8c7f16fc04b41698c863cb44fd8f2d091a0bac32586430c7e2ab47fd8b2d048a1234175864b0c862e2c31f8aad17622ef418d86b502d229ac5448ba2a5d7172c5b852938e5a1cac356826309453cb65d882eb091a191c5dd8f2d0b962dba796c2eb091a191c325830d17d92ec639790b71e5a0bac246864717622f3c0e78a729e5b1234175864b0c8e2ec45f68b8706361ad43218f2d179e1f9c93089090fda176c26786bf0e5a1cac2e28b6f0dc24e343874f2d891a0bac325864717622fb435f8b8708de0c6c3a393d909f616a45d0849f0ac6144c1fb852d10f653d25d8c883091a0bac32586430c7e2ab439790b717aa1234175864b17160c6c321816917461714544d1a516e1220e32186bf25260c6c26784fb09da220c44dcb7d0b8a2d42441c2eb0d6a123404b87e724c224243f688518bb6073ca60431b891a1d945c7831b012e0bac3238bf30c8621445ba91a50b862e9a428c31b091a1d945c785a58b8a025a18dc765091a0bac3258bf70c8e2fcc18d85438dba4fca18dc765091a0bac3258bf709f62d3c2798b75171e1adc267864325d6524c3b28ab10db6118c394848d05d60c6c20a887d110602bc25b431b8c8e192c5fb8bf30dba5422172c46305d6100423f86b5091a4544938954f120e2414462887f10f63f1c0fb848b2926190c2a180d305d6470c01a848d1f8e193c3269271080211fc3b387470e5e0b942d28f610f163cb418b831b1e7638e40ca8bb114ed16962e8855d0bbe14d4770818f028253a22a1c7670e5e18541f68411082642ac394901517464c445d042e589563d8c30a83ed08263dbc2d2806f095e) (ReplayFast.packedGroup 6 0x231430283fd239a23443d689a7134617c417d86fb0df203641118481116a0a5c414800510e61fcc10d8b77264e066ca318b8684371db42b4878c84131b4c9e142058fd6439a0cdc00313522694aa641978366066a0b7c6d90c4905b635b92831f8d02863609190810b1ec433540038eca05b400189370eca05b424680a10ac62e9c2b8856f0aba05bc2e882eb010a2fdc35789ef13e603dc3a3872f0e522dd494d855117e610543b586d10c4a233446788d1117a237c47c94530c0e1bec37c85f5044a0364a0740a182de17440b6876500062f0428a90c313de27cc0428bf701ee123417582fb0e8e29ec0b394ad169e24dc5ba8197014223e47c791df174e1dac8bf8bf281431abc2f888c50c0a181c1ff80a0832f145434286d10b322fcc455917f111e3e3c5d340a19126059c28a86fb0df2088c06c84e31116222441687f710020a5c0e58117116a14c42348899014220840cb41dd8d22130a0b7c16d0eca000c5058bc080071d940b68a7b091a000c3f38097010a1d94175816d17ee1abc07b81cf0b862e9c0b78b75287e136445c416f8ece1d84a348f970ce63dfca458eee800754d42ca82eb0eca02140b68bf70d5e03dc2468747169e3f1c20082e524e222fc463886f118a025c5ba888d1102225c46f88f91f1e29ec5d3955329122fcc3b586d12282402431285cf2a5e1be410f8439000622ca0b6c2eb22a2021407b848d120a223c7c7820502da05bc5d18bed04362f542e285bf16e251a45de416f891a05bc38f871d02da081417586b501ee1d1c48388c50c0a0ffc9f38035120a223c7c788ff1f4e229c43d80850ece1d8439481dd0d0e1a1436786d30daa0e9c10480970fce3f7c3ca831b072a0c5c9d383fb05ce138418e8b9307221662270c5bf17750c7621491a50c8208cc33e84e908ba3dd47b684e126950b9e1ca82e706390fee369868705d61ad43a38b7f16de54cca988b0907621efa173c7610ece3e4ca3481630ce62aac1be955684131cbc85b86d50da61a14104859907221a142cc81630daa05c4173917f155640f4595439197422a540b89533162108261c88b9283bb1234483889301ee0bac35a81dd287e025c37d86f901b223149f3822302de1c740b682050e8e18141ff83f7006a24144478f8f11fe21ec41d87ad0be20bec1d383fb26a61fa43fa8857106620c414b87f108ce1694aa2848d01ee02143b387610e8e1cc43ca852b0411169617586b501ee1be426786cd0c9d0826255820911050a5e11181db83b607ba104c6fb04460bec1048a99015e07bc8ee8a5903b62c641d9829684130a1c9fa944b042a08246448e1087f726cc9ec83fa83bb12340b7871d02da03dc482888f1f1e21ec4838893118a021417582fb0e8e0e9c0ee89db1366264c18d943d0fcd077635a86fb0df203649f382230c0a0ffc01a81690fee222c271856d03ba1e521d3c571291a1e521c8d3d9177650f45af431b8ece1d84394804713b626cc4c98429234a1b9c88f912c83bb1ad437d86f901b24f9c11186270c0905be0b6820505d61ad407b8747120e231430283ff27ce00d42468905111e3e3c44981690f5a0bec3c6878f20c61f9c2b88529274e2ea40ee816f06363ffc37c80d9074e138c1c8888b13661fda1d3c78d0ae21f9c7c785a5074e4f644d94627a6a6215caa2439189c60e44445917f13b61fda2d2c78d0ae20e9c1fdc5cb13750e9e37c80d9006a1fd441881ee8723138c4c98fb682df1234482888f0e8e03dc3c687e702da08147c7808517462fb49ec87e102dd0c6e0428907118a0bac35a80f70e8e18140b6848d120a223c3c685290fce157410293e703d23e3c47f88a704361b54042831b063b2e847c58a9486371b5436793d905ce1cbc394943d08d613ac4ee89d91556130c264855527d2108c05c8bc285cf1b4c3428b7f16be220ca99859902e22c2210dcba317da4f64a1e816fa5d62ef20b6c20505d61ad407b8747120e231430283fb27ce00d42468905111e3e3c47f88a70f5a021417d876b063a1e3404b85291752077410d86850da227945d193d9177a16640b7817102da0b9a10dc74705d61234482888f01ee241c46286b50ed618143c685710aba0ffc7c7889311a2021439787290c4a105418d86f904350c6e246876b01ee241c4688625082a189c482888f0e8e1e342ae82eb118a17d49d393e705f61cbc39492f101b23ffc10dc5511745081617586b501ee1d1c48388c50c0a0ffc9f38905111e224c4688169010a123417d8b4b21b22d243b586d1201217d43c686fb0df2086c2b880d925e1021607b82eb063605a4175831b010a123486c8b49063a025c10288ff22a10c763b59402840b2234246808521b22d243b5898513060814175831b01ee1d1c397872907222cf48a88905111e1e342ae90150aaa1054312862b0dae1b641008b33150e0eec18e4391aa3a3e3a102c31b0f5a021407b848d05d60bec3a3872f0e524544483890511fe2314468888f114e3f1c9f38f8f21b22cfc59e8b490a2a1dac2fa919b0f1a4e9c0ee855d0aa21054312862b0d0a1b641028599106a05c40b687fa8637021407b82eb0eca2d3c7e388bf114e0c6c5e0942102ce29ea18dc765091a1d1c17580f7010a2d3c17280971f8e231447c8f8f174e22fc20086b70ece1d84398872f0b4a3d9418d839122ea0e9c2108f932912)) (q (ReplayFast.packedGroup 6 0xd6c45c83c507a2088c95b8af10ed61d2c3238c9103da32ac06a8fed23522cb453b8bf705c21ad48578795120e241408a88c5111e414430284410f25181e08092e4872717dc5f285f917da1cd439682bf8f46088c3238cec856317dc5f289e713c617e45f687350d4a1d0439681c91172181c1e483d5068e0d140a7886f0f46088c32392b31976331c15f82b100da083455688b322360e4c1d98b2c85631a6c35282b111a50afe1ea85f917da17dc5f28647195608a44f089e500ea10d422c88d319ba0a1c06c82bf02863114199857b1f1921be39a85f70bf21cb433982330f4a117433b4607839222e42fb8be50d4a1d043968f99165a22f432191a917ee1ad43a888cf064607a4303886f120a460485848cfa55e2bc4658812b186522f60e488b9117a088c39a872d0f4522f63528f99165a17dc5f285f917da1a4c39687850c8e19cc65f87cf23022fda45cc5f717ca17e45f686a50d260d9c1ad867304464adc3238c7d07a60f5c13e48b39842331c1488caa915317e42fd84ab015e105c2198c18914b4c3c44cc4590a191ff63fe81fa910f52444954883a3462e2a43cc45b0721214657a8aeb0c8e2bba41dca7914da191c53948378afa46ea41acaf714f604645c748338d321a84386483194e629e43248a769053116c2f647fd812e2df23fdc45920f2164a3fac45920b11fc604a819c8fc33bb42eb8f768f7f1a449d54795962642ba3b3d1fd1f3d1d9635c87490c92281487347618cde19c403b463f8e521cbc31f472389d61312390cdd70e3712d47b447178e922a9a37fc51d2041134623a84d08dd7355475a81891c7d1b5e8678eee8d1f113c22c84c28d0b0e7418d4641807a4c6a31fc04b009e156a315c98f131a00ba314cfe90f51173e7fd85ce8c4f1ad43af8be48c4b16a427584a88beb100489d45cf8faa2cb22d2c6cd206d15c63c182f30e8915a605586c12605159e0279350871f09741c74565820247422a1c1512361088e5fa83bd044513a68c9912689c31df43eb42238efa088a26bc18f1a89134637584cc863b23fc453941c84471f6c5fa420988d6523a102c2e102322e141be41fb84122f641028bd725222f4418e90ef153e1b541118baf1ff62c7c3d886cb27ee46ac1d78ae30e521d8c1a58b7b11ae3efc5e38b4110c207ec5b2431d840a2f5c5308ffb163e0e5c18e431785c21d543df420597b208145308ffb163e0e6c0b2837b2096242c18b42099ff62c7c1048bd8891b084c8f2422384462f62240c39702d6456a234c5f129e5088e3be83bd04450fee39087170e361c8c481437b848a0dea1d3c2750c3d0e462fc85f70cf10c769fb8ae286371ac485743179ff62c7ca5f8b7a85d71adc3a890ae852f093414b42e78eb6046418742e58d72449a14bc6ed2091088e2e592fb16c9086e3db945e84130ecc102d0ef153d066e001803d00760c9a0b7c3bd1fb503de2f8953a80071f5400180f71522296458682eb0eca2e3c52886b50e8e27ea07bc00305d61d945c786b501ee1d1c246816f167229440cd82052162241c4628605120a223c4688729227a0eec7c58b7d17362e1c14b82010ed63fcc31586d70805066e0018a510eca2e3c0cd82058736067e7fd8b0c8337000c1758765171e1ad407b90b1120e23149f381e91212207c44988d1171629441ad819b15224f5437d83ab056e0c8413d810d19120254738819f034206720cdc003091a1ca41dd8f8b173622a45c3416f8eca000c5c7874702de0814479416f85ca241c001816f16ee12343a380f70eda1e342b3878f04361d945c782eb118a29448a88909103e1d940018b8f05d612349d389a713460becaa28ffb10ae2c348198165073655520b7c2230ba20bac3b28003171e1ad407b848d05f61d1c29b816f170e1dac2fa878d0296454448388c50c0a0ff42ba88a510b255120b7c223000605bc0cd8b5108c6082436e82eb0eca000c5c786b50f5a17c43948ffb1f162c3454880af07661b6c122868f0ffa080444394430c8105be29b82230ba20824379800301ee123417587470e5e1ca41738b5103362e1c3b585f50f1a1574222814b0aa215d420a88a5114620dc43c84e500a20b9448388c511a24734315816f26a90b9e00185370446174410482eb0eca2e3c35a89a7134603dc24685f10e8e134426b82e70f1a1e3c0a5863b274e22fc7fd8b0d010a18a454842e7899e0824001848d0ed6150c5c342e58eca000c5c7874721cd088e23f876500062e3c07b848d0e8e2df48738905111e088c2698b51052e2ddca7385bf16f10a5e3b6856484470bac3a3876500062e3c873890710fe11fc35a872f044652042448b7908c241b2111c76501ee082423f82230b723c8c7c087091eed088e04a848d01ee0bac3a3876500062e3c8738907118a47340f482b717490826175876500062e3c35a80f7091a1d1c5c5820916fa439c26d8907118a21fc44991cd0dfe51d40f482b7012a2e92104c76500062e3c5c582eb0d6a03dc8a8890710fe224c10484dd0dfe0344a3a420985d61d940018b8f0d6a03dc3a3848d1716454448388c50c0a0ff44d38905111e224c1048b5104461b445c3819b16ee1db43c793a71346086c3fa885905d612343b28003171e454448388c5120a223c07b87470eda1e3c9d3821b2685088e00182eb091a1d945c786b5112608245a880f70e8e) (ReplayFast.packedGroup 6 0x322461b4ba58bee17e402b935b10d2139c2718ba50b8e2ee25d2c6450b8e2ed25d0cc3b241231a2492c78b124a0e2a5cfcb970716033c01887350e5a1e9c5b58ccd19d2233c47e818f12062e7c3c58925924a21525cfccd3045a0e2c0c780cf199a011c2fb85fb082211fc6904b978716333467488cf25852e164818ccc93b7027c9ab807d183e276c6364b8397fe0c646014b7b888a138c82f857496df011c0228c9a96d705240a38cb896bf035c9734b5b98e2068462a460588fe10421c5c38b18fd103611f8fd4871733345ad8b6b081a4f2439a869b0d461cfc2fb85fb0822185424d85510986335c66f8ce3095a0e2a206c5f70bf62dbc7c6860516be10325b7d3c90bc90afe15f8cec96bf1a8c34980eb25412d6e66693c9199a2d7c5ad8b6b96d633325adc69b0d261c2c86492be96af144c2994b538bee17ec6514b0399da0afc66f49038bee18521c5c5390ba60e2a302d36d03ad0e2e66688cf27922d4c48186a50e821a4c5ad860507360e54581838b079e0a025aac14f2361181634d85f70d2617e45aa8b5716b61ad43a890af120e231430286430c8a191c38590c904452dae229891096cb05740eb4b6181c6075a5afc5f70bf64cea5a4c0fb122201cc09248d7889e235a5a0c04b009e155a595c4990b712c7e011923a93b701244ed4b1381ba075a571c80125ad2b1e2ba87e70af12a7e03e80d1013929d60a192ec94c31adc9424a0b8542446a4f9c355105e07ba4f7c7410e5a09a419291f293bb191c32282228df71bec7fe831a91531cd42fb85f90e5a22a43d149db807617f42fd808901f600ba4e6c6b10d6a2f924ddc18f17fd26ce49b8af715720e6c50f4937926e0e741cb8b30926f29ec1cc8a32920717dc2fd872d21fe104247ec8fd0892111c66d48fda3c63382467c5f70bf6481a43cc31520590ac63ab88ce84fb46a413e88fd047e0ac41b3835b10f24adc481869b0d260f4438848fd84fa0ac447e869b0d260f4438648fd84fa0ac447e92b712071a943498ff091fb0d6c13e48cf8d6a2daa45cc31305011e3e88c878e8f9b08cc10b427d94ea0ac439a87410f9a22e413e83c9119d09f615887cd04fa22e639a874111720f3c1a248cf868e0d140a7869b0bee1a4c2fc87110e1a116c075823324ba19e245cc5f90bfa276a3e6c9370e5a1f3446788b891bf21cc20c48cf85621cb448682d71ff62ae41f085f715d61d4435a8a1f0776237a45cc90d15ed1f3649b82b10d361a9434982fb1ff61f3459882d704fe26ec53d88cf11723ebc4e689b307764fcc558890311fa059427984fb258a2dd48ff80af18291f364dd87cc93b70b6c166821693770ec4158898f85ae0f823e6c93705621a6c16b88cf27e61f344c749b3991632cc1838c34931f0ac44c98a83141e0bec15888b91f5e27340e793cf1546412c27d890b05ca2a1a3e6c6a50d2624dc15882d704fe263c3aa83950f9a17dc4d98b290d6a276c24c89ba93b717dc59486b514661d5417d82b119ce22e47d789cd039e2c8c27d89bb95fe2dac58649b38d4a1a4c49b82b105ae09fc01c8a750f9a17dc2fc85fd0bf64684430904b11a2242c4d98bdf14da0b945a38499014e13b4673802f16da22e409a88e5173d26ceaa8898e93270eec16683e0931f0ac416b827d8d4a24dc349827c926f0ac434d8693126e47cc957870c926f0ac416b82b10d361a4c49b870c91af17e42fd8549085d233e34d86930e1922f64ec864713d121be19483448f9b1f34321869305621a6c38647cd85ae0ac21c9cb870c8e2e3214dc7350e8217e42fe8347053647e2158c72d05621f343218ce507251f3667688d705f6233c45e87350e8217dc2fc867311724abc437834511961f347d78c328f9b17e42fb867307921cd439687a505f64abc2fc85fb1f5e27344c7857d26724bfc3e68b3114f620d40b28c268f9b1a6c35186930e5a1f342d585dd09860aca4c7d1a9120729ec0e78bda90df233c43748d791ae240c46789378e8222e439683ab19120c92481c8bd23522bda46bc72d19ca2eb2469c307247d190611c864108ba45ea45ec8d7119e234c45c8643117a0ac435887350e8217dc2fc872d0f4a21bc22e8345119619dc1dd82390ea21d043968cbd1926322462c8c47060e287c55c88df93f62a0246bc5f714da234c45e88cf05621ac439a874110de2e0c1a288cb0ea60eec59489fb1551234e45e872d19c922f645e82b0919f0ac41b388bd87262eb245cc7350e820d1c8fc83bb0466234a459c5f70bf201bc0368676872717e41c9864b0c8a2fc21c9c5f70bf2501c5f442bf8dee32b2158c5f70d4a1a4c2fe82b107260afc1f1836306b607fc13e42bf916617dc5f285f917da1cd439682c311720f2c15f48b991661a941c98f99165a17dc5f285f917da1cd43a091a905a22fdc469834517360d9c57882230732191c65f48b38bf217dc33982b107260d9c2fc85f70ce61cd439683e311531e9422e907c872717e45f687350d361a8c3a085f70bf61cb41c9867313420d9c45983bb155a21bc3d2834908ba19dc03688b9117a04d45d19339115213345b848bd8d361a8c09b92490afa13345ea85c516e122e606080bb2236008c09b857d1f262f542df8bbc916717e42fb83930ce60d9c39a874110de0d123c9c22921a90e4e1ca85f717ca27844f285f917da1d041c9834f06ce))) (q (q (ReplayFast.packedGroup 6 0xe7447f89091f4e207c2a0903d12de18960b28a07279d15060b1817703320f040d881b31ad107de3a08625030211d43779317262a0fbc03b863f0c0a1edc00d90ef026e09f44d885130a8216ac4f887530d721e842d3817704ae16341e083830d5a0e548da90af085e2764483890509861dbc46288d110f613cc4f186d10f4e07dc394800311de221c100862d0a6107de13e803d007e4a640fb47a78cee182c94c867a8f4343bc2d589f10d721d4c4959317026e11d43db872f0e861cdc2cd903d12de0e6c8578907118a208c377803d007e43bc86689d9098613cc2ee88bd0f4207de30e89e903ee273a2a0d0ef136211d43db803d007e168c2cf872f0e861cdc45c84f313c61e9c86689d9117a18744e784010c8a3d5c2a08e78917b19ec1dd93608f4f1e9c8da48b98dde006c261842f10470eec8da462587de01dc0c086050c4a43bc4c14625807200fc31247a7878205da3a0c181262e4c547c9817707461632302d0ef0c0a11d437789c10b8626c47cb8fb121de09f43a08fcd13051d0623f85b88c7f0fbc03b90ef134918164c885c5138106061f78077262a4c5c31f818121de172c4c885bf138205e481e896f02e23af401c803f0b6e11ac27586cd0945060687783ef00ee18fc30285bf0b9627040c089908c0b17244d8418187de01dc98b93150c0a060431f90ef12de05c487786ff139e269445d803f21ee465c4c18679117a100475646ff8ec6533231fd0ef1371066e174835b033518160bc903c87df43bc0258049009e3e0c3028995098a3ea423a846b0d2e1a944de8985078225cc2e485bf02e226d44e287830ab618fc27993a907de4a9c4f389ed1352504c4e84605a1de1812352c04d00921aac34f82b48c0b013c02585cb0b9a26f437f89b48bb30f9c02b886d24161062273c23308a218dc33b444b88964f3215ec28f05790e368ec800326250e2e11883cf06850c66519831914522f8c2e28a2286331ca45198fbf14460c645188ad50b96289a18cc72914663efc5118fbd071a1b6c397831914561d7c51785cb144e42dc8138a21228a28b4a9384d50ec90c6651286b50bfe1eec3948a331f7e288c00187470e5e1da418c8a27216e43cc8138a210dca28b4200846309aa549c322928486331ca45198fbf0b96288a189c4cf0bc909a635b89fe844316e489085b483a312d42598f5482af1cd434d87d704f9028615080ba81030f9c20c407981aa0742029c121101a208a028cccd279233342fb85fb26760e2c2fc85fd0e8201e410c815700a23384040822b044e08846548ca104d609a4029821680a3333467485f70bf6328c03c83130442055c3a08ccd19d2233c1c580a1193e176402840a18716055c03c8313044e1d0410c822b063209a419a80a084d3301413489bb18550c663528693190a22e495b40a18bf217f410b832f0716014c64581ab1895014e13492e30142299a028c051192a31340d08c5f035206ac60b84af193101460298051066a30b46008c83256e0bec0c784e68627055c03c805300a21d046668ce9119e0e2c9638c4506324adc17d8313197e06443d38c0d09cf002441144af81be282a18cc38b19060cbc19a8cc7035631520abc0790e820e2c18c81571906482419a8b5b0632320c19a82271896068462e408199c2089c64740798e820e2c03c808102ae482463681a11912314a040c079170a334c5cb838b199a33a44678cdb01ae33842fb85fb25c230fc019921f104a104424d89ef181501e65cb8ccd0bee17ec3028ccd19d2233c1c5808119d2333446788fd0e8201e45c289db12060e2c0a4834f16922d4c4928c0f0fe6015c4008869135e12bc61b942518cd12be46784af02ae482463944af895630ec61384e7095e1bdc60990fd185d2d4e5a98ccc969333a466688cf11fa1d045c28903071605242fb85fb00661fdc41289ef1946303a4f7c38b031e07424edc903071605241a78ccd119e00fc2fb85fb12221044030807309364b2c49287f300ae200443484e319a230244d78ba118d2063c04f93570002307429f860718a126be0c2932a924b00cc01a803117062fea481cb6f066a313a040c0c516be4b2c040933480f333342fb86150716333467488cf19ba035c963814911fa17dc2fd8cd5008e1e9c6068031124a1fcc02b880110d22444208806f08fe027c9ab84e300f2308425580bc8f4f33345a98ce88e83333467485f70bf61d0448187a7194630323d3cccd19d21d0448187350e5a1e9c1c58b6b119e23f42fb85fb0822185423f849b180e302c6048c03008e1e2c2ec80d703f616a44d78c8917f600cc5d249af980e011c60587350e7e155c5fe853f135e4d6a3a0c7350d4a1d0434985f90bfa276c115822d044e08846538c87192e09a44f78c891db9276e65d8229044a32ac64889ef19120a6a481cb9707162dac6668ce9119e23f448189250716033c0188ccd0bee18549a78cd4924b0e2c666818f030a31145a48c7092070e2c66689251206063c0c28c311692318a481cccd19d2233c4928b970716033c0188b6b11fa240c9a78cb4924b2e5c1c580cf00621cd439687a716d6333467488cf11fa17dc2fd8b9f124a30fc48884110c2a01cc23f8cd32412487c6368803030a276a492c38b019e00c466685f70f1624940c2861503f6233c2fb85fb12221044039847f0b522e845d28047189e) (ReplayFast.packedGroup 6 0x241c47f89a51f4e224c0bf89f10d620194031803b007a019c03486790cfa27a434286891306255c2d4905b137224ac44385152276180c706468982fe27c45f087a7139d1a1602c89e30a4e264403180690d0a260c28484d51eed1a1602c89e30a4e2644323890711260c5c47f8fa70cf219f44f4806500c600f401f806700d2255c82d8f630c063c0233cc17f13e21ac40c089450daa00e401f86f90cf2133c26a84a9130519f601e803f0c86192c4e786c70c3519e60bf89f10d621d540c089450daa3ffc37c84a709aa25bc4c182e1073209141be85a9125605ac4dc464780b2278c0bf89f1062e1d54342892a8ab31d547f74527862e01640bf952313e2278c7fd896f26be0604a9189451ff625bc18b817f13e223fc7d394f6894f0adc01c803d136111f635894ec862f0c5c9b98960862f1df44b0405982fe016425383a308fa129c0bf803d007e0c5c94889f113d2273c4b787ad0d7626bc30d94b1134a2764321876b0a4e26e4344892a8a4f4a444f4876b0a4e1b642f9817f13e21d541ca85591fe61f022acc24502fe27c43d6803f07620f1c8d0886110be223c2ac909f1762264495a89828ab327a483189c0862f4a44293847d094e25bc122817f13e21ad41ca83b3062d149e0c092911289129e01c803d11a911f6948896082ff0ebc0bf877d077a1f7434886a125b10a4e48d88ce82ff0a4c4e889e902fe2704032803b00d226942c9856d110e3912149c9d113d205fc37f89cf00c6019c034831124ee19f428789e31306192c47e417f8f66060400a801b05264e1425385f102fe1af4a8a85ab0c8e09f44a28983140e26e435b87af0a4e422c4c8847d0db619e42678fab048615648414679a03e19e2293c4a705264e14323898302fe1af4a8a85ab1372149c3ab86431f8e231c44b93f7110e54fa33cc18100c6005400d803f00d202fc4c8842d03a307446e684ad1b95191e14993c502fd149e149817f278a26920bfc4a705264e1437f80630036019c034817f134a25e44ce87711f7e45144c38509133610b433b84d50c8a20dc7b38417132d05fe29386470b5626e414993f7223a221c0bf464785261d7493f452785261bfc00b801b00ce01a456a8771228a19dc41b85270ee242243ae87b30fae45f434d832a894f0a4c37f806500c6019c034905b15aa1dc44db8fbf0b962622241c00324f50a4e149806700ca018c03486ff20b61b2c8d583af0e524b641de91c485271bfc0c0806500c6019c03482931282243c241867d094e43dc49844a78302120c49f894515aa24e4499864b0d5e00ec01f94132a1610040c48e36890706044a28ad512721d2c4ff928d126224cc49a90270a2a158c3bc90ed0c8e24f2149c293124600ec01f899f27ee256408c90f72a362602149c293094e43dc24189a4894f0a4c48c448389060a4c2f888e30d964fdc1d7894925b226744bc8999166a25a4170839702ce090c36a84652581120e149929113490a4e14989db12561bfc01d8039007e019c034867d13c6192c2418a071c6e353c4438195075a3ce2241c03b24ee16bc4438e4685274fdc56a85f10dfe1ecc00a801b00ce01a4253847f0d6e100402882930d7a1b7c24187af08ca409c3bc867921161c3438586c908fa133c2ac8647090e090c5ca898a89072b544a7891c8527100435b847f0302018c01d8039002a006401f806700d219f448b90d3017e14248a2821712363f1c71b8ccb1a9e373c7ae8f0f117e248448f848305264dfa48dc64b0c8e274a48bc06700d219f42008065007600fc2c786c90c96248451089ac8d93100484644a78dfe01940338069122e19f4253858f0d9224944a3894d0b5e3dea253c06700d21bfc33e818100c600ec00a877b21a602fc3eb84a712fe26144ba864b015e35c2253c69f0d2200e401f85af094d1b2603380690dfe245c33e803b0d9226b448d897b0c9604642d78e468d9301a4032858f00ce1bfc48b867d0ac6259c364803f007216bc253869f21fe1ca43eb4967807625fc4c2864b1c85245e56a89ff251a245c4a3897d12f6238c3d7876d0d12259a4a7c99900ca00ec01f806915aa4a344a7858f13560464510c5631c6526664d28ad51331282e35e8710940f260c20089a4907f1b84279883e93ff16bc85349db85ae276a4c2c98512f127be0c48e9a93db0c0c1828e0c93b70ebca1a49d18eba46aa4e3d483094526ee08c8f4893630e8c13d40598d8201624d7c6bb007a00fca4a495586ce1ea248fc91f023225524c2c9170232251a2fac5130be9255e3af803d007e1b1430f492192ae046449047a7807a00fc3d3495188023d82492c9510c96255a481c043220923f601c803f1aba3d942428f7891df40f417888bb239d233e32489c68f1f1d2418483070f1d22f67028d3703123a4245cc1b91ae9208e76083091d9905fe4b7892b0076005c00a859502d605fc6fc47a78ebe457a3d0cd051bfe06146f6476f828e387231fc76b0c92418a0c0c06700ca018c03481808c0b1d5c8764541807a00fc36294b10c361d7c33d43ef97ce3e3a0fbc7e7154d06060c083ef00ee43bc98a93170c7e18140fb80bd0ede4f642a089828edf26442e689b08e830b843ad86b9226d1506877827d0c5a181401d803f21de221c2a089f10b561bfc71a8401139d18b63c1800305d2086a2a0d0ef125600ec4b0888705ca)) (q (ReplayFast.packedGroup 6 0x10a43c086e7290a25842a89171026a054c2398015099925fe7d984c692fb1ebc54b49698eaa25a24bdc0e70a11225604181768feb00c401b84650d6622543fa49798cca0a8a4bac57d0eea1d7c83a419b8d7613cc845909f0cce066c94782dc92df1dd494e496b87360dea4b4c03500660e6456d4967806a00dc3ac86088feb1454a374015802a1fd2303c0150c0d1fee00a87fa8ec300543b04567802a159a3b3c0150ecd0be600a82f892c30054aa44715802a1c523f7c0150fdd101e00a840692b300548fe4957802a26fa4a7c0151609253600a93f8929300547e04947802a41e24a2c01520c9250e00a91a685db00541764941802a4e4249fc015276d24f600a93049273005494a4935802a3ed2499c01524f112e600a84b8926300548f8451f802a147a495c01521e10e2600a8388924f005483d4925802a42b2473c01511cd170600a85c09247005483948f5802a23d21b4c01506d10b7600a82dc88e700542394921802a404248fc0152019247600a900691db0054476491b802a3f2a017c015005d01de00a807686e300541b849198f721edc0bd4917876a05da2ecc4370bb11bb6140825304a205da372c6ed0dca085a488d2e90f9d243e00a8459209924363ab907691fb1d5caa348fb8eea544a477c6b328ed1dc600187708d0b03ec34248e58d6e524a471c75313f5233e39d80be919b1ee48ac45fd829e075a2b8c5fd0ae123063ab953e910f1adca8547eb8d6e51823ecc7490fb11f7635b928a8a0f03cc283429381c20a4a040c4370101018e23b80628143037c05042f5878223ba0b7c77d02dd0a5e1df829682170bd408547d780062432191c00306450c9600183248ed3000c3b447c18006483a3d3c3bb058e0834155478f85ae0e8c9eb4779804a52a23b8c2e925a11cfe3b589f88e371afca7d47198ea62e4237fc9111fa11bd63ad91ca8db71d549e346c98f5e1bd2344c74b24dd08f600a845d047a41ca342c155024645d40bb467d80064bca323c6471db2071c6d04647836606c46e4462b93ea519a0fac39b03e90d361a68345020a4fba30ec01502ea1a7c23a94a686f705941bd461b9cfe06d46ed45fb834636022a0c1a11cfd0af610e9113057914d6027804b0a3a4e62297c4eb21ea13149da922680a3421c42d84ed0d7e11ac37085fb0bf2014499c83f7098e467c95182c525b50e4600a908710b608f427686e108d6421426194d101be11447e5872d0e7e1cd41c88583212a1552293c3390e89141e0c5908e864f000c19344a7802a3f9481144698cbe426a20bc18d153d0e3686580c1017a1434283808b0dc64e4a197c01526490c5e036807527490ade01880c70fd10a4e25f80bc8513040446041d180de01b433d419b802a074c16e4181868646541a3417f8e921d54809417d806600c468140bf82b20e32049c08911f501a6715818f1a91019e3668253014e09fa032c083283247fa031c2590172024a02cc5350e3214ba01fc6cb04f60a0401ec1e103fd00ee00a807702fa08f43d140398ea6442ca02401b8cba1c2a00ac19b0029006634886a10505005e6b28e0f052a385a00ac065062e05fc0c0803b007a005c00d904f00b200640318015128624f4358803912821dac725878f1e05006601e803f0c3a4f4c30d401580b20064033818100ca006c8278217017e005202cc0650036413c02c806700d2074433b40bf9ea60a54789406380ca006c827801700b20a4c01c89d50c8a272a01cc01b22fa019200ac01b002a018c0c08527017e371c00c80670302019400d904f042e00540318527017e0c5c01d803d1b5636946b8828d06120c1c6d88db907a236d200dc3bd00c9005e03283bd00b2005c01c89c900ca451448d917d0445005e02c817f13be00e44e486b50032005400b8527003618ac032806700d24514216867713a60a245d589ac85130c5c3aa803b007a239420b88cd1c763bf43f58309215d00e601c805912fe01940338069228a150201cc065228a00e402c8065228a074601e803f00ce01a43d386c70cf6186a01cc5270072262c02c898d00c601a423f850900ce19dc4c4864511f900e60c08059007224fc26a806300d2149c23f850900ca006c8a2842d0e36060400a80630a4e02fc6eb4039856e0a241d880af00c601a402c852708fe14240328015030202fc01c801b007e413c21681d1090a12b467b42898512016415b817f13be1ae418b904712d602bc032801500c6060429380bf077200e401f8dbd090a33d215bc05900c601a4293847f0a1200540c080bf26c50a26031806900b2149c23f8509002a060405f803d09aa0a2415b80af1b450ade01d8e3f062e0c1c797831706123cfc0bf803907a6249c6aa818f1dd10a2635983170f5a1d543de84d50d661b6c231806300d20164293847f0a12019400a8181017e0c5c00c8067120e23fc44288930dfa1be432182b7096e306c20a8b6329720a2410b8da8856f1354359803b007a0a44145828f16c632746618c39191a0cbc1838cb680cb149c18b805902fe0604032806300ce01a44a289f113c6264436a87ad0eaa1ac432389c10a1a136415b898308c6439c4838893287e1bf433e84a713d225bc3d3824508d2416a15bc17f13e21ac40c089450daa00e401e803f1fde241c44986fd056e1b344e346798d56128a323c31700b2278c29389910c8e) (ReplayFast.packedGroup 6 0x204c404461b8c363af2622cf431d7a06346ad41ab83563a5473481b71db130fe6a08d5d0dee35525e1d0ef178506ae61f8eab0356395a61fc1a5225530ee70c8e4b0dee38fa619c0ab04f24c0a18ac003062a1e8a60dcf771e461bdc7c048b99172306c6194c39a9c23bb261bc4590a1d30d64e885b8986736440d48e569837068c0d08d8295b72b6c60d81a3034235da60dcd93036a39622a0c5411dd92a5e70c86f71c9515062a08ebc92033ba471f81831d6917ee60d8a970bf6240246cc8d91dd930c64f18c2d030638fa331c66300ed30be71e8d5303123aca616cfc91d952f763a183488dff12a491b846b08aa1bfc1f584c28cf31a6433c44718952009c238937093e32f744f84c2b8306063c6934c2785d20c92327c4550c9e05ea610c18f09b12ee60218bb8983b01d460e4c1f80de01ac2c74c1d80e2163a60dca971ca91b960ef86e4972709c485148d99a5637dc0c28d0e8f4323643d08b931a3e37a25eecd111a8e063c71448b797ba280c35888b70f8507e60fc8c0a9833286453183991451305e01281fe982b441c9098ca497f7021c0554b67a6ee02aa51ac69722dd27e63488b6693e33b5470381951a7104f609e8bfa89b31bcc4f889f909b228d213bc44f0861099613282769827062469a4c0f8d9a1292606c0ef26292f7e2f885f317bd302e34b94829047208c6fd8dfd060637fa604c80326ad2fbe3588a0506352f76a968bef17b90c6e3aa831a93ef440c22e89f6980700cc01b80311a112fc65f88c029773011c5dc4c07887210fc73b4bfb97f6377c09f8dfc95771bcc55f84d91575301623984c297e303545f84c0397e203640688d3497cf2f9c6cd4bc38efa06024fbc67b0ce608e4a5a481381aa27da404c80913ed04f60a0813c901303645e142b7860a204a058c2b7101202c2600c04d046201da411c823060a0c1c7614bff9d9636cc0d48e6c97fb050c0a28f30975f08b45d7476f82921dba501ca0303f52fee0a181410276396a521c04914852fd65fa8f79087a3da25fac44708723dc25f8cbf1019e035c69f4bf19a5e034c7644be397c6364c0638d2e97d32fa45f880d3019a33c25f8cd35018e366a5f4c0cf01ae032467c4be78386398a09ec147027a378206dc04901b601da4fbd1e713ee36ba501c6491405014e0a0805297c7033c0648cf28df71ac43a486fa97b31a5435384a497af42c43a891ea97a3380c6f281a91ad52f3e09f8de6978f443c07748138286204c1ac4bc38196366a24ac49524d92ee60208d7c976b032c0688cf0976703c40974b8181c22e025d7c449259d2ea614682911ac504860a1923d02411646227854902a6164239ec73d0e660d1a171c5bf05c503e607c923a974b3ebc0018526974308941148ef2973f3c2410e8f14972f0c141848ef4972b054c2b348d98f42064c46c4b938316063468147a19a621e82293c5450a4d2e460c281831a2522e65c881bd11712e466c281c31c992e167bb8d5b090a3d8a5c1c4b3095a374a4f7c9ef1a812e06229850e936f43842d5937c85b726dc280850311ea0dc416d83e096df15f42f64b6b8eb646f25b1c0030bf21e0490a432f82b603ac1974b5f849a21c62fb86c70d590056024801488370f9c4358871080a106a005c00b01392d6e224822d0f164d6a0a4c1450292052c6fe4b53804602ea48fc0332591184624d91fe853f077c14f804d08ae184412f891f26192d269298a0c966b05742c54b058f5a499256dcd871d0606a47274aa7964616fc58c4a9f9bde3a240c78d22952f04b448081a10352363a533c189030a3802521c0df00ed28de4ed8b9d0b922eca516c0dd01be0f82515c46b0dce131a513c04b009a0d0a512c5bf14b5288e026823300ed28860e781652572127a225c44b29b6104a503c0e122360edc0bd49ff89ea13c403b49fb8d2e1a44024804f099926be3ab875b15d5135e26b8d331da6065470044d789ae06444d749f989b6134c52349f194be28dc26a8a4293d3100445688ab10fe21ec8df81951181278e74d8eb513bf1bdc75f49db8b8616fc5c949d9837e27560e28e5693a7175c2ea8f7493130d9c4c449cf8b8a170c5ae49cb8eb20b8435b8fc7080222fc9428fa70d1a0dda152c2a521961ab22d8c3b315010e4617085b080a30e440288fa08973147425c85a693931b842a749c79dee3c9c1838e22938339248ec8f7c937f16740bc44d789ae388a4dcc1d503a626e43b085850bc61c524dcc1d503a624cc3b08501250126de281850106e21ea438483e086c30ba41b083269363064469d49af9c02064c68349ad8a2a119420091c3135a231c2e98881090d26b620090eb238526ae2df87fc85eb170c52b42b58dd2095c1e08215207a0bd49ff8089056926960399168847f08e411f8326933f185c594499da3da2ba43ad8b80933708ec11b827a91a703cc469499981e2423a4cbc03101a240ca4c8c51d0269124634b869f09224c0c998461d84ae40f41e086a50c3926362fb875f0e89262e174832293131dcc32b875f0f451c96392837885ff17c418482ff282e182230ac6150a5d261e086834f0649261637089838d7a1c2a4c0c22f28f9258608c8b50841f083c32f90808a3f1e043739485202e10a48d28213046604d439d851f08ee451c266845b01c2022c03b808d2466419c3629348826b469480b82330426))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3460780a30a92003402b8bf50eea0c5461d8785187e027c1c2c3c91929027e639831f0066027c0e383d307923cac8498f52866f0f4c3d140a39896003402b80a3022f070c6d940a38386027e62f8dd680af160c589400d8b061dd42c082850de614dc1c285450a9200346168337062a1bcc6168c7908fe124c04f8bb51dbe05f469d8e091dde3b2c7738ee11b4208ac25a8057198e106c08b8c08813f30b400a82190de622642558edf02fa34ec7048eef1d963b9c7708cc701a2106c04f8803022e028a19bcc370a0a038465f85b90eba0cdc8444057808e1fcc02b884710da0f9a04fc0470bb100363798285001a0e142a48775013e30dc28280e1197e23ec84485b8813f1bcc2c08285001a31e41c285490eea0c5429b847f092e124c3e586f7013e000465781b1036636cc20e8f18813f33bc0d881b31bba10747a94001991608ac06a80471806487c3f487f3104a200c439884707ce354471c818f00f2027c2e280008f9733640d881b31ba63d2c20ec89901c2130464944059aa2063c71c43e787ce101420e46f78a8a05046438c490f3a0cda006c3850a920a143ba83150a6e308448c88fb211216e423f8919001a49441448646801b2fd461d8c3f17e231343e586f71e3e003478e46f780661e1411586f71ed23cbc02390b48f973de47b8800d8bae00321c2c2850eea1bcc65287cb070a30b23e5cca50eea0a143798c5b070b1f2c5c18919092e2264260808909760a4c1c2855b0e5e533a3e5c7750a0a16cc2dc87b70a3a1d743e5855b243232d425e8bcc98b706b46254315862a47624b7cc6518b606fc63d428599d20a144b78c9708ba4d1264bc96f050a330c666930f277647fc0af94ff192d3336142896f19934eec0a98ca4992f45941f04b839706325a661c96f050a330c9dd815929961f845264cc392de0a143798cc3277622940ac90d329962892607c0e316c9281e63a81bf199125be60d828508b2164c0ae815f07c2054c37988a51f2e459465248159dda06b473f480ba42e136640583b9902a25ba142ca070eea33442a48545009633343cf83e10f320ee42c1916b03ae3224675828501ba4964262857112ae303c66784d899a3281c666879f07c2160c0eb80dd18633d4473f81c11bb5308661681a713c5281e1e483b90eea160461887b70a3a3e5c05f8ccd0f32497c6688cd3140e3082668c7b71f3a22e49288c20999b0ee460d4c31879227441dc877518621e64675852722ca150265bc959068d319e3bd87b50a4d2936526809703f528965128a64869b1d0c1a6476f82821dba5ebc6b517ad0e2e1b1838a976704ec92349c3820e319a4b7c13b17651246353849088db11b44e1494d8afa25ba467c737119d20de3ba88368dcb08bc37246078092181a253ca27094d0af602282bc87830f044a64c5382b24c2a0fbc74d03ed27ce11289f28f2b1d543ca47658da21d92503c7b718a611c466843b999d2160c2c083b91f2e32dc0258ccd01c20dc45034ce19e3206fc74d4c819902069c63a4a07a17e0f845038cdd9dda069c75e4ccd996e15241dc8f970b0632fc47d90bf07c2459465d4cb787723e5c3ba8583217e32dc25f855b0a42333265bc583217e0ee47cb8cb699b70e041f04cb78bf605ec1c08cb698cb069c0d98c64999b47442a04cb79b3e06cc0d68e7287731bcc66186f3197222643ba8cb70fb60ee46664cb799d61dd405f86f3197216049148cb69027204c7a648fb865a23ea66ac1b11b1d334e3a2921918cd334690c8cb502ed333e65a817a85c70b8ca6c4ccd82f632ea3b3c04b0a8a1d9a665c743068d331e77384031dc1330e7cb94ff0a0932fe34e86a709992a4e3e18753152532f63af866d0f4513667bb8c1309b132ee75e8eed0346376a65cc45901d6143265bd4cb196522660708898996b1ee48c24cb394ca292c2de8a5a8dff50ac91386950dfd32c622e87970b1d32a673f8f51036e3af20eecca9181607722e3ca5714b6171c5254caba3f64b7498e846b1f6132a6605827f0d42130a642c5a5263928ae0778c8492ff28ac4bf4ca79ade33f40c48d8e91d700940f288ea92ff11ac913897f095132966158e95037239a2651c0e1223530ae0d38c2a99433bb46ad81851d79327e22e92a70ce532761b583e298fb31f475a4b83836206b46c1472197061c8264dc73106913266590839715c9325e73481c31b4132566d981c71e31324e152808c98e703440698f1e80d301a476b4c4d98e630b25c8d0a1172231346fc4c919a3a063c6f34be3844a087c7784bb5976a2f8a647c465007132360c981911a25322e221843d1eb1321e0a081471c4131f60de8dd6985706b472b4c139d7a39240c48d5a97cf2f9c6f98c2b1d1d2f9e5f38c2b030a342a5f3cc131c052f465e88be7031e31f2642d2ad00ed320e6bd8ed698fb346c0d48cf898e730fc0c78c3a98e303240678cfe98db063c6a04c6985ee00ba633c083070605da631cee91aaa063c71f4c219dda356c7bb8c211c91317e37b8ddc98bb060c0c88ea698b31b3413386ac98ab04ec0a18e6e98a73e7425494a10a4611548ae4c318b6a306a54bcc2d13c630c40c18a96981f12a491b86cd181e09fc236920518352ed606a8bb498a306240c58d489787413c5e14c4f8d9a0a02626c18f1a59312e7408e6d0dee39f2409c6f71ea51a4634891e89013) (ReplayFast.packedGroup 6 0x50c42058617246a07fa0a0c6430cca050420e8315057e2b141588aea857f046415f441d8d82370c85f9098862b2a1c1588aa882832d0c1588bc880b32bfc55c82e50232241443d805907ee10044cf40b3850a216c44d83950b02160c1428775055e02fc19b86c1074a216c21180b30e2641ac27f90bf02820c5457385c515990c5618a89c515460dc403b9047197a1ad45e4431582320afc2e28a8c857f0b8418a40b38eea0a1415780bf0b061e6420e801d00b627144b280b316ca046415f442390b61b04157897316462ae4584841d0232073c389906b09fe42fc1c694df15050e9636085830eea1604528892f1466287c1d28a3d083a1c4c83584ff217e283c1b88077028232f482386b514d9107636086650ec213fc05493f3248a1a8420dd2ef04fd0e9684e8a730be61d4c3d686b9215e23fc1d2870d20d61b84507866b14950e96321866507430ac45364337875627445988a7b17b60a141ca855d15ee20d417089c10b6a16e4a6e8ab1062b09145104285850a27442dc8001072a15745fb8b8b169629dc3a986b9215e241c48288ff10fe21ec4538315177a513428a8b2d0a620e84441431596962e2c5ea87750f6e3e5c05f850516e251e491784d307ee2f9471e916111050afe0e781651bd10a161d1800114ee1dd45968165075629dc5c589d117ee0e544418af1050a072414dc2e1033220744108fa7121613a2148c683224d0a1617089d117ee0e542ae828505220f841a7879d0dea1e5442686b5112e2f9402c83f728e50a464e88bf7078a099c31387a2850b0b844e88bf717aa1e7c1f082670d062882133c3b1224e23fc7d393ce82830ec484b405f965a0ecc55640018002017c37983d107aa22a40a085f70bf21bcc63f8bad19be175c50141418de622a422c859302a60a6a088c1111c41017e1d7805e81db108c017405f80020f1c1ea805f0b723d442dc81b31dd9017e00080ed00be050413385b519d6494437f426787a20f1c516846b0f6e3e4c9d18089058e1bbc14c84c30d8a151c2b380b30b061da20a0c0ed00020f1c1ea805f0282376c77681af1ea1050610485b5132213142a4854700020f1c1e882d1030103b600083c707aa0f440a0826f01da28b480e90fd218e16e42d18ca11965050602f80ed0282115400090fd23f6015c25441418002017c076903f21fa47ec02b847081db00041e383d50c8d017e379800108b248b402f80ed074a53e40bd40ed81da000422c83d5102a1bcc916895308d6125c2da87b7170613049c540ed8002054c22c80ed0b26054c600804b0a960f1c1e8803b00cf1cc41a2405f80be00041ea8ca480bf3224000845900be0f54379895318723e4c8698a2480bf0ebc379800108b2254c7c985b4801b06f46cc4001801a46a4142800d0e6a017c581845900ce0afc2fb85f90e5a0e542ae8267000233b40a088b7066e31fa0a0c1ad18ad00063798b0308b231e49e4869b0d4614dc46b860724b6133423f8cb9195a33b463f8c4719ae05040004067862a4b5202fc6f3050a00349e4872d0d2617e464f89a108ba22cc51185f70d36190402f911513a216e40338c2912390056786828d052236b2006c285002a00340ae93bb08361dd43cc89d10b7216d428e846f196a2d9405994310d9a019c902916c8837003400a815d2776274413343a79c6235340c48eaa870327bc70c426780ae0a120afc15f04ce06dc0dd8d8284cf36440e08e5682bf372473a81b51d5500561d38015001a0a14379815f08ba4c3c9dd944523fe184413a807102a61b1430f82670cf61ca4395872f2052490a0afc28502be0ebc2dc415f874e003400a93bb02be0f841c086f308ba01c433d877f02a65114362891922ca147423789910ab6229431784a30c1a533a1f3c0bd11710e9e0068015199104460c78d42816b31b470c40878b4e11ec4a74015802a30d41424015801a1e643cf877508ba0a143798015010e125c05a86770222246405993970c6218bc1d3852707c10e9e3ba8bdd0ab5021e00687990b061dd422e80b5010e04461428111194902d63ba800d0f3208e405a8067016502d61d38545016a0a121d3cb830eea00343cc8ca5011202ca04fc46b218d021e059808307cd00560068799002a1b14142849b074d015e52a85b4802b1b1400686570cda1e643cf85830eea117414286f3013e012c2a2854900ae01dc2368087002a13bc08889190166486429393971fba0aac37841118a8a02d64e88220810f160c02580770a8a1dd41f380ef04421ecc3b380b5010d027e006866d0b06027c00a8b82813f0a14006845d0cda1e642c1877507ce044404f43e78166022460640b3923248640bc81770706086a04fc9d10b69022e0258b82810f15143ba85270ece15c4059808b0de2129a02bcc670fb5003614280570de61164006930f0b26054c0af88a5268e2e0c22c850f092e130404f8919010d027e26084971f2616d43d9808799260f8202bc00d261e015c142809f0a8a2d941f391ff0b66021c05543e7850a003402b809f1912152c6168c4d184206cc48c85b9149a1f242eb85271e99021e04385a680af027c1f38c0f00ae30821f3c09f0a9600342c8815329a6491431e900f19124c3c5b286f3185a313452685d710623de2051c18913c5027e0068c4b261e2d940d68c2c80af040404183a302ed00362c1800d217e)) (q (ReplayFast.packedGroup 6 0x27a635b89e891a7089446940598afa0162582c23906452c0e98e88b89583040444a4abf81ce12642b4498b9ac20654678491d86b6262a46bcd5911ae391246ec22323922fda36dc46f11b910767638e15031e34f20ddcc8902dd06d66ab891d1d6d06be36d8b9e834b06ec0d781a51b21068e6f381a91ae5068620e81a11b2a06d472d41a1834606846bc49c186864aac10b47ef804a007401182530fdd187e0e886730156187c17bc027285d062e17b818b1382382255dd3f30e261b74983495392a6365a0c1ced91c62060c7554ab58932308a554c6e127e505060a093f2880714ac201486d81f6225219bd19f08d63ecc19b4187830e21b254fc5b30fa5299e0718b98908b008c0944103826e00a40818844946b4c3c5b24a2d8e864da2505d1a90d964e6c9814a039f7200fa0efc1df042d27be62a8bce880b10147704037806600dc71c48e18eea15f48ce41939f5e29a48ec90d700e623820c3c187222e3a520c3c187032634b2228c7130e22114436e842c8223044476849e7a73a27124e9c8db12361ea244dc89b17f22abc86f8b2e831731740c58e94938b01a46468d3b032a382234dcc710d3634ea4e0c1871bf126c67248ebd03163d0a481c13f120522f66928df1031e3a320c2c1851179005600a8f191e0e0a546d945578eea4e0c2ab41418dba05024d4c57d2175268602c90ba828305044cfc6992121266e37087bf0e21237627488dd2299050638986c102824cf413f497f92fe064c0c38d1492ff345c0c68e4c83cb0794a5246378c6e1f32470c51d0aa615543bf88e092e7175c2e988bc8edf154c2aa877f08591a8e3dc94c48bf31a8c37f40ed862a03b426242bd81c20af22c1c78b2935110e2fc85831ee6110c7ad467b8cf618dc0e841858ede34340c28df48edf063c0c18d288bf311142fc41498ede05244b942bd897e0af24b9cecf0286051c702466399f625cc6ce45f9887e111c7af4583888211247ae451f8bf2147a2c0c5830b0201da330c6610cc525ce0c78d6c91d72e5c70583031c35077e0ef88ea92cb111431d49539ace060c6c5494f888a15e2286c94f157d0af6226850c8197032c15e494f8ba22aec560492f9c423a7c0c48d42824f0554093491d8312390247dc06f0155235e0c48eb8916f1ec440a48b394d204a42928f9c9153493c55845d9a3fe176460f85ec914b17cc36c897c863b0c74172472793fe301233fc9090eaa449c33f872691372bd43aa8bf891330e5c08c8bc48d4f29a48ff86a690db3b5c6a481851d4d1a9e8a986a700d1112e6ad8f43032a39221f6c3ed089521363a4878c908f0eac4938c9c904b22842bc481585c220523aec39b0eb9205608c8bca8e4b249c1f046e58e4a5162193c6e5064d204e4e88a4c8fb71ce43d246a588f611e4352802e8f973d0429e8e708b771d5c13441e18dc254648d483af0b7646e40f084fe8f93145c8c347c58c921bea3cec75516091e5664483268ecf08842d0475d87f61f12353c19513610b1637182c527e10bde7158ed703063a9a12dca9f14ce34cc0c18d06816b02d4765419183223d0a0f3c25b05ee079a058c69d0d4e130a020c04101611c2e34b869f0e151d4634e86a709911cd639787370f451cb64098f188e1b316461940a39876028c61f46ff8f6e1a5c34f846f28351bde74381b91cb91bd629e85391cc11bc65138cb68db7087c1148f068d3731c40638da083c307843e0467b88a24bd4511442380e601ac28641b7836e371473981b51d5106de2118d8f036e360231ec63d0cf51a4e3d98a3513f246a48c5808c8c7b274c31e467b93a63baa33bc6771d711936334866700ed0ffe32683ff17ad19de7908f411e62356472284178a0e470420b466d89864ebc262466b8eee15c232bc77719361e9222bc45714450a4e149802726990a36146821d18ed190622184371ed50b3616693a28c7b174c774411b828a046a0ddce951b4206ec76c41e38f720edc161911107b209ec51a89f916be078a317cb9d0b9a2da2313cc19193230641cd839d15691286250897e8c2f1ddc9b74611845a487a29fcf7d1cfe14fc7b7403d85ae1b0446a8281133600f20c8ceed03223922306c72926c9181e49b8ab907362bda2fbc6ef16bd176607391fe8b4701bca8345918ea62b4a0c0c777030115c600192148acf052c5d7454b8ea61d443aa8ace86df24dc50f436586ca0d8c03b40b386de02ca127c24f005d149e77685d51ef913fe3db902489df1b0480d44e98d2e1a7c38843378dc213b419b885a89a738bc75481891a95131e05484ff0281129e3708a0a89472ea4709828f1ad111c66b9828f1c2911b61d29540871b03841c644238376070472a441d9ca236240d48e84874b117422c871286db0ecc36d427d841a0d0a0a0c6bf0281016602c869b21e609f219bd38b098d0c56024804f09890b3e7b792631e210afe9d1864680b32eac15f80590b0616041e883c7144e0b72164c2c9059e01da15fc0010b02160c02c89e7124d0a1634f847b18164b343884141a48a1c42059c36d00ed01665d58058810b1ad4471405987460eac19b89d10eea0a1415780bf0b0616041ca86c1213a0e9405985b9057e19945ef8059161a26a45698b390ec21ae417290bd083a23fc5a88085152101662ae814100b10afe360871310661c3485f86e12a06308c03688d904fe) (ReplayFast.packedGroup 6 0x2944525855917c21b4c4838a6d11261d7c37c864320e104b60998bcb06ca249c1f08265067a182c12040cb8b6e060c2f684cf01962d2c5c584710d72449448388ff10fe3e9c0968b71270e23941fb8be522c2064c578950f03664f3c2e7412d96962e2c11186b90a3a13c427a929b17da17cc3b5862d0f062f2c0c98af111061eac5968e391c8a14a43ce40cb830617b42e883ef09ae16447f78907112616dc28e8537099e18b43c18193253a1554226932f0a1225ec9528037018a0384323831f016a04b42c886b107620eec19883b5067a1d745bf8149022210740d786f90b0619440658b888a572e442d380e717f5135e0c185b70a3a17b491184f509e20fbc3db878317960d9494e8555097a04040998bcd0e4a1b1c3b48b5e87df1ac42db81830bda133c4a69179089a1564483889307de4a941b387a907c2190c1dd8b7f0df10fbe2f6818307de16da238cb8b169614743db84cf23de45e43ba8bc5120e0fbc43f8b7111ca2f943af898d065a1e921f7d179129a113428e84f5253612fc4ba83712202152c3d489ff1796190c3d386070e4a02141d889a8830717b40c185a909d60aca0c1c18315f6174423887bd120e241443f889310f6223c4948a3d125a295c53b8a5107de29e42b187910ca619447a48eeb028623bc42a4471830628f452891b70eee0d9c3d287a90ebe190c5368ffb06de0ac213cc34902c2288a0c1c5ed0306517413a8ca5191204dc5c8802323e909d60d291b11705069607090fa830717b427884f50b6e2f7c7fd8365034a00b420585b708ea169c288872f0b22135c47f8fa70f6e32945b98c891722060c0c5931d0e1a09d413c83b1072a2e74373861f22be237436b89cd10a2021453893cf2276100459441a58b6e11d47fd94310816166c9ce81630b22135c482887b0f6e24ac30383e70d4e237420286b1175204040bb80890c8e0ec41dd833d078e226c20e80b5172e06941478471161a14ac3314ba986ca2e0c0b0911b16c70eec392492b80062d8c217892b1946191c5af8b8296e70eec1f0800d053a0d32495c36507763ea41f0829d17522dcc4954bdf88ea1edc27a84f106e21f6c3d493830c86488c8db877714d21e944c687471ff650c43038bdf0dce198485c813102ee0224266924f09ce02144d483b106d1317666d83e297bf1f6c9c187b70eee26343d4842f12b629d4511865697a72f7c2f68bd309d61fbe2e58a4a8ecb28f453b8a790eca29ca0abc1570fdd2afe0ab8abe98b7055c918433782ae0cda62cc15729551a8e0ab86a2824f055c093470d82ae1c32335c1570cd513fe0ab84fe89df055c277457182ae15c25e6c1571799315e0ab932298ab055ca0d4b9382ae2e4a132c15704c92e960ab8ba4854b055c1524b4982ae2d2214fc157053d12460ab849098a7055c62948cd82ae233212fc15704bd0e360ab838c8c57055c31548cf82ae233a316c1570c5902fe0ab80be8ad3055c2b44c4982ae4e2a10dc1570435311e0ab9396987f055c9124c3982ae4f7261bc157274130d60ab93949867055c98144bb82ae12ea14cc157053130b60ab92189853055c9894c2382ae494a4fac15713e930860ab92509833055c92a4c1582ae474a241c1570905303e0ab925e981b055c92b408d82ae0232604c1571fa51ab60ab86ac8e8b055c3a24bdf8bda2f4c24c84f909fa13ac5ef8595180b05ec5facb9117e332246524bdf979616541594bdd841e251a5ebd00309112f4e2ca85b6979f140c2808bcb85e20ed41b2878307c20d141a3813318012f165a582e515e12e266bf8c890cc51fc63f894bc966f1afc80f45918e921d4c5c645599fde15642c8498b85c246dc50f47bd8f7a262c5c44afb8d621ae451d44d79fde2cdc873839b15f50cae0ab832b07bd00b6013802d08f223b21fdc3fb09ad0cae19583e296e704c41a14b6d977a17245d14a75820244a494e8136905f20bc53a495388ea51223d0c7a1263a254a59bd1c9208246cc59b4b5da29246ca5a6cffb16611d765578b2f16e61d745a647d9974e17245e04085968e2bfc59c8085150d17d635c8b5116ba2db42fa8acc8dcb05ac37244dd8e923fbc482888f120e224c35887170fb21d94a11946d008a087426e814b12c92ebe52b85c914b50f9e64490d7025229a403580230a4a488c1f34bad9cca06c40d68d7e9753022492548dd84462e8c5788b8b11ba44e44dd4b9f83ca085a5cec3ab0dfd2e5e5408a9513762a420bfc17f1fdd08ae1158c76928711d4a474427884e250a54bca97031609bc5c846f78dee069c0d68e52949f3ff4a2b43fb8366071c1fd45a38f6e182c2d187a093173fbc3a98749149d0fee4c58d96834b1ec486f83fb15222a0440a8a94801b06945cb800d1d112e5e0d381b11b191bfe1ad8c268d2f2fe47c28b8e83072e440c1931d0349182e0ab932102021da43058bcc8b47055c3db85a70d2e1aac23c847b0dfe49cc4ac85a30c1e1d121f7ca7914f6295c51e83ef14a1077626181dd0dce26025afc157264127be0ab8bd28fb71cc43ed49a98d7242bc47f8fa713520dec9e78a8093532ca41588b0c834b0ec40d249a19352268216dc9b905b50f0639b83c0898f0d3c4f741e38746078a16cc2d9098d0d3639b834c8c8311043204b138eee305217fc75905fd0c5e0388316935b1d5c4d643c18a4a0f024fbc76313ed))) (q (q (ReplayFast.packedGroup 6 0x2d497f859d0b362e0c05a83b5183e446c12e90ab06ca4ff414e8c5c80f3039401e809f0bba032c03c92ff1706097660f8089223643ec4ac83bb231a54944a9407981ca00f403c809f0b52307c2ee8ca502a6252c19981370b1e00a4011852508ba23b405592230d3e431c006833f225e1c8436b8b91148e29243248a44813f307c2ee87bb0b6e0b0412e92ff20162e0c04f911b21f60ad416c425d876a401481e800d04ba02ea160c7bb0b6e307c0bd8ca502a6252c09b858f05821c8c15942c18046027c5a980bd0dde1a3a03cc03d0bba03943dd8c1f097216a41608079016a135c5c142c182a646c409b858f0052008c22e870b11d901e60659439089a307c2e884bd0bb2135c4e4931f05ae2ee45f48c030de61c4c5ff9333027a50a4114905105823b6c421882700f22f440d68c0689af446c166899326661c4a25ec8b903560eec55480c08973307c2db84b9097a41a445c44bd82a6163c16b83a4897344f418680c0891b3b440d68e6e889b1edc0ac80bf2412233c658870b0b4d10761ee84af07c50a161428ca482933e9c4b540e5829200f42c2858706ce2d8c3ea857d0bba1eec072848d083a2ebc2268a6b16f1113622684739622172458c444d8d620d9c5b188e3152a238c2e48a98883b052401e87d50b0a161c1b38b630f7617742be80e5091a1ac42ae85a908e60ec4226841d161a2a44823884715a5113623983b10d620d9c5b187d5141e28cc8238847143d1076358836716c61f5420e85131622238c54a441d86ce2d8c3ea844d15fe10744238ab8889b1ac4471884708991236596805f171629dc556839b11c6091435c8719169616a45de40e586ce1ddc3dc83b50c2e232c1f08c57236204dc600875f05f2401401580e525a619e42db447386ce1c92238cc0d189911365438a81083b1d4c58d82e488373b640d68e7485b354943364149807a161c16c865b0292161438a41498bba140c280814885b300f42ee85850b0e0b7438a879f0f2e0f841578c5321320ed460782d905d20d841fdc98106910b662c387610ce21774a95899f055e1b041fd80a908360b621fdc7970f3e1eec2db80cb014a30341a4859b06522c0c13f40a592b2484c052827e87df11cc818802e85471aec1518655213e199c49f4389858a0de661c90cb20ad0d5e3739147253610a4246852108e50b6e0b8875305c20e64857803911fe1a348c442d38b962a320c9d3f7156d00f63ea812d032616bc9fb86bd13a246ac16b83af0ec60f8c8dc803d05a6244401292cd11f62aea13ac2e102324aea0c9c12d0b5e16ac2f68ffb032605ec1d7818703164b349fb88448483279c0c5419393a228f453c8a5b14ee2944519817128263fdc536412d8faa02160428a7b010a2f4c5e082db0a3a09042f687830aaa4a74226812d0a0609d45e580ca825b1134316883515ee064c2d48b4f17ee1acc0968b750a12118c36980e11ff6032c598842d06ae22a41d9937a86af1ec41d883bb279e2ac44308245015e304445a412d97ee1134099862d03261e0c28e8bf90b521edc27a84751f26264425e89ff17960d949ce8bf3025a1c9432485a313e10b6e0428bd317822e3c5d382410d2e2fe42d48b4f0bda0b6c9e094bb12a22faa16dcb8f15ee0f9c41a8e05187a31040d988151c5a0ed45984285a2362e0a120c08517a62f042f6828509e609045ba85cd174d0a160428bd3178216a45a78b8f0f6e17b426782850a3a1dd44a691ef22f22bdc1b381330fb61ea449a898d0c86139c1f083e317d6232c1d8839513962cc2142c08517a62f042d48b4f171e2e9c8db877706ce2bdc41a87a50f521d6c3af864317d610047e390e916ad032ea18802c810b17b4065808509f616dc142802d04e90a162f680cb010a13ec2db8bcf286209d628e84f30a021e0c94e8555085a04cc5ee424189e61404281837126f212e44a687a9085a1c2462e9430810b17b4065808509e6060e52b81118b9a292a042c241030617b406584fb09e614042818084811f08a44208356810b0d94047802d081602d42c887b7099e2fd404a82d70bf247dc61c83e30b4e316c1ca83ab0e5e2c5c04286b90bea42bc2318bd6816b24e4802408f834a16749ce87b70de60a14a18842b081609d45c18647063e04e40988c89067a05dc4e280370222101420e808f078e087c62d8bb5016a19048284285a73a296462e8a690e061c1c16d42418bda032c27982b28307060c06585ed09f613cc2808503099e1ddc1b890c50f52190c1204183a36e060c14280ca85b716740d286a307120fea142c5ed0a02140c1b887a90ec213ec15787010e0a1c249c187db0eee1e9416d83b506f2169c142867d0cae3224295437994d22f34098827884cb436c15482a4848329445258a6d147a1d4c200846314c1060e2f680cb09f616da065cbd3019616a452d85ed0306032c2d4849909f213f45e58c0482930dc43d440cb830617b426780cb15f616dc0a487bd120e221431681930f064a7420a932f048228f453b8a5114961b4ca878463036212da120c5ed0306032c2db81490a3a133c94d87648293060c2db80cb0bda133c3168149030616dc8f785ed019604cc4a6844d0eea147457d84f52536488c4ff837102c61f6c3d48cbd144641f41a283b10eea0dc43d2874717960f8c18c8395215e23fc7d3898b06f1052657d8a3d14ee) (ReplayFast.packedGroup 6 0x155635b86168a43041c63481768a1b3b640d38eaa899b469480b82330efe1b9ca4291d5026a0a9c290857f0e4d0d5e8d290170466155409989ff06ad0dee7d984cc85db000c176874486e319142dd41498d9a305207bc0f70bea2b7207bc14915e603dc0fd8ad515e903de1b8814915e640bc56887d3072a2874a7c80f715850dc67fd861f15d20524579902f12ba182c2d585ad15a22b0c065840108220dec1ca87cf0e522bd48a283711f7e2bb428289dd0ce614347ae437b82922bcc30585ad143a16ac5688ac303f603de57a861f15d23fec55b87b1228a2bb48778a7f048a1b641bd80f710be2b2c43d90d322122b5a305cffb156e28740b2861f15d205245798add0c8207ec2d78ad1158650844f488b1209646bc30546418b7e2b7230fc1491fee2bca30bc51508ca44ca0a4c1490c1729fc8778af48293182c11186b11ff62adc50e9269029223fa305d29115e917d657a8ff509c1179e23a883d0dc2312484f45d9867e2e9419942c1858215fc2bd8715229a177481545579da2069c74f40639866018a28fc3b3150d142e06e81f28a071a8c5e642d99172322416c44858dee3a1c64481b10f410d861b09177055e02fa1c2c9d1012d0a9e45d851e852b1ae464741958fde296a08bd30f00b23eb205ec5d91d9602f473685030bb23b2c05e8e6d195e070c0e28db31e3230842f38d411c32045c0ca8294822f176476580bd1cda070c6d985e71c3203c40e28f19079a3c5450482a7035e0f2408b923e870305747c683670b250a561e48f1684af1dd43d28f8911b5045e1828f16817b03e470c814f017a2d846a085fd01ba36cc08b8f1506620cd41e9882b1e0e0aac78b8295032a12e208bc14f017a2d846a085fd01ba03e470c8c9507920ef478b86ff032a0c1450f40bd9e4602f479085df0aad02f608b8e6d0096157401e82570a6e322408b8e6d16aa3a6c6578e19017a142c6a040bd822e39b45aa8e9b0312045c7368b551d3628340118105090a03743ea80bd24462eba12bc1171cda012c2ae803d0bc23c7c0a78381279604045aa9129070a350463985f501ba022487d93b1141215a40bb83ef04ae4934a0545f59c32051401984450aba045c73685d1063e36cc2598c9506620cf40d7935b12ca503c792951108fe52ba1c0c381022e39b4025855d007a17842fa8c891d3635046398e1919c20f241e68f171e2a141c408880525ad17d674d8caf0a173084242c1bd1b650e0608b8e6d0096157401e8caf070230846d98385037a3a6a1c2c101163a020ca0c8b548703045c736804b0aba00f42f0814f1a82121478b838501ba32241e48381020202245aa90fb276244a40bc842107de142c19b4385822e39b4025855d007a350424283851e2d12160c68195090a3a6a08bc1170aaf17647654117822e140e0dc8e9a87e3009c1f88b66890b4f2c70c41179e46121478d85570ba2177c79081172796386478f8caf184228249b58d410dde12ac639850308fe4cbc1f6895302f6438c2db4503888a14f4078813b2436138a242c3f727961214a8885df1e4512169e58e190276155c78f84850ba232bc2fa8117184235046398f230bbe140c79045f589564dac2598db2890b11fc2428b1d1a81179e0e181b91b663a6c504936b01721a122ecc5d9035a39b22ecc1b1034e06cc6d98e9b1e3204041988089039231740bb45c1a59a31e455a81578d82055a2abc5e11e45152e0eb85a902f205ec08391548a0714f45bd437382962d6a1b8d50520710b26371894705921c4219bc1d503a601da11dc503245505be2e4816e82c315f43ba816120e21cbc5a087a9066e0dc42be81610f5208ec3ba90710e5e2d041b9803d128e17621b8c57d02c21ea41eb857d02c21ea438985010a0615541b843378e261404281837082c327440b042f18d72152c8574161866e02a42db857d0aae0bc433786710cb626e48c185ed0a06251c1b8813302c1155e27985e4866f19bc178865b0afa253419b842d27c626e401e4337a3de0bc42798b6f107a053c06e876082c3155c0b0941108590bc62be855481534f1405485e70cca13ec59b86bf055e17042f6857d066e1c6c2d482b2815302a42fa80a9009a007c0108049009617043bb85e70cca15f499992d306922ec41789451117102a62f384fb0b8219c405488e70bd917064dc85c129e2179c33284fb004217d42ef933b282917d61b385f48b831ddc2f3866f0ce2182c2e086170afa4ccc1e78a268c2f1ddc944860b8bce1e643cd89b90beb012c02686568bcf0b5c88645d98f520f5c2f745a3a0a616822c8c6ef0dd23f8a2b4c3bb1411158e01e85e8812f07ec04b85088ab3425462b433b8872121419d80808aab012c860452b8a1215f45c644cd899a2e04261452980b246da284c7d516f9135e1dd8388864f1b443e2416f967a135c0b7877d077a13845cd82e906b60ccc19344d78a122cec3588ffb15f22af459e94ed09ad1426284877d167914268138b3c89f300f42f344d7a1de2a120ddc1bb0dfd12f61d98a3288d31b741d78fb906221af43d983af252e0b5c9f88469157e00fa25cc7d5141d113616b88d5273615a2127c253049d0b6616c8d61037a37a216cc1b1034e357a160c57b0afe0b7215ad4971466059c58c40798faa01e212ec54f098a1b9ca92409f8e464ecc87a4079807a1774072809f00f2)) (q (ReplayFast.packedGroup 6 0x4d2113c1690de6076c2ff859514a2059c1138b8f1ff62c340bd839713a20ebc7518ea50b6619cc8d584850e5e17242e585df16ee4a6c5a8422794a2059c2ca87bb05ca0c742db89070a22145c44985bf0b962ddc5a88135170e2df45bb89a30d5e1374552852b062505a60b48b8b0d820b5c2e585bf16a2427c5be416982d22d2c11385cb05ae49ac599422782d216fc5a141698a2a076c3ac84650802221c7e3860504d222fc46384450ba6229c44b94210abe2dac03e8169044e228c2e48ac682d3076c7e388c7112e230445f88a72842100428a8b6b1102181423286b70bfe1654441816927ca1af43d98163037a065415a86e107da40f462c8dd082d305a441a422781a6275a0edcac515a6076c7e388bf114e089a0edcac50aaa2b4c0ed88ad044f50840b38a1e83b7190c2ff8ad3135e1adc200846512be258c462887f2386121c8df822701a6111c258807f03b6001441687f31006157c04e8891114e4182258cad308021adc43f91bf08ca121c06984cf0ba217fc4d7895f12c617c44be86c90d9e12c457884e520ba260c4448af7100224342af8891114e4b5ca02455f8a2a100446081450a591556569855f158a2b9c2de8acd0a2a17fc4d785550c0a133c349864311fa2bc44c28af68abf2b145698ae70bfe26bc20084650aba1f9c2af80f715b21dd42e988fd14c22bdc32191ba8d272b9c26d8ac480a30144171467d8e9a1d3c3a58ace817302e41f7463f8faa2a0a29ac1750a6908ee23f823b21ee0d2ea7c82e2847717bc87b83af06963fec3d98c3f144a08ec31f885f0cd22c6454c83b3279e2b7a11dc9d1075e1ff41a5823a8c7f43dc4e887fd0b7e223c87b83af069627443fe8bbf0c7e2eec1538a368cd343dc4e889aa8ccb1b2c65586928be71bbc1dd82c323b517be2f78b43147a1b2c1d78ffb136e4fdc57f832b167e2b140b588988bdf17bc59f84751f622a1c9fb8a3d158a0cac08c85f30c9b3fec57f45f3848a0e5c1708a208bdf17442bfc6cb0b2a0ebc54f45718eae5194296453f8b7e14245e487dd1685140657594b315891336571889e88533b8c4c0828287bf1e0c2b8435780f217ba195c7d516710c661ad8b9b06861e0c199401b8dba140400d423b8b7e08ea164c5bf0a110b0602e85ea84771f545bc420f885213341ab8552833714747f085a70bba13a206dcffb0afe15ec0cd91ab013e4fdc1d792970ec6177c2d583df07c60d8c198817b007e036c45c419b8336493c25c820f228a13345198a7714f60654316847d143d083e0cd820f0afe15ec0cd86dd0476012a0cdc3190afe15ec02d926b06324a340ca83190afe15ec02d87b705824f6428e85f30d76066c334864d066e0b2429f899f09d2169c19586650f0623dc33cc895178d199628e910f0cca0a243c1855b019610b2195d1b90c1e0caa2f9c3190a3a4f64160857f0af6016c2be8a6f00da08e42f985dd133e13a42d391ff161d17ce28e93d90afe15ec02d8fe10b3e47fc60543918b564a5a18cc31907210f0e3ea8a78872315f45d58a7886330c645d58a7686330c643ea8a72863319e433e83190e9a15742f9876b0c920f0c3c688f327b21a8c3ea927714b60e4450f43c38c921b443b586790cfa0c643a6855d0f1a23e444986850d660f0ca2b86f9099e1a8c3ea8697149612e4a8b8245114a296a351cbab14f51a5e2bd857d0faa29b452589f70dde4d62342c7d514790c6618c91ab146119f633e8bab14e519f62ae87168cf32eac52844cd88521332337c6a10d320384046465182a61942333d40925fe149491146158c2a1692290c5bb22ed007600e852085db007417642c1803a0b022b1c01d0ac50cde00e833689f3007427c42c9803a0b22127c01d049d0fbe00e83ee814b007405242a3803a0a8a065c01d0195021600e808481cb007407240b5803a02d203cc01d00f104b600e812c807b007401e4087803a021a016c01d00590cbe00e832e8cc300743304581803a1602326c01d0c9902ce00e80b286cb00741b24665803a28aa331c01d13fd195600e89b8833700740cd4651803a243a320c01d267d08f600e823c8077007401d440d803a103230fc01d0ff50be600e82f8880f00742034617803a2562305c01d12ad0f0600e83c08beb00744a4453f803a251a29ac01d1281134600e92fc862b007449e42dd803a24e2140c01d1269090600e89328323007481a4179803a24c204fc01d124d022e00e892480ef00744734061803a248a02ec01d11e9016e00e82dc809f0074490404d803a23b2017c01d005d012e00e807680932e6c4c087948043281497c401f8482064200ec04d13f6013c024939f0096016c00f801d0bea027c055802109a205e445c89fd079e0f241404021809e012c0108553136a013c02685f5062a0084025805d0bc214fa02ec021009e01240258bad0dea14e429e81b11af90136027804b0042154c3ea860a8043022c010805d00c2164c29a858a80430084030805d01164f642c7801f003a4a7c026817681171f54027801d0042016c02e804b0092007c0bc88b903ae027c4ca85cb13790086045805d00b6075c2f185df0c2e0074055802100c2102c5c24617809601245c1805d00b6013c02481d70bc6131439089768c1726542e689b48beb022c02e805b03ad16ee05f83248117012404545ad835a3662026c04d1195) (ReplayFast.packedGroup 6 0x1f54525409b9026298a04ccf9d081e2b0413c409594da004452d408b80ee00f404540518f461e9411c8587066e027c1f1402f8a4a00ba01cc7d514ad004e2f0803c802300e400385ff0b2a026407a816702f6004400985b518de043c1714011800e00e418690f7000e00e427d807d01ea0264303913d0b2a00440b3805102f6026c6f982d727e605046f593b505a602546af84b305162c241028acc821f30fca4e405181520abc02840f5800e00e42ff85950fde289489e949c8137004408c85cb159902663dc8039000e17fc2ca82510f1e0b5c1d18c35248207fc11c910d05c501f68ec92bd0bd900e603e809b13a22d34008809b000e026403e86b51ff616544e88a33056a24dc08c91270072242423385bf103e2c24591819909d611cc0e48b6e813703d404c80110a2a17fc4d7800701362fdc53b88830d6a449c1ce913b120a24241fb887b103e059c2df85cb0a6206643fe8b710aba072409685a48137165400880f50136026403e8515000e11fc3578ffb12da25c45988a83165e28cc15a89370daa192c08c83ff00721bec5f78a9308ce0aec15c856d286503d603e80f51ff628ca07ac09900fa004400385ff0b2a04647fd8b2d165e0ad40bd864b013a16bc6fb8ebb288e435a04ec5bf1645026e7fd807d165a001c11d809900fa004428a800701362cb459886af013a1b3451989370232449c89d80390b7e24241fb84671646207c58484eb0fe102762ca82b48137026400885ff135e001c04d809d0d6a51fc28a80f514960464893839d227616fc482890900720fdc5b4887b103e1184298819d033230242ae8095039200f434840f588ce40f42c68163072a00e204eca8901371ee461f8006813301f47fd8ab880ff16bc75e407d8022001c03e8a1f14ee1abc11d82db14f501f6008801300fa2bc45fb86b505b501f60088375002616fc03e8607000e1b340b885150bfe26bc03f8af7106a0b8404c881d112206740cc8531012a07242ae803d285a2a2204cc8a71f4e5154089407f8d5e05c42ff89af05b642bc2e5803911c6241c47f8acd0d1a2a044688fa7290e1bbc24f824d05860ec4156871f040208548048aee80fb2b9c5ea8bdb0d5e0b6a009c669000d00460038011171e43dc164401180223fec5868ad30d6a001ca768a910b7e44f45be40119ff62c3456983990d6a0b840038595171605c4a768a91049a0b0c528817b224e23fc7d385cb0b7e459c5a88b7d076211ac61f86ef231e13ac156896f18c202dc2618c6b041a074c48d89de800f001c008819e800f004c20085150022076c2ca800714662dac15a945b1121001e009840108ca14540ed875904a2001c45688ab115e231443d8909238601fc299830905d6026453d40078026001c03e942081330ea4365941e80fb190c2ff859502ce28940ca8baf234a29cc41d864502c229da009c64d0023001c0ed80110c0601f44488013167228f403fc51516d5004e03e88ff112221f400380110c06076c0f681eb0c0200d40f482e10eb217fc2328169002614548df8b6b1182157c296848701a60c24224892d0fe6200496b809d00fe3a72009c4650c86269c5288b8f237e026c24380950132111c07a8863115e461c3e485bf0b96146428d8b7716fa004c41b813510d229c427240f58d96120412183af050501f607a89a703b6001c008807d1f4e180c0f681eb0c0200d417087590bfe17c43d781971072146428d8597022a043c52883971185045623282e106ea16543dd839902d20df4483824910fe1f8c3ef84870916200c22380d3013a48e409c81150b6e05ec86b8df6832f229c38e918714a103d60ed807d114e50842ca949680fb3e9c4538b39147a1204346811280230044346807d114e03d459c8a3d02271454a4c40f580fa3e9c4538011048a091c124868d0d06076c17080070eb217fc08989a71346043c1cc8169120e241448488c51096207c304830f06160ff41fc8143045a03d43ef82030fd205ac372809b032d03d607a80f30b31080e3f292de8227229c2f887af0a2a10044d687dd23861faca2688390ae2231c29d87871102225c243855f01a613344a7410f95222e3c36585cb075e17cc5a8407d8022091c124868303b60b840038759117e2074424807d0c12259c8e183fd07f229444d3816b072e0c3c1858115021e08b43ef95550fd100460ed82e1000e1d642ff80110a2a145c1958b7708ca044c42488ff02d229445c7816b072e12041858863069e22bc29f88e1026a0e4a089c0110a2a076c7d3848114a1004600881db117e01f48e1811314a105a61cc82f08227461c432848080fb21241708b39147a0e5c173401183b63e9c2408a3d03b63e9c24088a725622942003c00702d21abc0ed8b391ff62bfc16d85cb169e17bc59940078b921ebc0ed8169044e145444386050eb2119413480d309b611147e388bf114e508446388971182157c2008b6b0562044c03e88c9109e223426a87f50d5e0bfc96b8803100e1ffc435886725620bf4003801107d21fdc20f937f28f6080c12542fd86261c7c18082fc86271d642f888390f120e7c496830b03d61f8a17ec2fd0d110bfe28a88870c0a1d64232826901a6136c2228fc7117e229ca1088c7112e157c2008b6b00fa15e444f880101390ac620086af2a860ac496b82ff100614ec41241358b9605c45a885990a22)))) (q (q (q (ReplayFast.packedGroup 6 0x4d486b83d507ae0f3c09d8ffb028248740a281698c0e007a0a2c36f008105068d58fb90e6221ba09dc1350586074c1ea80e907ae0f3c39487830f021df44c08343225228348e38b53235a09ac09d84b9097a3aac0de8dc882770e9c30381c7037e362a09ac2c307aa0f5c1e7891d0ee21bfc18c8781130104be0b381651629035606a8ceb1841047e1f583f080f7000c03d83de823b0a747dd40d581aa328208dc4c1054a19bc25d40f382b24eb206ac0d5182603741dd80f1963e02ea06acc13019f3224654409b84fa0cda040c77500b21e9203dc737185101a622e8a22808f03cc0c4923e803f007c02080471dad01060348cc11842007c6a480d11e2e010473883cf0281007e00f80698082531a00fc01f0ba201ec7a08cc10ba63cfc0348435087607ac1c6406980f63d0400f85d31e7e03847a185d51dae01043e585d11ce20354715813b0066010c660806929aa114c2498d0101360e3499783e50fd212ac46f8f3c80d301ec7a0801f0ba63cfc8658f430baa3b5c02087cb0ba239c406784ab097e130479e855300d2107c20c80810c420f9479d849306f6450c0dc86bb028a3a9a034c07b00821f2c7a08e7101aa38ac078813b0066010c43a8873101a227408e811f0aee01a479483510fd1033e0208e7126d604d204dc453043206740ad804a803f01ec02087cb003d01a60678068803f007c04d8041019e01a464140cf808239c40e280ce803f026c00f80411ce2035471580f100663ca4481807b1e82010473880d51c5604ec0ce94d50aea0ee444e401f80f63d040208e7101aa38ac078813b00aa1114220844902d23cfc79d8f45003e0cbc794812f1036205c42c880d023642a45d9856f06a9046e93684950926112a067c3cd1e69026e03d809b019e01042a98038813701ec7a080d51c56033c0c88f4329aa010473880f1265e11fc249849b1e7e3524222819702360bec04d81b91d4e067c401888b26ae138c6dd84ab26d5067e0208e7101aa2064715409b80f6026a0cbc0d5019e38ac02084d91ce106460208e7101aa202c71540cf80f601043e5407b819e07a403d406981aa3304610806880f70104738807b00822d9406e94c6828b01047388cc126d6282426082a50283071479a40d5808239c406a813583723a9a07cc5e1217d03569e580cf808239c403dc1ad1dad019622781352a49011e06780d51a9101060208ed729ae06cc0d38f351d4e0cc420e404181f2050479f80471b7612cc0ed8f411c560514222814f00ca3e348b581d709a203a40e38d4900823cd2032c1411e7e011c6dd84b303b601942f24047808e38ac6608c2104063144753406582823cfc18f8dbb019a01946a4807b038e3cd203dc1db1e8238ac0a2803302823cfc22285d303da14dc19883cf1e5202f4114863b26b6503ca6a94eb08fe0bdc99b406582823cfc6dd81db1e8238ac0a28445038e3cd41e78041817a0cc419e8f0b035e0a3c020404780ca3a9c66080471a9230840cf404783b607b429b8f4102823cfc22285d31c56019475380f320fe53540a2803301a60644995847f265e3cf402384ad00f606fc4458f3509ca0cc43798f2904ae065c0ce85831df248347a24191900601ee0ed8f4102823cfc22281ed0a6e174c7158145114215e40328ea7101e51c4079907f29aa00cc0a781bf037a3cd46dd833101ba42a4a758201032101960ed81411e8238ac0a280331e7e11142e981ed0a6e053c080912900ca35240698203063e36ec03d81c710063cd445087f7066215d40ce94d4840728242c6952880f7050479f80d303b63d040a28033088a174c0f68537063e36ec03d81c726ae4cb479a847f1e760cc40ce935b295e53aa100cf291e8208bc11a82391e1602f47a294eb008a034422490b283d712fc79e4141828207aa0f6ca0d16aa3a9c0df81bd1e6a36ec06e83bb16a507ae0a790be83b7076c0f4c5df1e85076e6448e2b1982076c2a283df0a92053c2fe90bf01ba131439087d51496258456641db96aa3a9c0cf80dd16c9067e0de8dba81af035c199406581c601945b0419d9e5208940ce8ef881373d0c01e809a81af0f7c7d740d59982035c06a80c91e7e3c5c6dd931d0d9a123c13184bb05324b120cecf291982087c114822d1e163c5c7a29341053d065e715803503d23ca48548321044a4bdc4899162832b0bbc19141698876110479e83eb1e7505062f08f42827311642f18b34826b1dcc3bf858e825b1164908410f8bbe2d92030c23100c103d66f181c31ad1026e5328ffb1452043c25c8a1905c2026c3aa88130c4e02bc52f86b101ea3f5a087ca19013602bc52f8ffb1026189c532831b120e224c468810f0d0e093435883bf1f860a5c0fd820128f6411452e410f94ca3fec5148a1905c2204c313809b015e297c18d88ff1f4e0ddc07acffb145203d41d984b881eb3f0c52640afa5222992056c7d5032a04b405687d514f502b63ea8a51025a1bcc087847f015a1414a9b40ad8de61acc08780f50faa050409a912514f21b4c48388930dfa118c43f8489110a20c432981390a3a036c3bf8551082a12dc05680af0f8d05063ea812d01ea29ec528814114e626245f08a6c82831f54528810f01ea04e4231837114da25d42e28a6482731f540c141358d66293c892412d8faa04564e88a79075e03d47dc8a6d24e22942087c4d501eb) (ReplayFast.packedGroup 6 0xf4815425386ba0d7c025415f86b60f340ea83d30032007c7fd89b306c64004332820323fe057c19a82ab002a12e2096d4e3095204b20adc42b08624f8c8a282b28283056c0a04083a7b211d43db85a90d8a4a7c85b90370a5e13ac25293e3010604242048c15080e3b9412a92dc83ff3e240ff4251860a309c047424b896612b46df421185e60842124cbbd00222f92123c6c704fd090e22289650232188a0b4c78323c20d1a0a0c3d30156050458e836309a20f345b080e30106152c0b486cd1ff6193c2f24169815605045b08b1d06c617d20a0c3630faa0f4c00c82031ff605a2055c0ab07a60f347d2814081570d8c1e98fb90486299c07183d32002091c60b80aa848f0f4c00c87b30486400450580aa84870f4c00f83d3238e0d8c00c89f904061384303424182f64dac0448f95021205da116c5df01c905be0b78b3e8347068ca134227991222e2106cc47137e140a0ffd3090f49079606f858d2235077e182808e830303ec43686ec82c30ebc00f4007800e2d1a096cb850655049e67a8d19035234ca081d4390816114c2f2405b80b63e1a062c1a70b3d030e06c80d11aa902fe03c85ea811f023c50f40a986ca1bc2052c6170e89023ea91808f142a1734509408fa1a6284c04785c510b9023e8698a13251a286c0568a1127b2172c50b40858a4e025a02ec127014a12e402e8ffb024e029431f81e502c24efc4e88a9b01862a8453e86b504cd017602e929113a21954042405d824e058416b929106ce1ddc36080a5213a090c09680591546161c02e8103030101760f28243025a4a440938161014a0b5c360909d1ff601645518077018a017438984e9133e427c13b80a9055e1ddc05f83a5277e1bcc1b387850792077c209808e83cb049c0018f9b03c905860528ffb0c7e174416b89d10d8242740f280c3076208340b08395097207fc5478165039e09d20ffc2d70d8242740f281ff041b4a44540416182c23fec31f8399003d030e16b86c1213a0d9c06183e083ff3fec31f9291097205940e7813502322a420f2c2af06ce1ddc8db82e90b7614a411341a1a36e0ba41d585ba82c327449488ab081871b0416b8367033e04b40614127855e135a060c0c10dc20232052c12706ce0b5c14386c1213a04b405286550792030e0c0814f0eee040c0eb808101c62e7c03340a5845a049c09682d70d8242747fd8367277e1ddc15786f30f0a0a1c1f081df03ca0584054909f03fe02fc02e8077296e09dc4cf84e90e260314047c20d014a303c606813d0692149410b8679004a030c0d0808f15b507fe0f2929113a2021604285e883cb08b4093812d05ae0a1c0ef836707c21b0484e8ffb277e27440f2938301961d9c91a81ff042e195c1448101049e2c3a0f2c12700b208b409682d7050e077c1d2858b02a6045c360909d1ff60d9c9df8777055e032c12082470692085c0f285f909de0d9c1168127025a0b5c14381df1ff61b0484e8059074a162c0a98777277e032c12082470692085c91a8117018222e2123d213010e270c58742419dc6094c30b834883bf0b5c1b383e1025a3fec94889d103be090405485b7058217a2120c17b055e16d41208a371342236c2938133123642f4a6c4241981e15020efc2d71ff605ec09682af13a21c4c4198955229a13bc1d2805d022e436c02585b502a617ea096c367055e0b5c948807500da01c433882410e2620cc8a6873500b213bc096859f0565049e121822d050e0d9c3d4937905ae0f8c32a916b1f1a049c38280eb128a195c0ef8428824f0d9c16b83e30caa1ddc157812722d64efc4cf8247029e2c4ca9e4247a2d63e342688ae084870d9c16b83e30caa45ac7c6815d0c8242fc4cf8ae0845b0abc1b582430eee08b2121c00319ca14a4143865b044f0dac00182af0eee0ba4113855907f508b61748520844f1ddc1b0420d8a460fd2102c7b70bcd034e069833a84074fdc501420192322f320f6c0d5194d01962a38064809f013c29a4063988e018a0f5d46b0b4507a64bc82a283b71aa433740878e86021a0d7c67d1339069e2ee8012833f0f6c00c83dc833b0114146419788d612820c8c58113a506263d6867e826b0e5c14d4041923218aa00cc3cf0082006407483d703ae45ac0a78bc280830f54020801901d20f5c1e7813503220e2c39e8343031207cc613819d02be0a740608877017612e43738477097a097c0cb8a1e833b0f5c1ea80e9003207cc6138135079e18345b2819107160624020819d0fa20dba0cec17b0b36480c42e85c30071065e79583031df5064609a83d507ae0f3c30691ad003203a41eb8135079e0f540f98c2722d60624303804083134aa42c689c0828b16c455c413ba87629e209ac14f00324662013c50115e100660138145026a0b0c0e983d507ae0f3c86b813b003212e425e8a1f11d6271a013c3cf243900661e783d707aa074c1618135028a04ec00c82d1066e062490e80e904e6098c86b804103221cac3068ac1136217842ef84910c0e3ee480080ab27a2009c61b8217082218e422f4191a35a181a0c4d21d00ce46b40b440678e52019a0a2c3d5079e4f7a00cc13507aa050494b83cf07aa0f5c16181350276050433a87b303a6435c2f085df0b5605ec1689437003246ac3658c590d5a1324394872f0e624d741a28ee30566042c213855082831f540b4413b83a6)) (q (ReplayFast.packedGroup 6 0x4e0c2cf40a78d9a528c05381e10de1039602e87d501ca044204cc46f24421ddc1b3951f12aa13e49c187db0ebe116c27e809881cb1f541468a770d6203f41b3805114a2023c07282db14b503963bb828d01ca452c7ca946b0ac617ac51e87430e6a058c2c2858709ea288c837874080a31ddc1b3800307561f5c8db858500a1047e2e1885c820743bc25c40fd8faa28ca06cc78100061edc61440459e92261c3c840218d621dac32486d1215e0084483890501b22344425888f28f6518c426946d008a087421c814b18ee25a448a40f3878e02f2024d04f06b60ba40248fda81670f843d487a508b64062032cf2b1b6e07047374061845a547a01dc77b26523ef48eb402b8056037407180eb00de3eb42ef88cf2796168495e8483007500ae0aa81f301e61614015812b24764e9405983ab032900ee1598ee5032e2e140b7402b83e603cc03b81551fb224ec0f980f30bbe48ec01585e30b0a01dc0aa8fd901fa047c08188cf04aa0adc11e806100761dcc03282cf170a28e215bc2b7183633ac606411f919e12a45ec8317181a1862079c1f30bbe178c12a80f3023e12a45c28684823f09540f988cf01e6177c2f193cb023e168415c91fb0e4228fc2e48a40823f113c08f842f0856169464287510f7e1b9c62a42b9990a131215bcb85147505be0b782aa84ab043c9e5833304a90ac617d830702823cca02ac14102bd014e02a8305056e15cc02942af838616b2153d4c110b9083e10782a680af25cc5f3402f8f6e00bc1764007800e015a156c00713650aae00387d8854b001c59542a3800e1d9a110c00704410a7e00388348537001c52a4299800e2d1214bc00715c90a360038a7a8517001c5904289800e2ac2141c00716e909f60038bf684f7001c2dc4279800e1da213bc50d036606fc74a4275800e16da066cdc9019a3d32139cebd037a376a134c15d00d109961b3951f0776183212cc0330062344a12ac0d50c35092e26285491705092661194088237046c132423b9cbe366210dc9cf0c5d013601486ad0402096412a804c84071aac34f847b08f223a430b86a50a4a1d120fdc24b1b8212d47a3405b8dba012c32f805a83c30f2400f416182c250220dac55706623292009c7110996004a0c9cfe102c30584057416d878218742cf40298052008c616804c82d70d6c17487810776513a054c3bb1f2e3e4c3c18421034e50c44a19529011202dc05441618e860bcc083860a825f07140d98e68822b116c075804a81ef06d42e98c2e807f175c01f40e78b3619aa057c783043500863588020814b1174414409d81aa3354749409586661bfa031c54507bd00fe2ea8dd4804f001c2da40258282067a000c0010b11004606d85e8800f001c3ea801127ee009408a802714ca46ac397876321c20252013c0110faa29447fd80f727ee023c3a78025000e045435987b309b652cc39f8a6d14e61b0c3b1802709721acc26d873f14e628cc25e837f14b6264417a40278dce1e0403183bb11763e0c10a8425069a0292012c0110faa29dc9fb80110faa001c23f89d114a2009404a8a6d072202bc23481e1107605b452540258ec65462008c0250022001c94b85ab0faa11fc7fd817b056a2fd474a81b1263a3642012cffb252e00442d5817b004900460088384804b009494b8019034e009c4cf8fa2804f4fdc7fd87d5252e16ac15a81a7004a00643ea83af040609ec7dc8239004d00960039297003200443ea847f1ff627443d98b1d0922038c99883af0d9646ac9fb8c55004a3ee49cd872f0ffa1f042d381a7056a1c4c013c9e304910046003847f13a2174401382d7252e00fc008809d094e13a4073863d163a169c397951881cf4c3c2c491ff0a3a09a204ec7b3259a170407383af089a5464012807525d100fe1d7802706220b5c2e88fb9007e45ac1b183e2804f17443ea800708fe3fec07b8027165a0ebc36593f71f722a7c4418af117ca2e2c065839708021f9c0b284111d423cdc9008e24804f001c3ea8ffb01ee4fdc1d78fb9003e009c586839715a5009e23f94b3004e0e5c594407fa57a0f9a008c47f04ed001e3ea8011000e3fdc5a34011800e004404e85951ff604bc2d7912314da05ac0bd807e825f001c4e887fd0b7e02768d5876329f22eda008c0071ff62ca457f87630022439458c40118ec643fc7fd809c800f3fec00387d515fe53e458c812f29de0042097cffb29f22a9a003c7d5000e04bc87b82d710b60d2a097c007062204bc0088391167d04be34280070622059456283970f662d0c0e7832b04ea0ec41c4851e800f17fc09793f702c2001c59f41618d960ebc2f78b3302c216ac3e941618b8a2d0a097c9d1047604bc00183ad29924ee44d58bbc825f0044a7c8bbc81ef274407b812f075e40040fd85bf0faa2efa097d4f901ef27440b080f71ff628ba07bcffb04e605844e88afd13a203dc17d819281ef274458592970b562c540979421115621ec28a80f70eb604644608531164a15747dc803d165e0f2490e42738afe09ca13bc5b3252d09ce4e8816104ee0ebc9fb91ab1f7203dc39782731ff62c2c57e80cb164a0464208840104f2488c5348e3884f307ec2e28b0684ef2744a9c427393a20f0a0b0c16113a209cc9fb80f684e727441cb83c284d31b6c2d3426782ca09d2131c019017901b603a806d047e012c2068b0484bf) (ReplayFast.packedGroup 6 0x203400281f123ba17fc763804d1332068a026c4af0032368418f804d018e21b469d404d85ae00dc1e580190c4610d404f81591dd604c421d84e71dcd003e01d800f01f61f5c094400f807e00ec2578039006e0f1c00f8019028e0134181822506a6214c00281ef001e48fc0d1404d9cd606a46d3403f807612bc18f8039006e0f1c00f83cb00321f5c19e8faf17c600fc0a3804d1b4e38340648033060a04843118b27086a15ac04f81531dfd0136181835310a62034002804c807f3b147638e09104620bc8ee403b807e0b541618039006e0f1c00f801900a222e405d8023025230ac01d40519f5e0cf401d814713da2f8c1a98853101a00140268e0d0a0e3a5a026c1ef23ba003c8478e148077382474a88d31d8900e61e380190076062c0c38039044d00fe1e3891c807712bc1e38019007e271401d83b5158100fe64484af007700645c1403985424b7201bc3cb00323b442ab81b1095e36da016c03f1b4100a602c83d31f1a45ac3148080800f021c016814f03ae0374003802900a1001e016814f03ae03747c6916b09a22514644808700320cc40038037012e19dc2e98c7c806f001c01683311f1a45ac0a784d1128a32249c18221054600dc12b812c806f1f5451b4007805a053c0eb80dd006e001c139402d809a00e400382210076009c39d80870a4a00b413d8f8d003203c424c849d049e305426283bd0435013601c8221004e09ec237803b00320374366808d009900ee0438029019e45f404b9043036e16fc01d80d50b86294a067c0870052033c0718fe11449033e0438029033e299c622408787920f4c04381d7029e033c0758a2d044103ae90e8a3728d6086a071c02110ba0be44ed40cf810e075c0a7813b07a60f240b4408782760f2407580e3010e001c80e80cf01ed021e03580ff026e1f5404340ff80d60f240c2812501fe0884654418581ba061439b82210c35061607183d307920e8c0108c131996088207bc0071fc2061407b8a24830b21740f681c709a5021e08282a3146d00a601382210e5e1cec39b827b08de00a40168019010e038c0784087800e009c110872f0e761cdc5a4827b08de2e6404340f1849e313a046c6a10e7630841e48c4e809b1cdc39d872f0d5a023416e804c80af088439d8c2104f611fc0138525000e06540d583332812096c0c281bf036637a407880570b8a170c24982931d16100c45e40f18e6e1cec39780f0832b088439d8c2104f6009c29287370e5e001c0b78ca50666502402b80f18ab2025a055c9d51d5501f6055850b0bc20eac03e40ab803e30841ca80ab01e2061a0b7c497023503c6055839501e205bc04480fb02ee0f6452c8fce82df022407d839503ca05da078c08901f6245a055c16f184202ac9e581b91a5902ae06e850b00564f2c00c816f008600c40c680d50bc202ac74f8eb518e602f475c814b0452111463b828701e105e69f580ba81570d6c055416f991230840b793cb1a3a063472b416f991230844bf808901f605dc9b381e32235056e06e838f017504763bb8067068602042ac40418faa0f1c02080e5803209dc166864680830f1c00c8277023a01044ed87b701ca0f1c00c92ff2362149c31e806b134a108c323846b092e4ec462440878b4e021c9b441319da23bac2b38eee823b047402083c7003204448d88276823b0f1c00c811d02a6044208ec09707a21f6c9c187a9023a0f443ed87a900320f1c4c7806b00e63fec1b4951f14021cac3af810112b618c498c8b92823b00641e383d1131e00340d5896f0eee0d14098898d023a256c1388261042605e2020c019078e09dc02083c7003203942b2864681cb0f1c00c811080830f441e3815b0f06147400c864701120394033804082b714741e380190b4e3e4c23d903f001904ee01b802b00b228d2097c21f04523c1201bd03b0057075401b807704321e140ca85df1ff605bc010802b0bc6006409780bd1e6639240a1813b183609a411c8f111e02076415889f2827704bc2ef8f33005639240a180330bc63ddc2c285d11cce3dbc0ad8fc516da48840f5824104b900de0b7802b0bbe178c2e88019025e05742c783f308ba115460d80bd1eee3ccc7248f6f006e08a409d419582de00640ae8655074a163a0b7c57b066e036c2be8ffb03aa177c00c816f02f603541394193838e36420b7d3d91fc2064c81591ff03f209e209dc1431ccd04e611c81e6825f0e042ef81d5079a0f4c90e805502be094c2bd802b1ff626c42258895163a05ec08490b681d303ac07480dd133504ae28e883d040a3e4c3c180890d7609e4020411f84f63e5a024c77d077a0122088c12f083500e673f81b91d790086010803881cb047406f829d0462083c43b405180a2363c0df8dc480a3071c0de8ea880431f540728a7700a229e4146802114a223c49e0813a80430084072c7d505ae047c9358110814f0db425c40218faa29dc04780210faa0a3423e80fc80431f54156808f051a014453c87490972493c5398021064d0146028811e80d31ddc1b381a080c3032c99c895280a3029c3ea828d01ca195453b86b103aa074c0af853701fa0144528808f055a0b6c52d8069045a01842d489550ebe28f432183a080d311d43bb93751f2a1d0c39a938300d20d22053c7d501ca195453b815f0a6e02b451e877700a20ab42e385a9244211bc9ba80a70272))) (q (q (ReplayFast.packedGroup 6 0x4c7d78ca48027015c00f8013079200ee01d8d91037e372201dc1bd038e3aaa009c03b00fe006405086950d3a1ed43db801300ee09ec04182e2814300ec02b801f01ba02341e4814d018100ee028814100fe037408780a1014630843d481c900ae007c1e4826322fa01f41d3892f11ae06fc0e2814b1bf234b472b803301a2053c07c81d70cc21bac222819d1d3208cc22b924d042e246c0c88eaf00763ac41558b5d0681028e39587330f49028602b801f079202845038c208143015c00f83c901ba014405081d70a16053c4ec83a68143015c00f826300320f2403f80dd021e01440a085d10bc2074c95e80c3074e24bc37588d7014606fc0a584451bf234b4019819d1d32048422b8eb11d5e12b429c80d280ff09cc06a8050804b009402840578faa0ab2024c06d0515002e3db805100fe029c151829b0e5e1cdc2928057001a0ef4050946b00a2015c45c94090ab22e44024800a80af308402b88d8814f1edc02880a718422fd2053ccbb00a201fc45c800d000a158c16c85dd014e02fc3ea829e814f1774095851d0a9205642d3833d152e2e4434f85f923ca03aa050c29b0435023e5598119160101b63ea8ae70faa0144591816522e623fc4848fa7103e4f3c0d9913f0a11014602880fd011e028405480a7004202843c1806c815302a4010406d806e0eec03640a9851a1dec08640a181fa023c02880c90152028423e84b9015a0a9c3db8c3e815b008451e811f015902a60648051011e00849ec87d501fa11f425c80a9015a28f2028c0c9011e03f43ea805081931f54146405194b6014452840a1811e03f423e810280db09343db80c901420454089808d027e01b48fd877904061f040b3412b801e3f8201dc6f30075002609580088027004c00440298de600a2074c0e90011016e02d800881830304004405d80ba002200dc01b0011059e587800882b3066c0044157840a00220a6c3890011051e0f48008806f00dc004413f86f20022098c2c5001104be0ab8008825b1bcca23412988a20022092c6f305790486379867a823b1bcc5c04115a0aa0022089c4ff00110436813800881ff11b400440f7874a0022078c83f001103ae37981d081cb1bcc27340e38c3e002206fc30d0011035e3799400819f20f400440c998720022063d3f30011031627b80088173197c00440b38cba0022050c6e30011027e3708008813b1b7c00440998dba0022046c6c10011022e35d8008810f1bcc287408389da0022040c6f30ce501e6279800880ef1c44004406d8e1e0022034c7130011017e5578289154616fc2e28a99151a264455581f71521014e29280c4802f128c00b404d838a0aba024c1a70549002600487d5171500ee1b387770f6e01341dd82110056075400c89550f4a09949c187c116aa169c2fc8c0a801300ec02480090b7e2ef431685c3174500ee2e78049007600245788a771106073c0b281348093173c029877b1f7a00242e2803b077a01244fe8ac906da2a2a029c0090b861714a918b5880131f54004404d86ce00e43bb83bb07c2047416382cb042a022c03b80b2808b16a40418614801300240298b6c80133fec0298ba313c227945968a77008a2bc4441851300761d4c04085310ac21574170806d04461ddc029804d02ca04d40e48079039a072c1cd87b700be01a470f938306ae25543ed8fe7131a0024140812f06522e82040c2e10736224443d8fa7120a0a4424f406d8a261db44dd8897031101a61b388790446310c45b405f9c4e00e2022c7b7008a01a4111404580a62e8c01d8b2d14ee0ba4a5f890510f6223c1d5804480a700ec02985950f062eac026875314ee059c03682e906b62964596817b07360a545a58087115e172c089808116e21a3408684eb0e32042c1d8805f0412084437780b88103207c53b803b0736059c04081c90331021e01d839b121242bc0fe89cc810329dc0b38515007601343a988970a6202742ae803c80db00ec57880511ff62cb2029cbab009a00ec53b8bbd0c5a4f64578888316960b9447f89091f4e207c01d839d0c4a173a028c17105b60e6417086830d020df44329404807300e41f1404d90ba33140b2803b012e1d4c0268a9d048a0ecc0fa404d9f862f5201fc06d022900ee3ea827c807300140cf4037800a039201ac10102121cf41a1860d24e900b603c82aa804715f412f400f8afa00f2004c1a71f2a517436688b30131001600484af00323204002400b89f2003a002c0190796001411a8035001212bc05082a11f76002c01c826d023617b431e885c8017008c06f865102a6502452181911f2615ec04b80270fc1002601b8019001200d41e3801f00720f2c64482511c1100260d88037003236840a3831f006a001411a8039078e007c16a826b0d3633fc19e8dad043e002c6e98b951bb200b46b98305123e014c004856f1ff100b661283330a9a035a005c037000a00d419e8dad043e09ac67f80190d360b5c6d0814700720f1c00f800b1ae60c140048853063e247c1ac843d086e1e146ee920d1ba1002e002826b19fe00c400c869b006e36840a38c25063e00d401c85d9029a0cf46ec8dad0876087c00588551bba0a04016400b806218441038803001500d61dd80191706037c142400f8c7a025a002c3b5007200dc1e3801f003200ec257803f001e39a4762813f006a0c0c112835310a6) (ReplayFast.packedGroup 6 0xfc1b98ebe8067007c74f83251bf226c40ef4029804e1cdc39480290e7200341e483cd000e0754008802d00020c943c1807d004100b61db8178805300446c881c316be395a013c01b001a005400180111832003200ac3c90dfd004663a87b90f6e1ed415a400d9902001c2b18011001a22e400a801b876a000200ac1530006018c19f8c5680232fc461080070036069c46c8015000e069c008401b802a308400384f91722036a00ac015002f3fec0004015802a308446c8a59004100566528007007a000c124833f04ed001e0038015004e337200ac007194a00542d3851d016a00040028094802b001c6528015016a000200ac015020a322408584750906086a00acc8908de02d4000862d026e0084506806b0bf209ec46c4013a5ba054c88d91b1221e04046518a0927461524009952102a646c42a480b100c615148948f911f5e045c7c8805913ea083c13c814701b603ac62640138d421aac8a781db0985003e2b18667183e0a12002c3ab0009002e93383bb05d20fec48e40058746000600080050792007c1de82ac800b002c000950d00a20504a18923502f6246400c80050276003c2ce801503aa16a40d38b1d00260534126940b002e4cbc00d936b2a5217dc07280248037300c8c793011876006c22181c717fa37646eb8ddd1b6e02f418f878b0f25005e14381d503a6006453a866d26d62ee43d38337086a02f403280c30452131c12c8c7680272c7490e81d503a604ec1ca80192a1a05040e481631412005c0168029003618dc3e68a2303ba29d40fd8661002618d432c808f068e06bc14c828305be44d2014c0f5005218dc53a402d872a058c0a2802d02320664410890b005218dc3e681dd002619840bf8721050500a661d8068802f282458e921d03aa074c2e8813b003254340a081c902c60d0c5aa8a750a6e4cbc6018029028a00b408c80170c7e04d4144402d95220ecc58640298036246c10c831f1e563d3c7a680cd1c62050c12140158016000448c800f04f600b461f86cd22d601440a080150dce00d4100401580020014007827b005a01440058919187e45ac7c6817b246a50c40a08a09002a25149fd401581be27f461f8f8d22d60064262854f0d421b9c0a48029042e0052016c7d5001600040078f8d22d605ec2cd8005027650c40198945005900ce005800126d60014007827b0d9a3e340bd859d027600640288141286224640198b550202053c5608a75049e0834922842d0252164412b8639002900ce0058001001e3e340bd859b000a04eca18802d8ede086a012cc4b038a006a00ac01500bd006e39680688027023400d805a801f0004005923502f609046188b55020214743054005804a0006026800b123200b4002800100a22714000800b246a048c03894fd030100060248033001e01040008bb5009a0f1401b8013072a002ca18805101e62e0c6d0831f00ae01b435887c312121fb403b83bd0b860eec19e8ec7051e017c54a40779c123b440a1817d0f0a42cc21a84df0bb6157421d84411dce07fc20240578092013401b8e09077a0a7a024c001006e00cc02881b119fe063c6b94001806e00cc00580512a5200040d68c90800301440058033002600dc007804d29960f14a94813d123205f40798e691a7603440218001194604940b7811d00ae0a1c76f822b1ddd00060098077001e000402880370066013463180f3001654a41e2848d045239a40218d3b01a205f4007813d07620e54775863d0a7a0124036829704ce259203bc051006600dca65804d078a002ca908109020e0ec40078041006e004c01983951232014403b8c0d00ae18f4024806d052e099c284405788b6015a03bcc4d0f52116402bc0e102de021a026c647001654a4088400f806e00cc028800f034e532a007c037002600cc0058051001e05ec27c858702a601ac48c85eb02220a145c1859d000a09341548c4d10e204b2007c051001605ec0198013006e50c427c89190bd6166c0268c4d00ae003c60692ff003a02245c1405780a2002c0bd8033002600dca1884f9009a313405285eb0b3624642c7878300ae5484a9481070222156c1e281210691015e07786471706012c0808b5f0472093c1238278809b002c1618005057d00de534800a8027004c01b800b123205ec91a943121f204bc046810104020264019824f04fe01341f083390122015c2b192ff015e40ac3e081a700d1015e046800b002604041008037123205ec91a943121f204bc04c8033049e09fc02683e100ba01dc5af87c100ad01de080872f0b3605840424057811a002c009810104020264a18891921f204bc01b8069270202740bd805d00ae04cc10d405794ea03dc2c9404d806e150c1b38151046e27ac3c1851d065a1d1430780692702038c53a4013806e0234019800b123201440268fcf078a053402b81a300ee063c009812680ef004c11d40578112443c06280ba809b00dc005891907c22e0c046811b0262031c04f910e8067002c48c802d98422b045c14013809a06cc0e38d74801700b4009800b004e01fa016c02d069e004c0da8276805b004c640801300fe00e402b826f034e308440482d90016155c05e8229028600cc3ea802c806701fc02881a7002600f48ec8901063e00cc45c85d10016015c2a4827504961c8423f849b011e503c0b2843f1d5d015e02880131722)) (q (ReplayFast.packedGroup 5 0xc000800700120d6c1e493cb184d000e7fd800105f60024006800728622d54001936b001e2c747ed835b0f020d0c2198bb927965104131822f00ca0cdc11484c7086a0d4c42b89971a9a33fc0e08d1c801f000485b87371fb50026004800d8c5a005a004c7d5001a0024001800721f6069427c805d183d00360048003000e069488784f9001a163400190fb00d602240d290fd23f6003a006c0030012001c0d284f921f601ac04490fd23f60034007d235004250c4a908001005e03ec6588c4c801b000c0c180070706000c00481a509f243ec87e91fb0f6e00342cd920108e2307a006c007000600240b6910e80132e0c00392ff0ac5000e3ea80130022006c003800f2796003400181a7003a1cdc7ca400380120044009801b001e07540038b550032282402284750a9e1efc33686e70006035c04080248007000c02a860c803b0044009801b001e074c23a81a700a6198c7ca87430d15004e37780110012001c23a801300de01cc03a84f10d1e19b448d91b1128613e400c85690049004e377800700263e540b68525000205dc0b580928027001c0d38943016e0eec1b2801316aa026a009c03d25fe0442008c01b000e11d43168f97084200040d3817502e627bc13c80110dde23341f7861327d1004600083b5034e00445048055066e03b41058066802300f408880130c8d002606780f100f2001c00d815700121a64045801d09f22824074801f003201a43fc801128160edc030401f80f200740e984f8803b006c00480f100f200741f9815d0bd5007606780070036002460f911b0f6e01e407880890b36055c0458c1d04f2007415085df1296044200ec06901fe18cc212801d0e89006e00380170006339401385850b0e00a4000801b034e007c9f1804e803711d400d8023004e1e643cb87b70b0e00a40008c570bd6166c6068387022100a6013920100361edc01480e70bd500a601381a7062a3e543a1823e804f006c2b1401f89ea198c511813880373fec000862d000e2d5400393cb24ce0f24883401582f6001a008c0b90166012a006c0150035001e0068029000200ac0038c890029001e006802b07920f3401480010032001c0e98027037206f40088d83017a39bc00f8c211a3a063420b802100f6379a015c029001a009c0df81b90022001c01d8c211cea487400082fb0032322405e8d4d1c620e9c0af8f2b0452011a014c3b51f49009e01380ab0052009c0c98eaa80533224013800d00522e740004029a07a056a013c00d07920f3400c800703aa074c01580110ba2009c39c8eb91d3e02f401485e50066322472b8043038614f46c88c21005a34b4000803101a2) (q (ReplayFast.packedGroup 1 0x43bb800a8003000400b80030c5a001437f815501b242fc7c6850b0376296404b80cb085e13144e74003800a0d6c01c400180023fec00a40019ff6) (ReplayFast.packedGroup 0 0xb8a59002a005c00180050dfe05541ad80d91912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29344 : (runProg 6 (evenMask 217) (s29344,get4 s29344 0) p29344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29344 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z4776 u78 78),Z917,Z917⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨Z2573,Z7073,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z202 65),Z3677,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1126 86),(R Z5207 u63 63),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1925,(R (R Z6348 u64 64) u128 128),Z1925,Z1925⟩,⟨(R u53 Z2724 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R Z5532 u106 106),Z1296,Z1296⟩,⟨Z2073,Z6732,Z2073,Z2073⟩,⟨Z2891,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z651 u79 79),Z4502,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,(R Z5776 u106 106),Z1476,Z1476⟩,⟨Z2276,(R Z6913 u46 46),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4814 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,Z6094,Z1796,Z1796⟩,⟨Z2613,(R (R Z7127 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R Z251 u22 22),Z3727,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1163,Z5296,Z1163,Z1163⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,⟨(R u117 Z2745 117),Z7354,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z466,(R Z4034 u78 78),Z466,Z466⟩,⟨Z1335,Z5570,Z1335,Z1335⟩,⟨(R u121 Z2125 121),Z6769,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4579 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1527 96),(R Z5810 u63 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2344 u111 111),(R (R Z6945 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3547,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,(R Z4851 u78 78),Z1018,Z1018⟩,⟨(R u4 Z1833 4),Z6151,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,(R Z7163 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R Z332 u79 79),Z3776,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5359,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2013,(R (R Z6568 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7400,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4242,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1387 91),Z5690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2207 47),(R (R Z6828 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2943 121),(R (R Z7762 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4670 u63 63),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u91 Z1590 91),(R Z5837 u63 63),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 Z2406 47),Z7003,(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1104 86),(R Z4886 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨Z2700,Z7195,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z367 68),Z3829,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),Z5399,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2050,Z6682,Z2050,Z2050⟩,⟨(R u117 Z2835 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z595,(R Z4310 u63 63),Z595,Z595⟩,⟨(R u91 Z1424 91),Z5733,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2244,Z6886,Z2244,Z2244⟩,⟨(R u121 Z2976 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4717 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5857,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2495,Z7042,Z2495,Z2495⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),(R Z4780 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨Z2585,(R (R Z7081 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3690,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1130,Z5261,Z1130,Z1130⟩,⟨(R Z1948 u46 46),Z6362,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),Z7298,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3878,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,(R Z5541 u63 63),Z1305,Z1305⟩,⟨Z2079,Z6740,Z2079,Z2079⟩,⟨Z2904,(R (R Z7587 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z657,Z4530,Z657,Z657⟩,⟨Z1487,(R Z5783 u106 106),Z1487,Z1487⟩,⟨(R Z2289 u106 106),Z6921,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3062⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4819 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,Z6110,Z1808,Z1808⟩,⟨Z2636,Z7135,Z2636,Z2636⟩⟩,⟨⟨(R u86 Z270 86),Z3735,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1175,(R Z5302 u63 63),Z1175,Z1175⟩,⟨Z1976,Z6474,Z1976,Z1976⟩,⟨(R u117 Z2750 117),(R Z7366 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4045 u63 63) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1340,(R Z5576 u63 63),Z1340,Z1340⟩,⟨Z2138,Z6774,Z2138,Z2138⟩,⟨(R u121 Z2930 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4588 u63 63) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u86 Z1535 86),Z5817,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2376,Z6965,Z2376,Z2376⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4856 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z339 4),Z3783,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1215,Z5369,Z1215,Z1215⟩,⟨(R Z2027 u111 111),(R (R Z6600 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2787 117),Z7428,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4274 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1391 91),(R Z5701 u63 63),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,(R (R Z6847 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z7777,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,Z4678,Z758,Z758⟩,⟨(R u96 Z1635 96),(R Z5842 u63 63),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R (R Z7008 u64 64) u128 128),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3203⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3613,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1113 86),(R Z4890 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u53 Z1891 53),Z6270,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2705,(R (R Z7201 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5405,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2057,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2057,Z2057⟩,⟨(R u117 Z2845 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z607,(R Z4382 u106 106),Z607,Z607⟩,⟨(R u91 Z1429 91),(R Z5737 u63 63),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2252,Z6892,Z2252,Z2252⟩,⟨(R Z2998 u106 106),(R (R Z7822 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z864,(R Z4726 u63 63),Z864,Z864⟩,⟨Z1680,(R Z5861 u63 63),Z1680,Z1680⟩,⟨(R (R Z2503 u111 111) u128 128),Z7053,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z954 91),(R Z4787 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1763 u106 106),Z6029,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2602,Z7096,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3707,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,(R (R Z5276 u63 63) u106 106),Z1137,Z1137⟩,⟨Z1959,Z6394,Z1959,Z1959⟩,⟨(R u117 Z2737 117),Z7302,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z447,(R Z3984 u78 78),Z447,Z447⟩,⟨Z1316,(R Z5558 u63 63),Z1316,Z1316⟩,⟨Z2083,Z6746,Z2083,Z2083⟩,⟨(R Z2909 u128 128),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z664,(R Z4550 u63 63),Z664,Z664⟩,⟨Z1498,Z5789,Z1498,Z1498⟩,⟨Z2293,(R (R Z6931 u64 64) u128 128),Z2293,Z2293⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4824 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,Z6126,Z1816,Z1816⟩,⟨Z2646,(R (R Z7144 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z304,Z3741,Z304,Z304⟩,⟨Z1179,(R Z5312 u63 63),Z1179,Z1179⟩,⟨(R u47 Z1985 47),Z6494,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2755 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u91 Z522 91),Z4206,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1373 91),(R Z5586 u63 63),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2159 u46 46),Z6783,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4618 u63 63),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1553,Z5821,Z1553,Z1553⟩,⟨(R Z2395 u106 106),Z6980,(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3581,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4867 u63 63) u78 78) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1854 68),Z6210,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,Z7177,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5379 u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2031,Z6630,Z2031,Z2031⟩,⟨(R u53 Z2807 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4290,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1409,(R (R Z5716 u63 63) u106 106),Z1409,Z1409⟩,⟨(R Z2236 u111 111),(R (R Z6862 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2951 57),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4692 u63 63),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1643 96),Z5847,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,(R (R Z7015 u64 64) u128 128),Z2454,Z2454⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3635,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1117 86),(R Z4895 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 Z1907 117),Z6286,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2710,(R (R Z7256 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5414 u63 63),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2061,Z6716,Z2061,Z2061⟩,⟨Z2857,(R (R Z7500 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u15 Z615 15),(R Z4419 u63 63),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1438 96),(R Z5749 u63 63),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2258,Z6899,Z2258,Z2258⟩,⟨(R u121 Z3026 121),(R (R Z7832 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z890 u22 22),(R Z4730 u63 63),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u65 Z1698 65),(R Z5867 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7061,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z4792 u78 78),Z970,Z970⟩,⟨Z1787,Z6074,Z1787,Z1787⟩,⟨Z2608,(R (R Z7117 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨Z237,Z3715,Z237,Z237⟩,⟨Z1158,(R Z5291 u63 63),Z1158,Z1158⟩,⟨Z1965,Z6414,Z1965,Z1965⟩,⟨(R u117 Z2741 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z459,(R (R Z4010 u78 78) u106 106),Z459,Z459⟩,⟨Z1328,(R Z5565 u63 63),Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z6755,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4558 u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1507,Z5798,Z1507,Z1507⟩,⟨(R Z2320 u46 46),Z6937,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3092⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3517,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4844 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z6145,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2658,(R (R Z7151 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z323,Z3761,Z323,Z323⟩,⟨Z1189,(R Z5339 u63 63),Z1189,Z1189⟩,⟨Z2004,Z6514,Z2004,Z2004⟩,⟨(R u53 Z2761 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,Z4222,Z546,Z546⟩,⟨(R u91 Z1379 91),(R (R Z5671 u63 63) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2194 47),Z6791,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2938 121),Z7746,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4646 u63 63),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 Z1583 96),Z5829,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6999,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3586,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),(R Z4876 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,Z7190,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z353 4),Z3809,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u86 Z1224 86),(R Z5389 u63 63),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2038,(R (R Z6652 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u53 Z2819 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4302,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),Z5721,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2240 u111 111),(R (R Z6877 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2955 57),(R (R Z7802 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4706 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1653 96),(R Z5851 u63 63),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2472,(R (R Z7030 u64 64) u128 128),Z2472,Z2472⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z175,Z3647,Z175,Z175⟩,⟨(R u86 Z1122 86),(R (R Z4902 u63 63) u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u117 Z1914 117),Z6306,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2716,Z7270,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5523,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z6725,Z2067,Z2067⟩,⟨(R Z2880 u64 64),(R (R Z7530 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4474 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1470,(R (R Z5767 u63 63) u106 106),Z1470,Z1470⟩,⟨Z2267,Z6906,Z2267,Z2267⟩,⟨(R u121 Z3036 121),(R (R Z7842 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4772 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1718,(R Z5872 u63 63),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R Z4777 u78 78),Z924,Z924⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨Z2576,Z7076,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3680,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1127 86),(R Z5234 u63 63),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,⟨(R u53 Z2725 53),Z7295,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,Z5533,Z1299,Z1299⟩,⟨Z2076,Z6733,Z2076,Z2076⟩,⟨Z2895,(R (R Z7566 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z653,(R Z4510 u63 63),Z653,Z653⟩,⟨Z1479,(R (R Z5778 u63 63) u106 106),Z1479,Z1479⟩,⟨Z2278,(R (R Z6916 u64 64) u128 128),Z2278,Z2278⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z4815 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,(R (R Z6098 u64 64) u128 128),Z1802,Z1802⟩,⟨Z2623,Z7128,Z2623,Z2623⟩⟩,⟨⟨(R Z254 u22 22),Z3729,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1165,(R Z5297 u63 63),Z1165,Z1165⟩,⟨Z1973,Z6442,Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R Z7358 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4038 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1336,(R Z5571 u63 63),Z1336,Z1336⟩,⟨(R u121 Z2126 121),Z6770,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4585 u63 63) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5813 u63 63),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2345 u111 111),Z6953,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3550,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R Z4852 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1834 4),(R Z6153 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z7165,Z2666,Z2666⟩⟩,⟨⟨(R Z333 u79 79),Z3778,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5360,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2024 u111 111),Z6577,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2784 117),Z7401,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4246,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1388 91),(R Z5692 u63 63),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2213,(R (R Z6838 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u121 Z2944 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4671 u63 63),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u91 Z1592 91),Z5838,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z7004,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3595,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1105 86),(R Z4887 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1874 53),Z6250,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,Z7196,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z371 68),Z3830,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),Z5400,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2052,(R (R Z6686 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u117 Z2836 117),Z7468,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,(R Z4311 u63 63),Z599,Z599⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5734,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2245,Z6888,Z2245,Z2245⟩,⟨(R u121 Z2977 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4718 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5858,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2498,Z7044,Z2498,Z2498⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z945 91),(R Z4781 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1760 u106 106),Z6010,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2597,Z7086,Z2597,Z2597⟩⟩,⟨⟨(R u65 Z213 65),Z3691,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1132,Z5264,Z1132,Z1132⟩,⟨(R Z1949 u46 46),Z6366,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z7299,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z436,Z3879,Z436,Z436⟩,⟨Z1310,(R Z5548 u106 106),Z1310,Z1310⟩,⟨Z2080,Z6742,Z2080,Z2080⟩,⟨(R Z2906 u128 128),(R (R Z7596 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z658,Z4534,Z658,Z658⟩,⟨Z1495,(R (R Z5785 u63 63) u106 106),Z1495,Z1495⟩,⟨(R Z2290 u106 106),Z6922,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3072⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4820 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,Z6114,Z1813,Z1813⟩,⟨Z2637,(R (R Z7136 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R Z276 u78 78),Z3737,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1176,(R Z5306 u63 63),Z1176,Z1176⟩,⟨Z1977,Z6486,Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4046 u63 63) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1368 91),(R Z5580 u63 63),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2151,(R Z6775 u46 46),Z2151,Z2151⟩,⟨(R u121 Z2931 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4590,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5818,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2377,Z6969,Z2377,Z2377⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1044 u22 22),(R (R Z4858 u63 63) u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u68 Z1848 68),Z6178,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,(R (R Z7172 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z340 4),Z3784,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),Z5370,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2028 u111 111),Z6623,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7433 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4275 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1392 91),(R Z5704 u63 63),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2225,(R Z6852 u46 46),Z2225,Z2225⟩,⟨(R u57 Z2948 57),(R (R Z7781 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z759 15),Z4682,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u96 Z1637 96),Z5843,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z7009,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3204⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1114 86),(R Z4891 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1900 117),Z6272,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2706,(R (R Z7214 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z378 68),Z3839,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R Z5407 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2058,Z2058⟩,⟨(R u117 Z2846 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z609,Z4406,Z609,Z609⟩,⟨(R u96 Z1433 96),Z5740,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2253,Z6895,Z2253,Z2253⟩,⟨(R u57 Z3001 57),Z7825,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z873,(R Z4727 u63 63),Z873,Z873⟩,⟨(R u65 Z1689 65),(R Z5862 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7056,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z4788 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1764 u106 106),Z6030,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2604,Z7098,Z2604,Z2604⟩⟩,⟨⟨Z225,Z3710,Z225,Z225⟩,⟨Z1141,Z5278,Z1141,Z1141⟩,⟨Z1961,(R (R Z6398 u64 64) u128 128),Z1961,Z1961⟩,⟨(R u117 Z2738 117),(R Z7303 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z450,(R Z3987 u78 78),Z450,Z450⟩,⟨Z1325,Z5559,Z1325,Z1325⟩,⟨(R u57 Z2086 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2910 u128 128),(R (R Z7632 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z666,(R Z4551 u63 63),Z666,Z666⟩,⟨Z1499,(R Z5795 u63 63),Z1499,Z1499⟩,⟨(R Z2294 u106 106),Z6934,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3076⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4825 u63 63) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,Z6130,Z1817,Z1817⟩,⟨Z2647,Z7147,Z2647,Z2647⟩⟩,⟨⟨Z310,Z3754,Z310,Z310⟩,⟨Z1180,Z5329,Z1180,Z1180⟩,⟨(R u47 Z1986 47),Z6498,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2756 53),(R Z7384 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4214 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1374 91),(R Z5662 u63 63),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2161 u46 46),Z6784,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2935 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4619 u63 63),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u15 Z1567 15),(R Z5822 u63 63),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6981 u64 64) u128 128),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3582,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4868 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1857 68),Z6214,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z7178,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z347 4),Z3801,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1221 86),(R (R Z5381 u63 63) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2032,Z6634,Z2032,Z2032⟩,⟨(R u53 Z2809 53),Z7444,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4291,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5718,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2237 u111 111),(R Z6870 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2952 57),(R (R Z7796 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4694,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1644 96),Z5848,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 Z2459 47),(R (R Z7021 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3642,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1118 86),(R (R Z4897 u63 63) u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u117 Z1909 117),(R (R Z6290 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2713,(R Z7261 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5415,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2064,Z6719,Z2064,Z2064⟩,⟨Z2859,(R Z7508 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z644,(R Z4420 u63 63),Z644,Z644⟩,⟨(R u96 Z1439 96),(R Z5751 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2259,(R (R Z6900 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u121 Z3027 121),Z7835,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4731 u63 63),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u65 Z1700 65),(R Z5868 u63 63),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7062,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4795 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z6077,Z1788,Z1788⟩,⟨Z2609,Z7119,Z2609,Z2609⟩⟩,⟨⟨Z243,Z3719,Z243,Z243⟩,⟨Z1160,Z5292,Z1160,Z1160⟩,⟨Z1968,Z6422,Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z461,(R Z4014 u78 78),Z461,Z461⟩,⟨Z1330,Z5567,Z1330,Z1330⟩,⟨(R u57 Z2102 57),Z6758,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4570 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1510,Z5800,Z1510,Z1510⟩,⟨Z2328,Z6940,Z2328,Z2328⟩,Z3093⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4845 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z7156,Z2659,Z2659⟩⟩,⟨⟨(R Z328 u79 79),Z3762,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1192,Z5352,Z1192,Z1192⟩,⟨Z2007,Z6526,Z2007,Z2007⟩,⟨(R u117 Z2780 117),(R Z7393 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4226,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1381 91),Z5676,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2195 47),(R (R Z6792 u64 64) u128 128),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2940 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4647 u63 63),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5831 u63 63),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u47 Z2402 47),(R (R Z7000 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3158⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R Z4882 u63 63) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),Z6236,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,Z7191,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1226 96),Z5390,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,⟨(R u53 Z2822 53),Z7461,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4303,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5723,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2241 u111 111),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2956 57),Z7803,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4707 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5852 u63 63),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3651,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1123 86),(R (R Z4903 u63 63) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u117 Z1917 117),Z6316,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2717,(R (R Z7271 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5528,Z1288,Z1288⟩,⟨Z2070,Z6726,Z2070,Z2070⟩,⟨(R Z2881 u64 64),(R (R Z7538 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4478,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1471,(R Z5771 u106 106),Z1471,Z1471⟩,⟨Z2273,Z6907,Z2273,Z2273⟩,⟨(R u121 Z3037 121),(R Z7844 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z905,(R Z4773 u78 78),Z905,Z905⟩,⟨Z1720,Z5958,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7068,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3376,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z938 u27 27),(R Z4778 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1735,Z5990,Z1735,Z1735⟩,⟨Z2581,Z7077,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1128 86),Z5249,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u53 Z2728 53),Z7296,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1300,Z5535,Z1300,Z1300⟩,⟨Z2077,Z6738,Z2077,Z2077⟩,⟨Z2897,(R Z7574 u46 46),Z2897,Z2897⟩⟩,⟨⟨Z654,(R Z4512 u63 63),Z654,Z654⟩,⟨Z1481,(R Z5780 u106 106),Z1481,Z1481⟩,⟨Z2285,Z6917,Z2285,Z2285⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z4816 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,(R (R Z6100 u64 64) u128 128),Z1803,Z1803⟩,⟨Z2634,Z7129,Z2634,Z2634⟩⟩,⟨⟨(R u86 Z257 86),Z3730,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1169,Z5300,Z1169,Z1169⟩,⟨Z1974,(R (R Z6448 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z7360,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4039 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1337,Z5574,Z1337,Z1337⟩,⟨(R u121 Z2128 121),Z6772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4586 u63 63) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1530 96),(R Z5815 u63 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2346,Z6957,Z2346,Z2346⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3555,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4854 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),Z6162,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,(R (R Z7166 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z334,Z3780,Z334,Z334⟩,⟨(R u86 Z1212 86),(R Z5362 u63 63),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2025 u111 111),Z6581,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2785 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4250 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1389 91),Z5696,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2219,Z6839,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R (R Z7768 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4672 u63 63),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u96 Z1633 96),Z5839,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z7005 u46 46),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1107 86),(R (R Z4888 u63 63) u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u53 Z1879 53),Z6260,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2703,Z7197,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),Z5401,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2055,(R (R Z6688 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u117 Z2843 117),Z7472,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4312 u63 63),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5735,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2248,Z6889,Z2248,Z2248⟩,⟨(R u121 Z2979 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4719 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5859 u63 63),Z1659,Z1659⟩,⟨(R (R Z2501 u111 111) u128 128),Z7047,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z948 91),(R Z4782 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨Z2600,(R (R Z7094 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z214 65),Z3692,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R Z5267 u63 63),Z1134,Z1134⟩,⟨(R Z1950 u46 46),Z6377,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),Z7300,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨Z1311,(R (R Z5550 u63 63) u106 106),Z1311,Z1311⟩,⟨Z2081,Z6743,Z2081,Z2081⟩,⟨(R Z2907 u128 128),(R (R Z7604 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z660,Z4538,Z660,Z660⟩,⟨Z1496,(R (R Z5787 u63 63) u106 106),Z1496,Z1496⟩,⟨(R Z2291 u106 106),Z6923,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4822 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,Z6118,Z1814,Z1814⟩,⟨Z2639,Z7140,Z2639,Z2639⟩⟩,⟨⟨(R u15 Z296 15),Z3738,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1177,(R Z5309 u63 63),Z1177,Z1177⟩,⟨(R u47 Z1982 47),(R (R Z6490 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2752 117),Z7375,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,(R (R Z4047 u63 63) u78 78),Z493,Z493⟩,⟨(R u91 Z1370 91),(R Z5583 u63 63),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2157 u46 46),(R (R Z6778 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4606,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 Z1539 96),Z5819,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2382,(R (R Z6970 u64 64) u128 128),Z2382,Z2382⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3569,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4861 u78 78) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1851 68),Z6182,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,Z7173,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z341 4),Z3786,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),(R Z5372 u63 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2029 u111 111),(R (R Z6626 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7434,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4278,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1393 91),(R Z5706 u63 63),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2230,(R (R Z6855 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2949 57),(R (R Z7786 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z760 15),Z4683,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 Z1638 96),Z5845,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z7010,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3621,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1115 86),(R (R Z4893 u63 63) u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u117 Z1903 117),Z6274,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,(R (R Z7237 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z379 68),Z3840,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),Z5409,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,(R (R Z6710 u64 64) u128 128),Z2059,Z2059⟩,⟨(R u117 Z2847 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4417 u63 63),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1435,(R Z5742 u63 63),Z1435,Z1435⟩,⟨Z2254,Z6896,Z2254,Z2254⟩,⟨(R u57 Z3002 57),(R (R Z7826 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z879,(R Z4728 u63 63),Z879,Z879⟩,⟨(R u65 Z1692 65),(R Z5865 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7058,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),(R Z4790 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨Z2606,(R (R Z7106 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z228,Z3712,Z228,Z228⟩,⟨Z1146,(R Z5284 u63 63),Z1146,Z1146⟩,⟨Z1963,Z6402,Z1963,Z1963⟩,⟨(R u117 Z2739 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z452,(R Z3993 u78 78),Z452,Z452⟩,⟨Z1326,Z5563,Z1326,Z1326⟩,⟨(R u57 Z2089 57),Z6748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2911 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z669,(R Z4552 u63 63),Z669,Z669⟩,⟨Z1500,Z5796,Z1500,Z1500⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4838 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨Z2648,(R Z7148 u46 46),Z2648,Z2648⟩⟩,⟨⟨Z311,Z3756,Z311,Z311⟩,⟨Z1181,Z5333,Z1181,Z1181⟩,⟨(R u47 Z1995 47),Z6506,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2758 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4218,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),(R Z5668 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2162 u46 46),Z6787,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2936 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4620 u63 63),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5825,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6990,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3583,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4869 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),Z6226,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,(R Z7184 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5383,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2033,Z6646,Z2033,Z2033⟩,⟨(R u53 Z2810 53),Z7451,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4294,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1418 u27 27),Z5719,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2238 u111 111),(R (R Z6873 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2953 57),Z7797,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4698,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1646 96),(R Z5849 u63 63),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u47 Z2461 47),Z7022,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3209⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3644,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1119 86),(R Z4898 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u117 Z1911 117),(R (R Z6292 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2714,(R (R Z7264 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u1 Z396 1),Z3860,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5416 u63 63),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2065,Z6722,Z2065,Z2065⟩,⟨Z2865,Z7513,Z2865,Z2865⟩⟩,⟨⟨Z645,Z4470,Z645,Z645⟩,⟨Z1447,(R Z5752 u63 63),Z1447,Z1447⟩,⟨Z2264,Z6902,Z2264,Z2264⟩,⟨(R u121 Z3028 121),(R (R Z7836 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z899,(R Z4768 u78 78),Z899,Z899⟩,⟨Z1706,(R Z5870 u63 63),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7063,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4796 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,⟨Z2610,Z7123,Z2610,Z2610⟩⟩,⟨⟨(R Z249 u22 22),Z3725,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1161,Z5294,Z1161,Z1161⟩,⟨Z1970,Z6425,Z1970,Z1970⟩,⟨(R u117 Z2743 117),(R Z7349 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z462,(R Z4018 u78 78),Z462,Z462⟩,⟨Z1332,Z5568,Z1332,Z1332⟩,⟨(R u121 Z2121 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4574 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1519,(R Z5801 u63 63),Z1519,Z1519⟩,⟨Z2330,Z6941,Z2330,Z2330⟩,Z3094⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3543,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4848 u63 63) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6149,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,(R Z7159 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R Z329 u79 79),Z3763,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5354,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2009,(R (R Z6530 u64 64) u128 128),Z2009,Z2009⟩,⟨(R u117 Z2781 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4234,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1384 91),(R Z5679 u63 63),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2196 47),(R (R Z6817 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2941 121),(R (R Z7753 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4648 u63 63),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5834 u63 63),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u47 Z2403 47),Z7001,(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z4884 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),Z6238,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,Z7192,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z365 68),Z3827,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1228 96),Z5394,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2046,Z6666,Z2046,Z2046⟩,⟨(R u117 Z2833 117),Z7462,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4304,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1422 91),(R Z5724 u63 63),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2242,(R (R Z6883 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z7806,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4708 u63 63),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5855,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2491,(R (R Z7036 u64 64) u128 128),Z2491,Z2491⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3671,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1124 86),Z5201,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1919,Z6342,Z1919,Z1919⟩,⟨Z2718,(R (R Z7282 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1291,Z5529,Z1291,Z1291⟩,⟨Z2071,(R Z6727 u46 46),Z2071,Z2071⟩,⟨(R Z2883 u64 64),Z7550,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4482,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1472,(R (R Z5773 u63 63) u106 106),Z1472,Z1472⟩,⟨Z2274,Z6910,Z2274,Z2274⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4774 u78 78) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1724,Z5962,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7071,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3378,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z941 u27 27),(R Z4779 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨Z2582,Z7080,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3686,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,(R Z5257 u63 63),Z1129,Z1129⟩,⟨(R Z1945 u46 46),Z6358,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2729 53),Z7297,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z5539,Z1302,Z1302⟩,⟨Z2078,Z6739,Z2078,Z2078⟩,⟨Z2901,(R (R Z7577 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z655,(R Z4514 u106 106),Z655,Z655⟩,⟨Z1485,(R (R Z5782 u63 63) u106 106),Z1485,Z1485⟩,⟨Z2287,Z6920,Z2287,Z2287⟩,Z3060⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3473,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z4818 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,Z6106,Z1805,Z1805⟩,⟨Z2635,(R Z7133 u46 46),Z2635,Z2635⟩⟩,⟨⟨(R u86 Z264 86),Z3733,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1172,Z5301,Z1172,Z1172⟩,⟨Z1975,Z6450,Z1975,Z1975⟩,⟨(R u117 Z2749 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4042 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5575,Z1338,Z1338⟩,⟨(R Z2131 u106 106),Z6773,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),Z7688,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z4587 u63 63) u106 106),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u86 Z1531 86),(R Z5816 u63 63),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2347 u111 111),(R (R Z6958 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3102⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3560,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4855 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1837 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,(R Z7168 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z335 4),Z3782,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),Z5366,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2026,Z6594,Z2026,Z2026⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7422 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4266,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1390 91),(R Z5697 u63 63),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2223,Z6846,Z2223,Z2223⟩,⟨Z2946,Z7776,Z2946,Z2946⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4674,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u96 Z1634 96),Z5840,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u47 Z2412 47),Z7007,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3201⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3603,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1110 86),(R Z4889 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u53 Z1885 53),Z6266,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2704,(R Z7198 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1256 u27 27),(R Z5402 u63 63),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2056,(R Z6694 u46 46),Z2056,Z2056⟩,⟨(R u117 Z2844 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z603 15),Z4374,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5736,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2250,Z6891,Z2250,Z2250⟩,⟨(R u121 Z2981 121),Z7821,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z859,(R Z4720 u63 63),Z859,Z859⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u111 111),(R (R Z7052 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z952 91),(R (R Z4783 u63 63) u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1762 u106 106),(R (R Z6026 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2601,Z7095,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,(R Z5275 u106 106),Z1135,Z1135⟩,⟨Z1954,Z6382,Z1954,Z1954⟩,⟨(R u53 Z2736 53),Z7301,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z446,(R Z3982 u78 78),Z446,Z446⟩,⟨Z1313,Z5552,Z1313,Z1313⟩,⟨Z2082,(R Z6744 u46 46),Z2082,Z2082⟩,⟨Z2908,Z7610,Z2908,Z2908⟩⟩,⟨⟨Z663,Z4540,Z663,Z663⟩,⟨Z1497,(R (R Z5788 u63 63) u106 106),Z1497,Z1497⟩,⟨(R Z2292 u106 106),(R Z6928 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4823 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z6122,Z1815,Z1815⟩,⟨Z2645,(R Z7141 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z301 15),Z3739,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1178,(R Z5311 u63 63),Z1178,Z1178⟩,⟨Z1984,(R (R Z6492 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u53 Z2754 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4048 u63 63) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1372 91),(R Z5585 u63 63),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2158 u46 46),Z6781,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2933 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4609,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5820,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2388,Z6976,Z2388,Z2388⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4865 u78 78) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1853 68),Z6206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z7176,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1218,(R Z5376 u106 106),Z1218,Z1218⟩,⟨Z2030,(R (R Z6627 u64 64) u128 128),Z2030,Z2030⟩,⟨Z2806,Z7439,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z577 68),Z4282,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z5707 u63 63),Z1394,Z1394⟩,⟨Z2235,Z6861,Z2235,Z2235⟩,⟨(R u57 Z2950 57),(R (R Z7790 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4690 u63 63),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u96 Z1640 96),(R Z5846 u63 63),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u47 Z2422 47) u63 63),Z7014,(R (R u47 Z2422 47) u63 63),(R (R u47 Z2422 47) u63 63)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3633,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1116 86),(R Z4894 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1905 117),(R Z6280 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2709,(R (R Z7247 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z384,Z3854,Z384,Z384⟩,⟨(R u121 Z1271 121),(R Z5411 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2060,(R (R Z6712 u64 64) u128 128),Z2060,Z2060⟩,⟨(R u117 Z2848 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4418 u63 63),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1436,(R Z5746 u63 63),Z1436,Z1436⟩,⟨Z2256,(R Z6897 u46 46),Z2256,Z2256⟩,⟨(R u57 Z3013 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4729 u63 63),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1694 65),Z5866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u128 128),Z7059,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R Z4791 u78 78),Z966,Z966⟩,⟨Z1782,Z6050,Z1782,Z1782⟩,⟨Z2607,Z7109,Z2607,Z2607⟩⟩,⟨⟨Z230,Z3713,Z230,Z230⟩,⟨Z1155,Z5285,Z1155,Z1155⟩,⟨Z1964,Z6406,Z1964,Z1964⟩,⟨(R u117 Z2740 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z453,(R Z4002 u78 78),Z453,Z453⟩,⟨Z1327,Z5564,Z1327,Z1327⟩,⟨(R u57 Z2095 57),Z6749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2916 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4554 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1506,Z5797,Z1506,Z1506⟩,⟨(R u47 Z2308 47),Z6936,(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3086⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3505,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4842 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z6142,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,Z7150,Z2649,Z2649⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨Z1182,Z5337,Z1182,Z1182⟩,⟨Z2000,Z6509,Z2000,Z2000⟩,⟨(R u53 Z2759 53),(R Z7388 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4220,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1377 91),(R Z5669 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2189,Z6788,Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z7743,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4626,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1581 96),(R Z5827 u63 63),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6991 u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R (R Z4875 u63 63) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R (R Z7187 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z352 4),Z3808,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5387,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2034,(R (R Z6650 u64 64) u128 128),Z2034,Z2034⟩,⟨(R u53 Z2818 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4298,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5720,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2239,(R Z6874 u46 46),Z2239,Z2239⟩,⟨(R u57 Z2954 57),Z7801,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4705 u63 63),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),Z5850,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 Z2463 47),(R (R Z7026 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3645,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1120 86),(R (R Z4900 u63 63) u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u117 Z1913 117),Z6294,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2715,Z7265,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z404 1),Z3861,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R Z5417 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,Z6724,Z2066,Z2066⟩,⟨Z2878,Z7522,Z2878,Z2878⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4472,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1469,(R (R Z5760 u63 63) u106 106),Z1469,Z1469⟩,⟨Z2266,Z6905,Z2266,Z2266⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4770 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1712,(R Z5871 u63 63),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7064 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z4798 u63 63) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,Z6082,Z1790,Z1790⟩,⟨Z2611,(R Z7124 u46 46),Z2611,Z2611⟩⟩,⟨⟨Z250,Z3726,Z250,Z250⟩,⟨Z1162,Z5295,Z1162,Z1162⟩,⟨Z1971,Z6426,Z1971,Z1971⟩,⟨(R u117 Z2744 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z464,(R Z4030 u78 78),Z464,Z464⟩,⟨Z1334,Z5569,Z1334,Z1334⟩,⟨(R u121 Z2123 121),Z6764,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4578 u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1524 u22 22) u32 32),(R Z5806 u63 63),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R Z2342 u111 111),(R Z6942 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3098⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3546,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z6150,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2661,(R (R Z7162 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z330,Z3775,Z330,Z330⟩,⟨(R Z1207 u32 32),Z5356,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2010,Z6562,Z2010,Z2010⟩,⟨(R u117 Z2782 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4238,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),(R Z5686 u63 63),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2198,Z6823,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4669 u63 63),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u96 Z1588 96),(R Z5836 u63 63),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z7002,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1103 86),(R Z4885 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1865,Z6242,Z1865,Z1865⟩,⟨Z2699,Z7193,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z366 68),Z3828,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R Z5396 u63 63),Z1235,Z1235⟩,⟨Z2047,(R (R Z6670 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u117 Z2834 117),Z7466,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4309 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),(R Z5731 u63 63),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2243,Z6885,Z2243,Z2243⟩,⟨(R u121 Z2974 121),Z7810,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5856 u63 63),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2493,Z7038,Z2493,Z2493⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3675,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1125 86),Z5205,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1924,(R (R Z6346 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2722 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1294,(R Z5531 u63 63),Z1294,Z1294⟩,⟨Z2072,(R (R Z6730 u64 64) u128 128),Z2072,Z2072⟩,⟨(R Z2885 u64 64),(R (R Z7560 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4498,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1473,(R Z5774 u106 106),Z1473,Z1473⟩,⟨Z2275,Z6912,Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R (R Z7848 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z914,(R Z4775 u78 78),Z914,Z914⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨Z2560,Z7072,Z2560,Z2560⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29344 ok29344)
