import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37743 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 33538124849165) (lf 8926462042) (lf 33538124849165) (lf 33538124849165)) (node (lf 127007486189767) (lf 963869282344288308) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746397716005191888) (lf 1153043559927758862) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476770955) (lf 3424597) (lf 11476770955) (lf 11476770955)) (node (lf 7583703087) (lf 113262180548666) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 7896134307331279798330) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 140752253534230) (lf 1958125) (lf 1958125))) (node (node (lf 954862087049461892) (lf 3359103) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 139654889193596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 123159664345174) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 7231970450385677025328) (lf 2056371) (lf 2056371))) (node (node (lf 11611185315) (lf 95666438078510) (lf 11611185315) (lf 11611185315)) (node (lf 516155) (lf 810743596478529582) (lf 516155) (lf 516155)) (node (lf 1549287205854937160) (lf 6493929530858903093260) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9335178535360133824700) (lf 1153049060572987452) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3522869) (lf 1204363) (lf 1204363)) (node (lf 130304812916909) (lf 117659287601196) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 1135006070466347060) (lf 5973352521) (lf 5973352521)) (node (lf 134156258181316) (lf 1153022669609173012) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 774698310208405636) (lf 3539291) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 13691125836) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945547) (lf 123157785296954) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389500973) (lf 1153022670011826202) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 12483338298) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 918828887084285996) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705007239381) (lf 139653010145370) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 1153029268558086192) (lf 2023543) (lf 2023543))) (node (node (lf 1035923583082487942) (lf 112159112134710) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 140200551866543) (lf 9297996778346138517550) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008925627771322520) (lf 1153049057351761932) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445881521099734106302) (lf 8560262135479863541828) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 15033810990) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107537483) (lf 1135020364117164086) (lf 6107537483) (lf 6107537483)) (node (lf 131407143297191) (lf 1153006177068728342) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3539307) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 126458065109076) (lf 103916265447603) (lf 103916265447603)) (node (lf 8781650092566125297806) (lf 1035940071327088716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 7010591500505180471332) (lf 8523735119) (lf 8523735119))) (node (node (lf 516123) (lf 917511) (lf 516123) (lf 516123)) (node (lf 105015911211163) (lf 7600977387255553949740) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232775721031) (lf 792718203456716826) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440295481) (lf 8560136028093227171896) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15637749927) (lf 123157785034757) (lf 15637749927) (lf 15637749927)) (node (lf 1441185969646010416) (lf 1135002771931217966) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1135030266232471756) (lf 7010456380421731205134) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3547567) (lf 1153043564893814872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3342663) (lf 1253509) (lf 1253509)) (node (lf 105015105904807) (lf 12080578612) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249124497688531337228) (lf 15033303094) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638257865) (lf 7674674279463350894614) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 16912449626) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229322190992) (lf 963886874530332756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974965) (lf 1153022670817132582) (lf 974965) (lf 974965))) (node (node (lf 2617548835) (lf 123156846125100) (lf 2617548835) (lf 2617548835)) (node (lf 8389107757) (lf 9371909854331165917228) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 855785090914435128) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756268) (lf 1153040264211398712) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11745468587) (lf 954876379626373198) (lf 11745468587) (lf 11745468587)) (node (lf 11953868501719538221060) (lf 7527109350565335220276) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140202699579599) (lf 8191183109130111352846) (lf 140202699579599) (lf 140202699579599)) (lf 3293461)))) (node (node (node (node (lf 548871) (lf 3408175) (lf 548871) (lf 548871)) (node (lf 90673421238059478307651596) (lf 126452763590758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7896134315035445444742) (lf 9371909858729212428340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564909264) (lf 8191029990041315360788) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13624270987) (lf 3473751) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795126824) (lf 15033909306) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8707854107422429315212) (lf 927843785873408058) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 6789194537325686030362) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 3473791) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 7600842279266732589100) (lf 66524279136309) (lf 66524279136309)) (node (lf 48933972369429) (lf 1135024762163773526) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389599349) (lf 990895283926171696) (lf 8389599349) (lf 8389599349))) (node (node (lf 12148121765) (lf 98964972421172) (lf 12148121765) (lf 12148121765)) (node (lf 8523341879) (lf 927837185984872494) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509781) (lf 6936768482219049484300) (lf 123709622509781) (lf 123709622509781)) (node (lf 14093884496544902398014) (lf 1153035866567475262) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 11543642156) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 927843783054671926) (lf 14027399367) (lf 14027399367)) (node (lf 134156257886372) (lf 8191291198819703324692) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 918828891648401540) (lf 3514795) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 116562057658446) (lf 12550840499) (lf 12550840499)) (node (lf 114912858267791) (lf 1035951072080609338) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941677) (lf 8560145018799807512602) (lf 1941677) (lf 1941677))) (node (node (lf 6107127827) (lf 14227767303) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665770) (lf 1035922479140749356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704738771093) (lf 138546787516506) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 8560226095687728234544) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288670247) (lf 8926216246) (lf 3288670247) (lf 3288670247)) (node (lf 139650796044462) (lf 9298077843139431333934) (lf 139650796044462) (lf 139650796044462)) (node (lf 12765696389844702937114) (lf 8191020979543525720078) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304359002337) (lf 1153035867104346182) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 581639) (lf 3522881) (lf 581639) (lf 581639)) (node (lf 91276186993368266130636814) (lf 138550143057966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980291) (lf 1135023662652096566) (lf 13758980291) (lf 13758980291)) (node (lf 1071984270166769830) (lf 7305658333195195957270) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14026940557) (lf 3441009) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995733) (lf 139652204838996) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843434573) (lf 7896161339924160348238) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1153024869706203172) (lf 16040911055) (lf 16040911055))) (node (node (lf 778263) (lf 983047) (lf 778263) (lf 778263)) (node (lf 9224227824150619963546) (lf 918828889500385324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038939215151174) (lf 846773493613166640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164280) (lf 990896383974686776) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416589993) (lf 1144016568860000314) (lf 12416589993) (lf 12416589993)) (node (lf 97322144410151951708749891) (lf 1135002771931398190) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376087639) (lf 8559982882616152113166) (lf 6376087639) (lf 6376087639)) (lf 3227913))) (node (node (node (lf 1384593) (lf 3457357) (lf 1384593) (lf 1384593)) (node (lf 131404458746023) (lf 13690830902) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793849541) (lf 1144040757645852726) (lf 121509793849541) (lf 121509793849541)) (node (lf 893027) (lf 1153022669743390742) (lf 893027) (lf 893027))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1835128) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 9298122900026426048596) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1153030367398641702) (lf 974947) (lf 974947))) (node (node (lf 11208532131) (lf 1135001673023848492) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 94566053789740) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976533143) (lf 120958628094008) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347516) (lf 7674701321951836094524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745452195) (lf 1135020364721520718) (lf 11745452195) (lf 11745452195)) (node (lf 14295802051) (lf 8486340042399976734772) (lf 14295802051) (lf 14295802051)) (node (lf 139653010940110) (lf 1153024868229808142) (lf 139653010940110) (lf 139653010940110)) (lf 3162395)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 1144052852743716988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 98964100300852) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 6789194534027151147028) (lf 811043) (lf 811043))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 97318457409704) (lf 138550948364346) (lf 97318457409704) (lf 97318457409704)) (node (lf 44535523106831) (lf 954865383100809274) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 7674638252865355120666) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 11543830572) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639541) (lf 783720901215895596) (lf 8120639541) (lf 8120639541)) (node (lf 12544308436063486623812) (lf 1035945569556414550) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566517) (lf 7674701315354766327856) (lf 8389566517) (lf 8389566517))) (node (node (lf 56628540203047) (lf 98964972896308) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228341815) (lf 95665028251694) (lf 4228341815) (lf 4228341815)) (node (lf 123709622509721) (lf 1153018271025725452) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304358953183) (lf 1153043563148984382) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 106501) (lf 3391803) (lf 106501) (lf 106501)) (node (lf 8707655931444491223180) (lf 98967723868206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 1135009369000722486) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 6493947550754970746902) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113809185431691) (lf 3457383) (lf 113809185431691) (lf 113809185431691)) (node (lf 12550824083) (lf 126457662455886) (lf 12550824083) (lf 12550824083)) (node (lf 113813078204559) (lf 102262635364410) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1153040262198132762) (lf 1957999) (lf 1957999))) (node (node (lf 102264984453258) (lf 737287) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 1144008871808253996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8117540287063797563540) (lf 1144052858850623612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986798679) (lf 140752253747248) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825541157) (lf 8926462006) (lf 3825541157) (lf 3825541157)) (node (lf 516157) (lf 927837188803641390) (lf 516157) (lf 516157)) (node (lf 139103322218709) (lf 6936651389728249266190) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304291885280) (lf 1153049061244076102) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 112162266251316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 927853687049044106) (lf 117655261069366) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642343) (lf 7231916392896497319958) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 3539313) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 14362214486) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085573325) (lf 963883577471844430) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 6936768496512700645414) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812127759) (lf 16912449543) (lf 1812127759) (lf 1812127759)) (node (lf 4094124085) (lf 7896134299634698403884) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748167) (lf 855780694478536752) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 8560172056890246201400) (lf 1024123) (lf 1024123))) (node (node (lf 3154485291) (lf 112159112249420) (lf 3154485291) (lf 3154485291)) (node (lf 13624729795) (lf 927840484519755828) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418639) (lf 990883187016384526) (lf 69825364418639) (lf 69825364418639)) (lf 3195149))) (node (node (node (lf 1646761) (lf 3457359) (lf 1646761) (lf 1646761)) (node (lf 8781442908838841073806) (lf 737334) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 139646433427510) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007727) (lf 990896381692985366) (lf 1007727) (lf 1007727))) (node (node (lf 1243039678052057092) (lf 3219847) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 65425170178103) (lf 15436021862) (lf 65425170178103) (lf 65425170178103)) (node (lf 6107619411) (lf 1135023662652145748) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7231952435987167510576) (lf 679987) (lf 679987))) (node (node (lf 801734203301724323) (lf 918829990421299246) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1135011022429913260) (lf 1035922480349102124) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8191327264458147414166) (lf 140754334187576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224653501) (lf 7969930291925018607676) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550758539) (lf 116555749425157) (lf 12550758539) (lf 12550758539)) (node (lf 7822338331541218279556) (lf 918833287546896436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345490653) (lf 7305793436785970806798) (lf 141302345490653) (lf 141302345490653)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 1144037462735044660) (lf 7047028807) (lf 7047028807)) (node (lf 16443580581) (lf 1153018271562596372) (lf 16443580581) (lf 16443580581))) (node (node (lf 1207006484530044932) (lf 3391835) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 97318323159184) (lf 117661435084876) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364581849158054887438) (lf 8486466146488078221370) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389533805) (lf 1153018271965249562) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268893333) (lf 12080701492) (lf 10268893333) (lf 10268893333)) (node (lf 12416614568) (lf 810742496966901804) (lf 12416614568) (lf 12416614568)) (node (lf 119311307530437) (lf 1135024762164019286) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549813) (lf 1153025970023153712) (lf 16980549813) (lf 16980549813))) (node (node (lf 127005338427555) (lf 1135006071070359604) (lf 127005338427555) (lf 127005338427555)) (node (lf 8523341883) (lf 7527109347266800336942) (lf 8523341883) (lf 8523341883)) (node (lf 8265118743802991411352) (lf 8560117989505461846028) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304358756543) (lf 7969930296323065118788) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1155205) (lf 3522875) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 113261375242286) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 963883575726948406) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 7674539171474529533974) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927820697673220230) (lf 3342697) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 139651802185806) (lf 31339638464533) (lf 31339638464533)) (node (lf 131406606491791) (lf 927853680941187148) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210991) (lf 1153043560733065242) (lf 7584210991) (lf 7584210991))) (node (node (lf 102264984453258) (lf 1835143) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399648923) (lf 837764094731173932) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002018649834291348) (lf 138546787582064) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783959) (lf 7231970454783723536440) (lf 17114783959) (lf 17114783959))) (node (node (lf 7046897705) (lf 954865384510095418) (lf 7046897705) (lf 7046897705)) (node (lf 4094107697) (lf 123156979990574) (lf 4094107697) (lf 4094107697)) (node (lf 123160135106764) (lf 8191029986742780477454) (lf 123160135106764) (lf 123160135106764)) (node (lf 3260675) (lf 1153040265822011472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253511) (lf 3162439) (lf 1253511) (lf 1253511)) (node (lf 97318524477583) (lf 12080332852) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531386436) (lf 126450683035702) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528037642281) (lf 1153018271696814102) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3473779) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1835098) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 1135020364117262414) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 8560081975002093977638) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4228046863) (lf 810742499852582956) (lf 4228046863) (lf 4228046863)) (node (lf 68723570860085) (lf 963864884297777196) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610110881943) (lf 140749300326448) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 8191291218610912624696) (lf 2072827) (lf 2072827))) (node (node (lf 3154468875) (lf 112157702848519) (lf 3154468875) (lf 3154468875)) (node (lf 1613893) (lf 1035926877187260468) (lf 1613893) (lf 1613893)) (node (lf 12913288357382577635406) (lf 990888684574605326) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3178773))) (node (node (node (lf 1812045835) (lf 3244369) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 983094) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 1008918479199895610) (lf 130306960629957) (lf 130306960629957)) (node (lf 811051) (lf 7674737329858134196246) (lf 811051) (lf 811051))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 16912449648) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 116556286525524) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 8191183127821809025072) (lf 2007219) (lf 2007219))) (node (node (lf 10773132748219717271556) (lf 95666437832750) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 138551150149804) (lf 1135001672419835948) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076798001593970114710) (lf 140754334498910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 999920076172542012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33538124898317) (lf 1144030862511161428) (lf 33538124898317) (lf 33538124898317)) (node (lf 98530627489893313900199942) (lf 7896161325630509187124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961617) (lf 1153035863346249742) (lf 123709890961617) (lf 123709890961617)) (lf 3162407))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 548869) (lf 548869)) (node (lf 59926403915789) (lf 15033475184) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211393151171) (lf 1008923976355463220) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976714764496) (lf 1153049057485979662) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672361) (lf 116560715481146) (lf 62125695672361) (lf 62125695672361)) (node (lf 8117504253868195217548) (lf 927843783860142138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056429) (lf 8560289131788860375062) (lf 2056429) (lf 2056429))) (node (node (lf 954862087250813060) (lf 3383707) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730988573316399126) (lf 783720896786710572) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 963886882651390098) (lf 1035945568885227606) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 7305757426680649449520) (lf 1728691) (lf 1728691))) (node (node (lf 12148056227) (lf 95665565057031) (lf 12148056227) (lf 12148056227)) (node (lf 8523341883) (lf 810743597954924590) (lf 8523341883) (lf 8523341883)) (node (lf 12691900403601495457864) (lf 1153003977374351372) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2089087) (lf 1153030369009254462) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 11543461932) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 1144013269855305780) (lf 7047094345) (lf 7047094345)) (node (lf 134156258181284) (lf 1153024868632461332) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 918813498284261508) (lf 3244383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405347) (lf 13691191372) (lf 3691405347) (lf 3691405347)) (node (lf 114912858300559) (lf 102262098313274) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 1153024869035114522) (lf 7315497005) (lf 7315497005))) (node (node (lf 14564139161) (lf 12483354682) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 927836086473244716) (lf 1531963) (lf 1531963)) (node (lf 121510599237781) (lf 126451354222682) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523817079) (lf 1153030368069730352) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035923583015338118) (lf 116557158711350) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819316910) (lf 1008918478394589230) (lf 12819316910) (lf 12819316910)) (node (lf 52232909840411) (lf 6493920524759159963662) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099733975230) (lf 140752253911108) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 122887) (lf 3408193) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 126455514972206) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 1144027563506122806) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 6493992586751244533782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456911) (lf 3285391) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 14227996756) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092566125265038) (lf 112157702963276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 7231952429390097743908) (lf 8523735087) (lf 8523735087))) (node (node (lf 778267) (lf 1106032) (lf 778267) (lf 778267)) (node (lf 102816351084699) (lf 7896125292435443646508) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232775720983) (lf 828747000475746330) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440164409) (lf 1153024871048380472) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11879653541) (lf 123157785034759) (lf 11879653541) (lf 11879653541)) (node (lf 1597507) (lf 123156980170798) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7674539167076483022862) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 140752388325470) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384581) (lf 3375437) (lf 1384581) (lf 1384581)) (node (lf 96218744414351) (lf 138550545711156) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 138553498501174) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257833) (lf 7969822184643240591382) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 17046683738) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322158224) (lf 8486466160781729382484) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958563) (lf 990895283255083046) (lf 958563) (lf 958563))) (node (node (lf 3422871587) (lf 94565516541957) (lf 3422871587) (lf 3422871587)) (node (lf 68723570810925) (lf 123156845772844) (lf 68723570810925) (lf 68723570810925)) (node (lf 122609976631447) (lf 972878681226281016) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020088513050675347516) (lf 999920075904106552) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11611234467) (lf 123159127826510) (lf 11611234467) (lf 11611234467)) (node (lf 11953868503918762827780) (lf 7896044232040197341236) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1144037465621446862) (lf 1153022669206519822) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3326229)))) (node (node (node (node (lf 155659) (lf 3440943) (lf 155659) (lf 155659)) (node (lf 90673421238059478307602444) (lf 139646903238768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486430125394151096454) (lf 123157382643764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214430691536) (lf 6493947549655459119124) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11476885643) (lf 3490135) (lf 11476885643) (lf 11476885643)) (node (lf 97318524526761) (lf 126456320278586) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898083468) (lf 9298086856935755857978) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 6936768489915630878746) (lf 1958091) (lf 1958091))) (node (node (lf 10256777044238822162438) (lf 3506559) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655849) (lf 7895990184446622285868) (lf 3825655849) (lf 3825655849)) (node (lf 46734814781461) (lf 1035951073959657558) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 8191201142220318539824) (lf 8121131093) (lf 8121131093))) (node (node (lf 6641602578041397330052) (lf 837768495663366196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516143) (lf 95663551856686) (lf 516143) (lf 516143)) (node (lf 119311441764553) (lf 7231916387398939181068) (lf 119311441764553) (lf 119311441764553)) (node (lf 14093884496544365527102) (lf 990910678028714046) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 130304812884109) (lf 11543707692) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 123157785034806) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 1153035863748902932) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 117661569302606) (lf 12148170915) (lf 12148170915)) (node (lf 122609573945487) (lf 123157785477178) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484301) (lf 1153025968546758682) (lf 16980484301) (lf 16980484301))) (node (node (lf 6107127819) (lf 14362001413) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550665754) (lf 94565516623916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705007206597) (lf 139646433362010) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523800679) (lf 1153035865627951152) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825541159) (lf 15033475126) (lf 3825541159) (lf 3825541159)) (node (lf 17047216302) (lf 1008919577906233390) (lf 17047216302) (lf 17047216302)) (node (lf 12765696388194831515674) (lf 5682272792713718054926) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304291885280) (lf 8191327255104513048646) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 139649654702126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 117653784674358) (lf 13758980235) (lf 13758980235)) (node (lf 1108013067185733798) (lf 6789194535126662774806) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14027202705) (lf 3457393) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 14362034262) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 954876378217087054) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 1153035864822644772) (lf 16040911023) (lf 16040911023))) (node (node (lf 516111) (lf 1106040) (lf 516111) (lf 516111)) (node (lf 9224218816401005428890) (lf 918828890037256236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103367511432038939215151126) (lf 846773495223779376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 8191210153817619808312) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15637815465) (lf 927853682350473292) (lf 15637815465) (lf 15637815465)) (node (lf 13356277955) (lf 1144009971320356910) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 1153006176531857422) (lf 69825364451407) (lf 69825364451407)) (lf 3260681))) (node (node (node (lf 1646737) (lf 3359055) (lf 1646737) (lf 1646737)) (node (lf 131404458745999) (lf 13825065014) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 138546787516470) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 990895282181341206) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 16913268860) (lf 31339772796951) (lf 31339772796951)) (node (lf 6107603027) (lf 1035944469373599828) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 1153043561538371622) (lf 974931) (lf 974931))) (node (node (lf 11476967587) (lf 810743599364210734) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 1144008871808548908) (lf 139100906021037) (lf 139100906021037)) (node (lf 135804653068439) (lf 999900278990553144) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304224719069) (lf 1153025970828460092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550791339) (lf 963886877416013908) (lf 12550791339) (lf 12550791339)) (node (lf 117111747322053) (lf 837768494254080052) (lf 117111747322053) (lf 117111747322053)) (node (lf 139652943757518) (lf 990896381156114446) (lf 139652943757518) (lf 139652943757518)) (lf 3359007)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 95669054717996) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 1144013269855060020) (lf 4899528773) (lf 4899528773)) (node (lf 15906709701) (lf 6936768486617095995412) (lf 15906709701) (lf 15906709701))) (node (node (lf 1206988890263601156) (lf 3293529) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 797232803100295312) (lf 139650460008506) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784527) (lf 954865383637680186) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 7969786158045244817434) (lf 1663147) (lf 1663147))) (node (node (lf 963853893275631750) (lf 11678031918) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639529) (lf 9297942734051098345516) (lf 8120639529) (lf 8120639529)) (node (lf 12544308436063486623764) (lf 117655798153302) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 7969849220534656024624) (lf 7852433461) (lf 7852433461))) (node (node (lf 88858040197222780681601030) (lf 98963563118599) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 95665565122606) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622493385) (lf 6936804511016068513804) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358953151) (lf 1153049060707205182) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 172037) (lf 3440955) (lf 172037) (lf 172037)) (node (lf 8707709976289488486540) (lf 11677384750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 927853678659469366) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 6789095455934860443670) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198713999) (lf 3506535) (lf 113811198713999) (lf 113811198713999)) (node (lf 837768498751226002) (lf 13825343566) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609439694991) (lf 1135009369001164858) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 999920073890840602) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403070090) (lf 1106010) (lf 10403070090) (lf 10403070090)) (node (lf 105016045559987) (lf 7527109346167288709164) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406036) (lf 126451891175526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 1153043562209460272) (lf 7986798647) (lf 7986798647))) (node (node (lf 7046766629) (lf 138546787041285) (lf 7046766629) (lf 7046766629)) (node (lf 4228325425) (lf 9298086850338686091310) (lf 4228325425) (lf 4228325425)) (node (lf 139103322218701) (lf 7010438366023221690382) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249059040) (lf 990910679236673616) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 598057) (lf 3227973) (lf 598057) (lf 598057)) (node (lf 105015240155307) (lf 113261777895476) (lf 105015240155307) (lf 105015240155307)) (node (lf 1679437) (lf 1135024762163740726) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 7674638250666331865110) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812111379) (lf 3359091) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 14362280022) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858316945) (lf 963883578008715342) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913457) (lf 7010555472807673069606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228079639) (lf 16912539772) (lf 4228079639) (lf 4228079639)) (node (lf 4094124077) (lf 927836088755142700) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748119) (lf 891809489886953520) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 1153029269094957112) (lf 1040507) (lf 1040507))) (node (node (lf 3959791659) (lf 123158993608780) (lf 3959791659) (lf 3959791659)) (node (lf 14161600707) (lf 954862082686631988) (lf 14161600707) (lf 14161600707)) (node (lf 6376054863) (lf 6789194530728616263694) (lf 6376054863) (lf 6376054863)) (lf 3244301))) (node (node (node (lf 7379454317793767374980) (lf 3490127) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 1835062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 1144052852273938486) (lf 130306960662733) (lf 130306960662733)) (node (lf 909387) (lf 8191210135125922136086) (lf 909387) (lf 909387))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 138553901154406) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151171) (lf 1144030862041104468) (lf 5839151171) (lf 5839151171)) (node (lf 111830139851395718072385586) (lf 7674674293757002055728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 927837189676056622) (lf 1351717) (lf 1351717)) (node (lf 138551150198964) (lf 94566053969964) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076798002144061571222) (lf 140754334220348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224522429) (lf 8191291220809935880252) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1417261) (lf 116557158940756) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 918833288083767348) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 7674728318260832927758) (lf 123710025179345) (lf 123710025179345)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 1035926877858742324) (lf 5436416069) (lf 5436416069)) (node (lf 15637979301) (lf 7010591491709087449108) (lf 15637979301) (lf 15637979301))) (node (node (lf 95117487743115) (lf 3440987) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 13690945612) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 963872582355566650) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 6936804518712649908250) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393367) (lf 1089590) (lf 12416393367) (lf 12416393367)) (node (lf 12416614552) (lf 810742498443296812) (lf 12416614552) (lf 12416614552)) (node (lf 119311307530389) (lf 126458870415450) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007253) (lf 7674728336952530599984) (lf 2007253) (lf 2007253))) (node (node (lf 783718705347707014) (lf 1144013270325116980) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4228309039) (lf 7600896323561772761134) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905638552) (lf 1153024868095590412) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140204310257855) (lf 8191291225207982391364) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1220741) (lf 3244349) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 116559910174766) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 113255738097718) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 990876590483390486) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7600842263877932630150) (lf 3359083) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 117661971955796) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297862) (lf 927853681478058060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 1153049058291286042) (lf 8523735143) (lf 8523735143))) (node (node (lf 102264984453258) (lf 15436144742) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 1008908582655574060) (lf 103916399583387) (lf 103916399583387)) (node (lf 1761367) (lf 1144052852273938544) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7674692312553558081592) (lf 16577781975) (lf 16577781975))) (node (node (lf 11342766245) (lf 963872583764852794) (lf 11342766245) (lf 11342766245)) (node (lf 499769) (lf 1035923578652672046) (lf 499769) (lf 499769)) (node (lf 138553499295956) (lf 1153003977508569102) (lf 138553499295956) (lf 138553499295956)) (node (lf 3293443) (lf 140752254009424) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384583) (lf 3211591) (lf 1384583) (lf 1384583)) (node (lf 105015240155279) (lf 15033860148) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 7516930102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960348811304) (lf 6936804516513626652694) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 15435874394) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 123159127654478) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 1153018272770555942) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375530511) (lf 94566925910060) (lf 6375530511) (lf 6375530511)) (node (lf 68723570860077) (lf 1008923975818592300) (lf 68723570860077) (lf 68723570860077)) (node (lf 135804250415303) (lf 140749300523056) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 8560226100085774745656) (lf 2089211) (lf 2089211))) (node (node (lf 3959775267) (lf 112159112495180) (lf 3959775267) (lf 3959775267)) (node (lf 46734143692867) (lf 98963563135028) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025162959) (lf 8191147080333092323342) (lf 123710025162959) (lf 123710025162959)) (lf 3195157))) (node (node (node (lf 5033271307) (lf 3260753) (lf 5033271307) (lf 5033271307)) (node (lf 3288719405) (lf 16912449590) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 8486421110491804434490) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007659) (lf 8191291199919214952470) (lf 1007659) (lf 1007659))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 17046683760) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1135023662652325972) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 8560118009296671146032) (lf 2023635) (lf 2023635))) (node (node (lf 10773132750418740527108) (lf 123156980342830) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 1144008871808794668) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 140753058463843) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 140752253845564) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33538393350181) (lf 117656670568534) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 954862084565925940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474265) (lf 8191327224318187470862) (lf 141302345474265) (lf 141302345474265)) (lf 3260711))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 90119) (lf 90119)) (node (lf 90671650296583557193433100) (lf 15033475192) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127007486173379) (lf 963869283820683316) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153045214564942040) (lf 6493929535256949604372) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10403045515) (lf 3408215) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 117660227125306) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 1008919578711539770) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 1153043560464629782) (lf 1941707) (lf 1941707))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 6862972516317008347180) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 117655261102166) (lf 1744981) (lf 1744981)) (node (lf 1126035163149123762) (lf 7674692308155511570480) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 11611218085) (lf 1135002772535476270) (lf 11611218085) (lf 11611218085)) (node (lf 4228309039) (lf 810743598491795502) (lf 4228309039) (lf 4228309039)) (node (lf 1549304248486510664) (lf 6493947545257412608012) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14093884496544902529118) (lf 7969930293024530235454) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3408183) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 15033794604) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 9372080995515052818484) (lf 7047159881) (lf 7047159881)) (node (lf 129757942939812) (lf 7674701299961603538964) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 7527046280383705464964) (lf 3277151) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 138552156323916) (lf 3691405331) (lf 3691405331)) (node (lf 122609573945543) (lf 102262635184186) (lf 122609573945543) (lf 122609573945543)) (node (lf 2072813) (lf 990896381961420826) (lf 2072813) (lf 2072813))) (node (node (lf 972878684850667668) (lf 13691297868) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 33539064422427) (lf 963864884029079596) (lf 33539064422427) (lf 33539064422427)) (node (lf 134704738771141) (lf 126451891093594) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 7969930285327948841008) (lf 8121147495) (lf 8121147495))) (node (node (lf 1384489) (lf 116553870131207) (lf 1384489) (lf 1384489)) (node (lf 139650796044462) (lf 918829989012013102) (lf 139650796044462) (lf 139650796044462)) (node (lf 12765696389844703002698) (lf 6789068429939049660430) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099197104318) (lf 1153043563551637572) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 188423) (lf 3440961) (lf 188423) (lf 188423)) (node (lf 25841409253391) (lf 11677859886) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107521091) (lf 116555749425206) (lf 6107521091) (lf 6107521091)) (node (lf 1108016365787996358) (lf 990882088041611286) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 14026940559) (lf 3375473) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 14228062292) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092016033906830) (lf 1035940071998275660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 7674674287159932289060) (lf 7449731119) (lf 7449731119))) (node (node (lf 188431) (lf 983045) (lf 188431) (lf 188431)) (node (lf 9224227824150620029098) (lf 1008918478260371500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106488855) (lf 140754333941786) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 7674701319752812838968) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416524453) (lf 1035930175722176519) (lf 12416524453) (lf 12416524453)) (node (lf 4765294659) (lf 1035923579323858990) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 990876589946519566) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178761) (lf 140753059414120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646725) (lf 3391821) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 139650057355316) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510062301387) (lf 126451891093558) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108541313192) (lf 990893083158052886) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 15436873830) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229187940496) (lf 963886876006727764) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958547) (lf 1153024869840420902) (lf 958547) (lf 958547))) (node (node (lf 3422904355) (lf 94566926385196) (lf 3422904355) (lf 3422904355)) (node (lf 11658900734477227950124) (lf 1035922479141044268) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 118211661586583) (lf 972878682836893752) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756220) (lf 140752253812792) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12550774955) (lf 113258624057422) (lf 12550774955) (lf 12550774955)) (node (lf 117111747289283) (lf 837768492777685044) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269340878) (lf 990895281644470286) (lf 123160269340878) (lf 123160269340878)) (lf 3162391)))) (node (node (node (node (lf 286731) (lf 3457327) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 138547391594616) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 1035926877187555380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 7674539170375017906196) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3539287) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526737) (lf 12483166266) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695823) (lf 7896161328929044070458) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 7010555466210603302938) (lf 1958059) (lf 1958059))) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639543) (lf 783720899202629676) (lf 8120639543) (lf 8120639543)) (node (lf 48933972254741) (lf 123159664525398) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 8560136023695180660784) (lf 8121131061) (lf 8121131061))) (node (node (lf 1368103) (lf 98964972716084) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 123156979695662) (lf 8523341871) (lf 8523341871)) (node (lf 119311441764505) (lf 7674638245168773726220) (lf 119311441764505) (lf 119311441764505)) (node (lf 115457101795695841518534718) (lf 1044956072580546622) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 138550008840236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 1035930175722176566) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 1153043560330412052) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3154239499) (lf 3408231) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 13825163342) (lf 12148170899) (lf 12148170899)) (node (lf 131405666967695) (lf 1135030263882940474) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484269) (lf 8191291202118238208026) (lf 16980484269) (lf 16980484269))) (node (node (lf 6107389979) (lf 737285) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 94566053494828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510330671253) (lf 138546787582042) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 1153040263674527792) (lf 8523800663) (lf 8523800663))) (node (node (lf 7046766631) (lf 126452763508790) (lf 7046766631) (lf 7046766631)) (node (lf 4228358201) (lf 8486430111093989425198) (lf 4228358201) (lf 4228358201)) (node (lf 104576584825607806998102042) (lf 6493929531958414721038) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059068) (lf 140752253927494) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1237127) (lf 3424579) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 12080037940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893198019) (lf 123159664312374) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720617126) (lf 6936768487716607623190) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 936845489248256140) (lf 3482023) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447589) (lf 15034138710) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513254010252525640) (lf 9298113889528636407886) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17114718415) (lf 1044956070835716132) (lf 17114718415) (lf 17114718415))) (node (node (lf 778255) (lf 16912449541) (lf 778255) (lf 778255)) (node (lf 9224227823600260169882) (lf 9298077842039919706156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038389123694614) (lf 1130506872374657072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543862660726840) (lf 1153025970560024632) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15637881001) (lf 954875280114745420) (lf 15637881001) (lf 15637881001)) (node (lf 13624713411) (lf 1135002771931463726) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 7674584203072756809742) (lf 6376087631) (lf 6376087631)) (lf 3293449))) (node (node (node (lf 1384601) (lf 3408207) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 14227767350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849485) (lf 139646433361974) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 8191201127926667378710) (lf 892971) (lf 892971))) (node (node (lf 46732801122323) (lf 3539321) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930791) (lf 17047486590) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933443) (lf 116555749474388) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 6936804530807277813808) (lf 974899) (lf 974899))) (node (node (lf 12013838499) (lf 95666437537838) (lf 12013838499) (lf 12013838499)) (node (lf 139100905971885) (lf 123156845953068) (lf 139100905971885) (lf 139100905971885)) (node (lf 135804116066455) (lf 140749837197368) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 1153029269363392572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745452171) (lf 116557158760532) (lf 11745452171) (lf 11745452171)) (node (lf 13758963909) (lf 9297996781644673400884) (lf 13758963909) (lf 13758963909)) (node (lf 123710025212121) (lf 8191210130727875624974) (lf 123710025212121) (lf 123710025212121)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 123157382823988) (lf 5436416071) (lf 5436416071)) (node (lf 15906709669) (lf 7674638249566820237332) (lf 15906709669) (lf 15906709669))) (node (node (lf 1207006482449645572) (lf 3342681) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318457409680) (lf 113263388508236) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232104501263) (lf 963872580879171642) (lf 52232104501263) (lf 52232104501263)) (node (lf 1126030764565676202) (lf 990888685379911706) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 117657945956486) (lf 11678048302) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511308765289750364200) (lf 9371729710346070769708) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12544308434414017740820) (lf 1135024762163953750) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072821) (lf 990896383437815856) (lf 2072821) (lf 2072821))) (node (node (lf 88859811084653856798556166) (lf 98964972961844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228341807) (lf 1135002771930923054) (lf 4228341807) (lf 4228341807)) (node (lf 123709622493337) (lf 7231952416195958210572) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304358887647) (lf 7674737355146901635140) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 303109) (lf 3473723) (lf 303109) (lf 303109)) (node (lf 8707709974640019669132) (lf 102266258800686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 963882476215304246) (lf 14564335817) (lf 14564335817)) (node (lf 135805726957799) (lf 6936669408524805292054) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 113811198697611) (lf 3260777) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 13825409102) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 1144016568390123578) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 140752253567002) (lf 8523751535) (lf 8523751535))) (node (node (lf 12483518610) (lf 1835013) (lf 12483518610) (lf 12483518610)) (node (lf 105016045559979) (lf 7600896322462261133356) (lf 105016045559979) (lf 105016045559979)) (node (lf 9002984002601856041108) (lf 1135033558256975974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 1153049059767681072) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825606697) (lf 139646903238710) (lf 3825606697) (lf 3825606697)) (node (lf 516153) (lf 963865985285799982) (lf 516153) (lf 516153)) (node (lf 139103053717709) (lf 7674521152677973508110) (lf 139103053717709) (lf 139103053717709)) (node (lf 17249042656) (lf 8191327260602071187536) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1188989886728814596) (lf 3260741) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 97318524510351) (lf 116560312827956) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921869) (lf 1144031961552699446) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243881) (lf 990888685111476246) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3422773267) (lf 3391859) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085573321) (lf 123159127474254) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 990888686185218086) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375563279) (lf 17046757502) (lf 6375563279) (lf 6375563279)) (node (lf 8389107771) (lf 927836089292013612) (lf 8389107771) (lf 8389107771)) (node (lf 122610110881991) (lf 120958091026480) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007707) (lf 7969885253729721565240) (lf 1007707) (lf 1007707))) (node (node (lf 3154468899) (lf 112157702848517) (lf 3154468899) (lf 3154468899)) (node (lf 14161633475) (lf 98962086740020) (lf 14161633475) (lf 14161633475)) (node (lf 8523604055) (lf 6936768483318561112078) (lf 8523604055) (lf 8523604055)) (lf 3260685))) (node (node (node (lf 1138699) (lf 3539279) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 15435874358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 7896125300132025040954) (lf 121510062301325) (lf 121510062301325)) (node (lf 909355) (lf 8560145016600784257046) (lf 909355) (lf 909355))) (node (node (lf 1243039680132456452) (lf 3391869) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 65424767508503) (lf 139653412798566) (lf 65424767508503) (lf 65424767508503)) (node (lf 6107586627) (lf 1035944470044786772) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 7969822198936891752496) (lf 2023669) (lf 2023669))) (node (node (lf 88253503491431971867082756) (lf 954858787440328750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150198956) (lf 1135001672419770412) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076770979996205891734) (lf 140754334236734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664395965) (lf 1153035866433257532) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26941055131661) (lf 116557159006292) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834057990211) (lf 927840486801653812) (lf 47834057990211) (lf 47834057990211)) (node (lf 141302345490649) (lf 8191237152325639897102) (lf 141302345490649) (lf 141302345490649)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 113261241024556) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 1035926878395613236) (lf 5973286981) (lf 5973286981)) (node (lf 15906414757) (lf 7674674278363839266836) (lf 15906414757) (lf 15906414757))) (node (node (lf 112711552835723) (lf 3473755) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 15034056780) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 963872582892437562) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 7010591495007622332442) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 442375) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 810742498980167724) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510330785989) (lf 15033303130) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007221) (lf 990899681972748336) (lf 2007221) (lf 2007221))) (node (node (lf 8486285992611741450374) (lf 102263507337270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 7896044228741662457902) (lf 69823216672815) (lf 69823216672815)) (node (lf 977398781112287384) (lf 1153035863212032012) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140203773386943) (lf 8560226106682844512324) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1351813) (lf 3277117) (lf 1351813) (lf 1351813)) (node (lf 34637904994347) (lf 117659421818926) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302231115) (lf 123159127375926) (lf 5302231115) (lf 5302231115)) (node (lf 135805324288167) (lf 8191048005539336503318) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 927837190414786694) (lf 3391851) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593337380) (lf 14227816532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191291231262545068174) (lf 963882477960216652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 6936768495413189017636) (lf 7449927759) (lf 7449927759))) (node (node (lf 221207) (lf 917509) (lf 221207) (lf 221207)) (node (lf 105015911276715) (lf 8486340038001930223660) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106587207) (lf 828744801452490774) (lf 48934106587207) (lf 48934106587207)) (node (lf 139654554501334) (lf 990895284463042616) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 11879653543) (lf 963872580610506759) (lf 11879653543) (lf 11879653543)) (node (lf 499761) (lf 95665028546606) (lf 499761) (lf 499761)) (node (lf 138553499295948) (lf 6493947546356924235790) (lf 138553499295948) (lf 138553499295948)) (node (lf 3416479) (lf 1153043564356943952) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3227975) (lf 1646727) (lf 1646727)) (node (lf 131404458762415) (lf 126455917625396) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124497688531386380) (lf 8053801014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13282196222757367775272) (lf 7010591492808599076886) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 917594) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322191048) (lf 1144037464479875150) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111225344864161882050265136) (lf 7010591501604692099110) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10551960982613441822734) (lf 954857687928700972) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4094074925) (lf 963864885774172204) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 140754334122032) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 1153035866164822072) (lf 2056379) (lf 2056379))) (node (node (lf 3959775243) (lf 1135019265209892940) (lf 3959775243) (lf 3959775243)) (node (lf 97926090784102505085681668) (lf 1135006070465806388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202833862871) (lf 1153018271159943182) (lf 140202833862871) (lf 140202833862871)) (lf 3227925))) (node (node (node (lf 9597722763) (lf 3342673) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 17046683702) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 918836586081779770) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 1153035863883120662) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 3506557) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 16912449656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 1135023662652391508) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1153022671488221232) (lf 2023603) (lf 2023603))) (node (node (lf 10773132750418941878276) (lf 1035923580733145134) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4228341815) (lf 9372080991117006307372) (lf 4228341815) (lf 4228341815)) (node (lf 66526426882133) (lf 5460875833932270125068) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345000124) (lf 8560289152679581302844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26941055082509) (lf 117656670634070) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 954862085102796852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474257) (lf 999920073085534222) (lf 141302345474257) (lf 141302345474257)) (lf 3309863))))) (node (node (node (node (node (lf 286727) (lf 3359023) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651620) (lf 138553498574972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023109831) (lf 963869284357554228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564942032) (lf 6936651393026784149524) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 12482986042) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 927843785336537146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941675) (lf 1153049058022850582) (lf 1941675) (lf 1941675))) (node (node (lf 3691175955) (lf 3441023) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 7527055302971760164908) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 117655797973078) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 7969840213335401267248) (lf 2007157) (lf 2007157))) (node (node (lf 12148088997) (lf 1144009971790233646) (lf 12148088997) (lf 12148088997)) (node (lf 516151) (lf 837765192095285294) (lf 516151) (lf 516151)) (node (lf 1549304248486494280) (lf 1153011673955860492) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 14093884496544902529086) (lf 990906279982137406) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 126455380754476) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 918836583665713206) (lf 13490512069) (lf 13490512069)) (node (lf 134155989450916) (lf 8191246162823429537812) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92484965266054652776169490) (lf 139651667968076) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967751) (lf 1135009369000984634) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941709) (lf 8191210137324945391642) (lf 1941709) (lf 1941709))) (node (node (lf 1269787) (lf 14228168788) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 123156845477932) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311307415701) (lf 1135033558256894042) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 990906279042613296) (lf 8121147479) (lf 8121147479))) (node (node (lf 2751782949) (lf 117656670355510) (lf 2751782949) (lf 2751782949)) (node (lf 17047216314) (lf 918829989548884014) (lf 17047216314) (lf 17047216314)) (node (lf 12765696389844703002650) (lf 7231790287708884205582) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9408965512754617893054) (lf 1153049061109858372) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3473729) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 11677925422) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893214411) (lf 116556286296118) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365787996326) (lf 6494001593950499291158) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11879456909) (lf 3408241) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995749) (lf 138552693194836) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 1035940072535146572) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1153022670682914852) (lf 17114718439) (lf 17114718439))) (node (node (lf 516119) (lf 1089656) (lf 516119) (lf 516119)) (node (lf 9224227824150620029082) (lf 8486421102795223040044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232641372183) (lf 828759095103651888) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 7969849224932702535736) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15637749925) (lf 102263507845178) (lf 15637749925) (lf 15637749925)) (node (lf 5033730115) (lf 1035923579860729902) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 8191048001141289992206) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 1153049062854688862) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253521) (lf 3440973) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 12482723894) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082829) (lf 1135033558256894006) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 8191183113528157863958) (lf 909421) (lf 909421))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930803) (lf 1835120) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728595) (lf 963886876543598676) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 990896382766727206) (lf 958515) (lf 958515))) (node (node (lf 87650737709102135901454371) (lf 94566926450732) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665325) (lf 94565516918828) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804653068487) (lf 120958627897400) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436586065690684) (lf 1153043562746331192) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11611234443) (lf 113257751363591) (lf 11611234443) (lf 11611234443)) (node (lf 13758931139) (lf 1008908583192444980) (lf 13758931139) (lf 13758931139)) (node (lf 139653010940118) (lf 8191201123528620867598) (lf 139653010940118) (lf 139653010940118)) (lf 3277079)))) (node (node (node (node (lf 548875) (lf 3522863) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 139646903238776) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489772093574) (lf 98963563429940) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811075) (lf 8191093040436098662420) (lf 811075) (lf 811075))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 797232803100295312) (lf 12483231802) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784583) (lf 954865381624414266) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056395) (lf 7231916395095520575514) (lf 2056395) (lf 2056395))) (node (node (lf 83573018345606) (lf 15033475079) (lf 83573018345606) (lf 83573018345606)) (node (lf 3825639465) (lf 1008901985585709100) (lf 3825639465) (lf 3825639465)) (node (lf 64327403610133) (lf 1144037465016746070) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 1153024870511509552) (lf 8389566549) (lf 8389566549))) (node (node (lf 30239724199971) (lf 98963563118597) (lf 30239724199971) (lf 30239724199971)) (node (lf 1040447) (lf 1035923578652377134) (lf 1040447) (lf 1040447)) (node (lf 123709622509769) (lf 990888684440387596) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358953199) (lf 140752253861950) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 139649520484396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 102262098051126) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 1153049057888632852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5301985295) (lf 3424615) (lf 5301985295) (lf 5301985295)) (node (lf 12550824099) (lf 15034073166) (lf 12550824099) (lf 12550824099)) (node (lf 122609439695047) (lf 1035930176393625658) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906480301) (lf 1153035864151556122) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404369013426299748362) (lf 1089626) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 94905178115550791936065562) (lf 1135001672419295276) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003002018649834406084) (lf 1144052852273938522) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 999920075367235632) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288670245) (lf 8926396470) (lf 3288670245) (lf 3288670245)) (node (lf 4228358193) (lf 927837188266770478) (lf 4228358193) (lf 4228358193)) (node (lf 123709890928845) (lf 6789077437138304417806) (lf 123709890928845) (lf 123709890928845)) (node (lf 141304291885280) (lf 1153043563685855302) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1368199) (lf 3539267) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122137102) (lf 102266661453876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893197963) (lf 1035945568885194806) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 7010555464011580047382) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 126458199326806) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513271052884082760) (lf 1008923978100293710) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17114718383) (lf 6789194543922755797030) (lf 17114718383) (lf 17114718383))) (node (node (lf 778303) (lf 16912523388) (lf 778303) (lf 778303)) (node (lf 1548349) (lf 9371864818334892130348) (lf 1548349) (lf 1548349)) (node (lf 122610110882003) (lf 855780692867924016) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496542763149099064) (lf 7674728341350577111096) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400875) (lf 963882479369502796) (lf 1400875) (lf 1400875)) (node (lf 14161584323) (lf 918833285130797108) (lf 14161584323) (lf 14161584323)) (node (lf 8523604059) (lf 8191093037137563779086) (lf 8523604059) (lf 8523604059)) (lf 3326217))) (node (node (node (lf 1646745) (lf 3440975) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 14362001462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 138546787582006) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 1153024868766679062) (lf 909411) (lf 909411))) (node (node (lf 1243022085866012676) (lf 3187075) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638441930775) (lf 15435956326) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933395) (lf 116556286345300) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 7010591507102250238000) (lf 811059) (lf 811059))) (node (node (lf 11476983971) (lf 837765197128482862) (lf 11476983971) (lf 11476983971)) (node (lf 103916332548268) (lf 1144037462198173740) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076798002144061571270) (lf 140749837393976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653533) (lf 1153030368875036732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550758563) (lf 123159530479700) (lf 12550758563) (lf 12550758563)) (node (lf 14295867589) (lf 7600977391653600460852) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212113) (lf 1153025967741452302) (lf 123710025212113) (lf 123710025212113)) (lf 3457315)))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 11543167020) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 1135030263480287284) (lf 5973286983) (lf 5973286983)) (node (lf 16443580613) (lf 8191147083631627206676) (lf 16443580613) (lf 16443580613))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318457376912) (lf 116561923440716) (lf 97318457376912) (lf 97318457376912)) (node (lf 100949364644900102929465414) (lf 1008923976758116410) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 8191147086930162090010) (lf 1941613) (lf 1941613))) (node (node (lf 117657878806662) (lf 12080685108) (lf 117657878806662) (lf 117657878806662)) (node (lf 101716906541208) (lf 6862999537914772619308) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510599237843) (lf 1144031961552912470) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980549845) (lf 8191210149419573297200) (lf 16980549845) (lf 16980549845))) (node (node (lf 88859811120685952419553286) (lf 1135006070465789957) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216705583) (lf 1144009971319881774) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008925627905638600) (lf 7674674273965792755724) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358887615) (lf 8191246189211708604484) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 565253) (lf 3506491) (lf 565253) (lf 565253)) (node (lf 8707709976289488437388) (lf 112161863598126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 112158239719478) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 7010456384819777716246) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 783705509597364358) (lf 3309929) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 29140480991253) (lf 138552290541646) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532684431) (lf 1135009369001230394) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 8560289133987883630618) (lf 7584211023) (lf 7584211023))) (node (node (lf 12483518602) (lf 1835141) (lf 12483518602) (lf 12483518602)) (node (lf 105016045559963) (lf 7896044227642150830124) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002017000365523092) (lf 1135033558257041510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 7010609525898806263864) (lf 17114783975) (lf 17114783975))) (node (node (lf 7046832169) (lf 927843783054671879) (lf 7046832169) (lf 7046832169)) (node (lf 516145) (lf 9298122879135705120814) (lf 516145) (lf 516145)) (node (lf 1135030266232471756) (lf 990874390923231246) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162371) (lf 8560262142076933308496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3342661) (lf 1187975) (lf 1187975)) (node (lf 105015240155303) (lf 117659824472116) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 15033122870) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 8191147084731138834454) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573265) (lf 113257751461966) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 8191147093527231856678) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858203) (lf 783720902088310828) (lf 6375858203) (lf 6375858203)) (node (lf 33539064504365) (lf 954857686519414828) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804653084887) (lf 999895880944042032) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007675) (lf 8191246182614638837816) (lf 1007675) (lf 1007675))) (node (node (lf 3959808043) (lf 112159112429644) (lf 3959808043) (lf 3959808043)) (node (lf 945866985711370435) (lf 123157382348852) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 8523604047) (lf 7010555459613533536270) (lf 8523604047) (lf 8523604047)) (lf 3326221))) (node (node (node (lf 1006739467) (lf 3211601) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 917558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 918836584605384762) (lf 130306155323533) (lf 130306155323533)) (node (lf 811083) (lf 1153025968278323222) (lf 811083) (lf 811083))) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 983152) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586579) (lf 9298194957620464107604) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 990893084902883376) (lf 2007251) (lf 2007251))) (node (node (lf 10773096719422698307588) (lf 963865986695086126) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1135011022429913260) (lf 1144008871808729132) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076798002144061472918) (lf 17181925596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104127525053) (lf 1153040264479834172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 24741897609229) (lf 1135023663256404052) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687948871) (lf 927840487338524724) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345490641) (lf 990906276760911886) (lf 141302345490641) (lf 141302345490641)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 1135006070466281524) (lf 7047028805) (lf 7047028805)) (node (lf 16443285669) (lf 8191183112428646236180) (lf 16443285669) (lf 16443285669))) (node (node (lf 112711552868493) (lf 3490139) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300615) (lf 9298122885732774887482) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 8191183115727181119514) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 1105974) (lf 12416393365) (lf 12416393365)) (node (lf 12416516248) (lf 837764092583657516) (lf 12416516248) (lf 12416516248)) (node (lf 121510599237829) (lf 138553498501210) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 8560172052492199690288) (lf 16443416757) (lf 16443416757))) (node (node (lf 1035920284480454790) (lf 102258474139655) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523341879) (lf 8486340039101441851438) (lf 8523341879) (lf 8523341879)) (node (lf 1008925627905540248) (lf 140752253452300) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099734106334) (lf 1153035866970128452) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 11677679662) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167996995) (lf 113257751363638) (lf 5167996995) (lf 5167996995)) (node (lf 128108608413863) (lf 8559982887014198624278) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927837190347636870) (lf 3457387) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337364) (lf 15034122324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781587041621250719886) (lf 963882478497087564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 1153018272636338212) (lf 7449927727) (lf 7449927727))) (node (node (lf 221199) (lf 1089648) (lf 221199) (lf 221199)) (node (lf 105015911276699) (lf 837764096207568940) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106587159) (lf 140754333909014) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 8191201146618365050936) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416524455) (lf 102263507599418) (lf 12416524455) (lf 12416524455)) (node (lf 466993) (lf 95665565417518) (lf 466993) (lf 466993)) (node (lf 138553297895628) (lf 6789095451536813932558) (lf 138553297895628) (lf 138553297895628)) (node (lf 3514795) (lf 1153049061915164752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3260743) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 12080513076) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124496039062568972) (lf 138546787336246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282196226605859799080) (lf 7305739397988488773654) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 983130) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 941365585509941392) (lf 1035941171509903438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510795824) (lf 8560118003799113007142) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1335331) (lf 963864887183458348) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 963864886311043116) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415255) (lf 846777891659677752) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 8191327247407931654200) (lf 2072701) (lf 2072701))) (node (node (lf 90067113590792198824411146) (lf 1144026464464650316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11953832472922519257092) (lf 1144013269854765108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202833862863) (lf 7010591488410552565774) (lf 140202833862863) (lf 140202833862863)) (lf 3277077))) (node (node (node (lf 10403029131) (lf 3391829) (lf 10403029131) (lf 10403029131)) (node (lf 3288719401) (lf 112162668904506) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 7822347331036307374138) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133264657432618) (lf 999920073622405142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 954846693886673028) (lf 3539325) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 17046683768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 1144030862041350228) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7010609521500759752752) (lf 2056403) (lf 2056403))) (node (node (lf 99517413499043) (lf 95666438012974) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 6862999539014284247086) (lf 4228341807) (lf 4228341807)) (node (lf 66526426865737) (lf 1152999579327774732) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445872513899808129212) (lf 1153043563014766652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33538393350157) (lf 8926396506) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768226848774) (lf 9371900851529957670964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441489) (lf 140752253468686) (lf 141302345441489) (lf 141302345441489)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p37743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1544382510f853e0af2886c1d306a64352885c29d060e0bf2424c8490de6212c46e4ff99ff21bca403c903100d343e02a8d0f013144263468230a20f3fd442048af915e239c43743a98eb61d7412d83a8a20b1aec31747c991be1f2402a50f5a1ea01526bac3b51ae91f9647787e491ab23dc46a86f2a20344040789103911e1f6e47887daa20310742c34d0f8fa21f1a667cccf19ba17146874ccf8b8e172c66750ff99aa174468050fd823a043a87dc40d098943e617f8907104f239c41348d791ce235c379481b91ee206a83bc72b0d7615d42b985c307e61e3483b862e8fa323c43e847f380aa05dc3f987c6a1ef161c3e5c0550f96224287ac7c911be21e2879c04b04ed43c606280729fa33f441e04137824601ca09ac137004204d2877c1d306b60cb2876cfd50e1e19ac3b04539865a20e42d645318a621bdc29c50eb80de138a874c6a106c21d9a873c2b1055e4202846c75b0d9e423241cc83910962282872c75b0e6e1b1c3d050e38eae0e4c48050c78e6a431a823c759208d42d685a87a0910f239c44348bd8d6e132433f88bd092d438645488729fb71ad42e3872d1fb5437e4258838a1bb20a4458c8cd116141263ab83932091436e13d824c8f0f1d4c3c386ed065143667fa88f2a1af23cc44bc903105e225c1aa9002a1ab1d5c1be9048a0071d5c1c0812d21a20cac33e9002a1a701c414c50d187023f4a867c75d0ef61be41a250cd8d3a416a435c90310d54136306904ca1971cac35d8784a193030c05c50c782120c0a862c3f70c5d430e7e490c183920c8285fc44709011fa647787e8a17b1f2c02a50bb838e199245ec8bd11ee21b285cc4f10a9542a62c490a8a16f1d741d087a48f871f0c40150758d6a41d285ac6fd068942ce35a8784917f22fc33f50b18e721e7a47ac7510e5a1e223dec7bd11e942be26486dea0bb1d54220869f20b942b60f58694a1571d740f583a10d9e1e9c37e834ca1130fbc24050758eaa166c8449074a137426c44350a989f215ca853c6f90e0614ca852c75d03d60e8436783450dfa1e9a844c8970f0a1f0c3709088a147240c44b50758eaa16a42d3867320e91e2e3a9878aa1431b043c5509f91ea23dc42149018e5e1e222cdc751120224143e187bd11e622642d485a70cd61b943b0459781be045a2bbc59700de166a14ac4fb09fa00b2148c29500d20a422b8c5770df615c284ec6c30ea61cbc1ce8786a137239c4835099889e11340165097901e424a84ac4070e76193426284bb04ce031405b50938ea61cac35d87868c67183431950918d92101c39d864ca11f111c833508d87421e82845c1c10376188a7edcfdb0f0922ee3e188bb0cfd227e33f824b117a23dc40447bf8f7e227a844c8f30ec1421e34f8ff18b961d4c842876111e61f0c44b89011fe142162e584430d821d4c37086e50f0a13842d2508391ee2262840c44b089200b2270c4e1113141fe0148132a0fb1c141eac08d07aa039c016507b84ae0a5a83cc2850db541de8288906a0eb1bac3c250738e5a17443c24869919a21a2838c5b30d561dfa837c6db20db23d447b88c6a0d73f3c4625069900e240c46250678d5e4092832c1090a99418e2d887b2a0bb24143de889912021f0c47987610dca1692200c68520ba188c20086f50c89418635a905f8ea61e1a82ec685088e113431186250e360fc282dc2850dbd41663538694a0af1c543528622a0ab07ac139503f8d524092407d03f12011f063e0880ea0a7202c828c8e7115d413e0e8827d04950c6e18d867ea09b0fdc319504b8cfe227446688bea0930a8419450458d0241123c2c7530f09411e2d887170ef1411638a8622a087225c4818862a083225c81fc90311e52036466880c822302fc05e802100ce044281ec19b0d96067a81dc055105a1f2e46187ca85cb0f2c20542db85b61be41725039809e06f412b819a814300e410f80a0a06f037406d8704a06b0aa41a250338dfa1c0c2b750318a9e155c382502f81ce1464281502d8c821a52815c71d05bd40a60de81bb045d409e25783d1081140963ae81e50d29407e0918439203d408e3649021888e1a5280dc1e12035407e02781bf00e5407606c80fc8acf0e8c36783a68ac3159c2b08704a0371b2c138501980a210b403950178eb61cdc3825015866e04c2809c4370cc9404601c80a08fe723c43f9500d809e4032807c1bb009e05a40cf500d833e0064039500b809e06f40d0485991de2162804c4d900e5401e3a890050b520cac44b86e70ed31f0c4798768a00b1d4441788370f861efc479889f0b4e16a4372866b0ed1400e37885aaa0031d6435287150ef53ffe3a9872f073e1e327fec43700e53fee7fd876911e61f0c41788d3065219e43794ffb8cd219b437983291ff3235c47388329fef1b442624ff5920620ba270c7bd1209137626e806b09c13fce15482e29fe31d4c36084430f0a1bac2d24fef8f8221227f6c12d06613fae3b3866d06513fa60c48fe787de18a27f0c32b0dce3f827f2c905106323dc4184fe3853e0ca27f0c32d0cda1d8a7efc4330cc93f763a9889711321f0c3de88f3120a1d8433387849fb719fc482831b91ee22f218cc31b00da0c627ecc7090d3e1d8a7ebc70d06221d2a7eac75509d616927e9c755025a0cb27e8c8411f9f240c4804fcd8e2e1e027e5c7bf12153f26033806d0531) (ReplayFast.packedGroup 6 0x1c543bc519d916623728cdc8dd0e8e466645488e0a32f2204327874687db1a9c1f68620a2d71a948b55195810a02da8c9c7bd11c5464606f918f8236043a8c6d0ed0052102a8c5c2cd063146260e68664a30f220444d48b3888613c445688b32106438444585ad093a05442a651858d9e09bc13a81ed0171460e278857d1faa1524443889aa303047c07e517f83d60d128bed1730b5145ee04280bea2f340dc07e5125a24a3cca8bbc18905b945d648290831fb545ce8208762a2e31a843b148e5a1061ef4472516f82161f943dc516d8e3618828b5c7150c4145a62d783ef09f2162438d852ea113134422386a70b5e42228b3c6a72111459635587788f971f2c2c05163810a43228b0c0850171457e2688447097545760e0826ea2b71b3c85851598d9e1e928abc5b90ef1455634f8760a2a71a9c38d83ef0c4145463529046a29f1c248a6c69f2282452e8208760a293031405e514790e222728a2c6cd2161450e35585b50ef14506278912d88821692895c3f30c5d445e36685df0f3d44160a38dbaa1f7110c2d250ef81be043a876c5710ade140408750e983ae0cc2862c1cb0cc942d6366879ea12b030c05e507783a2229a25ec68b0979413e7b387451f8140be1e5840c9fdb147c2ce4feb80d223ba7f1c7b70f713f862be87469fb711047ea4fcb8ea641da687c6c92129240e0188d0e8a731d5c29c49018ea63f6a45ec43d117923de3a88ffa91e31d447f548ef80964502473c01d21f523963a890ec91bf1d447f048dd8e62431246dc75b21691006364840091b31d5c7f648d38c1a3f2a466c7571fc5232e306910491871d4c88b48c18eae43ba45fc75121d122e608d8316916f1ae48274111809a044245ac753120122ae2a7902e865b1d5c19640ef806603ba317c60d0c5d05ee01a817a82ef00d40bb4179806a05e20bac03502e90f7e01b83de87bb00dc1ee43e1806e0f8204bc031012d024e0188092812b00c404a409980620262085c045021503ce01980f2832b011c0ca4193808e064a07ac03301e90f8e01b83e282fb00d40be4197808e065a078c03301e10fee02483fa87fb01241fe43f980920fe21ffc04907fd1e263a987888c631834318486591ee219243fc8f710fd200648188009153240c45548839206220a411c90310451fae48187ea8027230c0094855918621523fdc8c30ff51fd646187f48fab230c3ea487b918622d242fc8c310f52176461885e90a7237c42947dd91be1f72425c8df10b920ae425882a9043212c41047ed90961fb2445c8a91115229e46688be82cf23340b34895919a232a3f7c8e70fdd220647388e4903b239c40e485791ce220241fc83f10ad21f641f88b890c320fc44a4851907e21f2427c83f10c11f3645387cc909b229c45b4811914e20423fec8a70ff91fde45387f6902f23c442847cf91de1f3a0efc8ef03bd1ede47787b68ff323bc3fc46f391ba1bca40ac8db0de5204e46c86f29003234c379467f918219fa1e4c84f07911fbe42683c8854f205415347cf90260a9a3e6c817054d077e40081de82cf1fbc0b340558f9e01523e3c7cd00a91f163e380548f731f1402a40138f72004a3ddc7bb002522662e78399025a0cac3788753065a19f437686750f1a241447b88990b5942863a990a086531d5c19443318eae0cc2195c75706550cbe3ab832e8ec31d443b047678ea21d9a7ecc7511fb11e363a9878c8b531d542d445ad8eaa16b22d2c7550b49169e3aa85a68b571d542d5512980a244aa893c04b225143f602690fca193012c86450b78d9e42da858c75b216140f6027903c8143031c0504fcd8eb23f32172c05105c9165e0268596a0e31d6483850738d8241ca81ac75d2069409e0289026a03b00ec80e419b809e066a0cec04f0339067e027819e8347013c0d1440d80a21032205c051081510260288408881f014420747a38eb61e8a3d0c75b0f411e963ad87a48f3f1d6c3cf47a78eb61e9a0d0c04f03410d363ae834c8efb1d643be40a78072029a051c0390145040601d810081ff00ec07f40fd807603f205dc04b017502fe02580be822701340894117809a045a08ac04d022902f602580bc816f012c05b40b9809602e2052c039014902a601c80a8821f013408741038076040a0c5c03d03150fc601f83f0868b1d741a243478eba0d1a1a4c75d06910d2e3ae834a8f031d643c0477f8eb21dfa3bdc7590ef51de63ac87789b0f012c89641ff8ea2449a0fdc1ff03f6361a3dbc7b70025450605b8087227f022434a513d9c0604fc75d4b759e6a3cb43a28efc96272dd4140828516252dd65e4827b16e944ee20683d30e0944e60f881ef226f1c1489ac4ff0a0200b2880c037220144ce7688eed05e63932898cf43077e3c3a897c029004211427e5c6bb0c6121ce3a986c109361e347e58872a25b03142519128a257127c1e8840aa253022405c51278eaa1d5c6535125877e3d9a87dc025089e43ea891c4f90a6938a609183169c4f111c2604da99c5236a42488e26a243007400f81328ed31d443b4482f8c1a1afc39981910c611f0e3e1882e8ec71d443b14805919a201288fc82711f144762218fd4a237064476e47658ea21d927f1c1d71fc544661078694a22f13c42e385a690e3233443851158b8e1e123b4c769105d444e47f8fef0781425e3a890970ec544062869100a223)) (q (ReplayFast.packedGroup 6 0x2ffe5ff8c230e2633fa5ffc70b0e1a2ffa967d1350ae54b36033831ea597075c126502f884e40ba964c881120d4b1e1a8835d14314b1631083ed205d2c5e1b0835506be2c5a8fac34b23ea0d1a961c6a10ecd4af60f292bd195d4b060908102a57f07941a452bd8df20d2a95dc35f14bd4ae63648694a56f01fc09952b5810a04ca959c0c101514ac638c836905521dec957c68706950fd61fa8adca4bb0e1c92e48158c1a2052956c3a103d6423437e834ca5571c243b252a989d2497a952c70f22e14a363ea87dea5130a7c1a8832aa45b019c14b43f587ea2b9c2d885b3251248b43df928d15f54a5e0f5834ca4f31c8c3c4522d87ea2b9c2d885dd0bbe48b2933c0e70a060094099522da45a29da92ec1090e6a4a6a916d25d1136221c9168ac315a21cd492f8af691b70e8446d4cb5a2720d12657c6ad06d61dea4a0c2a102121cd419583bb05fd0fd657c8ae707ea250445087bf21be23f46579279196a499c3739005825a401293cc38f252d499e1aa925721a132be57383f51282226c44388270bba177c6578a76996306341274caf870e49e464d8c8709e2042439a854d07e60fdc65787370d8e19340c68301061a32c21fac3f515ce4a942828afb24ce0e3c82e908711ea2acc2ed8ad0a54f1a7c3b352a58b7e114c57d926725470e3c950c8e5252e24143df878b0ce63f52933d26715854a7e06f8112a53b04fc6f7529b860e4a6614e82fea4f30e1c0969278a52f242c47e878b0f12199c3708760a52b04b41c088dea00b0d541c0900491bf0d5446f527986aa49e2949c17307b218a2948c72324f94a3e38f8704a50f22843df90df12164a1a946c90b2517492c53b5289a4ba4a242ed922ca51316942208aa0a4d31b2439d84070c89492e1cf88b4a48b0a7446b52438cfa0cc24a0c9410bb649a4278922d193616bc0969244928325042d7924b2485497692e84eb15854a1e1cc878b0f1219d43768330a50b1c3c3b252838e321dea940c72511ad496e1ca81d711b1495e3368762a4a3078434a4941928204b4648911d190d48de34f92509a6713ac2d34d138d9e0e843d34ccb83120b8a5b9c4430d8a12725abc30d0e9525062d385a909d6110c66543f587ea17c43da493d86721c121faca7715ce17742ef838714ee2d5c2d78b73025204ac49e894115422b4455981090e6a13c48a0889b104e221c2a690b924ae0fcc20b83f50e6e1b1c326818d06060c04151830b1fc52dce53b9245113622843df88870fda23f45b983a121ca236c1a78d1309e2495a689ccbd1fb2344a5abd22d24ba226c4438b571586291455992570e1e110c05787370d8e48da5b9d28114892d5e3df88fd1136221c1d088db21ca34cc67c834f24b61d8c1b386a116ae2dcc92f8b5ca5032b44084815d24ff02bc559467f8f8219fa8bbc71d22ed49f63b0880f0f1149ee11a847b0c5149e61509004a4ef44e41a5527589a249ce22392718d92477a937c6a724db1c74310526b8cee1692699c7330e5234ca934d24b0b4d499e2d78aa0a4cb1c243b05243a48616a2931c6c11ffd49860c482daa4bf04242a5c57d0a95495e92b8ad115664964577525d8b4a110c559525b8ea2226c443925b053a1c449278aeea4b7495c5fa8c051836496608483f70a99495e39987351a21495608c810ea4a7062431152518d422d2286ec733032220bc86e82fca49f183439988d6a49b0abc0cd524b825a2a3283bc6c520ed49260f88348a48f193c32352458b52169c22084f11979490e22184411971490623c86949fd31c6c7f4523f83a60d6c86a523d91021d2a91dc0af0d8a093291cd03f21ce0d1267cc7090e1e33e291bc6c5113a1efc406887111fa12743b083f30cda19340c68250a46b20e42d452338e124552918c109217148be3498232a45b13c42758ce4a457042439a90b8a453110c05786c50935489e150832aa00b40141955225823a0452911c8210de5488622385e4a43f06fc0d0521d8c9e188a46dc6cf03d6236a83ec7970f2641f4812521b8cfa16b290cc27b0781485e27c8532a42b0f94297521380ce139216fc2a905bd484619b813498a33144907c7390f4d42862eb90a0a41b089c34a520b8d9e2e42904c189240f1aa4314520580ce1682901c38b049948061b48780a3ff0d4c0e9832ca3fb1b4434a51fb910220ca8fcc1e5068947de1548704a3eb07ac1d551f38f7e242c3c44fdd8e463f728f8c90523df1ef43b051ed810e02fa8f5c1e5206947a60f791e783e20a528f2c0812021474639191d0a3c713ac8e751e1898e477e20384baa1430e3c85051dd879e0fc28edc7370d8e1e7a8ecc12706993f763848fdca3af1a841b087629fbb3f742d2866b0ce647563b0880f0f09474e38988d6a39f1c3c4728fdd0b4a24148e751d1871e1e2284dd09b0a95212e4258878a39f19cc3c251cd8c9e0fcc32251cb8c8a192c34086cb2383422c8e0819aa39315ec3a351c7901e1d8a8e2c6cb0c89470e0b6818aa38305a431151bf831a0fcc32651bd879610228ddc13d0a9546e63b191b7a1b20caa40ac88b1029465e3848727230615f47ea83f31136465c32251658b6645928dac6c70e6e10ac21c8644a367235c44d85a4a36313e429751af827a39da8d6c10f004202fa8d5c1c1033546a608f8316a34f143471651a5a10616928d1c3dd234320fc02a519f8d4a) (q (ReplayFast.packedGroup 6 0x22548418fef0dbe4dd43c0834f06d20f041888a30a6eb29143d48a4b0b6216cc51d8a371fb613242e38a3924d228f2929ca4703ea29146bd865114861ea4525881f146a1a9435a872306d607943c0937b0b6216cc2fd85f120be28ec51b890509d6110484185a50b56172c2e38127147228f41a58407206535ee52381f50f52292c52286b50e464df49bd905f1af6241a83cc69d20f135ee44093750e91207e35281f50f52292c5238723148a1ad41c1905f120a20c484189071102242444a875326fa207c3278749062228c49298d7b0f0216c42d98a3b146e13ac34d85ab0db60c9c1dc86e9114d35ee6bd836d2701494e0fa8a450f52292c35a866b08821b6c51b82850b66284c1b68780903f07d43d48a4b148e1c8c52286b50706417c4828831103e110451b85b30f020d3c44c481f83ea1ea45258a470e46291435a838320be24144188907103a4df440f8781069e35ec0e98a1306da28c4188829f057a411e0b986229af70d3c1c1938f06521a7414f8a1306da28c240fc1f50f52292c5238723148a1ad41c1905f120a420c3a9937d0b6216cc51d8a3709d61a6c2d58327271e0d441a98a3124a6284a193c679064e23520faca45200207d4356877714260a441428f3083eb0d3c8b28a37148e411c51d8a3f0eaa13ac22081f51af6194452186210c464e6c1ec8173103e284c9bb939914694dde509865114864e4451b84410eaa1a6c0e99376a7271d14288537794260a4414282071ab222ec401481f82e60d3c34d937d06da32bc10c8a31146a0c4414f82bd103e2064434880108b21b5c6ac4d7b83ea28fc8238a3b09d61d54523937d1af64e5c521937714260db46578a31146a0c4414f939327371c9c3918a3d149617748ed537783ea07cc9bb5397948e4e5c9bbca1305220a1479a4813914e204a0fad165146e28fc2209047147613ac523864f03ea227447485a50b9e292c2e191db14861c949be87470afa4ddc51e41f58c9e459451b8a3f0882411c51d84eb0eaa1a6c523937d112a07d452193912736284c1b68caf146228d418886d9099228e49cf8a4b0e460e0c3a4939da592417a9cdc89508820d3c34d939b273a28d29c8c6b527214e7e2ef91daa73b074c142938f0db64e4652586b72722476a9cdc1f3148e4e661b48a3105220c4414286dd86323bf20fac89510d2193c34d8a470c56183435988a70dba117c9cb8a1303ea1b6a9cbc7250c1a4df41b68caf146228d49cac311053e4e4e46a88e30e911b7644a88050c9e28ec52383d90c5205cc0e386dd0cca28d4037843903a6284c1b68a3102060c841888e210a1a3d8236ec69b069e32bc50982850416115c36e5223a5ce0a74911538da3ba0fc41e5856ea7070a74400537d948a4df452486a514824e34823938314754e462ef8a38a71f1ad41c192eaa71b290437386e10e0e1ea45258a470d6a1c343858a31147616c43c0834f06d20db451a8a130706074c974538b87b211629c4c30d06fa4434883d10707814a4e434880508b24a4c1035387850a0f029c2c1d306514e0e3858a46a703074c509537f8c9e09e436d537d8e12291a9bdc38914654de63d49046a6ef1ce49ba93710e92193c3288a430c461b1c323908b02d2066a9bac30d14654dce0e6831ea6e31ca451951e78e064d148f3834a9fd31abc7f4536f813e0a5a9b6c37b20bd4dae37e82dca6d30b6429853678c3614d29b2c1890d5208ba475c8eb120d4d8e34c9265148d4d867e7905ea6bf225436d535d8e5e28ca9add06b0f094d661f78536a6af0d543b353558d52494a9a9c70f0ec14d460138021021a4b3a0bac2b902e94d3e07180e10e094d3603e80c12022028c97680b72697111c3689326a693143406880f289171a0434584848907122c3428482a68f11fc2368694a68b0abc0f7834aa6871aa431147ff8c5a06541ff884f0ffd4d061f886a720414cfe01887b8a67b18ec2ad840ca67700c402280d126731f143ed80f0a66f1a1c349848690231c7431444c380ce028a25ec4bd09851fce36387a685131f1c40882888fe3011c0b087f3032a1fe43f88176a66b20fc3eb532da65a1992999c0cb09c94cc606484e2a65f01c4996c06d0b3d48b6036922c9c4f1b34713532b8dea1bec29953298d021a2c24353278d5e4942992c83f0fc53f1e36b8fc68fe700d432987f2a64710e4332532182460c7a98fc0df21f94c7629185a0a0df1a64837531b88321f2298cc071052d4c5e34c93158e220d7c3b141d588461b5c12581d503b23f8a989c6850d2608ba23bc6ad0e321e02233c46708ee1a52988c0d10a8a042a987c5190a4a1c12986c2ad06394c2e0728704a613102426b859ea60f0b2c07e53058376066a981c4a9081d4c0606c80fea5ff034c07852fd894a15a420452fb80fe028a97cc08b02654bde3fb87e0a5eb101c33252f38a4603fa978c4e325df019c2cf52ed80fa030405c47879f9e3fd43c352eb8eae1ba4453883512121e1a374c6e90dde4ba682f8fe5065141be8378760a573426495c52e7853a0c1c15e48eb91021d22445c88b11d54b962e38fdca5c713c42748cf0a5c31c7c14a8534a5bf199c82f52dd9ff2233296dc7290e4e314a96cc80111c123de15088f6a5af047c17152d584b60eaa969c0c304b60ea447752d180de01c418f52cd80d24b32679c4f109d233ca67fc11b063d) (ReplayFast.packedGroup 6 0xc6496b831e90771f7441d53f78f8a1f6e3ed80f4a7eb096c14b53f3803a015c05153f183920c7a9f7c06f00e20c82425c54110954fb606c8100a78304649e053eb86220c1c53c53e9861a2f5a9f3c48127cb008405153e390aa1f9a9f0c7990f654f7e33e85aaa7bb071c1184917922e246403953db98220c1c62e52f1886a4bc29ecc19f04dd4f5e09180730392071411853d58ff21ee287fc783199e43fa9e9c1cd062d4f4645090df06554f3e21b93cd8196138a9e5c7150f014f2635a872320bd4d5638e93549097108424783f9109613329e3c6810d0e09ca9e2c417078a14341fe858310ba22429e1c6a90c414f0606b80fca77713f408953b3823a15749d953b98fc621842c053b3885616729ccc643033d4e069a7810e8adb15942b68704a6fb06fc0cf537181ae0464089536d82d2062a8a1c7172285192e0de81cb0c954d8e15781ef068946ae32691ab0c894a3e31481c70c4149f63578234a47b048480e51e9a69a121a8e7c4f10b59465e1c488b5061a48f4483506589d6172c8e750418e5e417a469c8d31489290e39d8a3a947b0da49414a3b89f24a3a51cc4f1225528c6396838f24f9237630688dc91a7234c51f4913a08216aa469c8d326fa17242e68a33147a28e452081f51492291c34c830d26e21d8447c88810e92193c32892691485234e51886fb09ce234c525937d232e23e44438881122628e43668a33148e1ca418687490c9e194452192690c8a28f448ac3f320c9244e8cb88f3214623e4443882711f6225452081f514921a6451886fb0e06139c4698a4b1226245435b84430b5a3f540938a3b09f247a451e834d06f628cc39a81090a9a0fcc1fb8a430d8e1914326864f031a1b6c1df8300a32f29040fa9363149144ae3b0904121f528c652093bb270229245238a31147a28fc4698a4b26fa44ac52187370d8e17248a69197146e28ec9b693af27714db69be8a31147a28fc9c08a49148e234c525912b148617248a68a370d8e1adc51c85df088e4db48338a13052228cc9d99399050a0c3438e83191df14ee69c08a49148e28c451e87270d324df4519830d0e9223a447188950f7a1b6c1de8762a33b475c8369078a2574eec9c08a49148e28c451e8727147e234c525937d0d6619448ce93b914721b342e48a33061a45343a48a3711d2111c26888b1225612ea9dcc72726fa17141fb919b229a460c2bd8a37147616bc38d93b8a33b18342e185df14720fdc8ce53bf8ec24ef68c98746a777234c5258a3f270229245238a31147a1c9c34c8a41088628e43668441146e10ec278937d0bbe134425d83f30b9228cc084854d23de22129dcc3ef0a5d4ed678b83b11e1528c64698a4b146217745204a31948e4ed452186510d66234c525873926e228fc9be8a3314621e9c3d186cd1472110c186874911d2238c4588895210618bc1f9856f270229249dc8699091e1b629dcc7b51faa162451d4a319466291c9da8a430ca21acc4698a4b0e724dc49be837b061a1d2447488e111622254411862f20f20fcc509856f0af2079408290fd05fe0ac406f829d06960d9c51853b591a6292c39c8a4726e228fc36387f306f629040fa8a492766405c9db8a390b9a4ed29dbc40724d24eb42bc864d21fa0704013819aa76b291c519871d06322924186937d14620a7498b835f11f23cfc40e882711020de497382fd0e9207cc3f8c1b30fe14ece5238a33061a0aa419f833314620c641af93b19d36050c79f53af8c9e454a8cdc6b70c1a19448cd53ab9d0a3d9c9bdc11b02294db635886b30f4e1cdc521535d915223ca938c8fb23ab225436c48d3947e29040fa8a490d324df43b088fb11f223cc4588fcf26f6139c8ea88d3148547563ae86b5148207d452488f31f9e445451e937b0df62454489935d0e0644e427391d511f6176c85188950d3249a432786d9098e49c421d85ab024e28cc1a6872f26d94dee35a88f31f9e445451e91d526ba1d749bd8a43080e49a4364873b0c9a1c14926c1c124994dee9bd8a3b09d623cc7e788fb116223e4469c72b21264eac469537b9482475435a88f31f9e445451e85db0b124eb49bd8a42a75b101c39d856ea6f74dec84951158e5a44529d4c6a90465475652081f514921a6451c93ad0d6a07d4524937d14661cbc8ea535da6ba4ea438d8a3aa75b172c51f53a9a752170c37b86f5148207d452486990d6a4df43b088fb11f223cc45888811f9e417c51f85c709d63fc451e8a39275a234c5218407148e47242b748d38ea64df430688d311ae0bdc51953ad8c9e49a452193ab8ca2291a9d4ca4103ea292434c86b526fa4d743c289050f7a1d8c1af8a310e3e28fc8f18a3aa74f16d47e651a79f4a469c7e053a5825a39029d1c12d1d694e8686f890d20bd3f9e38d8fe6a7370e2482f539986c21a849be939914960e248eb909711e6290c7e78ff5116a443451a875d0e0a1cec51e85c7147d4e661b086a126fa1d6c80b870514861c84523830d0ec623e444087490ca229129cbc3ab06894e460fa8a48a71f0ab481b82e2a70329040fac71503e94dde82f867506514dd640e888111ae0afc284874a83eb07d451f52538e92443e44088c89af70a14103481f8622443a0fac1f50f52292c9bd81f5148a494c50982850d3a291c6bd86511486193c3d48a4b103e28d435286b50e46417c4848905121a)))) (q (q (ReplayFast.packedGroup 6 0x8b61168687046d0c76013864285df0bbc18e46438092011c78193991da10bbe970864305de393406f8e8b1c264c24783811d087240f2984c053019e008428693390092010c0a18f031baa520c78552e19c260bbc72680df1d16190c02980cf005201ac033903d1e0e143499c80490086050c7818dd51e1615a4a09503d9c260bbc726864300a6033c81e850528ba4ce42cf80490aba3c0a81ec2ef1c9a35342ce855f28ed190e1778e4d005210443218f030c363c0420e841b1e0e3c1408e855d2612512a177c02905de3c0c30d8f01207a107420d8f071e0a51148d4c1491e1540f61778f03207a4686216802902923c2c2aa916fa82651ca81ec61b1e02384c783850d008a014c067933890ab008400f8017004e4b82177ce130c860bbc783885506390fee1fd80f290ab01140198053078a14348d083e08987011402983fba17a1f7a177c6430986384c30d8f01078a0114082803300a6009c3dc805510b220fc1ef83e108a6141417783fb033e0c7c89943fb887218ac1fe853b0b390bbe21c810500ce048c776913305de067c0cd8eff0c56099c1fd8dd5091a124426f8f048c87104c18e44c39c260114019805309863c1c30d8f01078a190c42a85471e16015441f83e10a0a3c242f6857690ab011402980cf22dd190e0228053019e14ec8b744c389860c7630d8f0080a7014c77681ab1da20694013831d033d130e28683c526224f8c1f0431d80a63bb40d88ebd03723c340d58ed10c7a1864a3e8e4d1a9a523ca3e8e4d01ca521a161c6390cc9014e81e8f0d03663af401381a500a6062c35481ad1da2066c0f08233063a454c01084c3062d014e0d28027207a3c340d68ed1033e06cc75e801f002e008418e82950a0a014c0678d4d056a0ab407c82c31486384c32180f31e061f7c3f1885510c246a4783812328ba167c0358431086a3c0478283c507ba114ca319478a35351f47268053269140f600f8017004e008418e8295034a00a46a691a91c2640f4781842d27323b440d38ebd27721c7c161933d26cd4ee6714861926cd46a607c91a8a07b40f4986c2b5063140f6075831d0a0a51f47268053034a033c07987e310c240f4780930d1e0e4d262a28580a61b048c30b8e29261a186c171503d819e0c7428280f30fbe215402983c507c10c76a3e8e4d034a0c747818319056a0ab481e93b91c265234171861b1e024d24a4553b9a07a0c6415681a5004e353406e82d7289e1c14768863d033d4d262a28053269214349dc503d804e0c7481e81a51e1a06b4768819f0e7618ac18c947d03663af41698e131e063934a288f01278a522e9908f06a78b15149e2850d0cb23392a28cf0d03663af418c8189034a0c7c013831d034a3c340d68ed1033e18ac18c947d03663af41698e13056a3c0c7268053019e00a4037806702460fc478384530a8a522c6c480ef0fb21f7c42c87d528a20ff2a45c021202140f60d28f0d035a3b440cf903d0c894e6631f819e863b51f472681a5004e3534a458f07291a0c747098319063e0ad415682e300de4e6478681ad1da2067c321948f8e0a039ca43c13d1d154e66a3e8e4d00a6186c780850d26921f8c430858128fa39340148d4d0a76150ca438f0b0c76504c3828dd501ce0544745431d834a009c6a6811f206e0c74a2793991da1523638e8318a9170694990548988f6519c6c45487885a1032a42d45d0b3d520e25a80b8a90311ec051547f824610e42ce547da8fe51f4776547f834a009c6a681ab036206e47688ebd1e1a067c31e9476a8fb046c0d2831ea8f7114c22b947981463622a3bc619269d51d606294739baa51c60a2813f1c9a037c745546f8a0a14341f88f00a8db0f2c21383f0a8d7068c768546988ae0252a33c0790129519639c85e128450fe620a83f8a8c7115c784851f1e0151862158408a8bb517478585f51e1d517e6a68145269a3752a2ec58928a9516e03e80c1014551660e39018a8ab050c0a49454a8af035c08954559c9a50bc74554538d9a1e92a28c00f0129513e0d581a71dda0b4c75e544d81b24bca98dc0492635512e00b801f00e505b60b682b285ab40dc07f42c385aa0b0c3825449a69e5062a23c8d5115a18caa22c435094a1554204400b90f221dc3ee87d101de002c04a544388f6147c1f854419f920784916543f879640bc204943d8d92191aa1dc0e7027150e604080830d2950de2ac942ea6db06ec9b6533980664ce2a1ac03308424ce2a19c221052150c62d887170ef950be08e929ea85b0304808542b89f215e2a14c4a3095a1a52a13c4350bfe1392a12c413078a0fe442dc3dd102e216aa11c6cd0f4d4fee25e844709764ca436893fa919b0d441bf88cca8431c243b1541f8bc2344aa0ec38303a61e1a8a2c5e12289506e3978389060e3f4482f447786da11da25bc4b1096e1a5212fc25504be1a52875c0d3057203ba105c06721d50816102866d0415506608e85590225505e9dc80f0a82b12cc89352f382424bcaa09c4b50811504601180b6a81f069c0b08178a81b07340e28622a81712d48b0485d80ce01ac2ce400390ba42f400183f8a813021c12a80baa80f109c25a91bc9ffb032c7fe540584b2067401180baa80700dc20e90bca80308bc11a80c701454ffe44a889ca7fb03049fdc07d016d4fe601e803904694c76090931c8233046406b80fea5af) (ReplayFast.packedGroup 6 0x1240098069004202e43218eed091a080c72680d71c26014c06782b901de000c3ef43ff9e1a18b43f483fe8c8751c46ea8021002601a405b82390172123402981c5039a3af478681610ffd15b60a18e8a89e742f43ef90ea8407080c00980710a7601b427981f71e0d143e204943d0819039e073930a89e7080c29d801300e200a42a2854309e63c0a261c6a71fcd0bce009807100521434a3782f31e011046353862285eb085434a4237878a0fe2101c045020a004c0348053019e0084014813d1d16039c07280d91c2600cc11b8f0500f242f43dc87e710b2042c0a4814728e23c2c77f8dd5232a099c05c940b1da244cc2468f03039a080c1ff42eb82c2064a101c62d1e19004e00980d901ae3a2c09e8e4c821b10ac03940798822108c20a8f0d1e06353420d84211e023c1c30b933d0e09004e17580df1d16004c78682031e0e109470980cf021a3c1403c8f01261244040338745063e3bb203cc0df1d16109402980cf00f24ce4024804302863c0c6ea8f0b0ad2501a03cc0df1d1600846a68f0900f201ac7878141028651c477f8f0b1baa1e642f880b7017250543d886d104ca1a9434a40799e12037c74584250066014c014946f0986114c6c48079012a1f4c3eb931b10a23c0c266848d028610242b48f0a821b384c17580df1d16004c78682031e0e10940198053019e00a417a8d8900f2143c217810d0f8a4ce43e8864328dd043600f8017005201240218f031baa12a40628409021a01ca287c2eb01c6004c78682031e0e10947098053019e007c00b80291e02143499c8049008624a47818dd50a6a10a425480c50dea01cc97e935108110bd670980131e1a080c783842500a6033c01080c905ea3c0428693390092010c78180771ba90bd6064856c85d7004c78682031e0e10947098053019e393402282eb1e02143499c42eb9c9a01140098f0d04063c1c2128e130066014c17a87cb084a197c17a80450a1e0baa32fc2f5008a00cc02980cf0f7242f43f287df021603bc18382b527de3bb2287cf09084a00cc029802928de130c229846f1b123c1499f931b217a21643e98879112202542678585001e19441fe42eb9e12109417a80450066014c06780291e06109c2618d8905d642f477687df261a03ba17ac0450066014c06780290a76150c2a28f0b1e06109c204848d094a1f2499c8f0510f251bc22984cc85d710940198053019e352c6a487450b06143c28482ea85e711bc78442eb808a4cfc3e387e5109a042c32e865f05d60bcc17a86b3288d160e07891030b051fa642780548adb00842b6464388a602522b6c471014513ce8b78f0a8407080c21fcf0305df10ac014843f08120bbca39443f8aba155418ed1a91c990bbe25a8f0b029239342ae94548407080c782843505de393408e947528950bbe1018f05046f00840a494711e16375425580c50171080e024805300263c3420c8e13006642f43ef931b0fa6033c014823700de019c0918eed05de3c0499c831d0a0a080a18ece13019e009c01480ef056a0ae475e818b03e602646c494431e110bbe70980330092004c786841900a61f1440b802105dd08de70980330092004c786841900a61f1440b8021046e512c2188f0105df0f14a3d83de846f012402980131e1a10647098033217a1f7c067806b046e0bbc72680ef056a052478585f5062e44c2177ce13019e037c74580ef056a050c78588b90bea44c211bc04900a6004c78684191c26033c99c85050b41080e22983f08027004c00f801704063c1c21c823700e60304a394237823a517c726420380260c747098053019e00a40bc80f10fbe080c32194031e01080e709831d002600a40bc93e500a6033c06494351e0905e6282850d1e023c24219847b07e1004e709831d1b1240f400981791e0e033c07887df00a6500c30b8f0082f3185c78081791c9a014c8d08f0308264cea0fbd4850b3905e621c831d00a6033c08e933908263c0c097c55d290a4eca03bc4a90171004e6c4903d019e384c07887df0faa1f643f487e5063a0bbc75e803300a6008400f8017004e00a46a48d4d2672104403b845302f250d420e84171e0a3c0478183f1052a184c11b934f0e0a39340728e8b273201e4768809302c2080c0fb8013087e11649498867106a1fbc27984f50216435409742379a9a1bf431d840d081615b42b084a91c9a3c2c0ad8dd482f3384c1778ebd1b1240f403b8453063a033c0299339082200a478381791e020fc428f8f0882f310440148d4d08263c0c99e934f2342393203bc31d019e014c99c841101e21f7c3fa87d5003e005c0148d4d012a003403c80771d16375406f80e701ca393438282371e0e4cf478184151e0a031403981231dda0ae40bc4237819e014c99c841101e200cc0149435046e3c1478184a90c76102a81ec31d05de3af4709803300a6033c0148d4b1a923534282903d1e0e143428785091e023c2421983f10c2e114c2378f05084242f43e287c912061f7c3e88879040607dc0778095056e01e403d8e8b01ce039438287211026133c35b84cca07b14141778ebd1c263c2421c903d1c9a037c08e8e8b0b3a15640a18f0aa07b00cc067903d01de0ad415c8eed25c3048c9e9503d808a10e402980290fbe42f48d08f03082610547808f0508de0fc2321c47b1e11130e286946f08f63c0211bc4170985)) (q (ReplayFast.packedGroup 6 0x31041c28bb2a927079435487f30d9e344c37a949104de403c84586231fbe18a2a48c6a90432188c31484332189523e8878746a91709bc13b8fc9018603fca44c29903920b82a43c31f05c1521603681bf01fe0b82a41c187201e09bca3ec27728f7030c14c54798e1605e2a3bd10f20f151d6314928f031551ce458863298e70e1c63948f5871e175447a547187124102a37c38f0b9e1e22a31c38f0b9e1e2a8d2d11509e2171c8d28904a8bf01fc053545da0f222ec46251038b66440aa2ac08d026551464068828a6d71bd49b5544f83d640d2a25d17b017e021c1a554478d8a09ec0e8867ea88b172474254438bba456aa1fc72f1f9e3fd482f867521a9190e35c8642a6231ca4988542d807a018c01d8061063e0b6aa0fd2d705b950760bf8170a013136c8045409a8121d8a33fc4430cfe48eaa0dd3e32689504e47593c8a81f1ad41ae82852835502e1ae8a1ea813436486a540786aa1d8c4798ff507061cbc86a8675238d4c2e4798675261550162e7812d0f161e2433a86730dd614e29f2c42d08114f8e0118027026545f6220917ca4a7494c36d53cb8046078ca0050cf8d5a079486751c7a38e417a9c2c5cf19d90d5e14f835727094f1618487290e9149de3ae9276996b1d7465a4fcb8c1a3f2a8f8c69923e149ee353927a8027109c00951978e46465a8cdc73123354bd621692f49167173445951838e4e460a92fc73524bd44e63ae9138a277014489d48bd8d3622f29b3c72f26cd4cd638e9334a203106c88047d18d321f42321c6990c854d461a9941ca4ab01849a8467b81ae4952193c67b064d4c8e0e69322a65b10e499652c58d4e4b12374c66f0dd14aa639a92a8a6930a849a4533f8d8e4cfa820c6b520810b0e0e082c2a773109ca1f4611818650120bac1b102e90fd62e183f48793183c1e441678c22059a7f6c4311fd94a4e06392929f5710b47d54c07885a301a9d9c4372189215607c8854a73307049cc53a78e72507a46ec6bd11b94af61b592bca46f1a6491b52638bae498a465c72b119522ae1e788aa946b234c51a503d818240f203ec07d28594e8606194088fe71cdc3f952098e3a48229c4c6ab274d46f621391bca25310a489442e5884e0b929b3c393274241229a4c1d307260ca299fc737235523361a8828111994cf641582ff1bc305140a48de0a2270d7c1409113262d47c68f8904091730ab445c523983ca1b3c1d09238a66b0624904847b24f94c6e41b87bf0b554c461868748903f1c3440f530da64e11ac11851078f061eca466c37f220e2332914c5cd24514c2e7fa8328a5070db494153098b9616a2982c6670cda4ba297ec1e123554bbe21c85a0826f072409b46498d961922949c1c304360a62936c1c3031547de46a882505f90b5e08f810305ae0b52208c41107e146a621087b8a3430324054516f8e36189a89fc4350b39440e3558780a203115c1f19335013140f603e92ed0da202da7fec0450f913f9e936818a9f6b030c05d9409227d3eae31f840a9e07031425591609e031b4425f43dd839248b418f4009806e214c3e4800907b93b4606381ba9d7b030c8ca4e138d1a1a4c2624dfb857203d26c4c2650d2935360e58ffc9a97023404586949a9302342284c078c6e129c2054bada116067a45cc2ab0059224606584de90cf05a498248598d3e110422c484d8eba47da3ffc35327111fbe15582ad21311fa612f87e7818623ba3ebc43d08b11f4614291d70cbf41b436f464385021b6a2c1c75b0d9e1a5213ac06b25dd09b613a868d04d913ce35c824c887f1b3436786c717590ffe30686b311750fee35293ca85e71a1c3c042ef920a080e418922683ef1a9c24341bb80fe40420bcc7310afa466a097c1e7011d038e6fd8fb509223eaa03cd0bd11221612029c3f128da0f3425d4013a37a0f2c9a040038026000c29d82031c9a01b408a40038406393406b8e130066004c02980cf00063c0c03c80e31e1a07040e381cd1da23af4776804705720fec00980e31e1a0704768804700063c0c1778f0700f2080c72680d71c2600cc06f8e8b00e2014c014817928de1f146c4845301e71f44a3340e380063c0c03c82031c9a035c709803301be3a2c009807100a6033c01480f31e0e038c780812f038a06ec7768ed10e8a011c2c1946f0f8a114c78487d1291104be0718f0101e63c1c0018f0300f2080c72680d71c2600cc06f8e8b002601c402980291d7a04bca3784531e1211ec6c494670fa61f743e490eb008e3bb40df8ed0825f03cc78380031e0601e41018e4d01ae384c067941681c7038c0018f03040639342b48f0b01be15b2071c0f31e0e080c72680d71c2614341ec864f00063c0c071801300e200a4097850f0dea14d467387451dda0714313412f81e63c1c1018e4d01ae384c00981bf03763bb475e82db0e8a0ae460340f3800610fa03cc2031c9a004c036807100f23c34212812f1e0d01e601482031c9a038c07080791e0a035c7098013019e07040e381cd1da23af477682b905de3c1c17980f30fbe1fd4a07400384063934009806d00e235340018417082610647838f011e1a185c0fb855f269d000e1018e4d01ae384c01980530092004c0018ed103763af40df8eed01be13cc74540038092080c72680d71c2600cc009806900a60084a388dd5017212340018ebd038e0ffa001d4711baa) (q (ReplayFast.packedGroup 6 0x23431e87ac96f71834399819123ed1cf6275873c8c7b2bec356836b03ca18f415487190696440c0c48b768e7b11042d5463d86d62dec61183190a0a2ffc35681e50eba345c0938d570be217ec2d9876b15fe18f45328aa714fa2b8c2208729053a1d5427585ab1136228446b933d04b6358231ed12120962ddc9fc823300fe4d3497d813300d6037c07383f11a861cf4310863d2035355e1b583fa9a2f0dac61183190a0a2ffc0f286ad27f24d141a583490df20a6c15887810be22bfc68b825d04b640944aa8ae314fa42643aa84eb0e522ae499e85cd1ad61bca68bd3b1077a2ea674481431df12dee0f2836b0d5a0c8c2828b7b0b661dac5d4812716ee345c13c81c3052e01ac82583f10c42193c5718a35154e13ac35c869b0882359436d4d438ae20604967873b172d345e0f2823300fe04cc072939697973cdc1de8eee975307941d5834896f70dac0f286ad0f021be49cb4b77a80201fc11a4b61879a1a525a7c0c701510bce179834a96631ae436d45039bca0514735408d979602343d642d189d611046aa8d1684d3203434e86b903a2229c279814d1aad02361fd85fd0bf617c438a91030d4a14140468d430a0609a409382d1050a2bea168cb7716f62cc45b58b4f0e1613ac220869b0b56227444d886911024c4432786d727161882134c1eb28361d74282834b06920a6c37e82a905622ffca3a8ba90632308c83f938d079a045c34a8aff04d20b445b0408da8361d7414881eb208e4484825907f285a513c12e825b0d2a02341ea8451109a12f45cb946d0c76188283fd47517520fc2825c02520fd411e0f5875d06960d24154825d28ea2ea434a9045879a0fc26a1d41b0eba4114154942d23ea049c57d8a2f154e2b8c6a1869d088213ac045808d0b5640d434a889d07561ac436888950dbe132455c50458632308c8224d4395f6255457f8aa715c629f4385844109d60c342d5889b1102350c89a9311109a194439d8af4a08b3bb4532835d145d3d7e3538f558b563c9621d869497972f2c1b487ac9cc7015442884cc979705e45e583789a872bfc56b8cf38e4e15f43a54c718c9e411a5e5c34f17960cdc57d8319184628bc2828bff050a0f044228843104e2bfc5328a7d15c60a74394949705fe04f46a14bcb8ee631c2281cbcb0a062dda638c3191e92308e5e48c23060e31c2168c50519e61c9c2be82d10e9617ec6214d6980e216726b2d3ff0b55345e82585aa98e703240dd4c6d838651ea454c8a9118931a6137826d0da2458262ac11d02252f2e142827b1795310e4708c419ad2359c4004c099ebe398c2a38f5497bf039c09942d18a0a33cc393857d0e9635946b192d882f305e41684bc986220c345ef4bb3a3561a2c1eb4b97a8da18842168bcc96c3345c6048b6118aa0d741429132962b032c14c450385022c520bcc7a90d4a1c541bd875d0a0a140c1fd91030be217ec5cb917f03d6513c6348bc90dfa1c0c158834917fe04cc012808d0d2a1b443658bdd00de043c2b981788a071ea45cb81eb06d60da43b986a50e2a0dec3ae85051dea51d45d485030dfa0d346208c430da21b2c636826d00fa02148b08133018a00a45d94c438d2a09bc13b808d079a4d048644c41975a4db431e86228a071c54352836906d60dec3d48b9703d63bd45d494750a0a2ffc3b98c730a061c0c1588c410da21b2c1728c431e0f40cc87e857898db1c543528ba9218a49b48224c439792310c6344bc9870e31c2281cc730d4a1c540f58ef528ea00fc5d4875d069a1c1489080e707aa0f3c8ee850302661a5403f80850da21b2c5e4932904da0b942ff8fc921d931a61c38c6c98872e5c36586d102f30e1c62a8c6902f2310a639c7150d4a07ac77a8ba90f5217d42fb8c729deb0abc9f1834c98e707ac35287150eba51d401f8c73069a1c1489080e707aa4774099869500fe4ca2639c6a50e2a51d438182b118821b4436585eb05ca15d4087806d031619948224c41807e07ac3ae8695079a0fc4873804f21e52e5e1c58387172d2f761f88bcda51e19943104bc9a6da0b0c8224ba9a8ea01c42198ba897674ca41f84ba98316188a168c2d106f631cc5d981e523d60d24a4c8319175242942fa85dd29152ece3d68bb3214a2ea25d9c7ad06f617d42ee8bb303d6513ca4c831929160d225d9cb1305222f345d9857d07623c1a168c37b0f5a0b441b381e529320c645e4949317530e1c5d44bc986f617d42ee8bdc976f1c9435986510c6246643a442d18f5a0deca3b8b1305222f343858bc929120b443f9949b0d66194483c88c911024c445d4c38b17290b465e6870b0bea17dc2ef85dd1752310496d8bb30d4e1adc2be83b51dea1d2c18c82d1059a23a431188950c9e41e25d9c38b176d082634e820897530e2c5d98bb7175215f42648f2497930e2c5e44bcd87162f32a4ed079221f443c988547786f61eb4a4c870b03d61414a3b85f50f221774a42831917bb522c1a682b1022e2f72a45c59717bb0e1c5ee8c53062215f40a38e62a90b1c74154884d24ce0d32a3bd48b29121b3c1bd87f32156344c37a8721290a51dca4dc38718cd522e1c38c6aa8ef1acc3289477292952261c38b2ea90b0ce40f5948327c6521413782772916030c06c9488a90b067c03881c1290a189c0148410a9330e1c63754978eaa13ac46a5495a6221d241888bdc9883) (ReplayFast.packedGroup 6 0x3a2a87ec7371d2b177ca114e9383c65072748c6850d2608d2745cddf029a05147a590fd1cb939562238e5480171ea4001800b17ff48ec57e8a7b17fe1ffc516400b80160784367875b1d121abc0f0920903124c32744c5051cdb1aa49048b611c3d29262238d891ca919fe14287fe8adb07a40cc8170822300f401c822c8017000c736800b0f520dd45898ba124763b7474581110ad9002e0018e6d0f5229243d48afd0f522be43d48ba124760a040eb87a90a0a491474a86af15c2114c74687970f321ea43ad800b23d217ec2fe8e931d2215fc33f84cd129a2544744887906261f228f4cab709a2111c8f48e549d2b16fc74a5245825a2b8291dc7a9152147de275812d08824c6c7e951eb831a191a22ac4550dbd04463cc81109dbb0d4c5164e6d800604d2705c0251c1539360a68dd68a971c9c2a54e1fa4124d5421983f09c2f1344708c447090d382e014813a9bab039c09d4ba187020e2c5d04ccb8e3a332a0bcc7292489023606380a4801748ec7f590831011000e0bc808d0f52000c00583a11c15368e1de8da2879b0f34228400b8016477470887a91ba938463d480031c172be41408a489bcf16fc7a440038f52002c00183a123ba3756823831921e636c6a4990a49b4b0eec6d1c83b1cda05346d8483b829205146f3480b831a442a0afcde11cce05346d740ed827a0bfa001ce4d0016141476e833701da000c1ee922d26024982001c3370f32000c0af43c995fa0c3453d40038776000c6ea415f856a0cdc3cc81f30a0a057c966811f232a0f2470b814d1b45047e08f930087930cdc1918e0b019e000c077883b06c9057e282815f1c22046468b415f81d64982076ce4d1dba1e5c3c9879900161ea428293ed24da3af4823831901da387c0a68da481db411c18c803312a22be457e8a4914c629ec8fb870b0e521ae4076829d10164cf447694950e96193c8f586590cae1424286903f0c8a191c3dc843b07e6063481c83c90496057c0ec87b6a4db1ea43cc90470632382c06f8d169dbb39343cb87930f32002c3d4900b1dba0794805926d06960a6c82383190a0a254c4a78afd14f61c2c3948ae10eaa13ac354903f25a6439c99e85bf1ace1bca936d047069e0f0442291f79102209c57e8a6314f61c2c394910b278a063492391f6a0170794154836706953b763d48319208e2ea2726c00b23ba1ea47268319208e43cc3f9900b1dba47de5248a7b03222bca8f5caf915fa194457951dd86ce47aa899c13d1cb943f62ee929ea1e717c47a44e4d8632411c7774dd59baa382e705918f021e3be4033814d232a374a705cd171c164b348ca4dd587763c2c0a4814d1c9a3754857c10f00ce46527f5c4eb0b9a110c2d64f378d6e42ba797c5cd1fb5382e70581491aa305346d64d4383222eda33fcd43027e04f40a18e570cfe376a6a1ce97029205347188dbd0cff3fac67f42d1877615b2134c6510db504462ef85dd027e04f46eb81111c9d002e3d48bff001609a43d4867f0f321e4c3cb83a1145a2be45248afd14f60c346a1889d0682049c3ae850528362b8427582d11ebe16fa6a1c6b9101a225445b8d4320f10b4657c8a2d0d3a049c52486b905222b843aa81d105a22a944a789531aa204cc84080851c16173455b8e5589a21302705cef91bb6463c0a28e569aa30a4406f8d419e5e052472a4d179df20524725467f84d21ea433f944f063228b457e8a7b14c60c341ae8f368cff09a43d48291145a2be4524869d0d722b840e88d511a9e1ea433f8d17156e4ed4a3285c915a9002e13487a900162c4c279c3a102ab07ac1a4400b84d2406c1d082910f261e643d4875d0a0a05542fd85fd0b7e114c5168af914922bf45708a7b0d3a1ae40e8830d09e60ad4154834b03e22ea416b800b028604fc09e8ddb1cae02dc0348cfe80171d546a08e971c163a4c748867f029a10842668dbd001601f46c2456d8ada3c2a279cafd14f60c3418c8a6306ba3bb20aac26920360e8414887970f261ea4879834b039e1a1c87e8a2d15f2292457e86b902aa41e4327865115e61c748e0864682ab1e64462880709e63a540aa8f2ea1fb0c645318a2d15fa0d741888eeca1e70a4415483191dee411e531831115f9406e1a483470d1a07ac37e82910f4e39ae2f88f1497ff28b41428af884d314143d4837904d20cdc19d8bff0be235ac3f982a91cd62c4c3678d1304e609bc37a8085203535ae3f982a905223f243678d1326021bd46b54e6b8f522ffc2fd85f104d20cdc7898e6b1a261ce456a857d15f939ae19b93e30fe6068c5248af314f635960c88ed297ff09a419d83370f520de41548bff0d9e359413c827304de021473587f31a261bd480dd00f27c604cc0cf80d9037e0b82735c26906760cdc3d483790a0a1e442ee94849acb2ffc367826906760cdc3d48379055214146b287f31a261bd478a8fc9260235ae9f8948305c1359619b87a90bea177457e8ad50afa3e2a5ffc269066e1ea41488b131e2909a63d48bff0be20de4154863d16260a443ae8d65066a1e5c57c85050b7e0d3c5168a4915fa2b8453d875504d1359678b81431d192ffe3d48379055218f4589829117fd11f6235847d0d29350e0c681910c9e191c5794269861a0f0442386a71e4a09a268bc7550f521e642ef8d4f288e2ada5ffcf150f323cbc0a18e948c7b0e8494b408d82f2))))) (q (q (q (ReplayFast.packedGroup 6 0xa041c2938707820d3c09e901b144e0c043c9879723d52d8638786990ec223e4440830d19e623cc8518b61170e31062e185df0bba44746404b8796c21abc38786990ec223e444093110ca2193c1868cf30e52209c275875b0ebe2f3c5bf86cf03c24d549938373170e11a4236862104661bd43d382570c8e2a2a5bfcb9d173e1ce436386470fe64d545bf4bcf870a444c9aa8a4e96ff06341bd910b16fd2d86093870f09d6402c5c385f10e1e13ac093900b0d321d84479830d06321abc8518b61070a050c2d28f4b08761e5c8124b61824e42ac51a4b418d321d8447f8fef11e6428c47d880d0b56169c33e843b0ce6110c5a08b21179e2e645b04bcf887e1d6c51a81eb20b12c8621f875b16424c9c5b0cb9b173a49a45cf4b4185020e14599c14d04992c8621f90669467000c5b08b3314d22d845998b2129161c3c34c876111e6428c7ed85c3024e42ac14884410a0a1d7c2df870f0d321d844798751142e28cc14281d10d72355445d4b3396421c3c34c876111e6428c47c8881061a1ca49888cf30e96193c328857b16663f6c88e8b40966714143af85bf0e1e1a643b088ff1fde170c5e78c3317322cca619c1272156234a5e7c8fb112a0a0435c8bef0dbd2c86282870f0d321d8447990a311f613ac39e85ab0b4e19f421d86730886170c5a08bcf112a201434c8b2118660d8414282070fa241e43668173098e193c25d946d0e3a189a5f7c4c70c052d86282875f0b7e13ac3878bef16c22e1ca458a69024e1c3c34c876111e6428c47d88951fb6170c85588d30c861944613ca4d14ea0c44a449112970f1a643b088f311f21d4418687290632359c62081790536293c09381e5069a1e640a18f6296c3049c38786990ec223e444094852016527c282875b170e387c90486a90d9e07845b04bef8e1e1a643b088f3214623e427587510e7a16ac21d86770886309c5348bef02f22f82613c70f0d321d8447990a309d6169c2e1873d11f22204a4f8c2706ce4294a3b549f9a724c42a4dc38b222552663288642986b0dec9c34bcf91fe3fbc47c8881179e2c84619831119e64e1c61a837b28c9522e38786990ec223cc851948a97331b3c2e18b99270e52561bd87f30f4e1ce464c4b99967a2cdc93485cd16692cce38786990ec223fc7f7949516662e641c29386a92b1c3c34c876111fe3fbc47990a311f622547ed85c3292a4e1c1bd83850fe62e7aa4acb05167a2cdc14086b924d21b7c2648b34a70f0d849c3548f91f6203414086b9027e09325a0c8ff1fde23e4440870f061a4c44679864f0ca22d045a3c361050a2d0e1c383c096832d045a19269168d522e1e48c26a9130dec3f94bef82f22fbc366903ea8ef1c3c34c876111f22204a3b8127201652149aa864f26222e1aa42c70f0d321d8447d8895290951de38786990ec223cc85188fb112a141439e94771732521669c8642a8ef1d6c0f291dd0f2e39b241cc12d1fd51eee3fe87ba801704b439e88392511000e005800315fd507626487d68007002c0018afaa5b74b6c310432d86fe075c19651fba21a47ec988540186fa489a9ffc60d11754ed6186872905420df48868833106e209c3df82ff027a1cf29cbcd6717414e4e01583e728e93f863858fe0a71b523c83c4cf38e1633ca967c6b7259d310e6218748903f0d4440f538b8ff2064a9bac81105c24cf61ec80eb0a293f863938fe0a5b70f649c952cf89921b62001c00b000629f25e4d2271d120c9e41985ab0cee235a001c00b00060c9c5e44bff9f924fc25e4ca930dab19fc5174327801629f496d800b17924b3c0f986d5069e2994936883321aa0c9c409c4eb15c51b5696792db0632002c5e487ad03e60fec2d985fd0e520df415087570e1629945718aa706a22ffc27584410d36357c79d83c1064e1b54409531b86a2299296dd2cf00161eb41b6871922064b6a986c1891c3e0094a0052db94fa1c2c150837d0e522a9c57184eb025a3a2439e52cf8006002c5494e8b8d72203444a88b71d1641e2923c6b30ca25272829c24b20a618c28f4c833064e4352749c80d112a092c36d8e8b831a491a69cc64f26a930861558e9296f31b1c39b8646965f1b3472a400b8006002c3d491e9165e32dc69c8c2116f20e041a8828506ae3fd4420904707812cbe3d491e906e23a2c91d875707020a7c1a892cf06ae4a242848b2ea59f0c443d488331fea21041e083110632357c5d08729165e0a1463551e98f5247a457e526d86fa0d44466870b24d90c9e1be8351252e1ca446687570e1619e41939223104a238c4595297919a0d44385837d244e20cc936c81d104e2204459881ea3d31ea4745923b07022be48f492890a1229ea8f4c311119a0d4438581f3106620744138881103e22cc53d4e8b8f52298a744c7571136228446b90df0cf20cc2284c351053e0c441c0870b0e5204f417f8825105620c440d88ed21aa0afc3a58509064d2ffe3948351053e0c443ab884510862e84418867921a92e86385937491671ca498887f1221511ae21883f08793050c7ed400b8f52000c5ff87a900162bf2101c3f711662372005c0030f52002c1e4923b07021c2c0f086cf0eb63a249228ba124124d540c493270c9e11ac988927d11c60d3c1014ba18f5229ea1e4ce8b245a1ea491d8ba107464fc492283c91d393a2e91687a91d7a2e841d193f10792) (ReplayFast.packedGroup 6 0x1d8447c8857164223cc85188fb112a267c58f812b1faa050c2d5412b8ce6110c3e890790cae398a06ac04100222cd4001870f0d321d8447f8fef11e6428c47c888119e62cdc6208c2d0fe630d458f404180222cd4519845300061c3c34c876111e6428c275804101aa04ac61985c30f3217c42fa85a50ce60efc8378745076a3e2a095c70f0d321d8447990a311f2215c47d889509d616ac2d38673088a110c2e1884b02561f4483c86570e8a205a095cb0316521cdc68940d586260c4438784eb0d321d8447c88571642114c47990a311f6225440687510c860a0435c864f0cae19443a287410dbe144428983d901aa3f542d585c301a607549378bd882531a9c31040d58d7213ac222844310ed0106001870f0d321d8447f8fef11e6428c47c888109d633cc59b804101aa049c5a090ab171e3d8c58140d58b56169c22185c3087e03549c3837b0fe61e9c39c8c4e81ab2c9458193a71645010611c8281052201043cc85f107163c52020c00308a6010414086990e1e1d8447d88950d721b7c321864f11f2220459b88f32146203440284eb0ea20354246844321f6124c24789b716520d840e8820720ee1a9c0b98d5305ca189206ac65700061c3c34c876111f223cc851885709d6133443c87dd10a6050c2d28ef9088a0c641ef82b50251010635c870f0d321d8447990a309d616ac2d3867d0ff5004659a8a3300061c3c34c876111e6428c15389bd0022170c2ef911d185100460208b3d06260c4438784eb0d321d8447988fb1162225447c8881032607cc22990a30eb630b44cf86c701aa04ac36d867300223f52095c70f09d61a643b088f311f2267c189831110ae2c8422987510cae1d143a085110a26034c02a87c7107e1f341ef40d586260c4438784eb0d321d8447988fb1162225447c8881032607cc22990a310ae077c7f08011223a169421d8673264e1b645ce91e11735004638786990ec223e444084eb10ae2c8447d8895002215fc3a385110a261bb420d83db01a61b6433a812b01de1f643ef87f90f6e1fd40cb817d02cd00462d1870f0d321d8447c84eb10ae2c8447987510f72015485e8851107e1f7c5a8874300221adc06a860f07be04a6369851481ab200445d80d502ca1f3a008c70f0d321d8447c885711f6225447984eb0ea2133436c81290cde03bc40085150f9e00441ef4b518e1e1a643b088f910ae13ac28986d381a603ba0efc70f09d62c8434c87510cae1d1436987b900aa144441f83df0c1e003c008844503be22ea59ec31306221c3c27586990ec223cc47d88b1112a23e4440819310ae2c848518887101a1d4432182810d72193c32b87450e821b7c28980d3138a1b1c39b864507e607542e185df0bba44742a48c8083ab1cdc32786c70c8e063435c87f3136e0dec02181d50f8e1f3630780110f9a20024e2d35517d126f6001870f09d61a643b088f311f6225447c88810082215c5908453214626f44e2874f0afe2cf488e85a50ce641bc36c8287099a21e44cf87c8967b17343ad8a81269628d24e2c70f0d321d8447c888119e613ac47988fb116222540c990a3167a44744e24b3d8e1e1a643b088f9110233cc27588f311f622c444a81930b9a2712590c033006e14524e2cb21088e30a24dec0030e1e1a643b088f9110233cc27588f311f622c444a80410326428c321864f028644745408a8b24d22a124dbc6c70e6e1fcc323837b1961010638786990ec223cc85184eb0b56169c33e843b0ce61114221804109d6114c38786990ec223cc85185ab0ce6111422188770b4e212c21d89b7077e41ba4dbc5c9164121de38786990ec223e442b88fb112a21da020c70f08a6212c2e186990ec223e4440885711f6225467987fb087e2c8483786d90e921d3c14384c70e4215fc26687a710f2010428a80330f9226dc4e291df1379010635783d9006e12143e4809d008226dc4e28d0f13792c863278b208ff71c3c34c87610e7f0a0447d880d16790a9e51986af166a000c38786990ec223cc85188f9110223ec44a88b109d6079439f81272016064c15383110eb62f6481187fb17a10a9e38786990ec223cc85188f9110233cc1538b418b86177c2ee911d18710a9e09381e50d5e1c3c34c876111e6428c275875b21560a9c5c7902317121fee2e690fa854f049c8058c2683271d4430686b30ca21c943188b370c8620040b18311062603540c987fb054d1cfe51986af08a6000c38786990ec223cc85188f910ae23ec44a84eb0b56169c33e843b0ce61114221873f10962d4443bc6430502195c3a2887690971a643b088f9110223ec44a88b10ca21c9431786d910961d1a39fc6af08a61c3c34c876111f2220442b88fb112a203459b8b4116a2190c14086570e7e21de36f88178a220f7c40b887709992d4621f902496832cdc67987490c9e2c841408b3d829a480a59bc6510e4a1d2259aca3300061c3c34c876111fe3fbc47990a311f22204275875f061a4c44679864f0ca22d045b08b51170e0dd45cf8b051732447480d8b3506c23cfc5ff8f0a966b2cdc59e92691669406e1428a18973f0e149c38a18960b2c145cf8f63a9124e1a5a8c70f0d321d8447f8fef11e6428c2e185df0bba44745a38b50970f2d84093870f0d321d8447c888126221944327830d0e5242ac5c38a349aab1a9c3124b87824e23fc7f788f9104e)) (q (ReplayFast.packedGroup 6 0x77c38786990ec223cc85187510fe609140b382a58fe6428c27582a9054a344c8558739024e1cf42d385c9197d0a968518ba7178e110439e83ff024e073c1a6424584720a041c2829102ca3bbc5b8921f1ac9077e38786990ec223cc851837b02ca04ac5a54041808229e20cbc5c30bbe447461f404183ca1c3c34c876111e6428c275875b00821abc0cb85c30f2a3c942d241978e1e1a643b088f909d61d440ef829d249e065c1bd83a1222628d20efc0410d5e079438786990ec223cc85188f909d61d6c3a881df23ba1fcc60e924f05360d3409385ab1fd610ec5fb86cd0d29077e3cb8a6103b3402c09385ab0876419a020c70f0d321d8447990a30082064e2e185df1fb6447465d40418e1e1a643b0804111e6428c47c84eb0ea2059c14e924f0326065e3f98af083270dec1d0911302562e9a0b3cbf302570f2439e404191e6428c27591dd20160e84093873d0b4e16ac5d3867d0ce61cfa008c01100820c3453840ad8d66194439286308083004400180ad150e29c438780410b861e642ee812b02ce063e1c3816482cf2d64954888b19e505968eb909f270d04ae8ee831901ab0e1c87940418d321c3c06a804106f60e143f98165025623e44408cf31776091468140418d321c3c020812b11fe3fbc9c38a22825750848eb812a82cb1a643598651166e527447187bd284204ae1a78164808308e46a180412226193c0b388ff1fde4e1c0954167a3ae04ae5b28b190d8e1cdc32386a70e3a470206ac70f01aa0dec1c281670fe636c45dd40d583e61c3c06a812b11f22074413888119e64c4432781d9054a065c8528d1306ce1ce4600412b8d3204aa0b3c699166e238c3de812b83b2508206ac1e50e521a6411c82810d72350c02091130c9e035447d88f911fe22544408fef0dbe1d2c1e084c70af60d3c301933514b103560f286af28420d3c56d86c70e6e191c833886720523a449b7822e815b004400180ad14ce1a6406a85dd025633cc62540d58d321c3c06a935311f223fc4408fef166e059c9c38a1681ab1c3c34c935311f2220459b80d502cf0dec3f98c5881ab1a649a988fb0e1e23e444088950a0a059c3908d131716190c32780d482cf2cdc3a4864f01aa059c36387370c8e1914689886728da05f6354862482cf2e3c0ef90a481ab444c9aa8bd4815b004405680d50f3217d42fb85df0bba320c64a8c77099215f41c38f8481ab000c34c870f01aa4d4c47c88ff11023fbc6798b3702ce0dec1c287f3160a3264367920e82cf4e1c59c40d58e52000c34c870f02ce33cc59b93110c9e1d8447c882701aa31d463d87390d8e1fcc323935506f606348858be081ab000c38786990ec223e441387292622193c59b8cf3179e2dfc367949500061c3c34c876111f2209c39493110c9e33cc59b8bcf16fe1b3c47f8fef103a23ec43486590cae07cc06a83c10dae063c15180450f8e1fdc0a48193054a27140be82a70e6e1fcc1338646854f05140a48de12316373a152c29d11660af206ac0030e1e1a643b088f9104e193c5e78b7f0d9e215c47d889506be271439b87f30c8e099c0c6825706020ef406a81451bb5059e34c812b8e1e041e8f788e2815b00440018699015a1e642f885dd020e47749a988f911fe22047f78cf3168e2d62083c7290ea20c6408388f9110233cc600835f02cd041e34c9352815b0044056872900061a64387812b0ec223e447f88811fde2cdc98886570cb2041c15293871435041e34c876111fe3fbc47c882711f621a41c38699270e05941a783c10dae063c1518045027a42f43e387df0fee052408382a706320b3415a82cf02fa03bc70742a79e960cdc74f42a385fe0c04151804727aa06520b2d0a5142504ae00880ad0e52000c34c870f0ec223e44408cf326221d2c32b865902560592152c37b0fe63302122c7391a2505960b288d303bf0e84a49412b8006076438786990ec223fc7f7812b168507661a790a511a5065e9aa8b8081ab065c36f86b701a9065e26480d48257000c34c86d7070e000c387876111f621a40c7827911f2209c282812b032e176421e87d708ba143404881d506ce0c6446990ab07424fb470d41d583ca4ea20cbc3bd03260d9c18c88d307423d2a0c9cf790bfa3dca0c7c03700621182095c8a5114604ac85e4167853a4e5a0b2d0a5146d02b6001823905020e140b28291015a1e6473540ad8e1e010432c8657070a1ca434c876111f223fc4408fef19e61d2c9c38a1b05020e1438786990ec223fc7f783c1069e1ae447d88950dbe23e44138857101a21a44799113099202b406a81cf1e2e0d04a478e9682cb000c1c2911302ca1e642fa85dd23ba300418c857d1e8d05960f2870f0082196432b864f070a444c6a186b905021ca434c876111f623e447988ff10d2203444a8857104e22047f786df19e61d2c1e0834f015a2a7c3638737136e191c0c68145060102b635c86990e1e132406a80ad0de213bc276850705fe0bf4022818f02ca051412641658cfa076422f80311fc504ae7fe8047060102b63f5870f0ea202b4127824d0cf2200414d82f90696049c0ae40ad8e1e2c843a88043015a051485e87b905fe0c043ef86ef05460a9412280ef0f6e22ec1e3851481ab1764451814905fe0c04378804716421f22020d10f0c8500460018a3308a62cd4008804101aa0c4c38784eb0d32) (q (ReplayFast.packedGroup 6 0x8f453b432d8d8a229a173c00300220b9c19643c7a0760c52196c70f06aa0c4e34c876311e6225c56f42f78d9e1e9a173c0110702000c008870f06aa1a643b1823d11e6225c538423d86aa08f2167c04f00a21932153c693046109a614086b9065a04fc965416382c64e2c8d442458d6609a211ec8f31fea23e4413830d0e520a84076940080831ca447b401180222bdc0088041151907660cb88f90ec90106008800300820b3c3af82e711f209141bc81d922fe0a6c53b8319054d07663af824506f20b9c47f8fef11f208f4167875105220c6418981d9076e3bb213fc30d19e5091615482e711e6428c167850504fe07ac31e8ef5024e0bdc2ef824485ef0aa431e81eb0d9e1fcc6b58d1304de1bd4807819f00da06fc98082e084ff09fc1868a7684ff0b9c47f8fef11e6428c47c8881047a33cc13f82f707162ef2189c311061a2f6a0ecc3c11ac207640cb8b2b04f62e42185c31119e50be639c85dd1a250bde1c58bb528ca2ebc178c5cd22390b3e1bd83a114ee0c3411e82cf05cf08f494242cf91fe3fbc13fc3c1145209ec522423d86c228a20eccb8304f62c6a06acb6704f62ef2020c0110006010406a8a7723ba1c3c3a8830d25761d9447c88ff110208f47f78cf303b20f043f98d13070a09fa153c729061a1d44153835f1abe065a153c70f0ea2303c27583871ac2235a06ac0d514ed091656e8feb156507662ee8ad081ab076413c91dd0e1e1d4418687290632035436386cf25761d9447c888126221d2c0db857f048a09fe5c18bc50c1a065a122c30d070a35847a485fd1e8a133c43c81971326263c3e441978e520b3a06ad1dd06320c340cb88f9047a03543d3423d910233cc39c8ad083b3477438787510ebe1414229869f0ec223e44798881214616fc0ec827f19e608f4122920b18a109fe1888bda847b428c679824518a21ac418c8c5b1e92359c220823d117509162e185dd1fb634120ecc505061a0c641db8de6808300441d08a4514ee0c343cb837b03ca1d6c001824511e623fc8518fef04fe0f041af82a703b21414020427f80061e5c1d08a77061a1ca4387824511f222043a5857f2622193c679882711f621c43c9879906f607943ad875104fe0b9c17882f714be442c0c681910c8e2bba17bc2790d5e079480583670466027404f8133016e037c6d141d986be0762178c50513aa330c4ec8cbd09d6015442884cf245232e49348cc50c1a05e402042e78006091447990a302562b72167c29d17410a9e153900b024e1cf456e42a78256303a122c7970f320dec0f2875b0e1e14140cb82790ec21d9433686670d3e0d7c02082451012420c0eccadd14be13ac0ec4245849a02ac72a927e832f079438787610eca1a5c1a7835f045e062452f40419cda2fc2008c003002201020c9c2810d720be2020c041151d059e38e884c8083010434c816705ee4d4c47990a30326091462e84eb032e2e4c8558127059e1cf461b4245832608e41408291048a17c4152c3b51e29091662e869926a623cc47d8895100a1fcc35c86990ea20a9c12241938d324d4c47990a3060e0c2c0c985c30bbe2b7c275911d0b4e2ec45fb8127055218f20c9c30b060e1a649a988fb112a23cc47c875f0a0a1fcc0c98bbf18222da41c38d250d9e07ac8558d13050a1acc37a86db1ad6193ca418f150c46189c23c85be83271fcc18390a30d321c3c3a884eb078e064c17882e7249e235c5e386772156049c2d5419389d6428c34c87510ebe0a940f590a503260c4c1bc42a589d61fcc1838857060a1a64387875105222e145e382a9054a493c174871d0d4e4dd44338ed2878f13ac851828516222c740f5819306271a9c152430b84720a041c282911cd60e1434c935311f620343f9830b16d20c4c692430b870a0a0478b87f30d324d4c47d88950d721b7c32184231a9e0c2c47990a311f2215c458880d0e1e1d443af850509d63c5459085fb1e260eec77f85bf06f2114c15483c70e421ce440082e9116e2dc45af85410c650f1e74a87a70d1a0d340938feb099a279c87a4313832222da17bc3a106f628d456f86b905021a6438784eb0ec223ec479880d21460bdc17cc143027e169433e824c85ef16ac2d3867d1665059e020816714f247740efc30714c1064e367875b2156049c7aa416780821e5c53c83070d324d4c47990a315be29840b381272015059e27585ab087640fa020cadf0d321c3c275876111f623cc4028895214601040b3819303be065c85182a7059f1d6c17b8b92854f1a6414086b90dbe131c3f98751165a31941b081d10c1a22ec10486a70876110c0488c3f090a1b34a32902f0975077e1bd81651659064e38786990ec223cc851875103be064c3f98c3718ca1cf43598127048a42ac5c94245965a30dc63281d108824ffa0b3c70f0d321d8447990a3054e059c2e185df223a063c5aa41678e1e1a643b088f909d61d443f98167053a493c57841678e1e1fcc12281670d321d8447990a309d61d6c16782f78d9e07ac85581271ebd0b3e38786990ec223e442b8b2111f6225445887510522260c5888bc7170a0a140b286b30e66493c83c87d105ee193c21186550c661a9c38e86210c460f6443385111dae150403c42a786f6059451541678e1e1a643b088f3214623e4275875103be064c3f98167048a0a749278cc7178e1cf409390aa82cf) (ReplayFast.packedGroup 6 0x1fac28a831900862ca2591c7eb0e162c643918b2307122c944ea8a8896531ecc7a14b2597ce302c15084eb0de52c8e3f58bd713aa30aa590c5050b763d924dec881166d1fae3f58043137a284a58fc5cb2239284e58c872315b222cc57549bd8d561ecc51e47eb96321fac38c86ab008626f41a787b30ef5279e46b908324d526f64de8ca109d62c6461583890fd61c6435580430f6632ac3bd8a1306da2cea4decb190fd6279c57346f38ea61bca3f5ca8900861ebc28285bb1aee1c8c1c187eb137a0e949a58b1f18ae318c8328c3c963f2b640208aea963b4c14a034b1980862bb2185c4e906150106385804086170c2c45dc757106222ea587c5c723c526f628287af13792c164798fcf27912c0e35a8699238d28de54489d514b528ce9b088f294270a1435a870b27922424483890d112a215c7f790790782193c96d49e7870627549e4890514b620c484180430f661aac38c877b069e400c56c49d989c243ea4eac3830e461d4c188829f06a219e45d086e990661ba2379c6790de6235c86f86e9920e4dda33cc6790dd127164e285d70b9e33524e2cd210b9a33724dec5bb1f1d26de1aa8351182d260e0a68de891ef3ddc7b6850d1c4522de3508361238d22ce2e791e28fd70c8c3f583751ef5229621885a0909315cc2b884ff08151d167b283bf1e610a3e0de828e88f71d6c36790ac8617238c679419380d64c62021c04303260c2c5738ad915d613ac3aa870b109215f43a2430b907e064e021878309da064c57586ab147a2a220c9cae7008611ec575404388a6064c02185050ebe16ec3c184ed0646267c1b98f7a832714143af85bb0f0613b4385819315ce1a6456c876111f223cc44090a315120aa41858a73061a4c447b2864f26aa2ffc43c8f30861742dc31e85c31149064e3c184ed1305010e28a83190f0613b438587511ada064c34c88b309d61d8447c8881166e33cc1858043180605e462640438a2a0c646b688b3228a010a185c8f9110222dc1858d0b0742439245bc8f32146451439c908d11ed22ce3a8851518ae302c394829d262e0d7c5d088f883271d4428a8c1518c20d7c0cb88f9136d010e38586990ec223cc85188f91102215c47d8895101a13ac45988b7070e4c4414086b90caa064c02149b78e161d924cfc35114b5264e18c85151ec9260e282875f0b760c8c09a93a315b123de65082f1190910fe21f834c919b0cec34a48bb87fe2352020c4eb008122de5dc82f1175522ce62b82f118790c2e64b830b17cd22960938d329147475c3b0869f168921fe1b0847890ef111c2424539888604b41c085cd0a712026096873c8ddb1d6c36787c906d62022276c00315b2000c57384ed00061bb42768667000621da43cc28505022c3a43bc70b0f6a1d5427588770afa21265448acd0e72296c1888939126e1aac3ad831914e61ca414e887f144a0a141ae871510921b3c1d081eb0d2a3bd443c4849944a290414884791a8e212243fc939126e1d6c1b5887f14821b3c40487c890ff07941b58739062224e449b86ab0eb6350c572871507f61b1c93d9025030221e622590e7226d21de3a287b49013439c3ee474589d61d543858505151221dc51282850e8a2b9452d8311063220246b18d47236a3f242d0487794b60c4449c89370d561d6c1b581e5063220243068d6315ca0fec91c86c7236a4d1c2d0922d0465168e1b485a289db000c33384ed15ce11ec3da48518eae1ca41be82a1179121363c987971097352c6ea447b926e24e4539867f144a0db423b920903124cd423d83e703c2079c11688b9245a4fc48bb44ed80062b640018ae700061ed433386ab09d920461868c2a89db1c643ad870b126e24e4544836905521f7452084ed0afa2b3439c8cb524ee44e43cb93e314e60c346a18ae5202e0f5434a44ed85521f7452084eb14e61c2c1868513070a350c47488e315ca21fc363873709da3a2c51246678006199c408883f95b22b9c376c4eb14e619fc28a8a730dda296a408c8110f69205e1b591f8902314142dc8ad90e161d542758a891aae145418c8d67144a29cc52d835d0e520a7479e922318861db43b88c70901329cc3e78a5a8ccf000c57380030a0a16e43da847707f60da433387fb1449199e63c8ca10cce2cea3fdc67f14e51fae1a98a248f9f144c3e788e08fbb0e848bf47cf8e524e0a3e6c75705421ca496c85128c8b1b1c32247c98d5a49423e3c28116611ede7b887731f651d1635986510e4a4e323a1c7150e831a94314473f83a60d4c1c091f68cab0a0432a46ef86222332376c35124da47a2333ccab050a30ac095830d0d361c2c44e889b112a220479b9311166e33cc642864f195249a464b46558d721b7a307c03f007a18a22ecc5c30b49168e1d0944e8a971ce42b7451586224fa2289c72916ad14460af83870f32377c0a28e5c8a0f13a42a544ef8c1a4a02008c57d1fc2004428844ed8312204499e8cca80830d541be804088f30e1490c446186be299222ec3550ea20df415087351ff511167fa83fe887f07941bc43ff8cf21bbc19443df825a2b8a1e4c34d06920aa41bc42e7854a3bda126c6a70909004632783d90c41000e001875f00221eb2021c42309d62c842d5867d049606b427585ab1fd619f4266824d10f2010c3e4401180060044173838107922bda1edc5c522390f261aa870f0eca)))) (q (q (ReplayFast.packedGroup 6 0x2e662e790e297071a2c2444b818e1a4f125b3caad24d22b2a5b2c8810dd12d663ac8b8296a710c429b49d99736172c4ec4b2d889e13024cbc0fb00e5263e2c485db0c01258e356928282ef05840bb4001869e0e4c0cb800115c2237644c8fe52809224e18682fe8ffb19cc2d647f78ae61cec172428985ca14d20cbc7290e122c72000c289069e00041b68197144a0e4c18682a10e521ba441382ff0f060c8c084813d02920e9c09a8a210bb63a9a0cbc393061a0d3c15087290dd2209c17f800106da0a243fe81968aff194446e4197a792417c3608b5280030004386834f07260a8439486e9104e065c3fb830d05fe15fc33a905f0ffb241441887f9827a489a2bfd04926ce437c35a86bb121a15fc87147f780021c341a7839305421ca43748827173a241441892270f730c34076457f8b862fec60d8c15181e171c602819589f215fa000c3930f060c8c00082b506120c641d38b2880030d3c394839305421bcc3748881104e2cb40cb8289061a144c98882ff05fa10940d680450a7e1ee41b685810f96224c000819512c51ee61c982a1061a0d3c39486e9104e0bf4440851305fe1bcc29f8045262206b42128b2d032e16043e588930002263c0cac7fd166e06522bfc58927590a261a7934921be2434871834f0e520e4c15086e9104e0c340a482fe82ef1fdc0bb4197869e0e4c191870b16b20c34a1f8197108223841e08513262215fc327837505421ca41c986e9104e0bfc02282fd03522cb45cc81f3132e1ee414487f90d6a2cdc9b381db0329265e9aa899696b31c2c1a783930e520a845b3830d287e1bcc59686e9032e238427584e9104e4c4417e864f031a2e041b68add0cfe2cdc5ac926916c92d9e385834f07261ca4150830d287e1bcc59686e9032e238427584e9104e4c4417e864f031a2e845c0836d16ce2c345ac8b37171e2d925c0cb81181e300459b8b8f18192e86186839305421ca4374882705fa0634596867f03a64d9c35d86c119be33445c78bae973f101c2bc4b9da792417c3608bf497371b042e5878c97331ca458ec2a107262c725c9c1e104e12e4610e81230c092e3e39d86cb0c8d0876302913f0c0d0836106821d0d292e360e7827926c92e2e2ed927480231c2c0084b89815e2dca5c3c30925312e1698291c6946713ac5194b838da21f2233cc73b0cf12dfe1a7900086631ca42be85c924610c9e1508755025a2cf4193833081c3038408b476986b61da491f4839967a20e2592c023267d23662e488d894672c94334866f14661d825b8c6c70e6e47aa5b7c6990ec12db620183d68cf31884a3691ca832f0c241c982a10e461d5c3748679032d2da60e9936685db19443949051110202b4176874896c710f436c91cd092d28de2218a3696c323e447988d7214649aa5afd34f022d2d5ea39888896ab20c43de925706512d4635a91f0968f403c1374331a7be0cc25a0c5cf11b30e44150875709d604b459e85ad0cef19f433b8ff911b12c963a888d511ae241447c8b24967b0e44150812d1d112cee328862e96731c8c85948c391862cd627091149667352c09c49e78eaa1e1448389e7120900462748010966317548dd4b2d872e1b0c0eb92e8865b110c1964b2b8f421e8c36685e4964f1a341194b25a5be1d82319c6bb0c652c868a5911c8a931c9c2be84e9110e22042a491cd1fc12c661ad92a4946f0fdc8c14611837a18424c9d46d0ae1230639c870491474d44401489fa1b2230243fc2c70e0913b63da87a288f3427c43f404388f21e0c021850509da16e43d989928efb101c39d86c923551ac6a3785cf22e913b627684790f061ac4021850506d21c643be45b79c9e05146eb44ed95d62b6427584790b9e3f7223ccaed0b6e1ac4021850508f20da427685b9132511e62db8b1908f20c6428a84ed16411cf61a686fd0f4d11e63588367144a1ac4021836715b21c2c23c81270e7a1efc47e88a315d511e6358870b069e0aa431e8a73061a234c23c884315d61ef48aa45b795da16dc27690008efb16e43be483f8c1a1afc0c8889e8efb1ecc3be45b7808614142db883f146e0c6428a84ed1ec928de3d78d3118320d7c7bd483f8a0a010c2db8b190d621c2c41f8a370f5e34c47bd869f06c21d845b788f32016428c591c1270e7928de41f86b10552141402185b716321f7451b8b230cce3d941ee83bd1e612c8e02185050b6e13b47bd4a3785521c2c182830d18c62e3434f876111f623cc40290a30e7a049c38e917706960b7459381cf02e60d8413d8206907f1ac41548b190e16348468f87dd0d3e2ee43b088f911fe22047f78c57061a4c44327887f26aa2d8a358ca890d6228dc59286b1107e2c641b68a2516464ed45394b239646315a592c6b1107e441c8004b2385420e0c391870b03a60d4c8fd93670de6193c35d86c109d2346c66a92691a01284e09685cf250e169a41fc6b107061e0c02185050b6e1ebc1d38f8e8d631ac4576400b8702002a358ca89107e1ac427680430a0a1a945094b1980862a72509c71922ad26de43c8b6d04f62f0a45ac9b717ce0d7c65646b194e62bac544804115b1010e50980430d620d3c3f5c7b320011ac650986ab0eb21fac28a831900862c8c58c87530e4629cc1c48b2514b62cac6b68f4d032e0cd448388b520be1ac434a844713892cae02187b296533d343b98f48964b) (q (ReplayFast.packedGroup 6 0x80e398820298eb31d47974c2d985a455264cc5c9228111e623c91d6992f1ed48ed4b198d924eda44fc89f163118ce02480470c6531ee00187b498f315642bb4c778e4a1a6432893be815b1a64056935d0ec131d68a3922898e31b042e5878491d71c8c4758b3898c723ec630c8950c85315e3c1800298a301045384c4f8d9a12ea626c6b528c5310e35a85d50e5a1e12620c4bb187b10ac2064c378502142261ac69f0dd61b848a5912c985b41b432a4c298e360fbc241928f2011309e70081451d09309622091a4983b0c44386874898370a142844c198b8a453260bc4430d82469260ac7230f09304e26485cd1d59303e397939a981b1ea48b24c0b860e444a5cbc407172d041e3858699020e3f82601d2c922291276438849c98030e3c5494bf5843e3b425f9cf2d1c32143479048138e1a207444092e718e22e023d7c36b168117661db8f4c83b3076453244618006010a0ecc1d908c20d3c38583190bb2193c3d792e702e6415a3d7c29d0e160c3439488190086000c6b78d6d102620022ecc70b2622238c186829d0e5217646b68bf28bb3000c3d941d994ca2b8c23087af069e0c6458087550e160c346b681d888c317643d78319061a3d0c230835f160111862ec846118491ebe00187ae8bb317640214bf3a92e2b8a5f4c5c922992f9e0f591fc96fb13c42e290fa8fe3130c1f793688dab000457686d500022df43f8870d14c91fc60f9800116fa4c6c1be82a114ca2bec37787f115c604b4a0047f1861a1ca4419881d104e220415e82fd0fe24c425becbe717d22fcc5fa870916f92fd60008a2f0ed22c025f9cbe717d200045808709178a238ca4f4be98b6211dc36ac0010daa2bea5f3c04100022b225edc0d126712f663278b80978b0d545e248a78882229a5ebc4f108b92f3e82b936d0c8d2df60008d3b0cfe2df25e4c86910b12f1e384851311c62f1641887bd24ae435246ec39911b92f063539392977f07bc77a4bb186aa3b725cfc05924a906562ed81948c671cac3194b998e1e45523e4c7590f912e361b590ce96d74064039804b09792d863ae907c96831ab47e6466b8d0242c2334c4eb16c21d8c334866b11ae226c7ea430b89d60c2a322c7370c8924062ee873911751da6350876891771e7c2b387a28e3f01bc38f48518d4a183a424c7c3065120e603592048e3f019c26f47198d3246e22bac75b0e721c142bc9033064f04749c0432587b2193c8b5430b87220c9a020c041008508f60eb832880830c94428830d06fa0004001804106161c64385823d0e3e34a2192c3550002000c020830b0e320c3438587290aea1c7c1928ab68e3f141466c871f0b86177468492e319e6222c92f471f8e16476c6938d4328f22f048ad8d088aeb0d541858af88a131a6c79b404186160df43858001008224046974041861600040208b00864b13ac41c430b80860a84394830d06fa0c9400080030a1215d418587190e161c7c565915b109220c419481d703e921268ed830d0e52209447182ff0a2604142bd86090e7215c421488488e3f1774565457586a615d44b18a228a130c340008325000634ac33f871f0a124a5a428c4eb06fa0c343858729054222ec41282ff027a214238cc7190085264e1aa91b70ec91f361aa8b008e330c9438c837d0e161f34480c355047b08f43b247cd8002000c38585051a5e45149cf8d091a4e4b8c2be860d0f991c6638c80428ff328bc4b18a648e3f2dac4b18c128e330c94000800306fa0c3439482a10e320d3c1858ae3228a2b2a185c70b06151c6600085d980064002192c37d0e161ca4275832680030004385872916820e4c19293c915b9065e39d8b9e80030e4c19290e327924e142ec8197000216c41fd45d987260c949e48ae6832f065c192839327922e64694432580020e4c39482a1120e2414413888110620c942ec830d221a0bfc082871f0a0a1c2c4ea8cf32622144c021864f0af6285451087190d4a40041fd8621220617c44c9471f920a20c488685d9064a1c7c3fc85b1143d1fe64828831221a1764512471f864a00041fd45d9864a000435685d90e3e1c1c385870d0f021dec52a9107220617f42f8920926aa4c34219868d157a014c8428aa88e3f241c44093110c9e4d5415087290726241c413830d05fe041438f88810086144c2bd93110c9e33cc4ea85d9064a1ab4000871520020fec31091030be251b42b88a568e3f241c44093110c9e4d5448382a10e520e4c413830d05fe176448288310ff20d4452a45d9864a1ab400087830e2e3f34831877a8aeb0d4452c4325864a065e1aa8196864b2414418910d145a0c945d8890711024d5432793110e162b1a192c905106244345168ae105421ca41c98907104e0c3417f810517622414841888100024d547f48b8d0c9e4c443a68aa50dca1b8c2bd84410aea2b542a18b9b064a2be434d89008aeb3fa4552844112a6482401f93550c9e0fa435481890e3e13e42ec917726d61c0445c8fcb0aea079c5798637287208d22ecc4f9281a4b5c37e85d90ae52e364868fef120a20c41c99049171a0f025dcc1e303352ec6000878306320c345d787ad1e852ebe1a88a62973720c48418b9a974f1c6c9e14ba1898e459a5a6c69b16992e7638d915307de193c8e4852e8607011c0228302932f4d549bf936487d71c7c297853307d6265a5cdd2430b59) (ReplayFast.packedGroup 6 0x264a4f6c9270a06272400b8061021e018c19089eb002e0054098837312420d4472d813d1d3527ae2d88936939334144ca83071361140e3678061007600fc03285311392140c3cf89eb00c60184281831f175e005c08789c90d9e1e9c3cf89270f5227b412d892106e604445d889471a0a3cfc0a48e5a93db1b3c4e485030f3e1ea40318061063e2ebc49389ec9a0b0c341888988975f00ec01f871d1a5e2816381853693db018c030831f002e043c0af83731b49140e01d803f0a62249c367806100be00e400b801500360194a0c89ed0a6e1c0c2a7859f0bbe17d42f980b90906248469584510a0650c43e4836e93db005c01d803f0a625064493806100be0054032871d0e2e27b42cf85df01722484281c3730a0627be1aa8bae93db177449b492780c200ec01f8065124e14c44e4908d1a2617d44f5c59f09f214dc38b87b4939300ec01f89b98dea1bec29b4927874200ec01f89270df226e4381853493731bf484685fb10a21ed2493c1eb002e0054099834c8fc306cc20f933a88c34f442d3430b8e1e1a645904177888e138a09cc9271392249c0bb8017002a04e20bbc92702ee0c2c4dc89ef1346018400b9443022627ac08493a513d90c2e23089c713622ba4a2189fd0e6a2144506870f06162802230c9210082246a0bbc92702ee11840018a0488c3249c2308177937227d40bb837b13460a844f787a913ee27cc1aa8709178a1a6468241779372268c4fa8061007600f40318729061a0a841be831f1d82386c74e885113ee1c245e28769104a4bfc17e87e1034e05da493c92713f20e840f590d90ebe438c806875f18f5438e63d92aca1b321444a7500d8d9e018402f806300ca439480690d904ed2006470850b1001436e4d4898d0612280286cc017256927e64fc89b5141e43640ec49c9936a27e450780411391436650789b51a561b5415489c8a1ab464c3a74fb5807600fc2c485309f570e0c7d548518e2a21427d5c35520be203c942419d9f56095c31f802b0339190604386948c23096425b86110c823ed2867c17525ee43aa856d0b523b6103a84fd2c10e3a0b52842c7590eba0dca83ec51b0a521c127cdcf63157d3e5e6628afc9f2b49a45454d0f9512343c38a8a909a1f2a3c687871d0ebe0dcc527835f151e1e0c18887ad06323d0a687c71d149e0c4454987070dea2a3438a871b15222a0c98b88f911022cdc6798a8b1a1e2a12249c4931f3612447cb4493892a124c7ca5077a5fe4a34a3347c5882a42f2049c0c3012503ce07987c4a0cb034c99c506394de0004542504d9246252c000891ea0931dcc2de5041824210d42cf45858b02010c2c2409384b64652006c00d012540ee10f8290a0531b6c8368dcea03706f40cf4ffd9a5e266a7fdc33706e53fe657f8feb94fa1b545494fe38a8a01e27f0c0d92569337e66f87488c631cc43184fd5853e0d6415e4fcb8d6646727d9c8391f1710d42714f858bba1e8a7bcc43521e1383e70789049ee31a647f84f6380862ba27afc6a1284110fe21f8f309d973cac76581fd1b3910fe1db8f8e868f10fc1a34f5584f60a144bf44338866014a7a3c4f125c93cde34f87090ca249c48aa4c778e1231da792c6cd088e1312789d1430b4130563608c149e0f1b1c39b82ce8767110c8d243af885610d425d43ad8e121a6435a872307663c1c1d683af24a53c1e1d987090d321ad439193c9282624241dc935e87671a6438483b328413bfe01e94589def074486d4ef58d5206049e54ee38cf615ca76ec6fd1e0d232e4658a8a9daf1dcc3da4ed38a821514742410d80a20432768c6ad0f010946863945104a10d5e08d929e849f0e0c1ab4249849e19d41244e8b86323d32735c369289d383e8418d5e9bdb02dc8ca92489bd304fc6f6478d8e5a17543c64d638e62358a6f3c4eb23a532ee34e945c90931a744248d7a888b1d5c3b188fb11e6111465d4de591e61d9a6f0c2cb0a6d37561c990409b9f1a643b14db18c9a191c1e893e483e34d141a383490df21bf415886870d1a07c4a3a91ab079600b26d1c2af03de0d32050d439014135be48287bd117d35ae6d287991acf39bc0a28de8907f074413d883e8eff1ecc3bf4d6587d214da3fecfcf214613c42e387fd2229358e35e904c9ac31dc490e86da9abf110c9844d538736446a6a7c7b30ef61dfc38b85b89a770e14889411f86ce402c1548ccb22ee3fa408f4997912a265a698d1f30b51175e1cc85d70f192e1637886eb0dca0d541c19305170a4c2c3b147cd8f9a2a4a697c71d007a00ec1704d2b8e3a018c01e803b00c2521a16bc71d05ba0b5c1714d29a6aa2862693c003273d347e63d91da9a37378c0a28e6898a7346c6294c6b98d601046594d1b8082327a687c6c719b9342e1c59446978f0d545e34d0985420d541be8bc51a0b46e43dcc8250f71340ea0087b987021ca415087b88fdb13c409685ac82bb16b445087ed02b934063498480851f030c12c828e99bf464ca104cdd8bba000c3cf4cd9873e22da66ac3550706471a1d9c6b50e4623ec47c88f3112a22047e786db0e920ecc9e44cd1861a29b2663c4e118e133160008a7a99870d545474cc18b9a32e265fcf091bca09047714cbd8712424c5454cbb83ae0cb265cd173223932d653c88d98e6a23625abcb570a992c3e3968b0e99630e245a84caba37e1532654c6b50f15))) (q (ReplayFast.packedGroup 6 0x1d8e141870d127e05e442880170032018c1408311130a4c5c47c8881166e25f40cd896d17b22de20bcc85102f2005c02f8063052e0a0c0308015016e1d8c2ef8321141a0c4477c814d1ba51d8e4288a0682f30a0c1af87110ea2005c02f8063052e1234030801906421d8c57b897f0622351c0cd89af13fe3b3c1c2819107821df442284f102f11d8e031806106420a0c1af8711002e017c14b8851262e23e447f88811fde1d8c4c08311166e3bf41e0897d0f6a0dec87e476385062724a4d428390a2005c01e803f133225ac4c886990d720a044c48385132a1d8c4e4872902ca494c14189588f1717248a7401b802e006400d80650f1504461b981108b5713c42d548b786f64392100cf0f1b22080475f487d83362de2249c4931be637d42478df090030a0449f478b8d8e1cdc8ed85dd081246aa32dc35316d100be428802e8a171c747f9402f805e253a13ec03d007e3552127c6af0d3200e401e803f045a3a4413c8485098e197c5b7402f805e142c32d824f002e09f44b7896d07262d4213ec91b0a16196c3c5402f8a16196c307802f04fa1e2c4ad465b8e0e196a13ec24f005e09f40e8850b0d321ad401c803f0f160e348eb83610fa222dc84b88fb098e1c844d6848b1d251e2e127839d16a100be127850b0c1e00bc35a801712ea25b44ab870f0e5e3362307c01700be00e401e80630d5e079414b82308a17142c1c6824f0f16183c4d089b1160a2e62307c02f0c1e2d44127478b805e183c12786b523e2268a307c7090e1e27d2285c24f002e25c40178975173223cc7e7947112d900be0178ae9005e005c4bd824f0e122dbc4798fcf213a26aa017c03d098600fc285802f049e1ad401e89db0e1227b44ef450b805e16bc492402f849e00bc285870716dd142e017824f0d6a142c6128b6f0e122802285c9b522aa1c244fe402f91e63f3c47d8895049e1a6435a803d007e45bc38d860f0c9e26d435486db0a1609f44af824f213a00ba285c24f0d6a005c4bb8c2512f1093e12789910e221e2c8aa88f31f9e005c4bf909d135d093e00b897f0d86142c4f9878b0e3a280c4da824f13f51e2e285803d13e6130c4eb47638e121c444ca450b9236142c3b1477d802e00644f289fb0efa28223b1c92f07121cbc387806100be018c0328a33053a245a285c50b121e2482285c70f0a151d4e4078b6e8cbb18cc32e474987120a147e894708cb700f401f86a70c51142e39783551639132e7e8878a86e31ad436d42b79e42115c6c842a38d6a41e2127cc2513fd04e60228bda805f1ad488a89a8802f04e486c824f002e1c248eb88ff1fde23e4440882706c21a843918239005e0adc4d7830d07124c44289899b212e10940db865b054621f40228054856f018c030831f0272436412780170e12475c4798fcf03e61d7c3c1805f0d6a0a14a3887ad05324d4477e899d121e341200bd0d9049e1c2409c8017056e32c44ad42b792ca005e354837102721e0c86c875f0f5a005c12787090e461d4c030803b007a00fc03186252412193c1908991062238843a48d6d1ea63b1c15b880086e3078409c90d9049e1c2401c803d007e1ad434c86a904624fe413c834f1b9e23ec44a86db0c9e189200bc24f21b2005c09c803d007e25744f983ad0507193c0be424f8272436400b89f50e1e0a0c4b391d711fe3fbc47c881d06c21a843a9806100c626c418f872f280e0e244e388b7121e19bc4ca89c9053a0afc1e088d704f2142c1274283a1b2005c4fa870f007200f40f08af70d320a0c5cc876313b60d3c93e428395ee04e44798fcf28e226c2127c039007a00fc7618d9503fa3bc200bd0d9002e04e44a389a70e3a1c1c4c589690d4607cc428828300c2018c1908b1706e21d8c4798ff5049e07cc58b84cb1f6a341401c803f1e863ce46c985fd08ae3cea127c9bf049e263200bc9a70e3a1be44b481f310a20de40f58017002a04cc1a549a78272251c4c58283136a2d5486c8709139645547a388f911024c444d344cb82723d1c26549cb928e4364384896923ae2d5409c89470e4600ec01f88f911021d1c3a4857b060a14d43818d2f21b526d601d803f09f2162429a496990a2251c09c803d007e45bc38d86290c9e1aa44b283ad12d1262e01e898b0986276a4c5c283027200f401f806300ca26d4428916f0e362774332898b13a23d1c7f889cf032a272a4efc723007600fc2988fb50af6273c3a38c0313a126ee184829d0579258601c803f1b423e9c22b8fbe921f0aa469544cb937600044d3428395d22d544da850502721e0c02f8039005e00f401f80650e46243c4e988510e3618a43d58a070d52280c272870912c21ad483791d704f20a0c47c88f31d9622047e784cb0e8e2ce42ea87ca93370e2418683c08a071c2415d82b919bd04e609c85031336277c4dac03d0985266e42889eb0272140c5078a110e122d548aa88f91102266c39489b49337266c38e803b007e1d1c3a4857b060a14d43818ffc93d704e42818a0f14221c245aa915511f222044f54b55807a00fc4f6c64f22dd27ae09c8503141e2e044da417782ee12224c9c3752859262e34b860e926f1a643b34927825a1c2434f917c8a07249c38e8503007600fc69587030a6a1b3c69586fd126e17b42fd879e924f246c4938503128e27b44c587b913d626623dcc2a1070e0d543848b550f72) (q (ReplayFast.packedGroup 6 0x281e1a282b10265280e26b84d500e5280634286810096014426249ff8b8e172c55549fd978613245d549fb95ce2a742648aae873b0e7451a49f9950e0e4c53849f79d323abc36b8eba93eb04f4758446189e211824f6cccf13d927ce71e81451b8d27b687f8d2093d709946c3869485e71c74154836905e527a62cb8e768ecb1c241aa876493cb042444949e3817e02f40118069033523562648c748c5f2e6c41242ef8f52450a16bc2ef1ba90b5616b871d00da071416a902a8a7b0e1c14e875509e2042446a8825253513be3939051110213bc317853d0e8d278606c813293bf422c0cd44558d6a074c142838306a64d4410492eb118a1152492c3890e5e0d541508925260a2776479935693b701bc90949d7838e073417049d38d46416a4e8c6bb11e1273e5a98532939b0e0c82f8fe52511272e0f08bb8917b1c6c29946738c1a0fdc45e466f8ce619bc8d949c9850a09ec5d249c781d614ca451c1c305b90cae378832a8413074c35a828511460822489c7a926f21a043cf444586fe11123ddc44112264552222c355088909a61aa8268834f011c3dd81a684d31a643b388fb11e620347fa8268914f1d5445343ed81964f3c1f684e2840b03f4013818a806b00c401a8285040923c61aa838320be241441887bd0eca1b9c4784979899225e2401d351100624fa4dfc5d50212426c2ea8ffe936b0c64594411f8d5207941b3900b0312047c5bb4015802a3de20f8c01503e1043600a810c9363005461443eb802a0faa4d7c01516d51bb600a86ec935b005480447ef802a1fba45cc015117104de00a81369357005491c49a9802a35324d3c01527ad268e00a91e69343005495c499d802a44d24ccc01516c10f5600a83d4932b00548734993802a42624c8c01521010a5600a829488030054200498d802a407a4c5c015203100b600a802c80e7005403949898eba04d24c3cd8f1e4e115c78e4985943a289c1018a2283fb366c0fe8ec891831d6c460498184ea509a4bfc6fb0dfe1bdc5af497d8e2a1dea4bdc14b220925e634f8c2c8cd31d4433446678f06199a3e2c0490f8925de3aa8de692eb048484f49738e063b724b8c70f198125be3c18cdc91271ca4449496d8e1e2c824b5c70f19710186264806092d31d745f349678e223f524b2c68b1b61175e36085d692c31e0c69342038d7a080a4afc5c9245502b638480ac80ef031403b402f889e00ba175c3611ebd069e0d382ea89ff1ce47c2439589fe2db216fc71d05bd0b7638e82dc85c71c741714269872a09a23e7c70d0f9d25763688a4892b71c3c51949598e5a2cc24abc02b17650b461df82d0929f1d5468549478e762c62196c755065924fe34e8d7a854b0efc152492f8e46504a492c389287d248638e938e92371a6ca0e490f81a203ba00bc45700121f4c04a8005001e005a46bc8d71f22052c70048d7829e05346f748cf802a0fbc27e82952102027424448af89e215345b98871111121f674081451bfd054674081511bfd214609f8db6900304f4740477d8e760b3a36dc36907f5190e268915f097a40f4994460f81be42ba113c213044e17620b0c161219d176625c84b30d29143e1138213096d0f861ba837906720b8638e82e0856f1564912411b8236043c08a856b269d0a0e87088ce84fb10bc06284e2849f048483e909e81e700c4079424386be0d8450a4241878a104c1f04223a342028c1119438847f1d741548a4282f301ac034866482231c9c35b83f70ca202d631788af092d023e384870f19dd019635b889510e213245b140639102209c394830917020bf43278b7080c310f435b849680bf0214473403f84860904773403d9bb2374411f8dea807713f40994039877e1762017c1ed016a023a00dd0a31fea400a00cc4090a1e103431b84c0802f00dc22b841b2345005600b803f2412005200bc017002a21444c94017921e005600c864f002e017c0318297002a190c428802f00c200f401f8065003625c44eb828113a645bc3138625139a1bd43408c7b19ba0c844ed859d16e9006e00c864f04f9006600b805f00c60a5c00a828310a200bc030803d0032275c01c89651eaa0c8457b84c3062200ec4f940198032005c02f8063052e00541418851005e018401e8281003627742618321141a27dc188803b98f63bf201cc01700be018c14b88510c1e044200dcc63262d006600b801502f20a0c428898512fe25cc4b887110d6e46744ab860f06e6093a00ac01902f2005c00a897313ca1ae442889e90d3e0a0c017803d007e4c5c14088fb112a1b6c32789e3000645bc4f04019802e017c01c803f00c6006400d8297056d006e0bc801513ca00644f1805f00ca114c26f864300c61b5c4b0801b0cc900660bc801513ca005c4b9828100be005c031829702f2017c032845309be3caa00ac6430076005c00a897f09921adc42889850d3e0a0c00c80630efa23ec44a86d90c9e21f23bec69f262900ee00b801512fe132435b897d10a2005c4c28f371301005649f805f00ca05e422984df002a005c05d803d099200ec0578dcc80771df400b805f0076018c14b82811c291df6141801700be018c15c877d052e0a04779477d80c2018c19047638d2612120bcc1790c8700bc50588511422005c4c38283262e23ec44a86430c9e00f401f916f13f105e600b81790ec626020bcc80102f1) (ReplayFast.packedGroup 6 0x53472b4d8b844a08ac3114d858eb61e4c6c0c3330e091f4e0e58c7487c751942cf40378dae3d42002c00f008a00146c08e5307c63942007cdd71b3500264c38d8b006e00248d187d3001e361404a8d8c9b0b005c6de8d849b17362c0798e8e9baf106c2118f1e9b2f0eec1df8f048fc30efc1dd8f0c8813398470e8f5b1e9e3b143f08d9687a30f442044dd58092011c7244dd3836206e476642b98272374415c8e649ba304e47224da59b4a057a6e6cddf028e36ba6e2c1eb074209da6dec13d1b0136e609e8e589a4334844bdcdad1a5e051c3cc8dd690a725ec6f781451ced0f8e22b94690fa6214c1f14db38d0e07a40f08fe69b6300cc9fb4d0b9a161e646934bd99c2a3ca478d8ef317b2394a6cfc123037e0c7a506c04b1419101620288b89b373ca420f8f1a97b306e45ec4d9596c62da40a581471b5536262b38d89074510666ca8fbf08323ea26cac423082a3ec22c3c6590b0d363e0e181c905b535ee4c98ff69aab3bcc1da8f109a9b37740a28e589a5f05140a48dda9a57392c1da8e4e9a5337e40a28e7c82d71c741708705052a05a40b582708a8f151ca124d2796c2290a690c14b028a393a685cb631485341621c859e99e71a643849028961b0a141408b0c905720ac450417782ee1392588c28116212c261428281161133be38e89d7202e1992583c281160d337e05980cc9973186c1708cdf19723f7a66fc6cb1981337613c83bd22613366757813d1cf9333e7838183052932e602d8cb899831bf41678cb987d222e25d1ce0d028238924fec9fd174531d63328f0700e5318e0a28e38985b1d6c0898793269d042e068810a985346f420483d30a6d303674381451c05300e0a681451d052f9e0a681451c112f6e28c87f497b3107c09c4bc384ce219a5dcc537079622e25d9c42b0aba2ebe08e859e84371c741658704811b086c0464bab97562ebc0db81a91dbd2ebe5d58ecf035a3bea5d5c1ab037206d476c4ba59dc206a477e4b9b84ae48b2120d32504812e062b1897e96ff3e5c5484b75823a04324dfc72d137d0c261848a5e96e71b243ae834513421bf41674b6d8e120d7c18890d528411f0e50d8a7f0f8629a25b5d2c7149e0d4c50a4b699c6e05146e04b63828204fc09e8db296c304fc09e81431b712cc613291ec92b73eec6cf84571f4508060d881b51d7d07f620d801683f708040fd81fc91a30b841b748af80022bea446c0411551200e36a8a7c8e03193c32246c58a9a1b143808a7700022bda380c1890d8a05cc2a688030e0121261de83bf1e75200e2a686c5000206240b987c314551c0635a8a1703a60d4c40146c58d8a29f438089630f5229ca380c6c514ee05cc2a68b310536285c0e9835310911b163628aff0e021ea457447c383a60d4c88687c3127d1c0616390008d8b1a9416386f90ef6153436a87a915ce19fc0c48a248cf329f436a8afe8a9b0aa4544849185522a3c2488a9114ce2cc437e86f9151a15345498c0d0f5229fc4b1911714322a0435b84c9061a274c14288d11fde2dfc1e0454d85522a3454784911522299c59886f92792241c440830d0d4a1534541870b19e64c4459b8a850c9e2a2c82b8679058e440a2a6c5b108ee3f3450c834f0e911256186874889230aa4533849115261cbc598849511e63f3c8308a8c892b0aa4533849115261cbc598829b092a2a0c4ad8a86892b12541548a890e061be42d784c307de378224ac2a914fe48cc54743e587ca00b2248c2a915120aa453389231662124454087ef0d9a2a3c5468709061a059450c8495146a1ae45b144958e022c62248c6c50f061d7c1548a67166212443cc8797151e31ec5468709061a2a0c34c86b702ca2d8c50c8a3503c212542e68a86892b1adc24682a914ce2cc415687030dfa0a6c37c8495150a25cc8548589020a19ec2998535112616bc172882900ca29fa24ac2a914ce0c3459882ad053614ec08481171126399c41482c1132d124636282a914ce2cc415686fd0536125451a86cf288622ec08b8a850b862a1c39a810909e222342a683f307ee2a3454586990d6e19348e2818d04ce193c8638dbb105212448ea488d853622344158893151d12561548a8d0552299c15588af23b62a2c0c8823903461234598869905023bac76d829116c23ba424784950caa41a41244b6185ca4822128c1910ba60fdc12848af8472299c2e185dd150e2a140578735021222bc1f983f7267e2a2a362c2a914ce1bf45b08a3515123a545408a8d0d8a2d8e34c8a8f061a0a04394870924a611e43278d2896c31bf436787a70f420aa43c18a6716620ab438186f91512177400185f50be2045c5428a8f150614cc084830d058a39725aac19101592d4e3968a6e96630e04154838714cd2ca62ef9452964304b48518ff524363f4a192c69b112a21a422c83250db12c764c890668b4f13c42e485a69633078443fc6a90d291fd638e887e8cfb13e42c58534893b036495b4251815e1b148638251105219f424e4015809600520bdc1c304320a62006c90f0fbe1f543fa800d02f52c5e0b5818a960b1be4381852e896f083c11084b694931c74900430994ee0c2457b4985930a2882521cdbd028a38c2519c73514f92846274873524b10ace01182b2941f04f40a28dc48b0f10842c34a0d818601ca505ca89025a2b62159c0210565282602781c100e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c3118215030a01cc04d83cd0fea21fa74dca07244a3a3c2ff8113045a36c46014e8f8b261c6c61486a90b2a044c08a8e8f0e6e3c1c36387f30c8a198c3268073018e26c477a90389d1f1c6c35490c526aa188c86081c3141a369273dc9b90f4d39e69128d94940f16540898e79140e4a7c74785931d36027c756931325da39ec0e28da49d5b419c09a4e9b822639e497d945b259a165494f8da4940f01fc3468797140e04d2747ce79018e4a4c26192fa9cf3044c73c8e83164e40fc09a4e838d0a48ba73dd12100e52c9e3408b269cf31654089875b1cf21cdc78386c70e361aa40738d4b1c3a26c477a4e1d852a387273cc1130b2643149aa871b0d52188c0e185930b2a2834860942f1b49330e6618afc9ccb11dc3da4e61a36a0f42729c2591b29044e0898e518bea17926c5c75b109530fe30d8d98985b1aa44e58230885710ac20749cf842648320ced30f0905044e0ce84770f52273c10f811302424f042cf901d236a4bb46164113939e08940ce87a904ea1ab43d7875b02261e5ca1c84c3014530b63d482751b150b0608e8c2c82271ea409a81130581273e0ce84770e2e1d6c61f8793139e393e0909178939f30fc3cb819d0f5209d423b8717139e393c3e48319224e39267248a5a9c9f067461f87af074539260af831115d1362e7c5932d180530fe61f819d0f5209d423b8d8b024203f49e080211c8b02e46ca4d8b833a1ea461f82750e2e362c4e78e4504262d1c05e8d949c8b1ab411881e123da36524e7c11d0b3e4eec4e74d8b833a1ea461f8275244a359436787c9224e36526b2d22d0326167a426c6ad0f5e1c5c3ad884c987f30fc0ce4b478fe61b3c5a34c3f8f5e04d21f1c307187d06760ce87b4822709d408e859f07c610c44dc87a70d164f9c08942c1a5da36520cec19d0a4e4824160452583c247b2160c51b0a52165407e901d06e6036c6c28346833b164c0ce82250a4a0c6438e82c11aca481c28c8cee89034c3c2404525833a089411585950eb6149438e82e1240e0ab4976811309860fa49f988b9287201fc3fa45258a4a0674112822b0eb60dcc6c587370fe60ccc987871b240d362e2c9859502f2199438d84c3251e028c97d945b0a3200846c281131b29359638e8d8a8feb1e5c6ca4525833a1fd42928d8a87a31d6c5bc864507a240b23fac19d25da08ac10f85ff0b2a1fd408a8c028feb26e450285ff0fea38c23a7c3bf076e3d120cec75b033a1d3c970932305821cdc98792088e9f06749aa83188e9b1abc24346e18e9a1b843a7419d8b261d6c6b287970f2639140ce8b251c920624354920905c208c40f38cc09c9335943cb8e45033a164c2ca837303ca0e8472481c710ce378463a4e498eb60a9c43f4b259b62199438d86a9240e0a9c02d823107d24c3c81281e711720dca0cec5930b2a1d6c3e982190442083c0e590c51bc20a3434a871b0986481c0ce8b25079902fe04480be9c8f342c6ea86d71a8139169aa8d650f261d6c1b98333261e2e9a6b2cd650b261fcc7228db10cca431438d86a9240e016c723823107d20dcc0f388b905c1391672282190bfe38c2722cd651c8a391c1b982e10dfa1e9c34091089c8f079439e8681046139163f98d650b2617fc2ca8e4705c20ab47224e478fe635942c985ff0b2a0dcc1a382b11c8b044c2048d949acb1aa42c98d65140a26e43fa87f31c8a36c472347f58eb63fec3cb833705c21fd46a5943a9c8b2e9c6b2c5930eb61464722861b1aca391c7fd879719de352c66088b900b63f7a723c7f3218a08c419d81349c8b149428c875b1c8a1e5c3c98d85109539168de86450a4a17fc721d4911c6337c41db82e69c4b0efc1da8f1696230a145884d658e36359270ec71b1aca00b217ac2f50c89386e38d934284e31b3c1384e158046021c9ec42f58aaa1fca114c22905e90a9e34282a693fb0a044fe4e0d805a0a541eb4be797ce3d141d88f3a969b1a6434e8b4c9c0b1a649388dfb8e22373a01bc6d7077e00da6e8c1c328fa0a426d8c4392175369e8b584390e81366638d8bcd030214dc78382949afb17fc4c0417b8eb605ec10c81c301864db40c58291238607a4367930f0f2609da320d4150c8202e25f3c3b507763da25eccbd9028204f47274bd99d1a051c718400f8092011473c4005801e00120fecfc91c0900de01b81fd1b3110260618a0d051602dc05e802501120ae62068c4e80130a3c8648171132612ea002c005001105d612d83a2802f2f641df8408800f108c0038be71b4e005c6be4007857205d40038db082eb37446fd92f702e9382636b8d9a9c0b09d4869859e9c070cfc3824d0b9a1604f40a18e829a1738fc0a48eb698072d846858c031bf31b5c6ea4177886a05da6fac4bd0856375a6f9c085098137c678a8f8d0dae3e1a28ac51515d1281637c8a049b9337dc0a2814d1cf50f8e21a80c907c6138a680c6871a01300e6018dc89bab375409e81431cf500de01b8ef09bcf264c34a4de182f21cdc363864d0e3630a26ecc15f077e349a6d5c14d1b55365e6cb8f3b077a3bca3a0c665038e1d026ebc6cd098212f4226840c9bab3ab40a48e389b7b01146ea4b639b1a2d8a6cdce310286395a6c6c13d028e05247534d2b827a052474b83bf1d3d05867188e4b1c0a390c0b08e4696d334ac1df83b717952d8e5b18b69029636aa4bdc97b1a5e) (ReplayFast.packedGroup 6 0x48408c859d01fe01ac1d7802101722d8a5cdc6fd0eb61a4c1a68e6d06e50b064ef85f50bfe17ec0028c3f0d5e4cdc994874d1c2e120c3d38431058216740368067224e362c332861b12ca2e6c1184d8b8bea17fc7309491180530fe00289df0bf617fc61f86810d1a1b3c3cb86c7164a08c46d8918b1c6130fe002875b13be1ea461f83731b1610e42ce806d0cca387c9048e6d005651b497e4317862e2c926c5c9df0f5200da6b4c1231ad24c8261fc9df0bea1e9c16085fb000a1d6c6898c3f0872167403386a911de2d84660ca0f1c7530fe00289df164a17d45b9c5ff0bf6391a596cd0b1bf21002592c193245a16724efc0050aed1e063ad81130f4d143e1db8f488803366c0a4813d1d2d0c5e12b825b16f237d20bbc177090508b61109118800b00142fd822d04ea100418b92fa880300142fd8317045a00142fd82750146020c0f3945b0eb616f43b786950f2e39e2116c0050bf60c5c1168005080246d42fd850f0fe6167c08e812304ea35f43da876f0f0248b4410c25b1b491e06363875b1d06365c3e4882113f5143e11680050bf610048da859f02461b1c39b85210eb61e64287884d1afa1e0407385bd0ede362ca20936316e627ec5f34781800a1e04426c5fb062d1e063cc850f000a17ec20091b50b3e047436387370b7a48b43e490271ca61932287c799045a00142fd8401236a167c08e82750d8e1cdc2908e830f6a1dbc3e490251b161d6c25bc8ef1b29100600285fb0a3e4cb45d343178b6a1ed2116c005033317ec76b417b917226541b94005800a149c294875b02f61cdc292920682f700140bd85930a52149c0b04007800e093a0b0c6a91799026e3ad8737202e001e1648e4e800b026c0bd85f50eb6001400380b1a69a2cba003c005013605ec2fa85930bfe1b349f9945b1bae130439b87f30d0a113c05180c7000e4c4c61f943d02d2264c38d82c10eb61c6c0738c02800f001404d817b0bfe1b342fa945b0982113c05180c70d261a1425e85931bae1fcc11280070c7e09c438d8198800f17d42ff85931bae1b3420084c0800b05ec04d80050d5e385a002c17b0bea164c2ff85950136001c0028161189e02c439b81a3a05e26e2058c5950b26058462781a3054e08b430d8eff0d5202c46cc42a7839628320d1c161189e1b343ad871b0d522e9c77a887f277207844ef416189623adc7414005a44a026c0bd85f50bfe165400286f50f261cdc4dc902f189e52441538db1030a062400bc3171c610016003817b0f5217d42c985ff0b2a026c366875b000a005c0d18c4f096e18fc0b0837310fe48240f38cc1261d05863ad86cd139e3a540f983671a260cdc97088d31a560a040b041a38d0a113c3318a0d187e0a9a00bd0c5164900160bd809b000e1ea43ad80050c8a12dc2878017006f4d541b940178bfe3a542fa85050eb60d9c19b833306324c3c00b8d0b1a563822002c17b01363a5400387a90bea164c2ff86cd0a0a1d6c3c08c4f139e12dc817840d140a00ac89d871d1ff60dcc18c8d1303462eac0028037002d1e06003804b02f617d42c985ff0b2a026c3c08409054d1e0622787a90eb63a3a003c09b02f617d42c985ff0b2a1b346eb84c10e6e3c1c342844f000e3a0c74881c3187e01cca1e828d10cd001e0bd85f50bfe164c04d8dd70f52165491286cd0982113c34287f3000e30fc15387d30e360a340ccc6290a3236141d140078d9a130422787f31e0e1cdc0f9943d000e1c741b387ef202e0a540cc83a2800f1cdca1e87f30a0a1d6c7fd83731a260ccc4338319261e057c6ea8d0b1ba6001a0bdc75b01361b3413a878102f51fd659680a282f705ec09085271a0a2e9a0bdc09b02f6111c357822787de12220bdc7f5130239940bd86f50f261cdc99683191c8505ee7328981044e026c366875b28461ed46168717058205ec21c8e9b109a359412d8e48909b1ab413a82a716b2208647784c082f7089c04d94230f6a1c5c160884d1cca0d3c4c0875b0af62e9c82b930f02e605ec410850f1805208614d864515d2296c3868311057a20844768b370a2629d275bcc4f097a3a440e18a0c9d1f4d545d381811c3a0dcc158930e844f026c11382750d9a1d6c3c0c7b50e2e1ab43c09439042e40840514e3f8282051c71f403f807e00f2113c7910eb61ed438b84771c9e089a616c12327de167a113c09b0f6a1c5c3ad879128921ebc09a86ad0f021e64366822708724cb43318e9b1d1e1c5ca2487af026a30b432684b51b293a6e38b86ad0f021b343ad861b139e113c6cc4e8f841e17646ca42278f6a026c38b875b0f22512435687810f5e04d43cc8623044e36525a0c9fb1b2d272e17089ca8fc31b5c3f04b3380fe00ea503c48308a227ec0448dc893970d1c1b9411381ce0cdc599409b8226026c2fa87f596821ed204dc75b013614a429386a9174e4a3c31484390cca1cdc29247e18fc23d041de8efa8a4b048481b9307049d0f363c981668137044c04d83fb0f6908be9c487b48137044c3ad85950b261c6c3548c291d1e026c39b8f070d8e1914331864d18ea08bc119822d03ce30fa117c6a92872027c77a8e1d225e272c43f409b9d1e164c38d86a902262f341f7809b28b61494119409b8e36164c3548bcd07de3a3c0898e9b013605e46d880a3010208ba04dc71b0b261aa45e683ef1d364fcc2ca8a07244a)) (q (ReplayFast.packedGroup 6 0x149c6be817713be1e4c38e8bcd0d0e40d424849df845605dc38e87678eb6149228cc22b0a3605dc38e809b0a4e0b641a79371000a15ec28c85930f520dd44ef87210f1e1e4c3b390c50c4d1d9e3d486270c9e19940bc81c1251e1a1c1e4826f22c22d346908b1116261c249de876693bf08ac0bb871d0eb6001a28cc22b0a3605dc38e809b05b2149c99686268457146411591b51afa05dc002898d0bf6167c0fe8123168126363638737236a1c7461486450c9a1f0c966898c8a3308ac3638737236a05dc38e80051ca21fcc0cc8c290a32193412b82908a3308ac0bb8e510fe61b1c39b91b51afa1c740028c290c8a193433185190b2a1ea463a8375019a0e844f1451984561cdc36391b502ee1c74614864d1afa39443f992250f6a0da41d1826713f63722115cd7d02ee00144ef85fb0b2a17d43d492250a3208ac9f893230bea4c840e2850b092304d4596422b8e3a40ac16f87c30dfa1c0c248822b1b1e51ec6d2422b84562cb228cc9df0b2a28149f88a05264605dc166871d140e14643134a079afa2814991800513be1ea41ba81770e3a17ec91285f51b0a37c41db8d40940b05dc00289df0f520dd415485fb244a17d46be82e11b6228144dc8d13052238c41238b2c940b05dc00289df0f520dd415482e11b621c742fd8d7d0eb614649878d850f1e403c718829103d637424efc9df02ee1c746d387b493bf147c3da83fb000a07f4218859f024605dc9968d7d0f6a147c3ad883b0f2637c44fd83b71aa9269e3fa84828a4b149c292916e930f4cbc6be800503fa4c845a04849839a4c823e1c2db2056186c502449185220b6c8158d9702e612443e18bb109922c24784483b8e3a369c5ed905682ef1d6c0bb812101fa036c1278793063205dc28d8529024203f406d901700424f0480e883b02f2391241dc83b000a1ea41bc8177024203f480e85f50fea00849e08da521922cb241dc177024234142938005265e08148b747f58bfe41023f0d36d12c90a3e05e8e15017105de14787e10f5216d4355827507de05da3f0c28f0f6a17ec30fc5ff07e30fbc241428f86320a3c30f80050f520de42fa87e10522096c1f847e1a44a187c00287a906f217d43c08b6b169a35f42bd8d97063a0a1436b8a2b142a2db4516478186f2429446992250502189618b831c851f0c6430f87a9000a0de42fa87f30856164c6be850517ce189414890c5214a2dac912828f22c63692147cda51a163634a3d828f084638d470381a51b7a4192312c61f1afa00143d483790bf617d42c98595244a1fcc71881791412461405e8da48c3f4cbc714861f000a07f46be8b408c3f41242f28d7d000a1d6c3da8c2d06de1c5c3b892250c3e1e5c3c983350666361434a930f09f6281a30fc00503fa35f43f9932d1c610f965b0883b1c690c5e1218a2d06ba298a159c99107ca3832123c33706e908ae3ad80e70e0a04c40f68085056609c480782da8163091c76a40178502234a002c0050aee17d411583170eb602c400b44118eb62f7a00bc0051ad200142bb85f50456005c97683f1a44a36921e8c11d1b290c5e002822b1afa0f442bb85f510ba0c5a1e8c0050c3e15da18bd45b0d9a1fd2160c21710fd08ae00b80050f0615ec4ef85fb0bfe1ea411586af1c2e120c99b82350862186c1e8800315762b145638ac115521c248cd422b800a08ac090859d08724d54960422b802e00144ef885d13960b043d485ff0bf608ac3c1857b0c4a000c5628ac7152e1e04208831707e251b4086898702461f8442444118e122aec2088aa88f031e9c37e8a6d23f22f1c54146258af6193ca3f8003158a2b1c34c8b6d24c2295230fc7a90f06000c5548abb158a2b1c54b87090823306455e43f1897a313c9fa8e8285831b3c14b8b268457001408cc5f50aed005e00289df0bea1ea408c801704560fc43f98b6305810fc63cb87931ff61c743c042c1800a35a44ef8017043e17fc2fd8e30802f00144ef8b9b023221742fa85ff0bf6005c35793370e9a385c2418431134e0fc459282c116c61cdc3f9825712c90b064ef85f5000a17ec2ff885d02322e6c00b848308624cdc35789a707e2086499487a926aa0b049a143f189061d3435793370eb608c430d861f0302264407387931c61005e00289df02321ea42fa801708722d8c3f9833707e248247fd43f19c160fc2107c15f077e25ea00bc0050eb6005c10c8221041e2c9436786950c4a085e2189044802f00144ef89cb023217fc2fd821700de04d419b813506ce005a10bc119000a167410b813503ca1aa411842178246085c4ef85ff0bf61d6c4e787971c61085e08c821713be1ea42fa8410939701c44e54b9b80ba01642ce44118d161a149aa862105833fec37a87a6842f0464002843120960fc208cc00513be17d43ad8119043e085c11582c1087251fc5b1859d023a104481192ed1bb11046160800516c604643ad822b0d8e50e442e80a28583277c08c821f0bea17fc2fd82c08233277c3d485f5000a046437a871d0d52104430c837303ca344c59282308823277c3d48005023217ec2fa871d0dea17fc1b98d13164a0b069128e468233277c3d485ff0bf6001416086fd0f261cdc5b18119266e1d34241834d089210c4208818906e52d8e21c8665139701b42ce4119800a277c1608d690bea1e4c3c787a90dfa1d6c5cd89cf1396) (q (ReplayFast.packedGroup 6 0x2a600c816b000a00ec42e800913960a64107942f1bea1fcc39b80a9066e0e8438e93e311a6066c65f8243162625ea054c6cd1a264654260844f082100ee004816b003200ec3c9871b015100ee0048019000a05ac0868227010a04cc072803b0d9a04d49f185fb20961ea42c987f30f4e30f437a84bb0d0a1a4c5d6834506f233bc3118dd1059a38c2113c0190d9a05ac0048005021a04d489093e30f5250bc2608df507aa1fcc39b824702ce0c646d2410d8f6a1c5c09a93e3265e07f4990810d0a3e1dcc3b782df28e9043613a871701521cdc3c98df5265a04320e6c75b0e0902a6366875b01ce4f8c8908133132637ca004c009015217fc13640a9a44a0024107816b00321b343ad80a90bf607345b187f3044e395408c86a712ba4ff2113c78300062a5c55d8ac5158e1e2c55e41cd800a002442e80a913960a642fd816b1c8d02a6136800980321b34002875b00121ea413a80a91302111c35585b50d2a479411340a9800a00243d481fd265e09d438b816b003207349128335265a341409186a50152145c28f83d281531a94053871707f60f941b783a3005e32e405443e58d4a1b343ad90ab11de234c1408d26866b00140b580090f5209560fe8b2c839b001400c816b00121ea40fe82750e2e1fcc6fa932d021a147c6d3410d8d9a1e9c3f9875b137240bc25d86850d2623bc5a39056801305ac00c8005021a0c747e48291022a42ac1ba80a7005e002412b825b1bea2de43da93f10bf61f0c5b583e480133f2414881150d9a1fcc3d38df50f6a1bd437e86fb009631b412a85fb01d214dc8178008821b4894002810d003205ac3da85ff014e17ec2ca859308fa0cd41ba83a319be26bc0e687c316d60b461688d2b1cb50cd6002816b0f6a04341ba85930fe646246c68b68821b05ac00c87b50bfe001423e849d0e361e4c36685ff014e17ec2c9875b021a012c25b837906660cd44eb9320896f4d144d185370e0a184c19e82b11bcd0cd63ad83790666361419a89d705c213f433281830c2a2682086c595019a12f46fa86630219127685586cd0eb61fcc39e8df502f21a1c47744818d9a1d6c9668d9f16f237d447780b70d0a0094620447d82d62dcc3da416b8032177c2bb816b00321e4423e87170d9a1d6c07381330d4a352a23ec0190bbe1ed21e8ce3f1d5204f473a416b8032177c0b5826d841e1ed20b5c16b086a006425585df0f320f442cf416b8032177c00287b5265e1c5c0b585170a3e1dbc136932d07a718a480b86c5238509b600c85df22d61ed20b5c0190bbe4cbc99080190bbe1ed4912800503fa09d43c887990d9a1d6c136932d0d4a12dc0b584b50bb2098c3264273888e459a136c0190bbe00140fe83d282d71c5c139826d278e415434981ed03d2013c7e6836f1e020a545dc816a87a71e64718431d8bfe1ed2053c07d0d9a1304713844f014d0b4e21a85ff0b31083e3d485768233120c99b844708624d041e584ba815314dc66786288033001408c80a905a617fc5cd89cb10ba0064090807308724c0414c937101fe008405c8c028033489400c80a910ba4584107428f86ea0f840f58b46841f0014054885d13960a6408c8d69041d006600280a910ba272c14c80190f1e1cdc3c9828f1b29006600280a905a621744e582990bfe046400c80bd01721b3c01287a728c2099c3268b6316590066002811901520b4c2ff87a9063a10e4a3f8b631b4a1b1c3f9837906ea11f40b3864d12ca0f4c00c447d86f20dd415483a110ce0b8218ec00501520b4c42e89cb053217fc08c8c02814b01fc05242d3815215da117c6870ec507de22581f682ef1d3c6aa4119823202a60bb822f093a08bc09085290a3602a480b8e5128ae00140bb807d0eb61cdc72782c505a63692054c519015208ba169c22f0242515c294800502ee01f43ad80070f263652054c1211ca2515c002817700fa0b4c0548b4f08f908be240831d045e17ec16980050c3e1cdc4c6862789861f848b3461f890214668a984919b62130a240c31d045e17ec728800502ee01f416980a7004a0084a308c55090219144c692e11b4912060548b4f28be01f423ec17918050c7611785fb0f5239440bb82d3000a1d6c1ba837905520c7424882470676120423e8e7a89031d6c340868b0f1e1202248c31d045e17ec2c987a9000a0de438e8c2906ea0aa4728817700fa0b4c85592250522124439b86c70c9a219c26144919806275c332431d845e17ec2c987a9000a0dd4728817700fa0b4ca2f80a9014e2d3c85580690046008462a819b1bc2300a117c17705a6001413a80a9045e001413a80a92022112c0cc916684571acc35b8ab082ef08ac426817685a717fc978417784560b4c0bb83ef13710b4e29389a682ef08ac0bb800505a6187c11742d38eb60b4c2ff87a9033a0aa41ba42d384ea3e2c1f8422b845605dc293851b0e3a0c7416982c5202e4c8c313431d845614644c387a90bea4dc40bb85270a3635f438e8505000a124439b90170fe6059c1d1854d1b4a2ec412d8d97063a0efc1428f392202364a410ca0904ce0332248c22b0a32261c2fa85930a4e05dc00284910522431436788210f264dac80781c31b663742410c2910d9e4dc441087a6892308ac28c89870f5217d49b88177000a12443278db105ba15344c28bb1050a0c72248c22b0a32261c2fa859326e2) (ReplayFast.packedGroup 6 0x1cdc363800521ca15dc2ef885d01360e6c03f875b014a17cc108887f08a2259401590388be70b4c1f3947f013600145b190e50863484424e44118d521cdc363807f0eb6186c30c81810452039c425802d07aa409c1d0895687cf026c169839b07ce07dc39b92b70eb61c6c07343e785a6026c1cd807f25f605e439b871b08210b4e04d839b00fe0b4c2f682752902026c1cd827503762e9c2bb42e391720b8a169c3e705a617cc04d839b000a04d48a9822707e32fd446d8b2487cf001404d839b05a617cc97d80c7044d0b4e1cd809b07ce4884169843526621b347568c7285a70fc43ce83e724420014997827501363ab416943f1800a026ca1b885287cf026c13a92fb0737026c00283f107360f9c0fb90e5086217b490885e5026a4f8c46d84b5267d10c60fb8f03090625ec455833f0c2e405a1f3c09b0736021478183f10eb60f9c2f685e5026a4f8c2bb8275265e1b3425a851f016e191411783a1033e1d9c13743e781360e6c78183f126521d6c99b84830862454c1f3885d268245824bdc1f70e6e1b1c3ad84830d4e185c425439b87e2026c3ad839b0be617b49948483130207dc30b861312f526061cd809b0be60fc42f684830862001409a943722a616740918853066e0e84592849c92f71cdc6a584108737001404d83f10aee48842f28135209625ec21a859f024650dc4298337074235941cd497b8d9a1d6c25f8c3d21ca1cdc19f803a8f1f27ec3c743f181360fc409a495d9cb2051c78c484d887219945b18db100b607040b8c1711c390fc61f885df013650dc4268337074245ec428c8d3000a0a046a683dd096d21361f8809b27c6177ca1b800510a643948b0916322f601a436781eb27b11e3e7c3814b1bed0fc6997932107e110163cd8e0287e315dc20285210a2e026c3ad878f0f360fc23c7c0050aee101429085bd0a3e43946d344058136001499782750f1e0cdc1d0829708091e3e7b283b51f1d1d8e6068d4d0dae34a21cdd131077a3532128c39b04a10fc67018134851f27ec7dd41f788722d8c33281c70985026e04d87630bbe0014912828e82d7087c0b5409b81361d8c2f985ed090610c42ef83f103ee217405c859d023a1e3a400cbb114320d8454847638ec615da3fac16f03351f862238f008c3f187c79a46698e1e19a23e9c3b51df91d8e04d85e50eb61d9c3b184350bca12ac2cf811d024600146a687c3877e346a3b1c7630f861d6c9a647c3a65e09d404d85e5088e1b3425f8b750f1f00140e647679aca4d2c0fe47638136179422383ef04991d36357874d0a3e1212119c6af04651d3e1ba837304324c84170462d9d0e396436b8e7c8c3f3b6c3168f228b331b5c7c945258d022e0a1d8c3b1027e318a1d8cdc3027a36d2169c299044d026e16985ed0bbe026c0028f7b1d6a0ef41d8813f1e623e3c28c8dfe85a70b4c2bb447d954a132455b43d7824234120a8c1511d690b4e16985ed0136001480085bc85a70b4c04d800507ae177c2ca847d244a4fc419a851b896e146612d9094896f346c1dd8d6a88fb001423e9373093b337489883bb1df911f6002922504d9101666e8f3087af001404d932f1ef63ad409e83bb1d0233fc7b2426d93ee04f466c80dd0dae3a1a04dc26d0242026c1eb85770bbe17b49b880ff0042432401f43d784da14a49b880050eb6001c3cd833481370f5c2f68005233e026a1f2c529000d026e136812107ca10e42ce85270a52146c21c809b0cca071c3ad80070f364a3c903868701510f9600282d307ae17b411343d7800a0b4c13681211a0a15dc1e9c523044d0f266c88da10dae367219ac3351d56051c7204335828246ba136c26d0bda15dc28f851704ea00143ad83350eee48942f286cd0792012c2ec9415096a23bc04381e907ae09940168b2b0dfa03a21e4c005244a0732162c2c51c310cd613685ed0b790c766ff813f1d690b4e21a85f305a3276c2cf42c59c5e1b5c715428fa5da0732136c005244a02c212ad32d044d091e4e791c2844f3eec79886d71f8907360e68dcb028a3902107c43509c9073609f813d1b750676521813f027a36b20b5c291211a0dd2086c37902ce0dd206ecdb91d3102c64008eb4807f33045078850807b00fc01e80b11e2902a61e48374814f3acc09e8e7e8077067429085170e09006616391c28013098c47740058012048400c82d300320024090930100760064004812110ba4dc4002810301fe1c7406e80db202e2d8c4e58299165900ee00c80090eb61e444ba401980121fd400c80090a3614a49b88121000a1d6c054803b0bbe164c3d480a7021a1e4c0e680db1c9e001c15582a9074600bc0b5820f0fa6096c8628057080a35ea107c54d058a2ec4168416b801214a408687930ecd043600480a900761ea42c980190bbe14a429381210d9a00143f987a7021a12748c48db106ea2f349b5868501fa12ec0148c3c821b006400480a90076177c3f98df50a4e00149b88b2d18da45ba054c0190a3614a409086cd01b2407409a912127c6412c09982a91326021480b8c3d097d00ee00481211a0a4dc400282550012048468285290eb61e442924009801204d401d85ff0aee00ec2ff800900321b343ad80a91302111c9c486ab119902a618e803b807602a42fd85768153002409a8005007621740b5800913960a641078d69015246541d0828f2149)))) (q (q (ReplayFast.packedGroup 6 0x48c352940d063d088e111822793fe2ab42e88aca84472b5c57185c51571087697693fd28b601f42238b58842341848358370830b061470d41f785020a1458541a3819a0842051c28d051601ca03fcf0b1efa1b5c7b9402b85b61b148154017a6b61b7a002c0050056476c00b812126e201fca2986cd014621745b1913f0b3a37d41d7844f016e096c113944d04d9029e0538143029238ea0b8c0c5232904ee147813d02863a12051c005002e148c8cf807f002e149c015800523b6028c052851b174e45bc0e18b148147005c291802b000a476c05193230e89028e03f80170a4e00ac00281210146410409d916d22de28045018187038a1e7209dc527174d01fe002802b002e04ec2bb8121043a51349b881a300fd04ee002802b00fe04ec8ed8151814a454a09dc0050056005c03f85230a4e476c052813b02e1031e4ad8fbb1d023f0c7d68fa3091e151a03fc017024201fc2bb913f000a00ac8ed8b63043a51349b8826c8147005c00283d280ff001401591db077e005c29180050056476c03f8439265a05e4160407f800a00ac0518681002e148c3d29371044e10d403f84df259a10c40a840a3802e14a429380050056476c8b6808d88722f3203fc4350be5005e9128017000a00ac051807f018e11fc236808d1aca16bc59240c780fe028c002802b23b6031ca2986170811031e00b80a3018e4bec002802b034709c416940a58872431203fc0170146031c002802b23b601fc28b81a3216901fe00b80a3018e0014015875b00fe1b340fb80a480ff031c002802b23b609c425186070aee4cb403f82d283ef088c30340a585a2146a046d15904a6160a03fc07f014a023470d40c1829a05246dd40a3802e095423180050056476c3ad80a325da40f406093fd28a609949a392fb256609b4215851f16c5028e002802b23b607343b1807f03ee05e405141a3834611c426889b90aed068e30381a327f5118e23a861688572d8c6d88521240d095600b80050056476c2318255086a164c21584a7215a12a481788e71372028c59785768b270014015801708c6476c3ad8255086a145c366934d1e4a239c0514517800a00ac00b92ed0a2d0956002802b23b6181c12a451ba3b61024a2941a3834615da28bcdff1d02056c7e144d7830218a2231c2750192181a01bc6ad26f1005e91280050056476c00b803708c6135c2bb89cb164a17e42d990b722b2102499088bb0dfa1d3c28d4463806e001401591db002e07dc26b8577139621745928607053242dc8ac82530d5e22ec2c186f508c604a201bc0050056476c00b81f7006e135c2bb885d0bf2145c3c090b50d9a457c37a92c48a2f15dc2fc80050056476c00b81f70ec5135e00b80050056476c1dfc1f722a500de002802b002e476c0fb84d70c0e13448a98b91077e45246c390b722b209942c186ab006e12721dfc39b077e057a26bc0050056476c00b81f722a615da01bc03706e912de32b865315e10b0626f860683fb17242e68aaa802f4894015800523b6005c0fe945308121b3485a93b30dea1d6c25b89cb164a2c5412982c0896f514c36690b50dfa135c8ed8409086a4ccc30b89b90b2a40bc25b44d78126096c96983a328664aba25bd0b527e2476c9d994530dea1b3426286850c46070c58a9491096d10266fa825b0522064c9168408894710d444842c185824f0a0fec0050056005c0fe82718a32456484a41fd800a00ac0fe813505a507f6002802b216e0b4c46b833710a105c65d381fc8277181c2c98890802f489409d82d10c2e0014015801704e205c45c88744890327ac47741718946135c0b88481232905c685a89b900961bec37e94530eb603a428b83a31b120994133802f0c3a05c228bd0b70a2d09c609d8617002e00ac00282d104e22e44a29849d063b484418e4271827610d400b86cd000a00ac8ed88e7216a1bec37e94530c2e26e48178e130cbe199499181c1109a09c407483a30ecf0cdc24e465f8d9a13143428e13216a1bd4a2991db0c46403c13883a30a2f234c1408f3085a310d41684017827610d4002802b09be03141698481026a005c1cd4481a16e04d209dd2250276145c002802b23b6197c3b390b50dea1bf437d848108722d8c6d8932319de147c2d892070f3b0de424e4481800a00ac3b3945304da04d490890b7090212723b3c5170276197c002802b23b61d9c5b181791b624c8c28f85210b6202f490390b706ea12723b3c00500561d9c28b4781a2c209b23b3c26d026a42dc8bd465f800a00ac8ed857704ea4cb428f826d22c2465436690b70cbe382c61e465f89761a148b6413ba44a001401591db0c0e4cb416285770a0a4cbc13a851704da45848ca8085216a514c85b8267027626e49908bab205e36f432f4517a44a1d9c002802b23b61e7421c932d16c619940e085b10a2e147c290928f02c21a04343879f0f4a09c437e83a319de1e023cec0050ec51d9e002802b23b6181c99692250ec504ee06780d101a604ec720465f858a106499c4617886a17e416845f3818a137a208c6990d362a921f8c6990cbe373a1f3c5f909b90e6e6978d511cad0b4e5b0828f9c82052475c4211a7ba01ca0ddc4dd051d00ae3ad839b269a00aa04dc6cd211d00ae002809b05a60e6c1f3885d005606ec5b190e524221b1c21c8b9b1d5a104409a83f1262500ae16983e716c6) (q (ReplayFast.packedGroup 6 0x1ecc21a8f1280ef1d64043825304ba1a5201dcfc916b248b2004c077000e10d49e6800928ca1ec401d825510a500ee0038435279a0024a3287b100ee4ccc22380cb019a12a42568089014a00ec7e48221204a08b409a8528819b10d49e694650f62214a044c73b2122192c12c82968013001c21a9333279a111c04487b10f26178400482911a260dd2044c007086a4f3406581bd21224ccc04481510b760c7205ecd77045902362538e7f028a37f2044c25b075212b4a1987e6810f0a441b58009074901de0038435023a01344d493330077454c2d04039826e35d46b840098eb645143cb822c800f001c0cc8007001201dc21c931d0072148427c851f00761cec1df403b88721d049918db102c20f8201cc009000e01dc21c92ef00da199439d811d0b761dd409183bf010a153c0604009800e06640038009007614842c6808728b600e2043c0070076147c2c684f90a4201dc21c80090b6a11fc046873b01d2043404f809d02ee02e40e6403b80ee4bbc0038009023a07a40e6403981d20732004c0771092001c03b80090872147c27c8521010e00e43a081610276155c0864039810e001c03b8009027210e401d858d09f200e484886c9032e198c50480cd096602f201cc73b0b1a10e466c813b01ba07342aa89fd007209ac410864c8077147c2c684f90a4210e42da822f091602343be873b021a1d3435781a30d1e0224224817b00750236353808c8273002427c80770872001c043813909ca0f9c03481790d92065c25080bd8b7a147c29087590eee40c405e86288273001c2c6850508724c7422984c3058204e416693d282731f0c22740878012001c290858d01d1002603b800725de047400481cd0b7210e4977806d0cca047441c86a7027212140438334801301dc21c92ef00da199439d811d10723ecc10792f521221b24353824704aa15e437f80092045091e7d980071072083c23780770d4e10e4977806d0cca1b2497a84470e7613142a785bb0eb21dd43148705017b0b1c123408788d204ec0438261166202f4135924084c3424413085d885cb2ae455a8a81000229aa160d2ef0a420b94239928f0029098613087f4843b2d844f981491b5507a610e85ba8273111c893412393122f7a043cd45027a34fa03bc077000e021c28f916b0b7903a62ac855f0a524e02043d15300ef001c09c84351072168408e812300b201b47d982f5263a01dc043921110a5021e09c8435000e4c7417a88391f66168403680590246047403b91450b761d643ba82d31b2a153c2ab8333074d01de21a84e508de11cc2238255010e01dc4c491950dfa50a49a589691b662342043c4ad08de0e5423984470b761d64a1488ef010e4d2c4b481e9133a00b41b782ad01d104e61e482c1263e04e21e4c2c11766156400383c909f214843b985750f550b0600383c9033218b427c852102920b042ab83d087930f242dc80068793001c1e4855f0aa60bd47cd852107a30efc09c43c985ea18b41e48139028a051c4c4934d242237ba1e4c00705ea0f241e885570a9e114c1e985050a42148c1df82c520ee27da1e9c0070aae153c09c85bb0eea0efa1e8c2f50582052431642f58332001a172c51f114901de4c4847307a612b4042942900ee0cec2bc86f7109503060608c2684ab12ac1e9400784aa047487782550ab2001c28d426d81be4ada12ac007016210fc09a4177811a282484841599f1e3a040ac8dfe827327dc13681430ab20b02089c7390eb60c9a003c7b30e721d6c0898f9b09f20f940039465051e27ec3da825502ed001e00387b30eb61ce47cd83e50b1a13e42c587990f2e0b6c1d787b51b0a4e043b8942b0272065c8c48dd90962362209cc5370796003c09c8b6113e504e6598869501120a3c228400f955e173456c40078f66044c7cd849105ea51942c684f90a0a1ce43ad83af000e0efc29b82e527022f641e881b70dae12dc5d1800f0272419471c44918b1a1ce43ad879905b60ebc9c08b2c84270ebc3da83bf0ee220e43ad8c790f2a19046ca418595da173c56c4113830a044c24884f90f660ebc3ad8739000e084c2f084070ae9124621a817909221392109c28f09b90616089858d09f21ecc1d787b50eb61ce446083bf0ee2185ca3285e10d9a36149c092692856127c34a90571076061410991c28c2f1ecc39c875b0b1a3e2c1e992cd0c2e4e046ca46178e721d6c3cc93811bb1044e7d984350b42047409188390f660ebc3da875b0e7251942f086cd0ee2044c2408dd88be71c2483741bd837a41ea2e8c5cd1711115634d84548b6f1ce44b7459d8bbe2cba1cac44d0729166635c8e928b270cfc4cc45838e2a358205ac6bd016915de1c2883e8a8f1acc79b41579f863ad40ab8f8e8a5335140a18d788a373f0c0a18eb48a2f16dc0a581471b59129e0a4814d1b6d128e4ae83b7091f16647c444758d3225aa1dfc2d102690cce38283331b29014625e83bf098201443f7443f866e10fa238ce4d1e2d11b61c08c0088c71a2434784c4889f364470c90771d3110ae5158a190002285a0c2c18510760dba204c0390fa63c621e9c0c51f150efe88884bc875f1db43da42db8f661ed43ad87390f2e1db43b8811285a31d7449e41199c224ca4341811885833ef47e38f32851f1c6c9ac428da09a2552145ca7f0dde2942138ce251df20edc7a542558e2e) (ReplayFast.packedGroup 6 0x12861c4872f21f2303a24fcc6b19f50a2627c82890a95040e21087ca8203040c08092c1173d12460f286ad164e3a0c34a448f861a2f4a245c03f17ed121e1838311188d11fe3db8fb888d333ac0208c5885d31b1c39b82e8826f13c409b4451804600841538100889f27245a4444b84f62d720edc651061a0e140ed443f887e2f541868c108893331c6af443f86224f6a1f6d2c325564a9c5a543e58b8a04421e9d2c91fad0f466258ce10082341a1e4c5cb163e1efc4858c148763204c48343af99ae010461d43a9a3322cda1d2cd1918a633a215ec37d05790e563848746857b1c2415e437f89862e740c082f686671d5c14f871325b90cbe60a880f2555002641a8008857b0a8415e8bc6863b1b0447842f78d5e233a15ec45d178a14fc412889284bf2ba456c870904bd0776386924683b743743738d42834f1944392860d0eae1c34188829f183a0bdc5db88e309ea13dc418881b065e0af40ee81db034d0bde386939485eb23243e342e980ca2272031c29d00c50b9e59b82e909dd0a9e35382a685b7139c4e382be85a70c1c69d42298d5e08a424242c78f7e23f495342c189f64852153c3ef0e3651d2152cf771cde150c7bf40658d360192149d2090a5a332a135c65119e509861ec891a84bf2f5c539425d8e124ef4955425986d64afa12ac36b1da1094e86f88ff126d091e2e28cda847b123c78c422d835606d476d422182aa37b210fc21f028237a210fcea70296371a10cc2191b1a38f40a78e368433050409e8e72842f3e440a38e8484271ff4470420f8d52135a0e5c1cb13161f8414941e99e8e418a0f1c6fb0a5d070e5468af906b628a20ded06315a506ee39681a38e5e29ba0ccc6990d3a28b20bdc3ed09b905de52f8af906b22a320bac0c925f505ae59f836317d5055e3288a8a82a3010463340a9952202a457e41398e124a4209bc6b5166a16b2091ca1f14da2954a078ac28233502c52a41138d6a230a086c1e3005903a63df85ac819b0d54544405180a24a22065caf7151a031e4578a76817b027415940a9998a2c02052c72307060a7c5b28fd681470a9428782e6814338cc0a28dbe811302240a381451bd50226738814b1b6d021e0438147027a3a92043ce3b028239c2028c833103a207a01fc30d06222f4201cc5cf254500664c984c080130dfc11e4007807200fc8cf8009000e00e400c871709f21ecca3282db1b0a05d4089403f800e00e400c871709f21d640514019801200e43ac800700321ce48a286cd28ca0ebc3b880cd0742096c4258112803300e4028800900721d640038123019a4d2c2dc400980721d640048007007e153c2ac8557010e00640528717077e02244fd919f0ee21e541d880c3224e1fa2044c7590d56450c04487990142121c22590c91b29029601c803f0aae021c00c854f233e1e641094019807e153c01c8759000e1dd43bb801900721d6401f85570eea021c2a783bf0ee6001c2ac883902460334367822d282a0732043c5e9007f021c0528007007e086470d4087810e1ce4003829101520bda052c087000e02943f980a9800e02a401c803f010e1c5c09c866b0ef1021e01c803f00121ecc8a189fb010d02a601c803f0e2e13e43ac800701471ddc00cc51f003245aa043c9c51f7900660e580a50e7618a43828219003100fe01c8007007e0334028873922b61b3c3d383af027101463d9919e807f001c09180cd00720dac41c87730eee1dd43ac8135007e235c893825e807f146407482d28073001c01f80510b1613e42c687b5017a021c02580a90aae12e4259803901460432054c00700a216342c58087141a070c02580c3026e1ed427c8505001202a45fa8ebd263e028c1bc837507c2059ca2680c68153001c028858d0b16021c15387b50a36454c2de4087817a1ed40548086817b00fc3da9145000e4b543da816b010f00fc3da8009097a15740604051807e001c02894650f62021c06584b9096605442dd80bc8197021c01f805128ca1ec4003800901962fd44c48ebd0da2046411681508233111c10b85c112b62a72065c5bb02ad021e01f805128ca1ec404380a98ab2214a043c03f00a251943d880070012054410f80cb0b760462028c03f0012001c05487b10f2e021c3d887390f320ebc02884bd0aa20582054c007007e451496a803f001202a40b5c55924220732054c4bd0b76157443e40398186012c0c98291007208b2043d2d304b650ca028c71d0f621e5c3ad8050807f001c01f858b0b1a02a404385590f6a214c90880870ab21ed40e64087807e16342c58007010e02a602585192742458c05440878f6a021c46b83370ace42c41d340878f6a021c2de851a81d3157c1934087800e00fc3da858d0012021c10f83790e3a03a2043c08721622714700813f1d7103a607480c0818f149c2ad80c682c342146c0837282a3048c003403f8f6a00fa054d095014602a209cc5192422044a044c6cf20764ca201fc5bb000e002409c85590aae17a40b5803f0f421b3c9949095011100fe2dd8519242200fa09cc5bb000e002409c8739216205ac99481ba82731ec44e28fc282271e64089821c82473f2441c90d30b41033691681930b41032e2e08dff02963e3a044c5c10f1d021e3458681090e122c28f85ba80ef1a6483a403b8e721e8a004c007086a4f34999844700121aac03b94650076))) (q (ReplayFast.packedGroup 6 0x12cc429423d87ea4774191854d22fe142c46982910c360e2c11e40f58646153415a875d0a5614b4908850b05be186c0e2811b25a24b341d5811f0c3a1d7428283f505320b1431680f5008a03443f188610b0e4ce420f84190bd6409c4b44587850e3cac79685871e6920e63fe813490431fcca32828880331b3400c480f8eb61e4c1d18705005e1fbc45c83cb189d1ff63ad87931c051fa64eb8fde893f127c57b47e7857a29c22b0c6f10ac11f860a58e5c880b1d6c202479fa1422ad2380ca3115311b4624693ad0e02299c4e887c283d32a3c4928a788207173c54d40ad820602b40f48acb150e0af436841038f3e18c434f813913f23f745c28102815b02b456f479f95462b7c82e924b14f11a3e338879f0c621a3c34f838f027119c635e86708baf491470785d68fa71e94236813924f21a7c4828a9b14fe20c43de92948f8f1f3457f8aa715c6249c54947b7954a2b8456a84f1088216943df890b249629ea3cfcaa315be1e7c56946318c622a6a3d2caa315be421c55a436394560d8c530479d95462b7c8a08ad28efb2b3c56d8c99153d1c064928cbc8daf165c429426994f2291c1c28269151e059c6058a60839f110415491dd145622fc47d88f3114e428c0e791d90b5518c65538f471531058e0238ace82072a147a38a92815b171c56940478e122dbc47d88950d3231dc0568547048a011c0d4810280c3018457c806115ee16fc3848add1542058c174915511e6428c64c87a515a10ba62e185dd229e2b420b1caf715f6173c7a390871fba41745688ab309ce432c2ed93ad15dd01862df841102c62b8457e8aa50dae0ba40308ad509f21ce42a590a907e619ec89187070e3a298c18881ab15e64eb455b847d291a17347ac40618882172427885a5113a226c43888b1112a209c44388810c622adc030857f259e0fcc3808af28c63225445886cd0c622bcc39b87f306f629ec180c727061a042465583008c631c9c35986510c621dd460e9079031a0fcc5318a2d1842313c42a899285d32a9422085c30bbe177455b847d15aa04445be82e915e51b5e5708aa508822bf458086b50b9e1c8c59c8683120a420c2d487ad071e18242ed8ab708fa04fc43941638efa2b7c54d878115c6058c56585dd0f49058e3848b6f11f2209c47d8895125a24c40b18adb0f3a1fcc1bd8a710e120c3492e81650dad1e7636387370b86177c0328aac8efb1e3c3be879c82c7526417381628efb1c245b788f3214623e444387b70efa1f1c3d28a988f8f1724278872716fa169454a843b189e2454534477d8bbe17743be47b789de1e943db47c394d64eb453a47bb870e224a3dbc70916de23cc8518c99088223e441387b70e122dbc47990a3193223e4413814f0292050c3dd86f1112629ba3dbc5a90b4a1bac3788a6f061a0e1c07644ef8b86177c2ee84ee8f3b1414551879d0f3e2b4c3d2c739215219ec38d91228f3f17248a0914d0f7e1c4447e8a61117e4824515479d929225142e185f10bbe177455a8ad3099245047dc8f9f113a107444a90f7050e14223c7c7ad0ef218223c0cadf0e1232c4538477d952a2df454c44ef8e122dbc47990a311f621c4220914f0b5213bc55547798b860ea43848b6f11f623cc43890a31f9e2ce45538441229e16a456b85db157213be35b84c9027e126a1d4caa304e62bfa0d5c3a90ee9058e3848b6f11f222043a886b30ca231dc0568547166e13bc0d5816285cf1c245b788f911021d44359865105ce02b23bac7250cbd006e00d89dc8ec7173c03b474f8e1228e23a2c5c70e57417494546fb94fe249453446d794b2482451146d194e2171c53746bd8d1e2b5c2e48ae28d1f173c2ea8aca8d072b845528c2515a91a0684688d28ce32c045538ad715c645348a087110f7e299447e9209117e28ba337c7ad0c1119ae53680011505198e63d8cfa8cbf1acc59d465380062b1a325c0031589190656481d983b229f2313cb01154e25e455c4623861a2bda30bc38314cd068e830878d034515d649b88f31f9e15d22f4c1cd0a320cd22ecc2190286363471b45c5a0da4b3a2e0cb6f0e1e1c24562421f8b82053c10f45c1843e050c0a68dc08b431e0c63d8ac5150629b43dc8ac68b1b1b0c82f909d16a515e63878b028aeb0e3c654456f8d6a1b04559455b80062b2209bc5c7026d146e2d7855a886b0dac28d442f886a10ba052c351014908261a9820884e7417461a90b283e309cc313415582aa07c22b3c56713cd14f639a853c8acf19c433745618e622d5a2adc6a71361155e38a8da68a9f174c508453f81a2505a29bc38914d914a66788ccd19ee080c67445278cf60b82291c5d910a5148614a85328a374afc3cc92bc845b08b45d2450f829605046e540bf8d2a176405f44f5828e050471940a1814204fc09e8dae89cb3f24204441f8832107c295856089bf4f8c0cf4007800e001226bc06f040912c614a84b089832c5c82c44b78e464e743a5442f89f210a4217856f0dea19f2258c3ef0e3614d2209c20b01f90ff60bc84de878b0f14209885b07f912b661183e308931c8c397844889531d7446644a796222bda247c6f50dee15ca245cbbb0502348a243c487091e2ff2224c72b18c90f8e21f8c23089200fe245803f07c5107e25484a71f6e107c7cc44a9884212a2080d0a9020112a620d84231f41129e20e84251f39) (q (ReplayFast.packedGroup 6 0xb1438784eb04d22394895911d11c61a5c44d88a10f7e215c86f88fd252a0cbc687801115090ba62ef85a10c1101fe0e780190b5e01fc3c185af05d217c4325870900060ea21e8c699079b17344b643a995522b0c2e686990b8244ac47d84e709e221c455d82f90a96234c1f985d085d316bc30485c30bba0ba44728885073a25b434c83f485d318242ee8aa915762df444d87bf104e23f445f8a6d143e4974174407f8d9a177c84786090f06192c63d870914da287c03f8ac2873b2aac55a92a914d50cbe5698cb5151d09a63878268858b2aa455d8a830702110c2788355025a14e4336900684d32a0455588d914d5073e00c82690cde16bc0e78ac684d300641628269065e19ba19ecad11ee22aaa197c4eb0b863f7458788e515a624142ed879e84d316bc1348a83170a284a134c5af04d2170c5628f471576176c554832f06c20d7c50f82e9823e2952162c0190b5e156c3048ac90b8623944428aff15f60b1434c88f312da428c55c8d330bb6049c56b857d13ea141a173cb6f15f50b162e08afa855f19ac562426995922b1456187230e123d1c34c8b6f15763fc447c88f315523f3c939906115820bb453641cf95fa13ac58085c315f22ce44838905110e420c58f8d33156e176c56a857d12b1058e1e88c94815b188c53b407f861a063a030c5cf2196313469a40198b7e02b43ad806107b214b428e852b0032177439c88c11042152c854829b06f60fcc082934f00fe058c5528ae115fa2be453d84410822224c4148869116211643ba847d275a2bca0b1c0f502c603d42ee854b07e61c243b088fb11f221a44588827039e1dd444987c3123629a20b1cadf151e006e1aa801a80ff04141bd829b0e72177419182f902ce0cfc51a8319021e48b403f8af9208e0a045d4407f8bba152c1f9873901ea01fc384876111f623e443888b1104e073c3ba816315b629c40318a58839f224c53b41638eea17443dd87c280ff09a457b401980c214ac28e80ad003201fc2f883d9026a05745528ae115aa2a449228af9088217242d5841118260e04753889d11422adc43490df08be4a24048880f14c505760ae816195962b4c54290d70ec905760ae8adf0fce2a1a0aec4f10b9205745518a7f0e121174534415da29a453c3739005151d01fe1ec86090bbe01fc5528ae115aa2a449228ab70b4e2274434891b15f101fe09a83d901ea01fc57b8aa105d22b7203fc5c307520f8c35b840509920e7409f8eae80330184295851d0a0a02b40b085f1003246f403f8163154a2b8456a8afd15f22adc23e8af3087a0f9203fc6c705cd00663ad86cd02ba109c1e5840d0e6e1fcc80b81671a260dec41c8d85055e0ac4070833d11a600644c989a1015621fc309829116f2063403f8b13080101fe14882c5048623ec47c880d104e092403f8a7715a2497452f407f83ee01fc2e48b0c82bb1b3462784bd087602ac173816315c22b5457e8af914f62bcc27885c90212076c1c38c3302b9058e07a816315ee2b44550878b15b9058e0e7892b1532058c56942e78e6e405c322864d1a2649320e7c1cf0e122dbc47990a30efa0b9c5388c9914d1073e56f8aa315e20fb430686b3079a073a0b0c0610a56147405683d90c12177c8de816107e90fb656f8af114f2298430687110a79058630485df02c22a945708ad5156e246c8218b7c82c3104430485df0b860ea41f1816107da101654d874f15450fb635b814b07390f8e5658a9909de2b4a0b0c75b07c61e6c20281670e0a0c640b080e10bd212721f1d0e51f063e241fb84c9153d0ea62ef8aad156a13bc54a439d887a246c264886310d6126a056c0ad0b7d03d634c869f154102b6030851d01ea02b41ce8ff916fe07a437d823f06c61c24843915505ca23cc7e786d0873f42cc48287bd16de1c241d48ade873b170c2ed839d0fa62b8457e8a91156e1c8c2eb439d8b861f1c58040ad81ea3fe40568aa515c22b5457e8a910b8e13c41c1912d09c249e21c9c2730e550b4613983ec847f2a1c4928a7082730e4c1ce40f581ea04e433740ed87120c34220924b1a62241c4828827210644b437880ec847b173c11f41398a0a170c11e853b0bb60b441b1813912a225345708afd156e29ec931839f120e276441388810dca1bc4186919726220bf41a1c425068504e62e1823d05a20d8c2ed87a5071e1e2409c89050d3e48dc3de900b25560d7c52842d195c62c043bc8afa847b08f43db823d03760f8c168890521650fb63a28ad081eb03d4337407780ee166c94543e395ba2bdc57c8f4715a10d8e391872f14f10d0e0d687ca85a31ef4841879d246618c2162d23707da49941b1423f8f022b7207ac06101ea1064162852b0a3a0c642ed85f1024e1d7429683e30e0a0b440738343256a214c2b490ef09ca08fc8e584ad1e9a052c6f142c58b860b141fa441980c203d4093875d0a561474296833f0e0a0f8e39085f10b8614141fa82c50a76176c2b583e306323d747b08e211cd2108429f42c5847a1ad4341878f0f0108fe30d86a916ed08f656b8b01154e2b8c8a78afe81eb17c403080f50a5a14ac2f883230a9a14740b3823d07ea08fc19d91dd0eba0b1408d8bff09450b1628e8167064615342f8875d0a5a0b8430e82c50bb615ac42983aba2c61022162c5eb0b2e148a11fc75d0c361fa4309863505c208fc254811b0bd6) (ReplayFast.packedGroup 6 0x4603080110256046608c8a870b622af46288ade823316cc2d88119152e29fc5348041154504662d985b10232057400588090e7e226c450882721be0e0409687a9120205844b18a4d1282295a0b0c381025a285c4a08a2082bb1ea45338901150a17247ed889b110e4aa4547411995060e0409687a912022aec0ae85c912c60462095c061025600420aeca9714aa29b455d84f10b924974415912c825709843d4823f02c20a440958add14b229c458682c4825716cc3d485b102ba08fc130829103ea05840e7812b04f6294453482c5860e1b72130c7a90b66236c95690b70eee412c2ef8d4908f504ae2d985b10f5208fc0b0815d039e09841ae81f505220c649f5827b07161a8c7768d471dde48444a7812b1752226c2e185df0bba221c1ce42618f52297c52682610d021cdc5308a5d0e16491a130c6a308821d542bb8a5d12c2235452941cf8f5208fc50a8a291436285c389829d060e073c0fa8681288642dc39b8a2b0bbe289c3288984839f0e1c275875516f6289c4b088d5143905763d4823f02c22b0c54b8abd14aa29b434d84410eaa0e1c183815d074226d446d415d943e29b452a81f50d7215dc56087370d8e2f3c562864f0e1a527208cca97143e110491a91fe82271cfc5174103a3a228aa076d04b27c641fa008c0610b6616c4008813501da11b408185f102262a1c56f86d514e1044e23685cf022604b40e7411394fe2a0c1748a8e820701842d885b3026a040c54d8add150e2af422a8a2312c629644ea8ade8207040c5618aa1151a002c39f8a5f12c628a2081c5cf195224148418103025a044c75c8d331abe2aec2ed8aa8820729fc7ed8a8281db16cc2d88a93154e2b8c564855b00161cfc3fc401180c216cc2d882c50ed617c43b785fd0ab61dcc008810315422a5c54d8aa3071e32a427587230e1624142b3908305360bc46994011871e04640768add157a2b7c39193c91212241c43488571102047c0088a59159630740ae864f155a09848b540ed871e173c1768441195224148418fdb0b4a2b1437580ed14d904661c7811915ba2af45118adf0d360a1439193c904222424483864f0ca2225442b888100222b6c60d8b6682330e3c2e782ed0882046465482a9120a420c2d482f1824e47d2162c0610b6608fc0b082c505e22a8450d8a51281e29a2178c5b1047e05841788add14462964a078a7086173f449e442f1871e173c08c82ed95862bdc174c7230d61046635a8ca9120a420c7ed8ac514aa287c08c82e786220a1426542c580c216c40b08ac904d3076457f423f86d604a20b0c369200105765cb81e50eb212f4819934d102e0d2c049849082531ab44be407f95e629ec0ed8af880c304a4162801900c217f42f7813b02ba19ec8ed890126f6045408b816100fe01bc036871f004219942d7846f017244f4173904f0ba607f20aec4d1228a05840ae8ae11522491411f41fd94d62234540412980c200642f785fd216e0c8c51a82c523b604ec33d82ed03fa1ce413485af08de136417382e902521594205816700520c64087922d224a17345598a6b03b62ac2094c73923b643b42a5806d0dee199409442e7958a2b7c55a85cd234d09a638f82690b7d07f62f785fd26f60454037806d245a103c33281a1224a0b9c0fe82e885db476c85b8323146a04ec26a914526f6045408b806d245a00a433281a1224a103417382e90b922b4456781db14dd0ba656d8add14e22d5457042e795ee2bc4140861e858b0b1409a42d195a629bc55d8041150905860b08ad4858b00642fe85ef00c242dc07a859721de464427f922d0ecd09fe27c854a84d319ec08a810f085e463211fc5c91d71088e21b83fc80c3088c0308ae0847b4654060422380c22b743c08ae2827351c46218a6e81eb05c40604077818a4582030c0771602006403085af09a22b1c55b83c915f9018600c8af90d6a04e429d85ef0bfa131c2df8aa5082214142208061156e172c57e8b3912122414434908301ea1f5a030caf90d6a131c0ca8af315fa194436c88c51f9e018209ccad50d06305c2688ab681eb43ec7e085a909ee10740939417027619ec7164077803201dc2d784d108ca11cc13f856f01ea4a8c2e58ab50e463eac09c8a8081eb2b0c7b88aa880ef01dc00c85ef098e16fc07a84f904463fc411e8a9515662ad42a3870919621f0a11ec5bf032a08f42248393073e2a82111c4c7154e2bec1118ab9047e2bfc39d87090c4e0b9c52588fb0d9617340324223898e065411f4077803201dc2df84d104460b142b7826907660cf2162cac915f60c2c55c4077803216bc16280f50d7a0b44550870114d201dc35a8575027a1b9c1dd84a0858b131c56b84f1154e110435e86710b4a0f645e4889c82731d745548ab3156a29ac38785c116a223e409c82ed03d62ac4365869484ff2b2455c83d115f509a65548b0f155508fe5538afb15fe151c57a41cf874e3a9a03fc067018a04540604019803216bc03f8ae1157a073c3c180030c12177456585c314e22b7c954888b04fd073e2d78abd15c608fc0e788f31f9e0e3c850909311ea2ab456d8b8b1595073e45f928514460d7c08f8a5880ff00642d781cf0f0601fc56386530c12177c55b82f11136221c3c186530c12177456a8ac714f60cc457e407f803216bc0e7807f0b4200642d781cf00fe0ba430485c30bba))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba40618d4f0f262b9c015934f14b60c449d8899f15124294469810f050248b45d440c381e6282c12c80c3025242ac14882708187087c0798a0b15d22bb40c2838f04e23d2c061831104420da452d40f381e604a475383b51d3d04a656c800f0b92519456640f395da0e3c0c28ea681bb19ec979857281af0da4094836928361ab48ee900b2242164a069c3270abe4892052c7230149026635a838301e641e204ac6f503c501ee12080f080f3016402d831e80632a6c0968a7e804312948de400d81a600846a68e5902923ccc06e8f031e5601e44ae8d5b1ab2035c6c89211256a3c3c06780d91c3200c40d680951e6a03c43ef807b08ae3c8430d800c8063008406e8d4d1cb205247998f31256a036470c80cf12ba484478793e3026a035c6c880d300623c0c7958079008a42f499c87df0a0a243c15a835d0576240c75f8453038a062c11f85be801b3c3c6c88ebf03f60aec0064095835a3cd47878e1901a236446ad8d59040203bc3ef807b03663afc0fd800c80f71f5442f8099099a133c04a81f90d6e01ec65d41b388ae186c79041ad836606b41168ebe84033c3c70c82bb1d7e080479a81ad045b2f0c76d42019e1e386415d8ebf056a4b8430d8bf281af00841f68d4c81a7008406e843112b900c66ae8031269a364203cc421082a106c7968f231e4212d42aa91bc80430084799814d0286053c6ee8e991e32037c8c780850ece04c2010c4051e5a035c29d85691e4619ec70c8033082e012402680210f9601e413e80428043035c2b1856b01a63a640108d5d04ca3bf411681b904023cd430c810f0e0a01bc1618409067e1854425427d80223cc2132c021231d034e20280d70ad23c8c2b5853b004204fc0a08ddd1e32463c77e840b07fa04fc6ee8f2d082e3cc406980eb282e09f45f982651e55102e77e81a5045a06e41008169033e099c79a8639235509f6019841700921f1403c87df06221b4a132c4ab0bde09f206bc117004310140148021019e035c06f8e99027e05046ee8f19081612e425584b51e563c8c024840d26f6045470c8f2d1aba01bc03380b704ce099411694350a0a4d045f9440d9e5a108406b8e19019e14ec2ed8f63282d102e06f8e99027e377406b8e19019e00842028f2d009a02e403380c51e56108408a853b282e3cc428280111f35101615b811d1e66050c8778e9887fb19ec70c43ed9aba4d321ddc3bb18110f9636490910d2a422c3fa42ed8d420bb2178c73505e10f8e1ae824314c5006600c860a81c7124c6d4850d01c5080e5458c8d191e080c63f43df8d9e1e821e9c5dd06a50f4635f819120a50f268a285df000a0d4e0088604865b13e438b88c081e71154079432b9fea04b41c0832b164100261aa81d7088a1b8c373832d00110b6e34e8285100a22541e442d7874227a49564209825a18bc3dd41b1853e0d441c186b5060e0b5c09e84a081e71ad434e835303a6082414291ff127e0f0436f81b1084603ca052c0a50af60a7c1a886e9103a1c3418882db0de50efe1c3806287531c243918b0285e7004430142e795e229d40208ac0844f1944702421382a629020f3c4f10b922c820a9ca3f272228d452281378d32006a081d1510b62040c1a783fa820716243d485b1026e049c35e83e30af6079c3d782f302062b5c57f8afb15c628bc53282851fae0c4447088ed11063fbc85c81530781040e081821315ba0b9c56f421382564744483888711023f5c52b84f112b1040e5158a1507a6040a0f3c12707c615ec0f38213075211b48308907110204b45478fd7149e11dc1df8a1884272bec46e8a8c826f16242d885f50f521af409b81351d65079e56e8ae315be0f4454341378af616242d885ff0f521ebc0f386ab2112292409b8afb15ee297c2b7838f0e1a0c4425b41378d7a0f8c09b821315c504de35a82270f0a241c44083df1fae2b7c09b8ad287bf296452b8137888604da0f3c7af0db61af40f38add15c62b7c51182e794b20e3c35a82e683cf0f8c1ef8afb15a22bdc0f38a5e87c706ec5198ad687bf084c35a8785120e22041ef8441026e2b4c7eb8a5684272b5c57f8a6509e2084c7eb91870b59089e2b78ab3156a28745298227071e0b9a1efca511fae2a8a1e8c6b5014a0e0c52c93c908ee0fec4848a23069e201444a869d050a074c1e4c93f02e6160a1dfc2f307f60d3c24a8a66842710ec2209167154d079e1098fd6821b079c08643bb8a8a150c7ab43af843246b410f43a987be2a4a1cec5ed002108f6008839d047a00144e593210bda489453b8af7061a0eba1cec011047a17b42bd9225073e0ea41ce43af9ece0524734423d802217b42d7851f075e48941dd90b70276030411e8ebd22f64b34218945287771d7c34743af802217b491283ae876706fc63443af826a04ea11ec23d02750ea61d48ad70212511457143a999620ea43878aba873b29f4536870f16de04ec47981271f9e1d8c1ce43a98d6a32c437289be873f2bec5688ac3161e2b721cecc4318950e4e7c881491ced086610c814f0bb10cf693383be8663317c6968041194d0cbe38e941e85e30a741af866885db0d844b542e999da328c57b804118b50b161d78c8283eb173c7ed87bf121632a206acb0d01a9073e5618ac514da076c560416194c21b54526415d8c9e19447ca412b95ee28ac53c940f14c101864e48b07089d) (ReplayFast.packedGroup 6 0x334425b42c78d761b04560926915510aee2c48ac50af60e3c9e4890711020aec53642c3a6aa287a15dcac50e463f5c52a8513055e1c24159c2a7158d00562038014855b1a3434380c511dd0a9e1b486db0547400414dc5f1053317f42fd827c852b01cc993401d803a0e72149c01d06a5006600e8018851b00741bf4283803a0f2213ec01d05e509ee00e83d2821b0074086423d803a08f2008c01d002109c600e84b084cb007429040bd803a02f2131c01d0565097600e8b1c84b300745014253803a0bda116c01d0a35088600e83ea839b00743764131803a26b207fc01d1355028600e83d480f300744ca4073803a264202ec01d052900b600e802c80b7007403940598eb61ce451d85ba80af2b4c1868a6e809f49c4a10404d849e40aa00bc6b5002d012e7e08ed31f5d00ae1aa870905020fc200fd351118a0a8a00ec04f12a6007400f86ad12fa007c48f801d009e254c3ac805700b6250c4a5802b04260a5c0ed893b1e0e0a343d9849127e616cc1fd402b923e252c1868079003a013c4a9804b009a08843d983fb0be2057a00fc91f00ba25543978911003a04c41bd805900b6250c142869d281e084448c864f063e1c74027895300b2007c01580ff07f61a94296862080bb247c02c804b009a016c4a5831f061a144402d8059063e007402b829909390076098801f003a40544a5804d00960874098805d12aa1e640e6405d809e254c02e83692099017602c80570096013402d805d122e0c8418880a0833b0e247a44131809601348908d94809f015c00f801d0096013402d804f12aa250c116838f195224143de9317123206746ca813123ba244414c82850a2d067602783a72242250c116804f12aa0e3c65489050f7a4c5c48c80570096013402d900b12220a64142819c845b013c4aa85cf1265013e4a1894b1e0e24ec027821303b6247a027c94b0e123c1c49d86511f962444359804f00961b3c0f08b9304ee09e41d0826b06aa248a110c04f00961b3c6e2801f003a012c02681311b2a1e6410e41978e36485a059c7a923b500561109269087242440e0873b0d920b3c1168197023a01cc00a84bd0166251a00ac22d032e047493492ef2122070400a84630e36034a116d26909f24bbc27c85010dee49a4848873b0d920b3c11684bb24e610cc342899302d218a2120c72904b908b637f86f721221b244ed84470d4e131434a826307c9088693484392122070439d86c9059e06548af8591140601cc25d84bd08661a14059894710ce1bdc3144155815e05520efc30d03bd08363d49070840322fc57e41fb84f628a20fcc44b176907b6140821283c72884569867f150907461aa8a66838b074c1ad8253065106ce3998281105e0f44828866d05e906b698b806311f106163538bcc82ab30dc14186b7087a132424d4129858e3262074c44306aa04b4195838111e6237c6e788370dca03a2093c571091e13e43fb91b081e73a840a18f6681bb04ac57f402fa53a3aaa007c02f1512037452d829f133e003c1c08acd15b2282c2e4846081bb00bc0038963144a003c5448acd14e60424150910d1066209c3dd8ae8805f00bc576800f159a001c539838702120b5c003823f144a084c13d80c385220032017c007005e2a748a18f9a805f003c56c87830bce001c007844115d22b342e491d1120a420c8e7813d14e60c349d5400f800e003c576838f1f36450c54e8ad9030a1104574872323a234c448381271416209c9588a5b14e604f45c3400f9f36001c8a29143065a0a6c38b873915b22abc0038ae713f6137435b800f0d0204d45058eae801f001c1c580af245221b443a88310f82496c77b8a89195e2892003cad91f361c5c3d98ae7001e1dcc003802f0b8604a42e48793159a13e47719216805f2ba43d98f9b15ce003c3b9802f14b60c443868007069e1c5c0798ad90eb2030c14d86fd214e03ac33d9037057e460440c881d09ea0cac4228a8907820dac1428a2481872ba43d98ae7001e00bc52d8311069e03cc56c80c314160dac31e8a25042621e40e8838b0d720f0416d884681873e6c1968acd15ce2ba4061836b0c7a0a4410988791d2e0e2c9f08e8c818713c43938a5b0e1a2a241b78381053e1bbc7448a41239e1b3c21d87c8805f0db41b48a250ff62a22007c7b315ce3e6c0798ad912721d640aa8a0b005e170c00781290b920fec3668793159a1dbc19684f901861b1415687ef074625cc06e8695080607b417140c395d2296c18c80c282ab1ecc5738f9b15d203cc49c89a309e629cc10981db15ca1cdc0b38a5b0632030c21a93e102a900be9c48a9d0d36110449c8a8907020fec2d4889d114221a444a90df251247fc52d8a25052606249aa92090536193c1ec852d07d243a4967845f05c629045578091005d03ce9f18135024e2b645748f9b0e2e1ecc0d680f3069e0da41b587710672296c1968acd054e2a7422091cf1136204c53941ad95b204a42e487fd09f22b32079cf9b27122a743d98ae70e2e2ba49f1813512721d640798a250d5a035c0f28b770b260c6428a8a73068a0e1c1588f4b179651543ca820c81e72b6422081270b520a1434d93e312721d6444e8895183609145578ae50e6e039c97c86a51341030e7cd87170d4a1dec061938901e608746a7879725a60c4420083bd276103ce3ac8f9b0cf61c5c352877b2712)) (q (ReplayFast.packedGroup 6 0x4ae2648ab708a627ec17980dd803e287204cc8f31f9e00d635a946328e229c200cc0190d6a0e3c01a88411f9e068a01ac019013200d456a8d6f027100d61c7872d006a503c0dc812b01b906e604c801f15f900d604c8257003e29ec1c786b50f1a24143de89091162201434e82850e5a175400b842306c24c5c1e0803503720c54416887b0cba42f2095c3610af103761c786b50f1a242440282570d3a0a1439685d5002e108c00f836116060f0401a86e50dce06e406e891d078d03763c68907104e1cb44df830321ed026600f838f0d6a00640dd905f121222544a48805120a20c404c8a8f03e61e0c153812a8033006412b864f003e037455a926915e103761088909112a24347f789050f7a20c44588805003e07cc3c1863301322a3c06e82a70401006600f828503e61ad43c190a1121222548668509098e096c06e8aa315d21c7400c83692205006600f87830f5a073c15d801884b7007c35a8a8f0cb629e212bc69d050a0dc44628fcf042351c400f8a78840f003c575401f8d3a0a143918207003e08441c4838d060e084a103c257040e0d3c1a99000840f125412b864f0e461a7414286b520ae05cc12d861720be2424402820703a6299a12dc257050a1e0c12d82a705b60e3c185435384ae1e0c19987b284b70d3c12b800f06660d3c80082578ca2193c14281f30f061eb4061800d06ba0d4c1c4830d0e922ffc7a6834f06c20f8c12b825b15e60b7c5c793711a350d760f98801092a185c1d48a7a86a70a143c187ad001a07cc1ae835307c60de486182db1e850d761bd8a7b06c20ea21a9c1f30f061eb4061944f069e29ec1c783a8860f0eb453d8a670d3a0a14391821106f639ac34e82850e460dc44648881183a2932168c7a90536156c7fc82a715fe2994188871715f61ebc517828506ba1a9453e8813108a2d0a0f1cd83028a35fa0eec51314f906f6568818f83c606f45428ad503ba063c53741e3959a2b440de8ad714de0b4401b81e285af1c341c18311125d0a765668ad104720a7456b87a905022b4c006829112c6295c377823f15090a7656882d722a22b4414e82d785362b4c140838d279224341fd8fef069e266c537429d95762b4411c8281071a0034148922d06a6295c537858d0376430414e8307120e35b44bb8aca841b1e0c569805706d6083456641dd8d3227720c7cff5221a2884569805795aa2b5c38481dd11f2209c440818f150a29bc02b931105420df43948b370c9e0bf45b88ace831f2b540ee88f911021c245378057166e2b3c08f873714ae0b4c109818f0d01077634c93172842295c1aa811f1509063e3da818f15aa0b5c5108ad30f520e842d190e514ae2b3c0ee8a6e831f0b5c5108ad30e1229bc02b818e85af2b4c16b8ad506db0db456b835314ae0d7c1d4838914dd0db638483a123ba295c98b831111f2220459b8acf077e29ba16bc36b05ad0d4e08f81bc824f049c9e08196868b17243f642f585ea2d7a1a1ca15062228aa17ad2250cf64caa158c4fd05621c1216dc1df14f2077c1888a4c855f2b0c091c12306d60abc1fd878320021ea416d85b8855f048c157836b05ea0cce14d83fa85eb08fc09142af82461ab41b5877f055e16e2091c123157e1ea450f919f04c2030a157c453055d048e5648123054f0da415387ea82af0bd400841198232055c196800719590cb63af81570f6a04620abc119065a0ce43d4833302ae3274661812919490cce08c87a9066632da19cc5dd05320c9a199c11902ae48ea180c38702121eec378830082af0464196870902ae0a641938a8517d22a1a0abc70902321b3c2e187910bbe17741998c9b22aa32040ab88fa8667170c8a78a86865b1e0c08c800315050cae0d688f9137a2a2a08cc32b233e0464544432b951e2a44543878b06560cb40078cac86570cac196d44315090cae574869f0d9e1c245428739228a456c3d085c306f6270c4e08c2b194220440218c8522aa1ca489588f90de2209c44082fd26220d0c2894329a37a2c12193c4f90b121ce42ee8ee3032d0c8665b8c31061a327c0848bed06321c3429e8d3d063f19ec912897f1179055e34d889500ca055c96740c3850a030a17bc3f311950bd608192c082034f0408042f392c60a6c23b42e38622301211ac351066502460488234855f0abc54b82db95922afc2d987a9233d0abe55f8a97055e16cc3558a491aae048a16bd0010536355a167c3a1070e3d32163c0c50901007e35a801e858711dc4b182b385361eca135c35f24ba447c7ec4245a3ba3a2a0d5c6990e1215fc1fb88ad20a206ac3de88c91b9e0ee412240d78e3a035a0e7cafd0e1e2bdc6588a7882a716241598ac90bba2b142bd81cf15060b0c560815322b629b43d48bc7158d054e561815305021bbc52a826b158e1ea44b180c284d71acc1aa826a858702cc5638bc714d9073e2c48ac505662b2456187390bba15ec17c8153039e193c3288ac101661fcc3228ac70aa229b40b38a5506f606b20e7cac3158a29b40e7830d01661b845638c6111d10ace2c48ac50af61c8c29b82c3055e0acc4708fcf20be424c3c48ac10b861b0400a8aa885671c8c7eb839505662952161c5890a6e2b14391857b0c9e0b1c82f82cf1212241c482890d158e201444a888110623fbc7eb8a55054e2a0c561892901320b0a167c589158a1c2432782c70af6) (q (ReplayFast.packedGroup 6 0x2d457f80910e121f445648a2f01ba193c9aa81d8816b1adc34d908715be1c24391813900c6335452c811f150d005e5808ae10d361adc57e87230b96005c6388909112a241c413843d10e2125c1f986d90ca22bcc36c864f00320a04516821314f64d5432483891016298a048c02b15fe1c2401b86b702561a6c02392cf00cb2324440931114f9011e57f87090fa228bc327871b0d524d54532931706be23e44098a7c8057011c0558afd0056170c01b812b016a084c06b8ad300ca21b4841809080cb1b3c2e1843d0d6e125c1fb8af10e6e019205ac0b515a6035e2ee8ae8816b1d442e1843d0d6e1a6c05a8af10ce60fdc24b886f10d641444628d6304761b7a05ac5c30e6e1b1c032c065113a02468a08ade808f00ac05580370256011c10980910b8610f405a8af302222b542ee8206816b1b3c2e1873700ca20a444482070bba062456a4091825600dc04886cf0e12170c01b812b0bca151c5b7873915ca019447d40918b8610f435b869b0bba48cc47d88f310e2225485184970db20fcc32786510c8a2b3c64c8ada808f00ac2e18155006d00ae055802b192e024401580d715d214ec2828207126a011c5724091805602ac01b843d0256024464b8acd0ba60444572409180562ba202bc2510212174c1fb85608057035c28280ab006e04ac015805715fa1c9404883f307ee2b540a9827e80af04ac01b80ab01ae00ac315850500ae02d4569873902a613e42b9867b0e360a2205ac43d0d6e174c39883f7016a125c3278a7910de21ac1c38109104e231494d89d314c24d5451540578f061adc34d86510e4a1c2404892cf07e60fdc4648881072a15ec3e8827f00ae2882048c69b0ca2197c45492ce80571adc015809115e22bcc38487d1144e1c244bc821305f20e841b691dd14ea09ac52e40918e6e1b1c3f98d1306f6084c057843d0d6e0a0461b88c5100e21ac12491bf093100ae21e869b01c600ac10986cf01221cdc8ed8339037a174c03288291112227447d834503120d540ab418995fa0c0453d41579fb22b7a048caf115e629d43848d0880571adc0488af100562bca048c75b0e6e1b1c3f9837b0502075c3ab843d0d6e1a6c2848599118e231441a88650636201c1ff824b069e27bc400818d0d5248240c4864d07b20f2c490845b021a0242071ca91151e046438489790425035e05581bb01ad037634d85c51731035e06b80ab15fa035c01b80dd173223cc8518f2f15bd037656280d79f36038c2e1812b006e02ac06e80d70e6e1b1c032889d11f63cbc5cc8ae081c704ac01b80ab01ba1e0c68f80d7815604ac01b845301ba1c2c06b8b990a8e23cc56d90a307b6199c4bc8acf2886084a06bc0ab08a604ac06b8af31f7619441118fc481bb2b1c384854722aa2b0447d87370d8e01942e187f312f2084c53687b907420cb206bc7830ca5030e00c8a2a815702ac00782a307f502ae38a80370256114c06b877301ba003c00e80c315be02ac57f85cb1f7902ae2d88ac515be007421e86b70d3602cc2e6911d113a21a443887d70936125c1ec80ab07e61d0c2ab80e305b2055a06ec0d708a6003c06180d7001e00742d88773006e04ac06e8fbd0372173455e41b98ee60d3c05981b9000a11fc2be81bd053a42dc10941b98ee6510c1098281001a524414840dd8b6200dc21e86b7025600747de80dd0e1606e419288e9002215ec0ee41b9887a1adc01a83251211037655e85cb1591035e3af820701ae03743c1801914560b0c12a8a6103472a3c0d88a7881af0d3c01b86b702561a6c06b832301ba1e0c01a80011212241c44a881d0a121b641438657123a068c1618a4d035b1c8c3868311053e27544e69065057d068e00c842a81af035c06ec2d1233d035e1a78783003200d448386a501ae28641b48a151026285a06bc6a505860954527881314cd030e1f3801080c7288c00c8ae2806f2ad401b82e5006e2ae406e8037035a2adc229836b0d5a2ae41618a530346353a01bc1ad156e04ac34d8453006e29ac06180d714a60c640dc837b0742084c32a81db1192018c55841b986d61e0c5c682d109ba2f9a061c1ad156e00dc3528aaf0f060b4451e80c2806f06b455b8aaf150229ac0fe867f006e28720d6c69b156a1c240dc81cf157206b433a86b90456084c39b8d1314d62a041aa9408835b06b40958ab50e121a6c36c88c911024c4453541ad82562ad438487d1143a1a6c0e78ab90372193c32893551562294c3f9837b035a29aa0e7c7090d6a1c8c00c80350272335450e890914a62a041b381e5132d06ee22985be8373170c0958aad04e62ae40dc8aab0bba2aba0dcd141229a22743df871110d223f4529885907b2482445f8a1c825706e42648aad099223ec458812b155623cc8518c98825713240dd8ab902561d7c22989fb098e17740e782010532000c1938aa88403177430091db0b7e2ac427c854b07e61dd455a41cf88a627ec26481bb15721774095857b02a62ad463b800323b62ac20ddc099037304ac2649233156904e604c93168257132455a84c9156e114c4fd812b14a604e40d1c723003200d450e8907103a220460e864f0e2a4d0c0b9881f150232bc14d82548273132422989fb05a22ae40618037047e07f2061ca1d018640048cf826106dd04ae2648ab708a627ec09582d11572258c50e82850186168c08c87ff14d5) (ReplayFast.packedGroup 6 0xa6c0028a5917de00aa00ac0130f06000c0484013949a298452c8013149e0e44150800914ae042427885c90411004e52f878300250026048801514be005c52880450012298c2d9919e8013297c02294430426005452c8a530f061a640048013149d011600a87830122177414d800314aa054c0934015808a296400a8a5114c6297c34d91450f06006c52793a704261ae41408a61017e17ca022c007228900568a28007088e2964a32837b228a178453180150136293c09680ef008a0242077ca15113e01f452a409b8bc25194223801514ba298c04d93a704860de407f829104262934a0d819128d502fe532875b14c2193c3288a5d0d8e1cdc3238645031a02fc1098a4d01de1ca40ef8a4f008219fc150837d14aa285417e915316322094528843b2106005c203818f068a296205fc64f14ca29843288a5d0e6e1b1c05f864681df193c5328a610ca2297432287370d8e0e8468980ef179e1ed463d837905360be474a85f514aa0ca48bf40ef94ca29843288a5d0e6e344c0f5864f0c8a1b1c3ae887f095e005c5289153039a31ec52a40bf85b62934530823910ce415c5318c7b0e1211e452a8e1b1429004e5308a650eba02fc327865114ba4394363873723b6191c32283a10d02219c18c810b02fa386c16d828103ca1aa4009800d0c2215a468d40bf94ca1d7452680ef14ba4394363873723b60e84340831903be042c14081e50d52003405f922d1a360adc08a827b14b503be5328a4d0632077c07782cf0425050e552801715f1050632693e50c8d04e6141809082170a4407f800c803f2a8c5508a1b003e2a9a07fc21303da07ea074c5cd01d103c60fb81f881df0e140d940e3820a0eea06ec78308d9035e38689ba800f1ea400340d18d220ab2066c75d056101c62fc8010802b49a484881c1080e005436484c504ce066c39d90ed00ce5042032c351034d01262d783ef22ce1a9c9478130808b1abc3ad859d269a177c14c8e1680871774071402180e2162c110400f80663ddc0248f6f00aa388c01080451ef6003c737813d1d46359c0a38f6b012600340a080cd0022010a024c0551c46003c73780d1009203bc15a8033027101260198f7700aa008402288f71ef61414a36846f1eea108406e87e2808b00cc7bb800f1cde015471180d11ae6505c0788421083a109420b80ff0fb23dd47b68f811ede184c3f28c070216035c77282fb1ed60b1c6b3402180663ddc0078e6f00aa388c06880450a760a942a28f6f009203c43ef8065286a500c0108f74809300cc7bb857d00922ba2032c0331eee003c73785451ede0a946b3813d028e12d47518f6b00ca45ea024c033001e012415240338122003c737814900663dfa0a0c1a9035e3b945e18ec880cb14641338141001901560078e6f00aa04f47514055801e3f846b3402180423db2024c01d1ef500ce2f68f7a801f0124007829300660192024c033001e3dfc0a1942f1d4500ce048853b02aa003c0ab8f750c1215742c48f6f009210540b78e2300660624731805508a6213c0c24189801e055c304858f023a3dfc0d2898302862834751800d232206d47a14185846e0fe47b683c308d505be0ab800f0c1216242af8d7312e9055e00782930bf23dea0aac48d001e3dfc4c1814f02863dac7518519232212720a0c1a91dc9003e15b814126e205049bd8f7b01c240ac00741418a7615642b48f771ede012420b867b1c4600cc0a08f431ef605543e58581111e0c3c3ed41558a0a00447cd41418ab235cc08d871d02733dec007c011001d0446039824c81ff105c20e8f6f07963db203ec07d00de044203ec3ef0d4e454c38d928f025621dc03e80ff2112111c088842d0cfa12f425f86cd0bcd04ae21b84d300b504461f7871b030903fe353871b07de4a3c8a9901301fe16d435383ef2112454c2618877020605e403e84471dfe072c78084bf0d9a1eac4db800c8207019c07d8451202103fe353871b07de4a3c8a99013217d038e39c90a881bb2184008858481af0f2c6038613273218fc0b791290d2903360198045082e3f8a05ac141029636fa048cae7040e1a640488de5008e2a24103889715b1024602380cd040d01961038acd008e097c544400f808e003c45a8a5b15122b9c1038dfb11e63fd41c08a0b2511011e5398ae7001e081c57487090f6a0c340238a25023e296c16993170272084c47c8aed11020e8459b90e515c9011e18682070e122b9c00c924702ca2bb445b8ae4806f450c08187b280571adc38486990056011c03282431b9e23ec43888950db2193c32880370fa2289a032c6b70e12005c3e88a1b00ca193c3288a270d8e19149379153237a287c2db804280cb1c243e886990db223244409311142d011e3e88a2e80571adc3848699002e00ac0238d3900ca1b62023cd390d6e1c2434c86d91192231c46287bd10d6373c1a788810e124c441aa854d03a21f74914821280571adc38486990056011c36c88c9118e22043de9311262e2932023c6510c9e1adc0238a4d262e23ec438803714e9011e3848699008e084c32a88c70f7a2dba023c64f0d6e1c243678047006e21b43de8bc51b9e4c5c527834f01fe2942023c6510c9e297454f931722a623cc56082e721462df402185b7041a2a2a01bc4430c8a0fcc2e68496805729941af8e05008e190200bc12b006e1adc055802b002e)))) (q (q (ReplayFast.packedGroup 6 0x28633d802d014e0a6c3d4875b01421cf41a683490d9a1be438182a9069e034c29980ad208e00fc21f807908ea121a050d0ab014e1d6c34687a70dea034c13e80d1043d00f63679054805b02dc05380a1005a035414d815f01ae057c06f87f3021e01b491681a10079035e17c8596816b51942cb40a1805a035405380b50bba17d406a80d70142165c09240a1805a029c2ee80d526e2028206bc0d5014e00b42ee929f014102de01680d5014e02d605a8e9d027e377a016c0d5014e0a6c01680b70bbe425405140b7805a029c14d80b701ae180c08d859128ca0eba06bc0d122921b3439e40b7814e00b405b946522f502de06a802d014e0a6c30780850fe602dc75e817100d2180c0d0800514ee035c0848d1701b2399c2e4848a81b304246a98e670b922ef206bcbb51aa63442016c2f901b2165c05381eb0d9e03c43f98147214a0d3c68980d9010a0be406a802d05361ea462b80d704fa131c0be814b01c6338c6728ce919ce2fe4359822681c7038c6048e670a82397a0a5c9e12655035e852834f1a261c8405387f305f20a6c3d4857b000a48f457b814b137205d453b870d1fae238c47087bd1036208c06b817324ba34548b88e1b16b905d660f87090e96238c3de8fd907de2fc20a5c00515ee15ec3d48783188a33d45fd8ce50cc618343a887cf09e22af20a3c147218a45743324147887210dc13e40f181aa0be406c85df22c2019c94f9163014e0a6c0788147076e39720a3c1471e9103c672581471ddd036617c80d5014e18f407084f522663a7206ac02d0631026e06a8b13025203c2045c471029e052c6ed406ba03609da016c0a7005a1fcc03580d90552022c042809b028b2784170409ba3ba2ffc966919503d61b3c13793e30136067a045c06b01b20aa4053829b01124644293402d80d6036405391dd0e3a0a6c3d4875b0f221774073802d206a4ad40458088814337340a287e0811719ec1ab83e0805b1e440b3871d0eb6039c2ee85df0bee170c05391dd05361ea40f5808b067607bc8f68291005a142c1e793711a020612035c0d90552029c38e829b0eb601ac3f986c70e6e060c80b85f50bba039c05092f902e9061628b8b13094e018406a914f01e105d638e90350d2a0cf416c861d0a6101ae05391dd01b20524148806b0bbe17748bd859701fe145a035d1dd02ea1a343d387390b2e1a4c825806b032d05d68ee8291206a0b3407f8eef029e3be20a4c0a723ba07ac0c1818702ea1fcc0a44175814e060ca2782d905f21c7414d85f50f22059c19e80a10a62187423d41498d9e2d1c0cf8dd081b3029c154834d0c7a477438e829b0eb6036406891ed0bbe5194301811ba44a086206cc291043e365408d80b501fe3bba053c7930f2e1e643d480a7067e0cdc1d0875b01b24ff475e91950c1e05c40ea92cd04fa03fc026862481b30cdc1a083a10eb603640a49191263e43bc16f827d245a0b6c0ba81d50319052619b83a10eb6065c0a48319030a1c7407381988293057c16f82da81b30cfc19b834107421d6c127867b01b209f40ba8197033206140ea815f032648b444882db029209620ccd3e304b9065e14880ff073505d62338174814f0e841bd87a90f06084c05386530c96000c3848a6d15860c3423c9113143e402c00a40a78f320a6c282818f0312029a0c7c7a90af6054c0028ad115ee29dc57c8add0e12144c445895e831319ec0c4418d81fe0c5c7764189832e0c7a0c2c3a106324b341ee836720164bec0ea417d88524c0a0b7c5bd008a16ea0b4c007143d058654d801715b9055e015812b22cd05563d49144807b00f410941498392228a093c375001d00be287802e820713e446040ef8cf6485a04dc069076501e601f85cd087d01ae8ca917b02e201ac15c4037847a181a003ca29000e0242015d15307de1a9c8b38489086e4cc2003c00721122872003c037145e0bbc51680791442001c51381ab1455001e38d8037145e001402283ef0a5e13f404a82c10986123400386c7028228ac0b4802b00e62e8203cc007091a00dc51785050e7217740a98913145a28ac01584c704f900de00385cf1452011401b8a2d033228ac8a9864f09860fbc35a872316721c244848907112a220436c8747173a131c2bd84fd22ce120c29880730206060c07e4037a7121e0c0228a2b00f21c3400a80370fe101e65148a2b1672241c440872322a6193c9c4804511d61d1c2bd87f10685001e04d8ae300f22b840039142817f4db40a0407995ba2b7c51180790e124ebc8ce407995ba2b7c384809b15c6288c35c86b30d6e084c56d8aad0e6e01e42ef809080f3344c03c8a7081372b7400c8a2280f31da454340458b5e024200ac091001200540b08a4e802b297c02289050f7a0052022c009006a299200ac015008a298c03c8b6e808b002414d8a5914ca16cc2d88a5114aa00d400c8905142a420c59192bc802b00245328a5f002a293c0228a630032355c50a4045808a01e63848a60808b297c0048a6501322dba00ac1610013298452f800914ae00542e48a58802b004c0038a630122005452a800914ae011452c914f21122942022c013000e298c384809105361e0c05f801514aa002452b875b14a6005c35b81ab14a2467452e8a150e6e1b1c022879914b203a45279067177e01e4129871b0e090116009800714c61e0c52980090122) (q (ReplayFast.packedGroup 6 0x24580408b801231ba044c0091a29021e00483768107002467e4079801233da038c00906e501b6004880080d300241bc4067a292182a032cf030c15017e004904680a7000c01d40438012010a028c0091a6e054454540258e36009201dc009007500d60b48a1a806340dc0b68704804b130c5e080be80130024048400b8f66003a004c00b00a2007405985b10b66002401294430062055401a821306f601940b08963047e13ac009805315de2bdc546860d0e4a08d2029c05f002e0a2a012c00b00a20074059802500de00447f68556804b00940058009222e1bd4028801d0d9a02cc2d885b300e2014c3a0916a804b002c028801d016616c42d986a50e2a2f745e6802500a216c4825801d00223fb442e811d01720872032cac3002e2a5a028c009233d007e6698cc91902010461c400b8012002c3528a3d05e6467c2d99151003e2b2454b8a83143e11545614035852203fc028401f8012002c3528a3d05e6467c2d980351526007c5534035801245448cf85b320020d3c00582f30d4a28f401a806514fe237454d4065801240041a78add0b9e3f6c45090df11322a3201ac06500ce007c1cc845500d1007e0898ae2801700248cf85b30e2a40048a886a5003e002c1b780ed024600d403280ab12d2113483f8da306f609a400c806983ea288a005c01f0012467c2d9900122a20dac005806795062a4c5438a7f01ba07d2005c0092002007c8cf834f0b66454400a800b03622374538400b95c62a9c0058ac880cb2a9c00c8a1a806b0a440f68050803f2bec00f800922a22a34561801513aa2bda00fc00920020dac8a8919f055e2bec2d98af70e46007c3588adc80130b4401a800901862bda02fc017154500d614d83fb00120a6c23b8a6115ee0dac0d1400985360fec004829b0ee22924179805f0855002614d8003006a0c641d38009149e299c188819c801300d4004876d069e0a6c00186d5002a0e0c9e48907103a1ad416b89d5014a196432b89a5035900260048a8c806b1dc43b6834f00be0a6c12a8a29142e00d41d88a1480bf006402f8333069e1db43b8836914ee1c8c00a8813120e51bc56e405f8032000c065405185360032021c7ad00061ed2014c5af09a2263a013c115022e01b401480270336050201ec8150a9d00ee40081268063000c01d402d829e085a00dd31f0525002606380038f52000c004801b15ee29dc1c382a1061a1ca457c8709057a2f1441282ff15a20414021401b8012000c016829b0f521d6c02f808700360df403c803d0e3a019c17a9245037a00c4570403d8012021c00d830d0f520a6c016831913de0dcc79e401b8f520a6c001800900d2021c01e801b002900f63d48a7b00d2021c69c829b0006002402f871d00ce0d5434c942111e63fd4028803d098e01942ef827c80cb0e041aa80651872079c61d406581d229c2028c6750111006e02f83510e1a0c4414f80510d32508447c881d12ce0afc0b9871b2686019c32785030e4e006c6254051853e0c4438686ef06a2017c3ad89b3172a0e0462f86cf03c204b4032928900a2319c4198ff502e6207442082bf078203ac13c90a70ada1c6c3548b1904ca020c11840878f52002457e8355010e1c1c1894087853600b4001800900be1d6c03382f515be29e4569837d025a00c2034c0090f5201a457e80090f5201a453c8a2b06fa0a840e2406980d2021c0e9807906aa1c246e788f31fea02268688a70810f285c03cc3550e12373c4798ff511f2209c6814069945a19fc53d4009805a2a3c00187a9005a0024034807914ce1c24186838702ca2862034caf7196630bc59f830d0e1211e4175821311f204644408c7d275e4c42004c02d00122a3a018c10900d100260168a67005a2a340168a870006017c004871d0536019c01681bd070e000c02f80090e3a01e4384829b0eb6019c17a802d021201a45f48fe9006101e6016923a801300b43d480090e121c345f640098006017c016829b0f5200241c381890086021c03c8be517c22fa45f140878642329a03cc30d06564c5a004c003005a0a6c3d48009194e45a4190400980f2238c3de9317001101e6394828c80071e0c001802d15061e0c00187a900f229dc6248137157901e603c878300061ea4329837d05421ca4186870906aa0af45e38bc5104a210c471889306060f0498881b7084a1f2c09e871913e101e63c1864a80ef0aac610817f05ba06fc19740698b9204d471b87991c79019e077804280bf1624002404f85420e442788677068a13c459e403f86aa0e040f384f10a7223cc92b403d8d32013a016c29b014e019c0438067007a00b416d87910eb61c7407392b5014e0a6c044403d80ce00b414d87a9007a017c01f80ad208e1a6421f807912da121c021800504fa01dc046405f805a00f405680a70fe60a6c36694651d2a001413e84d518ae017c0a58486807b029c0168305053601a4a32803d010a022c8ca81710c062174282818e81170aa401683050292051201ec6cd0fe6022c0f5803c811747740454069814e1fcc050917b22c645840f586cf04de01a426f40a1814e1fcc05081eb0d9e00f613b803d27c6406a050c0a723ba00b4182829b01170a440514067805a029c05090ef016a165c036806722c20be42ee8297016e477407f808a816f01e471240a1814e1ea405087910bba2e040708167068d) (ReplayFast.packedGroup 6 0x2e40248faf1f4a03dc1e2859f0095008e01080310986454c0e383ef0e36114c2828bc127ca008c078805b0cca18ac03485e301723ebc7d283c526e20f5c02540698e6e1b1c012405b8986454c0e3803109ad008e2619153038e00c401084d70b5e130c8a981c707de1994011809502420812011c5af0986454c0e3818b00460fbc01281f10a4a136c8084059819a00a2024c4c303020fbc05e84130221011e01f80a0808b05ac1ac835b163500ee3ad800a80630114261818322a6071c1f786a700620a3c29886ff09fa017421c807322ce1224064808100b636c42ca9023041500c6261818322a6071c38d80f901f601cc0248156805700240154021804245a40234021a2a6130c38d83ef004200c42bd80d715ee193c050824114ed00c627c853501961d6c39c8030804300ec7f4916909f2130c8a981c707de1c6c33281790cfa008416582d900b20354005403b8076130c8b484f90e76086c004828e80773fa48b4875b017200ea032cf6701e605340498de280c3024c0ea404f80060132020c9ed0bc63d9a017c03f001d00b609a802d006e031a016c0b911ae021409980df005a0e4a006ca7d15fe00bc04683870e120c341b3800702ca2bea003ca23008202440038003144600fc0148a1f006e445c50e89710d3228a2003c04f001a2d6c511803f0252001c5a24053806e010c846404f89f21ce401f8043001e013c0b38068801b015c029803d000e000c01f829100c2003202bc0030bba1624149405580d2003a026c037222d00fe01f835f0052005408f8361144601065158a2f0e460e3c2e792a128de417401a403f86be00a400a871d06aa1534048875d069e00dc01e8003222e512c0268b5f10fa0134001823c805300bc00080b500520104051803f000602b402a81bd0bba510c8ed807f04250156221801f06f60d1444d8827014e0a844f2404f808600ea020c02f000200fc0018283014100fe0008206805f02a4000c029008200bc391878300020c74172402f808200a4021880300020104384802f012200a4a2181bd057a29ac01f8a70800301040178091005200040218feb288606f415e828314ed0006014835500820e0c1d48029000229da020c04103d22bfa020c091000600a457b828315ee2ad40748ade805f024401780290cf200a41098355008223cc955802906aa084c01481d70d864d9c53c4029809e00a45408091014a2a34547870900ae373c4798fcf00aa06f48398a9311f622c42bf8a8b0d8e000c39b88f90ba6152454191db003a003c00280170fe229fa02ac0a5151a2a3c38480910052015c6e788f31f9e005c53f8a810d32343c54383cd0b9a2a0c0a98c150b5e13e454992171182000c39c85dd02020b2402a4029951a2a3c04880a500ca2a4c391806b037a05742ed8a870b9e22cc139802916722a0c53f82b31212065432188b105ed00a604880a50b9e22cc1398a83005229fa035ca8d00ca2a4c54780a50e121d4c621406580ca2a32033c09f00b5015e1aa81d100da1c2402b801515020c34033846d01a234e4497406780ae00542a6834f00da01dc021869900ce1c743ad801f009a06f40d58a8b0d8e405c8ed85c3150e0e8c4b68a8309fa0a52026c75b0e3a040c39c80e305aa4c84026406780d6005c033835514fd01ae03280670e122dbc04c80d080cf03ac0548065808604e202bc2b50135014638d83ef041e094c297404f802a010c038809b001d00be1d1802e8083075c1cb86c30f0d00f61d0801f800600bc1ef806b0dea456400e84ff0eb6007c17a803d15ee29dc1c38e77021202243dc8c9a807b000c01783df0dea456400e84ff003e1d6c17a800500ce019419a401f800600bc1ef806b0e42456400e85c321ca13fc07f806700820014032801f01b200f402780dd00f21944041404f80a2013c0599479016d013e0968eab1d620e442be808a807b038455e401f8186007c55e8163011e0b14274804f00ae317469282a10079015e55e947908d1013e54594791949007e34c93a3003e324c1e68c88803f2a2c34c86510406041c1e6801e8083030c3908af714ee03b467c82e900ae01040278ce480af2a2c6438c9b146e3242017c02f0006439427f80ff04262acc5778ad100ae29da07acab315de2b4402b8212805f000c27f800501ea03fc008802f0b2e0562033c00300cd03d600180ff002200743d18067805e01ac09a40118022019a071c00304f500de023800300d61e6c14980370e7248941d080f5027500de0358739008e000c3cd8293000a00dc050406b808e03fc00186fd01c618f408283ab177e07ac367873700d64152082c04701c61bf431e81eb0d9e03fc39b92cd22c22efc9be827681c7011c39c80030dfa03fc07186d7005d03fe0018b2881c7038c8bd834c80af064435f805681e334741238d0c81c707ac8f6409b81c60d7c052406181360182055c01901550026004816e8137002404d40ef80120c5a076c009093d03ae004814280b3002402c40e3801227ba054c009015101fe004807e81c3002419840dd801214a206cc0090749035e004817681ab00240e140d380123fea068c0090f99031e00484ec818700240ff40bf80121ed205cc0090f6102de0048c8a816b002457e40b3801232da056c00915c102ae0048a2c814f002453d40a580122a42051c009156d02860048af8811b))) (q (ReplayFast.packedGroup 5 0x2619b875d269a0182003c04305b60912002c0ef00a9000e0298213008602440008007000a08e401b875d0646000c0088009056a1c740b38b5f0216005c0f983672016003c073926702662ccc03a800b107a1f5404b81e2801700fc1b24009806e000c0008007000a08e400883190012017c6f180af0145002600f837b00020b6c8898014800f08e401b91450122177413d8007027645ec06040078aa6006c0b3831905b603ca001c003222d0006050800100122bec04880470006003c00f921114ee001c02b803d009e03d401b86c723b6009c1fa80b08013001c53b8add0b9e0284925905d00122a82003cac3000e002c282839f0141001e56e80211ec6000c0058505014200a45688013006e01342e481671566499c176900b000d008600580a115a217241788a76801700840058afa8043028401c8adc80173d8c00185dd0526510c00f80a1007e00cc050800102160cdc1b38309063203ca004c71b0d4e130c8a983ef0042008c0058009030200942d7802b09fa13ec02e8073021a0274242843702f6138c0628233005204bc19b85e5005900ae8a983ef00461c6c29a800b0042002401285af01e2130c0c085051b6200c431a87370c7600ac2f180b900e638b47d78fa5019e01ea018c00b0046002401285af22a60fbc38d8535004234141058439175e09d42618db1030200c43a6802b013a1a2436386cb0c6e1c142f180bb04c6039410e403180b201ca015c00b0046002401285af22a60084682820b00620fbc261874d0452419c112803a804b130c0c08253051d002601180310042130c8a981c707de00242d789b90a6216546d8813103e100268a980250986008c1f780091b6214c2012c00b004200c401180250d1600aa012c3ef004a00244dc400ba112111c01884c322a6071c020807d0d92002a020c0210046130c8a981c7008201bc0244041898606048449153038e0fbc3538d05025609c404e88768047008c8a984c3038e010433286c92112111c018804b00170284260875d0eb60114043800a8097008c8a984c3038e0104024c6650d92423c0144041804600c41f7915309861a9c03784370cc221dc03e80fd203a036c033403b81ae00ea011c0310042454c1f784c30e36008c02d806f087210dc21680510b5e01249e0901d01b60164033822f0082178c01b8028808303c457b8029006e02e4025834b23160b8c0204067844a08541a5802880b7130c011818122a6071c1f7871b00b616bc129852f0242019c116405ba2a6130c0e386650046060401080310e3603c402d8059009218dc12e802880b7454c26181c70cca18ac1f784530a0a1cdc31d93710bc6) (q (ReplayFast.packedGroup 2 0x18a005c0351166288a004c0290006023400380aa800b00a400280078016053c08f80070012047c18c82db0016170c02180f2801300240088043001d004608f80d306320b6c00585c302be09b40ea80bf00c9003e08f831905b6002c2e180090036378c0ad8e688017010c048811f06320b6c7b3801d1ec9) (ReplayFast.packedGroup 1 0x4001800f0012173c1398029000e0d8c00c800a8007010c002802900060024021800d005d003e01480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37743 : (runProg 6 (evenMask 217) (s37743,get4 s37743 0) p37743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h64 h78 h91 h96 h109 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u80 := (R u16 Z758 16)
  have u14 := (R u32 (R u16 (R u15 Z761 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s37743 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1093,(R (R Z4638 u109 109) u124 124),Z1093,Z1093⟩,⟨Z1797,(R Z5382 u109 109),Z1797,Z1797⟩,⟨Z2501,(R Z7035 u64 64),Z2501,Z2501⟩⟩,⟨⟨(R u65 Z207 65),Z3710,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1191 32),(R (R Z4815 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1971,Z5533,Z1971,Z1971⟩,⟨(R u117 Z2737 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z491 u78 78),Z3880,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1366,(R (R Z4903 u14 14) u78 78),Z1366,Z1366⟩,⟨(R u121 Z2125 121),(R (R Z5789 u48 48) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),Z7644,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4242 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5200 u109 109),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6752,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3209,(R Z7768 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,(R (R Z4759 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u4 Z1836 4),(R Z5415 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7127 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3741,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2005,(R (R Z5559 u48 48) u109 109),Z2005,Z2005⟩,⟨(R u53 Z2762 53),(R Z7352 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3994 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5090 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2174,(R (R Z5822 u48 48) u109 109),Z2174,Z2174⟩,⟨Z2999,(R Z7666 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z968 u91 91),(R Z4322 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1594,Z5233,Z1594,Z1594⟩,⟨(R Z2294 u124 124),(R Z6883 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3259,Z7810,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z1135,(R (R (R Z4777 u14 14) u48 48) u78 78),Z1135,Z1135⟩,⟨(R u53 Z1879 53),(R Z5462 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2658,(R Z7187 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z361 68),Z3809,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,(R (R Z4863 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2027,(R Z5682 u109 109),Z2027,Z2027⟩,⟨(R u53 Z2820 53),Z7513,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u16 (R u15 Z708 15) 16),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨Z1487,Z5127,Z1487,Z1487⟩,⟨Z2194,Z6245,Z2194,Z2194⟩,⟨Z3061,Z7695,Z3061,Z3061⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4393 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5290 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2400 u78 78),Z6923,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3339,(R Z7847 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1166,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1166,Z1166⟩,⟨(R Z1950 u46 46),(R (R (R Z5490 u48 48) u91 91) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u114 Z2695 114),Z7242,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3858,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1338,Z1338⟩,⟨(R Z2080 u120 120),(R Z5753 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2914 57),(R Z7587 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4162 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1515 32),Z5164,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2226,Z6497,Z2226,Z2226⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7726 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u117 Z1053 117),Z4514,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1736 u50 50),Z5328,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2444,Z6989,Z2444,Z2444⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1100,(R Z4694 u120 120),Z1100,Z1100⟩,⟨Z1813,Z5389,Z1813,Z1813⟩,⟨(R Z2505 u80 80),Z7050,(R Z2505 u80 80),(R Z2505 u80 80)⟩⟩,⟨⟨(R u65 Z214 65),Z3721,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1205 u8 8),(R (R (R Z4819 u14 14) u48 48) u78 78),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z1975,(R Z5539 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z7332,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3884,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1398,Z5062,Z1398,Z1398⟩,⟨Z2140,(R Z5794 u109 109),Z2140,Z2140⟩,⟨(R u57 Z2947 57),(R Z7648 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4254 u91 91),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u32 Z1560 32),(R Z5211 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2269,Z6819,Z2269,Z2269⟩,⟨(R Z3234 u64 64),(R Z7786 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1121,Z1121⟩,⟨(R u68 Z1851 68),(R Z5420 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7160,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3763,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z4849 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2010,(R Z5567 u48 48),Z2010,Z2010⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7368,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4011 u14 14) u78 78),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1469,(R Z5097 u91 91),Z1469,Z1469⟩,⟨Z2178,(R (R Z5833 u109 109) u120 120),Z2178,Z2178⟩,⟨(R u57 Z3003 57),Z7676,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4338 u91 91) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5256,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2319 u46 46),Z6898,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3293,(R Z7822 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3619,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1150,(R (R Z4782 u14 14) u78 78),Z1150,Z1150⟩,⟨(R u117 Z1903 117),(R Z5471 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2662 u113 113),Z7220,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z373 68),Z3828,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1320,(R (R Z4867 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2033,Z5708,Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R Z7530 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u15 Z712 15) 16),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨Z1497,(R Z5134 u120 120),Z1497,Z1497⟩,⟨Z2210,Z6453,Z2210,Z2210⟩,⟨(R Z3074 u64 64),(R Z7701 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z1013 68),Z4418,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1680,(R Z5308 u120 120),Z1680,Z1680⟩,⟨(R u15 Z2414 15),Z6930,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3675,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1173,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1173,Z1173⟩,⟨Z1955,(R Z5502 u91 91),Z1955,Z1955⟩,⟨(R u53 Z2722 53),(R Z7247 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z436,Z3862,Z436,Z436⟩,⟨Z1343,(R (R (R (R Z4886 u14 14) u48 48) u78 78) u124 124),Z1343,Z1343⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R Z7617 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4182,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1533,(R (R Z5169 u109 109) u124 124),Z1533,Z1533⟩,⟨Z2233,(R Z6519 u46 46),Z2233,Z2233⟩,⟨(R Z3183 u46 46),Z7735,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u117 Z1062 117),Z4546,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u114 Z1746 114),Z5335,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z7000 u64 64),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,Z4730,Z1105,Z1105⟩,⟨Z1818,(R (R Z5394 u109 109) u124 124),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7107,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z228,Z3729,Z228,Z228⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4824 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1984,(R Z5547 u120 120),Z1984,Z1984⟩,⟨(R u117 Z2750 117),Z7337,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z3980 u14 14) u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1407 32),(R Z5070 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2157 u46 46),(R Z5807 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2953 57),Z7654,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z935,(R Z4298 u120 120),Z935,Z935⟩,⟨(R u15 Z1565 15),(R (R Z5218 u91 91) u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2275,(R Z6828 u64 64),Z2275,Z2275⟩,⟨Z3243,(R Z7795 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,(R (R Z4768 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u68 Z1859 68),(R Z5429 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z7176,Z2635,Z2635⟩⟩,⟨⟨Z311,Z3789,Z311,Z311⟩,⟨(R u121 Z1280 121),(R (R Z4854 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2016,(R (R Z5581 u120 120) u124 124),Z2016,Z2016⟩,⟨Z2806,(R Z7391 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4019 u14 14) u78 78) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1473,(R Z5101 u91 91),Z1473,Z1473⟩,⟨Z2184,(R Z5852 u48 48),Z2184,Z2184⟩,⟨(R u57 Z3013 57),(R (R Z7684 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4358 u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5265 u124 124),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2386,Z6907,Z2386,Z2386⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7832 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,(R (R Z4787 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z1919 u109 109),(R (R Z5477 u91 91) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2671,Z7230,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),Z3832,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1327,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1327,Z1327⟩,⟨Z2058,(R Z5721 u120 120),Z2058,Z2058⟩,⟨(R u117 Z2848 117),Z7568,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4043 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1501 32),Z5139,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2217,Z6459,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7710,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4482 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1698 65),(R Z5316 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2418,(R Z6967 u46 46),Z2418,Z2418⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3684,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1178,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1178,Z1178⟩,⟨Z1963,(R (R Z5507 u91 91) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2727 53),(R Z7261 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z3868,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1348,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1348,Z1348⟩,⟨(R u57 Z2095 57),(R Z5766 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7635,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z859 u113 113),Z4206,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1548 u96 96),(R Z5184 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2237,(R Z6532 u64 64),Z2237,Z2237⟩,⟨Z3199,Z7754,Z3199,Z3199⟩⟩,⟨⟨(R u117 Z1069 117),(R Z4573 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1760,(R Z5359 u120 120),Z1760,Z1760⟩,⟨Z2483,Z7009,Z2483,Z2483⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R (R Z4754 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u4 Z1828 4),(R Z5402 u48 48),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2601 114),(R Z7117 u64 64),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),Z3735,(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4840 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2000,Z5554,Z2000,Z2000⟩,⟨(R u53 Z2755 53),(R Z7342 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3988 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5080 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2164,(R Z5814 u124 124),Z2164,Z2164⟩,⟨(R u121 Z2979 121),(R Z7659 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z956,Z4306,Z956,Z956⟩,⟨(R u15 Z1569 15),Z5223,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2290,Z6837,Z2290,Z2290⟩,⟨Z3247,Z7803,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,(R (R Z4773 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u68 Z1864 68),(R Z5455 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,Z7182,Z2646,Z2646⟩⟩,⟨⟨(R Z329 u79 79),Z3800,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1302,(R (R Z4858 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2023,(R Z5659 u120 120),Z2023,Z2023⟩,⟨(R u53 Z2810 53),(R Z7396 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4024 u14 14) u48 48) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1479,(R Z5107 u109 109),Z1479,Z1479⟩,⟨Z2188,(R (R Z5869 u120 120) u124 124),Z2188,Z2188⟩,⟨(R u121 Z3037 121),Z7689,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z990 4),Z4382,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1617 32),(R (R Z5285 u48 48) u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6914,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3323,(R Z7836 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1161,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1161,Z1161⟩,⟨(R Z1945 u46 46),(R (R Z5483 u91 91) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2684,(R Z7237 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z418 65),Z3839,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R (R (R (R Z4876 u14 14) u48 48) u78 78) u109 109),Z1331,Z1331⟩,⟨Z2067,(R Z5730 u109 109),Z2067,Z2067⟩,⟨(R Z2880 u64 64),Z7576,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4126,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1507,(R Z5157 u109 109),Z1507,Z1507⟩,⟨Z2222,(R Z6489 u64 64),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7720,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u53 Z1039 53),(R Z4499 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1712,(R Z5322 u91 91),Z1712,Z1712⟩,⟨(R Z2422 u48 48),(R Z6978 u46 46),(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3691,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1182,Z1182⟩,⟨Z1967,(R Z5525 u48 48),Z1967,Z1967⟩,⟨(R u53 Z2732 53),Z7272,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,⟨Z1355,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1355,Z1355⟩,⟨(R u121 Z2112 121),(R (R Z5783 u120 120) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2934 121),Z7640,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4222 u109 109),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5190 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2241,(R Z6708 u64 64),Z2241,Z2241⟩,⟨Z3205,(R Z7763 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z1084,Z4586,Z1084,Z1084⟩,⟨Z1787,Z5373,Z1787,Z1787⟩,⟨Z2491,(R Z7026 u64 64),Z2491,Z2491⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R (R Z4658 u48 48) u120 120),Z1095,Z1095⟩,⟨Z1802,(R Z5383 u48 48),Z1802,Z1802⟩,⟨(R Z2502 u80 80),(R Z7036 u64 64),(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u65 Z208 65),Z3716,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1195,(R (R Z4816 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1972,(R Z5534 u109 109),Z1972,Z1972⟩,⟨(R u117 Z2739 117),Z7290,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z492 u78 78),Z3881,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1367,(R Z5058 u91 91),Z1367,Z1367⟩,⟨(R Z2131 u109 109),(R Z5791 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2944 121),Z7645,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u114 Z899 114),(R Z4243 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u32 Z1557 32),(R Z5204 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2266 u12 12),(R Z6763 u64 64),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3211,(R Z7781 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1118,Z1118⟩,⟨(R u4 Z1837 4),(R Z5416 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7136 u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3753,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1250 57),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2007,(R (R Z5562 u109 109) u120 120),Z2007,Z2007⟩,⟨(R u53 Z2763 53),(R Z7361 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3996 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z5091 u91 91),Z1447,Z1447⟩,⟨Z2175,(R (R Z5828 u109 109) u120 120),Z2175,Z2175⟩,⟨(R u57 Z3000 57),(R Z7672 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4330 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5251 u48 48),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,⟨Z3260,(R (R Z7814 u46 46) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R (R Z4779 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u53 Z1885 53),(R Z5463 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,Z7203,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z366 68),Z3823,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1316,Z1316⟩,⟨Z2028,(R (R Z5683 u109 109) u120 120),Z2028,Z2028⟩,⟨(R u53 Z2821 53),Z7514,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u16 (R u15 Z709 15) 16),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨Z1490,Z5129,Z1490,Z1490⟩,⟨Z2196,Z6249,Z2196,Z2196⟩,⟨Z3062,(R Z7696 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4395 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1659,(R (R Z5294 u48 48) u120 120),Z1659,Z1659⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,⟨Z3341,(R (R Z7850 u46 46) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1167,(R (R Z4797 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1951,(R (R Z5492 u48 48) u91 91),Z1951,Z1951⟩,⟨(R u114 Z2696 114),Z7243,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1339,Z1339⟩,⟨(R Z2081 u120 120),Z5756,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2916 57),(R Z7593 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4173 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1518,(R (R Z5165 u48 48) u109 109),Z1518,Z1518⟩,⟨Z2228,Z6513,Z2228,Z2228⟩,⟨(R Z3180 u64 64),(R Z7727 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4526 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1738 u50 50),Z5331,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2448 u109 109),(R Z6991 u64 64),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,(R Z4718 u120 120),Z1102,Z1102⟩,⟨Z1814,(R (R Z5390 u48 48) u109 109),Z1814,Z1814⟩,⟨(R Z2506 u80 80),Z7056,(R Z2506 u80 80),(R Z2506 u80 80)⟩⟩,⟨⟨(R u65 Z218 65),Z3722,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1209,(R (R Z4821 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1976,Z5540,Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z7333,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z517 u12 12),Z3885,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u32 Z1399 32),Z5064,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2145,(R Z5797 u48 48),Z2145,Z2145⟩,⟨(R u57 Z2949 57),Z7649,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z911,Z4258,Z911,Z911⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5214 u91 91) u109 109),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2270,Z6821,Z2270,Z2270⟩,⟨(R Z3235 u64 64),(R Z7787 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1122,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1122,Z1122⟩,⟨(R u68 Z1853 68),(R (R Z5424 u48 48) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,(R Z7162 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z281,Z3784,Z281,Z281⟩,⟨(R u121 Z1270 121),(R (R Z4850 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2012,(R (R Z5568 u48 48) u120 120),Z2012,Z2012⟩,⟨(R u117 Z2787 117),(R Z7369 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4013 u14 14) u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1470,(R (R Z5098 u91 91) u120 120),Z1470,Z1470⟩,⟨Z2179,(R (R Z5834 u109 109) u120 120),Z2179,Z2179⟩,⟨(R u57 Z3010 57),(R Z7677 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4342 u48 48) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5261 u48 48),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R Z2320 u46 46),Z6901,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7824,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R (R Z4783 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u117 Z1907 117),(R (R Z5473 u91 91) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2663 u113 113),Z7227,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z379 68),Z3829,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1322,Z1322⟩,⟨Z2042,(R Z5713 u120 120),Z2042,Z2042⟩,⟨(R u117 Z2845 117),(R Z7556 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u16 (R u15 Z713 15) 16),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨Z1498,(R Z5135 u124 124),Z1498,Z1498⟩,⟨Z2212,Z6455,Z2212,Z2212⟩,⟨(R Z3075 u64 64),Z7702,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z1015 68),Z4470,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1689 65),(R Z5309 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,(R Z6931 u64 64),Z2415,Z2415⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3680,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1175,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1175,Z1175⟩,⟨Z1957,(R (R Z5504 u91 91) u120 120),Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R Z7253 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3863,Z440,Z440⟩,⟨Z1344,(R (R (R Z4887 u14 14) u48 48) u78 78),Z1344,Z1344⟩,⟨(R u57 Z2089 57),(R Z5763 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R Z7631 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4190,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1535,(R Z5171 u109 109),Z1535,Z1535⟩,⟨Z2234,Z6521,Z2234,Z2234⟩,⟨Z3196,(R Z7740 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u117 Z1064 117),Z4554,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1749,(R Z5336 u120 120),Z1749,Z1749⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z7005 u46 46),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R (R Z4751 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u4 Z1822 4),(R Z5396 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2598 114),Z7108,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),Z3730,(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨(R Z1231 u120 120),(R (R Z4825 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1986,(R Z5548 u124 124),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z7338,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z3982 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1412 32),Z5071,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2159 u46 46),(R (R Z5811 u120 120) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),Z7655,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z938,(R Z4299 u120 120),Z938,Z938⟩,⟨Z1566,(R (R Z5219 u91 91) u124 124),Z1566,Z1566⟩,⟨Z2279,Z6829,Z2279,Z2279⟩,⟨Z3244,(R Z7796 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1126,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1126,Z1126⟩,⟨(R u68 Z1860 68),(R Z5443 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,Z7177,Z2639,Z2639⟩⟩,⟨⟨Z317,Z3791,Z317,Z317⟩,⟨(R Z1282 u91 91),(R (R (R Z4855 u14 14) u78 78) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2018,(R Z5582 u120 120),Z2018,Z2018⟩,⟨(R u53 Z2807 53),(R Z7392 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4020 u14 14) u78 78) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1474,Z5103,Z1474,Z1474⟩,⟨Z2185,(R (R Z5863 u120 120) u124 124),Z2185,Z2185⟩,⟨(R u57 Z3014 57),(R Z7686 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4361 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1611 32),Z5266,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2388,Z6908,Z2388,Z2388⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7833 u46 46),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3635,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1157,(R (R Z4788 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1924,(R Z5479 u91 91),Z1924,Z1924⟩,⟨Z2672,Z7232,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z392 1),Z3833,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1328,Z1328⟩,⟨Z2060,(R Z5722 u124 124),Z2060,Z2060⟩,⟨Z2866,Z7569,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4044 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1502 32),(R Z5144 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2219,Z6465,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7711 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4486 u48 48),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1700 65),(R Z5317 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2419 15),Z6971,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3686,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1179,(R (R (R (R Z4806 u14 14) u48 48) u78 78) u91 91),Z1179,Z1179⟩,⟨Z1964,(R Z5508 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2728 53),Z7262,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z464 u12 12),Z3873,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1349,(R (R Z4896 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u57 Z2097 57),(R Z5767 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2929 57),Z7637,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z864,Z4210,Z864,Z864⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5187 u120 120) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2238,(R Z6568 u64 64),Z2238,Z2238⟩,⟨Z3200,Z7756,Z3200,Z3200⟩⟩,⟨⟨Z1076,(R Z4574 u120 120),Z1076,Z1076⟩,⟨Z1765,(R Z5360 u124 124),Z1765,Z1765⟩,⟨Z2485,Z7010,Z2485,Z2485⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z4756 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1831 4),(R Z5408 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2602 114),Z7119,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z257,Z3737,Z257,Z257⟩,⟨Z1235,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1235,Z1235⟩,⟨Z2001,(R Z5555 u120 120),Z2001,Z2001⟩,⟨(R u53 Z2756 53),Z7343,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5084 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2166,(R (R Z5818 u48 48) u109 109),Z2166,Z2166⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7661,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z964 u91 91),Z4310,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u15 Z1570 15),Z5224,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2291 u124 124),(R Z6847 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3256,Z7805,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3601,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1130,(R (R Z4774 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1871,(R (R Z5456 u91 91) u109 109),Z1871,Z1871⟩,⟨Z2647,(R Z7184 u46 46),Z2647,Z2647⟩⟩,⟨⟨Z330,Z3801,Z330,Z330⟩,⟨Z1305,(R (R Z4859 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2024,(R Z5660 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2817 53),(R Z7397 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4032 u14 14) u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1481,(R Z5108 u48 48),Z1481,Z1481⟩,⟨Z2189,(R Z5871 u120 120),Z2189,Z2189⟩,⟨(R u121 Z3039 121),Z7691,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z999 68),Z4386,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5287 u109 109),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R (R Z2397 u78 78) u109 109),(R Z6916 u64 64),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3325,(R (R Z7839 u46 46) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1163,(R (R (R Z4792 u14 14) u48 48) u78 78),Z1163,Z1163⟩,⟨Z1947,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1947,Z1947⟩,⟨(R Z2689 u50 50),Z7238,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1335,Z1335⟩,⟨Z2071,(R (R Z5734 u48 48) u120 120),Z2071,Z2071⟩,⟨(R Z2881 u64 64),(R Z7577 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4130 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1509,(R Z5158 u48 48),Z1509,Z1509⟩,⟨Z2223,(R Z6491 u64 64),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7721,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4502 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1714,(R (R Z5323 u91 91) u120 120),Z1714,Z1714⟩,⟨Z2432,Z6979,Z2432,Z2432⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3692,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1184 32),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1968,Z5527,Z1968,Z1968⟩,⟨(R u53 Z2734 53),Z7280,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z482,Z3877,Z482,Z482⟩,⟨Z1358,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z5784 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2937 121),Z7641,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z889 u50 50),(R Z4226 u48 48),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1553,(R Z5191 u124 124),Z1553,Z1553⟩,⟨Z2242,(R Z6709 u64 64),Z2242,Z2242⟩,⟨Z3206,(R (R Z7765 u46 46) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z1087,(R Z4606 u120 120),Z1087,Z1087⟩,⟨Z1788,(R Z5378 u120 120),Z1788,Z1788⟩,⟨Z2492,Z7028,Z2492,Z2492⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1097,(R (R Z4662 u48 48) u124 124),Z1097,Z1097⟩,⟨Z1803,(R Z5386 u120 120),Z1803,Z1803⟩,⟨(R Z2503 u80 80),Z7041,(R Z2503 u80 80),(R Z2503 u80 80)⟩⟩,⟨⟨(R u65 Z212 65),Z3718,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1197 32),(R (R Z4817 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1973,(R Z5535 u48 48),Z1973,Z1973⟩,⟨(R u117 Z2740 117),(R Z7291 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z493,Z3882,Z493,Z493⟩,⟨Z1394,Z5059,Z1394,Z1394⟩,⟨Z2136,(R (R Z5792 u109 109) u120 120),Z2136,Z2136⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7646,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u114 Z903 114),Z4246,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u32 Z1558 32),(R Z5205 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6767,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R Z3232 u64 64),Z7782,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R (R (R Z4761 u14 14) u48 48) u78 78),Z1119,Z1119⟩,⟨(R u4 Z1838 4),Z5417,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7139,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z277,Z3754,Z277,Z277⟩,⟨(R u57 Z1251 57),(R (R Z4847 u14 14) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2008,(R (R Z5563 u109 109) u124 124),Z2008,Z2008⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7366 u46 46),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4002 u14 14) u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1455,(R Z5093 u91 91),Z1455,Z1455⟩,⟨Z2176,(R (R Z5829 u109 109) u124 124),Z2176,Z2176⟩,⟨(R u57 Z3001 57),Z7673,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z970,(R Z4331 u91 91),Z970,Z970⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5254 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2316 u46 46),Z6890,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3261,(R Z7816 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3616,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1141,Z1141⟩,⟨(R u53 Z1888 53),(R (R Z5469 u91 91) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2660 u113 113),(R Z7211 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z367 68),Z3826,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2029,(R Z5698 u120 120),Z2029,Z2029⟩,⟨(R u53 Z2822 53),Z7516,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨Z1495,(R Z5131 u48 48),Z1495,Z1495⟩,⟨Z2198,(R Z6292 u64 64),Z2198,Z2198⟩,⟨Z3072,Z7699,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z1010 68),Z4403,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u1 Z1663 1),(R Z5303 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,(R Z6928 u46 46),Z2412,Z2412⟩,⟨Z3351,(R (R Z7851 u46 46) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3672,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,(R (R Z4798 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1952,(R (R Z5500 u91 91) u124 124),Z1952,Z1952⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7244 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3860,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R (R (R Z4884 u14 14) u48 48) u78 78),Z1340,Z1340⟩,⟨(R Z2082 u120 120),(R Z5757 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2917 57),(R Z7596 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4174 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1525 u14 14),(R Z5167 u109 109),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2230,Z6515,Z2230,Z2230⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7729 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4538 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1743,(R Z5332 u109 109),Z1743,Z1743⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6997 u46 46),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R Z4722 u124 124),Z1103,Z1103⟩,⟨Z1815,(R Z5392 u109 109),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7062,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3724,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1211,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1211,Z1211⟩,⟨Z1977,Z5542,Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z7334,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,⟨(R u32 Z1401 32),(R Z5065 u109 109),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2151,(R (R Z5798 u48 48) u120 120),Z2151,Z2151⟩,⟨(R u57 Z2950 57),Z7650,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z917,(R Z4282 u109 109),Z917,Z917⟩,⟨(R u32 Z1562 32),(R (R Z5215 u48 48) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2272,Z6823,Z2272,Z2272⟩,⟨Z3237,(R Z7792 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,(R (R Z4766 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u68 Z1854 68),(R Z5426 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,(R Z7171 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u15 Z295 15),Z3786,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1271 121),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2013,(R Z5570 u48 48),Z2013,Z2013⟩,⟨(R u117 Z2788 117),Z7385,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1471,(R (R Z5099 u91 91) u124 124),Z1471,Z1471⟩,⟨Z2180,(R (R Z5835 u109 109) u124 124),Z2180,Z2180⟩,⟨(R u57 Z3011 57),(R Z7681 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4350 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1607 32),Z5263,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2321,Z6905,Z2321,Z2321⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7829 u46 46) u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3625,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1153,Z1153⟩,⟨(R u117 Z1909 117),(R (R Z5474 u48 48) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2665 u113 113),Z7228,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z384 u80 80),Z3830,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1325,(R (R (R Z4869 u14 14) u48 48) u78 78),Z1325,Z1325⟩,⟨(R (R Z2052 u8 8) u48 48),Z5715,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u117 Z2846 117),(R Z7562 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u16 (R u15 Z714 15) 16),(R (R Z4041 u14 14) u78 78),(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨Z1499,Z5136,Z1499,Z1499⟩,⟨Z2215,Z6456,Z2215,Z2215⟩,⟨(R Z3077 u64 64),(R Z7704 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z1016 68),Z4474,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1692 65),(R Z5310 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2416 15),Z6953,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3682,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1176,Z1176⟩,⟨Z1959,(R (R Z5505 u91 91) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z7254,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z450,Z3864,Z450,Z450⟩,⟨Z1346,(R (R (R Z4888 u14 14) u48 48) u78 78),Z1346,Z1346⟩,⟨(R u57 Z2091 57),(R (R Z5764 u109 109) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),Z7633,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4194 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1544,(R (R Z5174 u48 48) u120 120),Z1544,Z1544⟩,⟨Z2235,(R Z6529 u64 64),Z2235,Z2235⟩,⟨Z3197,(R Z7747 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u117 Z1065 117),(R Z4558 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u114 Z1750 114),Z5338,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2481,Z7006,Z2481,Z2481⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R (R Z4752 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u4 Z1825 4),(R (R Z5399 u48 48) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2599 114),Z7112,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z3732,(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4838 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1995,(R Z5551 u109 109),Z1995,Z1995⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7339 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z3984 u14 14) u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1418 u12 12),Z5072,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2161 u46 46),(R Z5812 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7656 u46 46),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z940,(R Z4302 u124 124),Z940,Z940⟩,⟨(R u15 Z1567 15),(R Z5220 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2281,Z6831,Z2281,Z2281⟩,⟨Z3245,Z7797,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1127,(R (R Z4770 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u68 Z1862 68),(R Z5445 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2644,Z7178,Z2644,Z2644⟩⟩,⟨⟨Z323,Z3797,Z323,Z323⟩,⟨Z1288,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1288,Z1288⟩,⟨Z2021,(R Z5583 u120 120),Z2021,Z2021⟩,⟨(R u53 Z2808 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4021 u14 14) u48 48) u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1475,Z5104,Z1475,Z1475⟩,⟨Z2186,(R Z5864 u120 120),Z2186,Z2186⟩,⟨(R u57 Z3015 57),(R Z7687 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4366 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5281 u120 120),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2391,Z6911,Z2391,Z2391⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7834,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3637,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1158,(R (R Z4789 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1928,(R Z5480 u91 91),Z1928,Z1928⟩,⟨Z2673,(R Z7234 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z404 1),Z3835,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1329,(R (R Z4874 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2061,(R (R Z5725 u48 48) u109 109),Z2061,Z2061⟩,⟨Z2869,(R Z7574 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4048 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1504 32),(R Z5145 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2220,(R Z6477 u46 46),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7713,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u53 Z1036 53),(R Z4497 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u65 Z1703 65),(R (R Z5319 u91 91) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u15 Z2420 15),Z6972,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3376⟩⟩,⟨⟨⟨Z175,Z3688,Z175,Z175⟩,⟨Z1180,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1180,Z1180⟩,⟨Z1965,Z5523,Z1965,Z1965⟩,⟨(R u53 Z2729 53),Z7263,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z3874,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨Z1351,(R (R Z4897 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u57 Z2100 57),(R Z5779 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2930 121),Z7638,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z885,Z4214,Z885,Z885⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5188 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2239,(R Z6600 u64 64),Z2239,Z2239⟩,⟨Z3203,(R Z7758 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z1079,(R Z4578 u124 124),Z1079,Z1079⟩,⟨Z1776,(R Z5369 u120 120),Z1776,Z1776⟩,⟨Z2486,Z7013,Z2486,Z2486⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,(R (R Z4757 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u4 Z1833 4),(R Z5409 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2605 114),Z7122,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z264,Z3738,Z264,Z264⟩,⟨(R u57 Z1239 57),(R (R (R Z4842 u14 14) u48 48) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2003,(R Z5556 u124 124),Z2003,Z2003⟩,⟨(R u53 Z2757 53),Z7344,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5085 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2167,(R (R (R Z5819 u48 48) u109 109) u120 120),Z2167,Z2167⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7663 u46 46),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z966,(R Z4314 u91 91),Z966,Z966⟩,⟨Z1571,Z5226,Z1571,Z1571⟩,⟨(R Z2292 u124 124),(R Z6873 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3257,Z7806,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3602,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1131,(R (R Z4775 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u53 Z1874 53),(R (R Z5457 u48 48) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2648,Z7185,Z2648,Z2648⟩⟩,⟨⟨(R Z332 u79 79),Z3803,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1310,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1310,Z1310⟩,⟨Z2025,(R Z5676 u120 120),Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z7502,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u16 (R u15 Z706 15) 16),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨Z1484,Z5110,Z1484,Z1484⟩,⟨Z2191,Z6189,Z2191,Z2191⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7693 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z1002 68),Z4387,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z5288 u109 109) u120 120),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6920,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3331,(R Z7841 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1164,(R (R Z4794 u14 14) u78 78),Z1164,Z1164⟩,⟨(R Z1948 u46 46),(R (R (R Z5485 u91 91) u109 109) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2690 u50 50),Z7239,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1336,Z1336⟩,⟨(R Z2077 u120 120),(R Z5737 u48 48),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2882,Z7579,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z731 15),Z4150,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1511 32),(R Z5161 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2224,(R Z6492 u64 64),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u53 Z1043 53),Z4506,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1734,(R Z5325 u91 91),Z1734,Z1734⟩,⟨Z2433,(R Z6981 u64 64),Z2433,Z2433⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3696,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1186,Z1186⟩,⟨Z1969,(R Z5528 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2735 53),(R Z7282 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3878,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1363,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1363,Z1363⟩,⟨(R u121 Z2119 121),(R Z5786 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2938 121),(R Z7642 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z890 u50 50),Z4234,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u32 Z1554 32),Z5192,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2245,Z6713,Z2245,Z2245⟩,⟨Z3207,Z7766,Z3207,Z3207⟩⟩,⟨⟨Z1088,(R Z4610 u124 124),Z1088,Z1088⟩,⟨Z1789,(R Z5379 u124 124),Z1789,Z1789⟩,⟨Z2494,(R Z7031 u46 46),Z2494,Z2494⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3536,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1098,(R Z4666 u48 48),Z1098,Z1098⟩,⟨Z1808,(R Z5387 u124 124),Z1808,Z1808⟩,⟨(R Z2504 u80 80),Z7043,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1974,(R Z5538 u120 120),Z1974,Z1974⟩,⟨(R u117 Z2741 117),(R Z7292 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z505 15),Z3883,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1395 32),Z5061,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2138,(R (R Z5793 u109 109) u124 124),Z2138,Z2138⟩,⟨Z2946,Z7647,Z2946,Z2946⟩⟩,⟨⟨(R u114 Z905 114),Z4250,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5208 u91 91),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6805 u64 64),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R Z3233 u64 64),(R Z7783 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,(R (R Z4763 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u68 Z1848 68),(R Z5419 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7155,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3756,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1256,(R (R Z4848 u14 14) u78 78),Z1256,Z1256⟩,⟨Z2009,(R Z5564 u109 109),Z2009,Z2009⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7367,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z599,(R (R Z4010 u14 14) u78 78),Z599,Z599⟩,⟨Z1464,(R (R Z5095 u48 48) u91 91),Z1464,Z1464⟩,⟨Z2177,(R Z5830 u109 109),Z2177,Z2177⟩,⟨(R u57 Z3002 57),(R Z7674 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4334 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5255 u124 124),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R Z2318 u46 46),Z6893,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3263,(R Z7817 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3617,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1146,Z1146⟩,⟨(R u117 Z1900 117),(R (R Z5470 u91 91) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2661 u113 113),Z7215,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z372 68),Z3827,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1319,(R (R Z4866 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2030,(R Z5699 u124 124),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z7521 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u16 (R u15 Z711 15) 16),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨Z1496,Z5133,Z1496,Z1496⟩,⟨Z2207,Z6449,Z2207,Z2207⟩,⟨(R Z3073 u64 64),Z7700,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4410 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u1 Z1666 1),(R Z5304 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,Z6929,Z2413,Z2413⟩,⟨Z3352,(R Z7852 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3674,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1172,Z1172⟩,⟨Z1954,(R Z5501 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2721 53),Z7245,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1342,(R (R (R (R Z4885 u14 14) u48 48) u78 78) u120 120),Z1342,Z1342⟩,⟨Z2083,(R Z5758 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z7601 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z833,(R Z4178 u124 124),Z833,Z833⟩,⟨Z1531,(R (R Z5168 u109 109) u120 120),Z1531,Z1531⟩,⟨Z2232,(R Z6517 u46 46),Z2232,Z2232⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7731 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u117 Z1059 117),(R Z4543 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u114 Z1744 114),(R Z5333 u48 48),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6998,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3543,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1104,(R Z4726 u124 124),Z1104,Z1104⟩,⟨Z1816,(R (R Z5393 u109 109) u120 120),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7092,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z225,Z3726,Z225,Z225⟩,⟨(R Z1229 u96 96),(R (R (R Z4823 u14 14) u78 78) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1982,(R Z5543 u109 109),Z1982,Z1982⟩,⟨(R u117 Z2749 117),Z7335,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z3947 u48 48),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1405 32),(R Z5066 u48 48),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2152,(R Z5801 u48 48),Z2152,Z2152⟩,⟨(R u57 Z2952 57),(R Z7651 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z928,(R Z4297 u120 120),Z928,Z928⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5217 u91 91),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2273,(R Z6825 u46 46),Z2273,Z2273⟩,⟨Z3242,(R (R Z7793 u46 46) u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z1124,(R (R Z4767 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u68 Z1857 68),(R (R Z5427 u91 91) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,(R Z7172 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u15 Z301 15),Z3787,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z4852 u14 14) u48 48) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2014,(R Z5577 u120 120),Z2014,Z2014⟩,⟨(R u117 Z2789 117),(R Z7387 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z624 u14 14),(R (R (R Z4018 u14 14) u78 78) u109 109),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1472,(R Z5100 u91 91),Z1472,Z1472⟩,⟨Z2183,(R Z5837 u109 109),Z2183,Z2183⟩,⟨(R u57 Z3012 57),(R Z7682 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4354 u91 91) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1608 32),(R Z5264 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2385,Z6906,Z2385,Z2385⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7831 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3631,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1154,(R (R Z4785 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u117 Z1913 117),(R Z5476 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,Z7229,Z2666,Z2666⟩⟩,⟨⟨Z387,Z3831,Z387,Z387⟩,⟨Z1326,(R (R Z4871 u14 14) u78 78),Z1326,Z1326⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z5718 u48 48),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R u117 Z2847 117),Z7567,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u15 Z715 15) 16),(R (R Z4042 u14 14) u78 78),(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨Z2216,Z6457,Z2216,Z2216⟩,⟨(R Z3078 u64 64),Z7706,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1023,Z4478,Z1023,Z1023⟩,⟨(R u65 Z1694 65),(R Z5315 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2417 15),Z6956,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3683,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1177,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1177,Z1177⟩,⟨Z1961,(R (R Z5506 u91 91) u124 124),Z1961,Z1961⟩,⟨(R u53 Z2726 53),(R Z7256 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z3866,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1347,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1347,Z1347⟩,⟨(R u57 Z2093 57),(R (R Z5765 u109 109) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2927 57),Z7634,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4198,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5177 u48 48),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2236,(R Z6531 u64 64),Z2236,Z2236⟩,⟨Z3198,(R Z7753 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4562 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u114 Z1755 114),Z5352,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2482,(R Z7008 u64 64),Z2482,Z2482⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1110,Z1110⟩,⟨(R u4 Z1827 4),(R Z5401 u48 48),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2600 114),Z7115,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R Z253 u14 14),Z3733,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4839 u14 14) u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1998,(R Z5552 u48 48),Z1998,Z1998⟩,⟨Z2753,Z7340,Z2753,Z2753⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z3986 u14 14) u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5074,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2163,(R Z5813 u120 120),Z2163,Z2163⟩,⟨(R u121 Z2978 121),Z7657,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z942,Z4305,Z942,Z942⟩,⟨Z1568,(R Z5221 u91 91),Z1568,Z1568⟩,⟨(R Z2289 u124 124),Z6833,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3246,Z7800,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1128,(R (R Z4772 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u68 Z1863 68),(R (R Z5451 u91 91) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,Z7179,Z2645,Z2645⟩⟩,⟨⟨(R Z328 u79 79),Z3799,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1296,(R (R Z4857 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2022,(R Z5584 u124 124),Z2022,Z2022⟩,⟨(R u53 Z2809 53),Z7395,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4022 u14 14) u48 48) u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1476,Z5106,Z1476,Z1476⟩,⟨Z2187,(R Z5866 u124 124),Z2187,Z2187⟩,⟨(R u121 Z3036 121),Z7688,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z989 4),Z4379,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5283,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R Z2395 u109 109),(R Z6913 u46 46),(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3317,Z7835,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1160,(R (R Z4790 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1937,(R (R (R Z5481 u48 48) u91 91) u109 109),Z1937,Z1937⟩,⟨Z2683,Z7235,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R (R Z4875 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2065,(R (R Z5729 u109 109) u124 124),Z2065,Z2065⟩,⟨Z2878,Z7575,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z721 15),Z4122,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1505,(R Z5153 u120 120),Z1505,Z1505⟩,⟨Z2221,Z6481,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7715,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4498 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1706 u113 113),(R (R Z5320 u48 48) u91 91),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u15 Z2421 15),Z6973,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3690,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z1181,Z1181⟩,⟨Z1966,(R Z5524 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2731 53),(R Z7264 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,⟨Z1352,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1352,Z1352⟩,⟨(R u57 Z2102 57),Z5781,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R Z7639 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z887 u50 50),Z4218,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1551 u78 78),(R Z5189 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2240,(R (R Z6700 u46 46) u64 64),Z2240,Z2240⟩,⟨Z3204,(R Z7762 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z1082,Z4582,Z1082,Z1082⟩,⟨Z1782,(R Z5370 u124 124),Z1782,Z1782⟩,⟨Z2488,(R Z7023 u46 46),Z2488,Z2488⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,(R (R Z4758 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u4 Z1834 4),(R Z5413 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2606 114),Z7125,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z270,Z3739,Z270,Z270⟩,⟨(R u57 Z1242 57),(R (R Z4844 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2004,Z5557,Z2004,Z2004⟩,⟨(R u53 Z2761 53),Z7350,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5088 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2173,(R (R Z5821 u48 48) u109 109),Z2173,Z2173⟩,⟨(R u121 Z2982 121),Z7665,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4315 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u15 Z1572 15),Z5230,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2293 u124 124),(R (R Z6880 u46 46) u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3258,(R Z7807 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1134,Z1134⟩,⟨(R u53 Z1877 53),(R (R Z5461 u91 91) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2649,Z7186,Z2649,Z2649⟩⟩,⟨⟨(R Z333 u79 79),Z3806,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1311,(R (R (R Z4861 u14 14) u48 48) u78 78),Z1311,Z1311⟩,⟨Z2026,(R Z5677 u124 124),Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R Z7511 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u16 (R u15 Z707 15) 16),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨Z1485,(R Z5111 u120 120),Z1485,Z1485⟩,⟨Z2193,(R Z6232 u64 64),Z2193,Z2193⟩,⟨Z3060,Z7694,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4390 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5289 u109 109) u124 124),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6921,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3337,(R Z7842 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1165,Z1165⟩,⟨(R Z1949 u46 46),(R (R Z5486 u91 91) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2692 u50 50),Z7241,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z1337,Z1337⟩,⟨(R Z2079 u120 120),(R Z5743 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2883 u64 64),Z7586,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z811,Z4154,Z811,Z811⟩,⟨(R u32 Z1513 32),(R Z5162 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2225,Z6493,Z2225,Z2225⟩,⟨Z3158,Z7724,Z3158,Z3158⟩⟩,⟨⟨Z1044,Z4510,Z1044,Z1044⟩,⟨(R Z1735 u50 50),(R Z5326 u91 91),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2435,Z6983,Z2435,Z2435⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3708,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1187 32),(R (R Z4814 u14 14) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1970,Z5532,Z1970,Z1970⟩,⟨(R u53 Z2736 53),(R Z7287 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3879,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1364,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1364,Z1364⟩,⟨(R u121 Z2123 121),(R Z5787 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z7643,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z895,(R Z4238 u120 120),Z895,Z895⟩,⟨(R u32 Z1555 32),Z5194,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2256,(R Z6730 u64 64),Z2256,Z2256⟩,⟨Z3208,(R Z7767 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z1090,(R (R Z4634 u109 109) u120 120),Z1090,Z1090⟩,⟨Z1790,Z5381,Z1790,Z1790⟩,⟨Z2497,(R (R Z7033 u46 46) u64 64),Z2497,Z2497⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37743 ok37743)
