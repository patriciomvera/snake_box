import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s28388 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 117659421491228) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 107764756799556) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282196226605859799080) (lf 7969849224932702535736) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1646737) (lf 3359083) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 783720899202629676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 8117504218126684389388) (lf 130306960629901) (lf 130306960629901)) (lf 17114734831)) (node (node (lf 1812111379) (lf 94567060422700) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1080959575597465646) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 855787293226024980) (lf 14564352197) (lf 14564352197)) (lf 136905775456441)) (node (node (lf 51129237069845) (lf 113255738097671) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 9298276018015710412876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967038159) (lf 7674737335355692335136) (lf 14967038159) (lf 14967038159)) (lf 3416479))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1144013269854748700) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 5903624713299868942348) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1044957171957956702) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3539315) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8855355984270085161004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 7674593210272011567118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312604388730732592)) (node (node (lf 10182836929063844724740) (lf 1080959577006932014) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 8486430114392524308532) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610110881943) (lf 6789122477532624715798) (lf 122610110881943) (lf 122610110881943)) (lf 2089211)) (node (node (lf 12819112079) (lf 136353804124165) (lf 12819112079) (lf 12819112079)) (node (lf 69823216705583) (lf 138552827412570) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967054497) (lf 140750106165284) (lf 14967054497) (lf 14967054497)) (lf 3244303))) (node (node (node (lf 122887) (lf 3178833) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 1144026463994478620) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 846764700271378444) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 8560289170271767347292) (lf 2056395) (lf 2056395))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 1116987273641672748) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1153040261392826382) (lf 1712209) (lf 1712209)) (lf 974899)) (node (node (lf 3825410071) (lf 1144013270459334708) (lf 3825410071) (lf 3825410071)) (node (lf 16577454231) (lf 918836584605384762) (lf 16577454231) (lf 16577454231)) (node (lf 16711885015) (lf 8191345245313766752282) (lf 16711885015) (lf 16711885015)) (lf 69826975227999)) (node (node (lf 1318945) (lf 136347495645191) (lf 1318945) (lf 1318945)) (node (lf 175926021652528) (lf 1144046255204073562) (lf 175926021652528) (lf 175926021652528)) (node (lf 1153043565163249824) (lf 7305739412282139934768) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3195163))) (node (node (node (lf 335889) (lf 3178845) (lf 335889) (lf 335889)) (node (lf 11068532859376786243596) (lf 136347495645212) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59929625468941) (lf 8191147079233580695564) (lf 59929625468941) (lf 59929625468941)) (lf 1941677)) (node (node (lf 3288604689) (lf 14361526277) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328744) (lf 963882482120884270) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027432137) (lf 7969714097152671875092) (lf 14027432137) (lf 14027432137)) (lf 17114800375)) (node (node (lf 14563942553) (lf 112159112249420) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 8486430127586663841868) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605901) (lf 7674674284960909033504) (lf 68725718605901) (lf 68725718605901)) (lf 9445881521099197104318)) (node (node (lf 11611185315) (lf 1144052852877934716) (lf 11611185315) (lf 11611185315)) (node (lf 1459205866317692932) (lf 103364428587034) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118798886) (lf 1153025970023153712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1116988373152940060) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 120958896332892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 1153025970560024632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767374980) (lf 3539307) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 9297942734051098345516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1153042460281896972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911055)) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 8855473078959908634670) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14161584277) (lf 8117423157731438084116) (lf 14161584277) (lf 14161584277)) (lf 141303956054201)) (node (node (lf 51129505521677) (lf 1135020364855738446) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665325) (lf 1080981572138434638) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827023) (lf 1153030366995988512) (lf 1827023) (lf 1827023)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 102260621656092) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 7010429357724455305228) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1153035866567475262) (lf 909411) (lf 909411))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 8486430109994477797420) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 846773496498749454) (lf 114912858300559) (lf 114912858300559)) (lf 9445818464107210014928)) (node (node (lf 810731505810817156) (lf 1144009971790233646) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846777897163456660) (lf 1080981570393604148) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804116066455) (lf 1153018271696814102) (lf 135804116066455) (lf 135804116066455)) (lf 1711436586065756268)) (node (node (lf 12819062927) (lf 138552827412485) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 1135033564296872038) (lf 17114325179) (lf 17114325179)) (node (lf 14832836817) (lf 1153043561404153892) (lf 14832836817) (lf 14832836817)) (lf 3178773))) (node (node (node (lf 1171591) (lf 3342673) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 1080977167783411740) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 8191075021639542636556) (lf 13758980235) (lf 13758980235)) (lf 8389533805)) (node (node (lf 13892722831) (lf 3441023) (lf 13892722831) (lf 13892722831)) (node (lf 7583703085) (lf 9371981911925203976236) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 5903633724897170210836) (lf 62127843418129) (lf 62127843418129)) (lf 111830139851395718072385586)) (node (node (lf 5972893717) (lf 1080966174076698682) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270038) (lf 117660227158074) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777817) (lf 7674593220167616217120) (lf 1777817) (lf 1777817)) (lf 14093884496544902529086)) (node (node (lf 1319065) (lf 139646903238746) (lf 1319065) (lf 1319065)) (node (lf 175925618933792) (lf 9372081023002843512934) (lf 175925618933792) (lf 175925618933792)) (node (lf 843875) (lf 8191183127821809025072) (lf 843875) (lf 843875)) (lf 3490077))) (node (node (node (lf 598057) (lf 3162463) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 1117019159478976540) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 8117396131735627300876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999)) (node (node (lf 10805715087) (lf 6040027141) (lf 10805715087) (lf 10805715087)) (node (lf 1080961228892078224) (lf 927837186790375470) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948553) (lf 1153009475469443092) (lf 16174948553) (lf 16174948553)) (lf 17114783975)) (node (node (lf 50031738724379) (lf 1080976069681348684) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424494424216) (lf 1035945575730430028) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1567303803656044572) (lf 1153022670414479392) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 17249067257)) (node (node (lf 12148088997) (lf 927836086473162780) (lf 12148088997) (lf 12148088997)) (node (lf 13758963909) (lf 103365233893414) (lf 13758963909) (lf 13758963909)) (node (lf 131407143297191) (lf 1153030368069730352) (lf 131407143297191) (lf 131407143297191)) (lf 3375405)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 918833285130780700) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 17181409403) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 140750240579646) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 8855247897879028072492) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139655) (lf 1153002877996924942) (lf 44535523139655) (lf 44535523139655)) (lf 16040714415)) (node (node (lf 14161207443) (lf 918829990421299246) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 9372080992216517935150) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832672917) (lf 1153030366190682132) (lf 14832672917) (lf 14832672917)) (lf 1153058410315055288)) (node (node (lf 10478164982626875768844) (lf 14362402906) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 103916332548268) (lf 1117005965339344974) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114587351) (lf 8191327234213792120864) (lf 17114587351) (lf 17114587351)) (lf 3293449))) (node (node (node (lf 106501) (lf 3440973) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 1144016568389681180) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 8559955859918876213260) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 1153043563148984382) (lf 614443) (lf 614443))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 117659287633964) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 1153022669206519822) (lf 131405666967695) (lf 131405666967695)) (lf 9445818464106941382832)) (node (node (lf 152833727062022) (lf 117659824873524) (lf 152833727062022) (lf 152833727062022)) (node (lf 12819308695) (lf 1035926877187555380) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061472918) (lf 846764701210902554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224653501)) (node (node (lf 14966513807) (lf 139652339056645) (lf 14966513807) (lf 14966513807)) (node (lf 1564847) (lf 1144046261109768304) (lf 1564847) (lf 1564847)) (node (lf 14832771233) (lf 1153018272770555942) (lf 14832771233) (lf 14832771233)) (lf 3326229))) (node (node (node (lf 204807) (lf 3277145) (lf 204807) (lf 204807)) (node (lf 12550758563) (lf 14362034204) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 6789194529629104635916) (lf 1679437) (lf 1679437)) (lf 8389500973)) (node (node (lf 1187857) (lf 94560953008133) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 9372080991117006307372) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448525) (lf 846761402273316884) (lf 14027448525) (lf 14027448525)) (lf 137455463973042)) (node (node (lf 10268893333) (lf 1144016568994218042) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1135024766324801594) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 7305703374689027883040) (lf 51133398212635) (lf 51133398212635)) (lf 141304358953199)) (node (node (lf 11208532131) (lf 1144046255673950320) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 138001326899212) (lf 13624713411) (lf 13624713411)) (node (lf 15637979301) (lf 891816092124102704) (lf 15637979301) (lf 15637979301)) (lf 3277089))) (node (node (node (lf 1384583) (lf 3342687) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 1144046255204073500) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 140750105968652) (lf 114912724082829) (lf 114912724082829)) (lf 7584210991)) (node (node (lf 11879456909) (lf 136347495137285) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 9298086850338686091310) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 7010555462912068419604) (lf 6107586627) (lf 6107586627)) (lf 2023655)) (node (node (lf 10404369013426299748362) (lf 1135019265209892940) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11585104751532957843482) (lf 1144031966787518540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353229) (lf 1044938478381236256) (lf 16980353229) (lf 16980353229)) (lf 17249050865)) (node (node (lf 10846892702916925472774) (lf 1080958476085461020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630151028807) (lf 936845486160740400) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108013067185733798) (lf 8191345257408394657840) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 1035926877187244060) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 140751447810128) (lf 5973286983) (lf 5973286983)) (node (lf 16712016041) (lf 1044949475376562256) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743823) (lf 9371783753541599313964) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232238784527) (lf 7305631307199385174030) (lf 52232238784527) (lf 52232238784527)) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 117659421491207) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8486421107193269551156) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960373522580) (lf 8560280123490093989908) (lf 120960373522580) (lf 120960373522580)) (lf 1040507)) (node (node (lf 14966595739) (lf 131955757547525) (lf 14966595739) (lf 14966595739)) (node (lf 1564735) (lf 9371981930616901648462) (lf 1564735) (lf 1564735)) (node (lf 17248805085) (lf 6789194542823244169252) (lf 17248805085) (lf 17248805085)) (lf 3244301))) (node (node (node (lf 1155205) (lf 3408207) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 1035940071326973980) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 8117261023746805940236) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1153043563685855302) (lf 1941707) (lf 1941707))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 1135024765385277484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 1153025967741452302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 958547)) (node (node (lf 1761431) (lf 1116991671687872517) (lf 1761431) (lf 1761431)) (node (lf 16577405079) (lf 1144013269855060020) (lf 16577405079) (lf 16577405079)) (node (lf 1549304248486395928) (lf 8191147086930162090010) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1153060609606910140)) (node (node (lf 999903581619568790) (lf 131948912263173) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4228325425) (lf 1080990361923141722) (lf 4228325425) (lf 4228325425)) (node (lf 17248755873) (lf 8191210143922015158310) (lf 17248755873) (lf 17248755873)) (lf 3277079))) (node (node (node (lf 204805) (lf 3440987) (lf 204805) (lf 204805)) (node (lf 26941055082509) (lf 138552827412508) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 7305703363693911605260) (lf 44535388872717) (lf 44535388872717)) (lf 16175177933)) (node (node (lf 5435957263) (lf 112155286536197) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849681) (lf 9371756733043346669614) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595529) (lf 6789122476433113088020) (lf 132505178595529) (lf 132505178595529)) (lf 2023543)) (node (node (lf 10805780629) (lf 117661435469900) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 9372026955618059157562) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357895706) (lf 8191147090228696973344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304358887615)) (node (node (lf 10773096719422698307588) (lf 1144050653720461432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161633475) (lf 140754333843470) (lf 14161633475) (lf 14161633475)) (node (lf 15839297700) (lf 7674701315354766327856) (lf 15839297700) (lf 15839297700)) (lf 3309861))) (node (node (node (lf 1384581) (lf 3457383) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 6641611587432091074604) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1153025967607234572) (lf 114912724033677) (lf 114912724033677)) (lf 8523735119)) (node (node (lf 14027202705) (lf 139646432673799) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 1080981569990950958) (lf 1466531) (lf 1466531)) (node (lf 1728659) (lf 846777894947979284) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312)) (node (node (lf 18143888236565) (lf 117661569687630) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559963) (lf 1135019264605634636) (lf 105016045559963) (lf 105016045559963)) (node (lf 192420910940238) (lf 8117423164328507850784) (lf 192420910940238) (lf 192420910940238)) (lf 3195139)) (node (node (lf 11342766243) (lf 810743593928343580) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520195) (lf 140754334122032) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500754985) (lf 936852088934760504) (lf 66527500754985) (lf 66527500754985)) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 95663551791132) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 108864268427334) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175145191) (lf 8117423177522647384120) (lf 16175145191) (lf 16175145191))) (node (node (lf 1384601) (lf 3391851) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 8486285994806401679404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 8191291194421656813580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194319)) (node (node (lf 1812127763) (lf 1080958477495304236) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1116988373153300526) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352149) (lf 990895282047385620) (lf 14564352149) (lf 14564352149)) (lf 136905775325369)) (node (node (lf 51129237069837) (lf 1080977169192976462) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 9372081008709192351820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587351) (lf 7969885240535582031904) (lf 17114587351) (lf 17114587351)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 918836583665713180) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 6493920523659648335884) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 140752388063326) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 9150503889449974857772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364581849158054887438) (lf 8191102044336818536462) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 141303419363505)) (node (node (lf 10182836931263069331460) (lf 1116988373152940039) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846777897163571348) (lf 9371873829932193398836) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804250415303) (lf 7010483406417541988374) (lf 135804250415303) (lf 135804250415303)) (lf 2056379)) (node (node (lf 10403111055) (lf 136353804230776) (lf 10403111055) (lf 10403111055)) (node (lf 1432213954964701230) (lf 139652339056730) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 17248805073) (lf 7674701308757696561188) (lf 17248805073) (lf 17248805073)) (lf 3260687))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 117661569237020) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 7010483400919983849484) (lf 6107553867) (lf 6107553867)) (lf 1663147)) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288719405) (lf 1135001672419590188) (lf 3288719405) (lf 3288719405)) (node (lf 44535523156041) (lf 1153042460416114702) (lf 44535523156041) (lf 44535523156041)) (lf 811091)) (node (node (lf 5972893719) (lf 117660227510330) (lf 5972893719) (lf 5972893719)) (node (lf 16577257623) (lf 9371864826031473524794) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 1153043560733065242) (lf 14564384921) (lf 14564384921)) (lf 69826975096895)) (node (node (lf 2214830105) (lf 136348502523994) (lf 2214830105) (lf 2214830105)) (node (lf 175926021652512) (lf 1135043453861691482) (lf 175926021652512) (lf 175926021652512)) (node (lf 1153043565163184288) (lf 7674674293757002055728) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3244315))) (node (node (node (lf 598033) (lf 3195229) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 138546787336220) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 1153018271025725452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16980484301)) (node (node (lf 5436088337) (lf 14362386460) (lf 5436088337) (lf 5436088337)) (node (lf 8855234388183685070992) (lf 918829987535618094) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 8117288049742616723476) (lf 16174948557) (lf 16174948557)) (lf 16712130791)) (node (node (lf 14564139161) (lf 112156226453511) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 8855365009061525962828) (lf 16711622837) (lf 16711622837)) (node (lf 51133398229021) (lf 7969822190140798730272) (lf 51133398229021) (lf 51133398229021)) (lf 9408965512754617893054)) (node (node (lf 12148056227) (lf 783720896249823260) (lf 12148056227) (lf 12148056227)) (node (lf 13758931139) (lf 103364831240224) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 7674728336952530599984) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3244351) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 1135002771930857500) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 122058407960670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 8117504242315940200504) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1153043559793541132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911023)) (node (node (lf 12013707411) (lf 1144008872278605868) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 9298194936729743179822) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14832836805) (lf 8191210134026410508308) (lf 14832836805) (lf 14832836805)) (lf 136904835801273)) (node (node (lf 51129237020685) (lf 14362034181) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 1117010369157464142) (lf 139100906021045) (lf 139100906021045)) (node (lf 2089183) (lf 7969930276531855818784) (lf 2089183) (lf 2089183)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 1080966172666970140) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 7674512144379207122956) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 8191327250706466537534) (lf 909387) (lf 909387))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 9150512896649229615148) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945543) (lf 7674638246268285353998) (lf 122609573945543) (lf 122609573945543)) (lf 9445818464107210014896)) (node (node (lf 1237015) (lf 918833288956182580) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 1117010367412633652) (lf 12819308723) (lf 12819308723)) (node (lf 9076798002144061571270) (lf 140750106050582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436586065756252)) (node (node (lf 14966546575) (lf 138552827486332) (lf 14966546575) (lf 14966546575)) (node (lf 12819325103) (lf 1144040763551629414) (lf 12819325103) (lf 12819325103)) (node (lf 17248788697) (lf 6789194543922755797030) (lf 17248788697) (lf 17248788697)) (lf 3195157))) (node (node (node (lf 1237127) (lf 3178841) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 1117005965339246620) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 8560009903114404757516) (lf 13893198019) (lf 13893198019)) (lf 7584194637)) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 62125695672337) (lf 9298239971626505338924) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396576851988690042896) (lf 7969669061156398088212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023635)) (node (node (lf 3825475609) (lf 1116994970222804997) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675349635222) (lf 1035945574522470458) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711885001) (lf 6789194540624220913696) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902398014)) (node (node (lf 1319057) (lf 1080990363332509798) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 9372081028500401651824) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 8560118009296671146032) (lf 811075) (lf 811075)) (lf 3178785))) (node (node (node (lf 79791760605869320014184452) (lf 3244383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1135033558256893980) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939107644646129676) (lf 855787292689154060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584211047)) (node (node (lf 11879456911) (lf 6040027143) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 8486430111093989425198) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 6494001592850987663380) (lf 16174948497) (lf 16174948497)) (lf 17114783959)) (node (node (lf 10404368996933625331722) (lf 1117004865827602437) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1531963) (lf 1080981572004216908) (lf 1531963) (lf 1531963)) (node (lf 1567320846287601692) (lf 936852087324147744) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 17249067249)) (node (node (lf 12148121765) (lf 117659287257116) (lf 12148121765) (lf 12148121765)) (node (lf 1646789) (lf 936839988602601510) (lf 1646789) (lf 1646789)) (node (lf 135805189808295) (lf 8117504237917893689392) (lf 135805189808295) (lf 135805189808295)) (lf 3391789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 927840484519739420) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 17181925564) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 990899682778251332) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 963872586381869100) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139599) (lf 1153003977508569102) (lf 44535523139599) (lf 44535523139599)) (lf 1974385)) (node (node (lf 12013756563) (lf 927837189676056622) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 963872586918740020) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960776290500) (lf 8117504222524730900500) (lf 120960776290500) (lf 120960776290500)) (lf 1121531562716496056)) (node (node (lf 10805797015) (lf 126458199326725) (lf 10805797015) (lf 10805797015)) (node (lf 138551150198964) (lf 1135020364117262414) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587343) (lf 8191345248612301635616) (lf 17114587343) (lf 17114587343)) (lf 3326217))) (node (node (node (lf 172037) (lf 3457357) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 927853678659469340) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 5903651734897633214476) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 8191291225207982391364) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458745999) (lf 1035945573582946348) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 1044938477173276686) (lf 113813078204559) (lf 113813078204559)) (lf 9445818463007429755056)) (node (node (lf 152833659912198) (lf 98965106933812) (lf 152833659912198) (lf 152833659912198)) (node (lf 16577454265) (lf 1080962874132348980) (lf 16577454265) (lf 16577454265)) (node (lf 9076798001593970114710) (lf 8117288053041151606810) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224522429)) (node (node (lf 14966841495) (lf 139652339114110) (lf 14966841495) (lf 14966841495)) (node (lf 17114325167) (lf 1135043459901522040) (lf 17114325167) (lf 17114325167)) (node (lf 17248788641) (lf 8560118003799113007142) (lf 17248788641) (lf 17248788641)) (lf 3162391))) (node (node (node (lf 335879) (lf 3342681) (lf 335879) (lf 335879)) (node (lf 12550758539) (lf 126458199326748) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 846773496364531724) (lf 44535388921869) (lf 44535388921869)) (lf 7315497005)) (node (node (lf 1140973581) (lf 95666437472284) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 7600869301964008489006) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178595533) (lf 8117261028144852451348) (lf 132505178595533) (lf 132505178595533)) (lf 8389599349)) (node (node (lf 10805780631) (lf 927853678659469317) (lf 10805780631) (lf 10805780631)) (node (lf 3825639465) (lf 1144031965579558970) (lf 3825639465) (lf 3825639465)) (node (lf 52232909840411) (lf 7674638256163890004000) (lf 52232909840411) (lf 52232909840411)) (lf 141304358953183)) (node (node (lf 11476983971) (lf 1135043453861691397) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 855760901658624012) (lf 14161584323) (lf 14161584323)) (node (lf 15839592644) (lf 936852088397889584) (lf 15839592644) (lf 15839592644)) (lf 3326241))) (node (node (node (lf 1646727) (lf 3514795) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 1135043453861691420) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 7674701295563557027852) (lf 112713566560397) (lf 112713566560397)) (lf 8523735143)) (node (node (lf 14026940557) (lf 138546786828293) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 9371873826633658515502) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 7674638249566820237332) (lf 6107586579) (lf 6107586579)) (lf 2023639)) (node (node (lf 12550627475) (lf 1144026463994478597) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 1035940071327088716) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 140750106132512) (lf 16980353229) (lf 16980353229)) (lf 17249018097)) (node (node (lf 88859811084653856798556166) (lf 1116987273641295900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027628456416746422278) (lf 936845487771353136) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720617126) (lf 1153042462697816112) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 1080962874132037660) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 5903597691702104670220) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803273) (lf 140751448539216) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403045515) (lf 3359091) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 7600977387255553949740) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534087) (lf 7674566188674247294990) (lf 52232104534087) (lf 52232104534087)) (lf 111225344864161882050265136)) (node (node (lf 29139004497941) (lf 117659422220334) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 9371864822732938641460) (lf 103916265447573) (lf 103916265447573)) (node (lf 120960776175764) (lf 1153042460818767892) (lf 120960776175764) (lf 120960776175764)) (lf 1007707)) (node (node (lf 10805764239) (lf 131955757719664) (lf 10805764239) (lf 10805764239)) (node (lf 4228341807) (lf 126458199326810) (lf 4228341807) (lf 4228341807)) (node (lf 14967087265) (lf 846773497975144484) (lf 14967087265) (lf 14967087265)) (lf 3260685))) (node (node (node (lf 1220741) (lf 3440975) (lf 1220741) (lf 1220741)) (node (lf 3020251147) (lf 1080976068271767580) (lf 3020251147) (lf 3020251147)) (node (lf 15638143177) (lf 8191048000041778364428) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 8191345275000580702288) (lf 1941675) (lf 1941675))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 1144031964640034860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 7674728318260832927758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 958515)) (node (node (lf 1253401) (lf 1116991672560844852) (lf 1253401) (lf 1253401)) (node (lf 12819259543) (lf 9372026952319524274228) (lf 12819259543) (lf 12819259543)) (node (lf 1549304248486395928) (lf 1153018271965249562) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1153060609606779068)) (node (node (lf 999903581619568782) (lf 131950321729626) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4228325409) (lf 1117019159478976602) (lf 4228325409) (lf 4228325409)) (node (lf 17248690337) (lf 1153025969352065062) (lf 17248690337) (lf 17248690337)) (lf 3293463))) (node (node (node (lf 335877) (lf 3473755) (lf 335877) (lf 335877)) (node (lf 11068262641749675245580) (lf 139652339056668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132727140365) (lf 7674638245168773726220) (lf 51132727140365) (lf 51132727140365)) (lf 16175177901)) (node (node (lf 2214731789) (lf 112155286536199) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833321) (lf 963872586516086830) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948559) (lf 846764700808249364) (lf 16174948559) (lf 16174948559)) (lf 8523817079)) (node (node (lf 12416393365) (lf 117661435002887) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 9372062984415078187066) (lf 8120639513) (lf 8120639513)) (node (lf 104576584816600607743361050) (lf 8560081971703559094304) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445881521099734106334)) (node (node (lf 10773132748219717271556) (lf 1144050653250650119) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 945866985711370435) (lf 103364025933844) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1892455) (lf 7969849220534656024624) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 1646725) (lf 3211625) (lf 1646725) (lf 1646725)) (node (lf 130304812884133) (lf 6862972516317008347180) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 8117450174931155845132) (lf 121510062301325) (lf 121510062301325)) (lf 8523735087)) (node (node (lf 7674638256168252850316) (lf 783720902088310828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466515) (lf 1117010367009980462) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 7010591491709087449108) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164280)) (node (node (lf 18143888236557) (lf 117661569236999) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 1144026463994593356) (lf 103916399648923) (lf 103916399648923)) (node (lf 192422991355994) (lf 8191210140623480274976) (lf 192422991355994) (lf 192422991355994)) (lf 3260675)) (node (node (lf 11745435815) (lf 837765192095219740) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 103366441852984) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 1044938479991849016) (lf 66528037642313) (lf 66528037642313)) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 1035923578652311580) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 114361826566224) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016103) (lf 8191210153817619808312) (lf 16712016103) (lf 16712016103))) (node (node (lf 1646745) (lf 3457387) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 8855220876281263800364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8191345237617185357836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194287)) (node (node (lf 5570256915) (lf 1116987273641295877) (lf 5570256915) (lf 5570256915)) (node (lf 64324987297813) (lf 1135002771931217966) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832787653) (lf 999902481302142996) (lf 14832787653) (lf 14832787653)) (lf 141303956185305)) (node (node (lf 18143888187405) (lf 1135020364117164037) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 117661569335374) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827031) (lf 8191246169420499304480) (lf 1827031) (lf 1827031)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 927843783054671900) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 6789068428839538032652) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 140753059151976) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 963883581498310700) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 1153012773601722382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419314353)) (node (node (lf 12147925139) (lf 1135002771930857477) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 117659824504884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 7969714098252183502870) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 12819062935) (lf 136353804124167) (lf 12819062935) (lf 12819062935)) (node (lf 12819325103) (lf 1080990368768327782) (lf 12819325103) (lf 12819325103)) (node (lf 14966988961) (lf 7674728330355460833316) (lf 14966988961) (lf 14966988961)) (lf 3293455))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 113255738097692) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 7674566187574735667212) (lf 13893214411) (lf 13893214411)) (lf 1126030764565676202)) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695688749) (lf 1144008871808548908) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1153043559927758862) (lf 62127843434573) (lf 62127843434573)) (lf 811059)) (node (node (lf 2214797333) (lf 117660227526714) (lf 2214797333) (lf 2214797333)) (node (lf 855785096216887446) (lf 963883582437834810) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777865) (lf 846766900636844064) (lf 1777865) (lf 1777865)) (lf 69826438225983)) (node (node (lf 2214830097) (lf 138546787336197) (lf 2214830097) (lf 2214830097)) (node (lf 175926021586976) (lf 1144050653250650202) (lf 175926021586976) (lf 175926021586976)) (node (lf 1153043564894748832) (lf 7969822198936891752496) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3277083))) (node (node (node (lf 335897) (lf 3244381) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 139646433181724) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344237589254090412032012) (lf 846777894411108364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980484269)) (node (node (lf 5436219409) (lf 14361526279) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 8855355985369596788782) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432081) (lf 8191075026037589147668) (lf 14027432081) (lf 14027432081)) (lf 16712130775)) (node (node (lf 7969822190145161576596) (lf 112159246467148) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622825) (lf 9298086866831360507980) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 8117396142730743578656) (lf 68725718605853) (lf 68725718605853)) (lf 141304359002361)) (node (node (lf 99517413531813) (lf 837764092583575580) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931139) (lf 103365099675684) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 8117450194722365145136) (lf 131407277777095) (lf 131407277777095)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 1144009971319816220) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 127555966140515) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1153043562746331192) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 6862999537914772619308) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 6493920524759159963662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718415)) (node (node (lf 14161191059) (lf 1144008872412823596) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 9298239972726016966702) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836757) (lf 1153025968144105492) (lf 14832836757) (lf 14832836757)) (lf 1153058410315186392)) (node (node (lf 10478164982626875817996) (lf 14362386522) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 139100906021037) (lf 1135024767666978894) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579599) (lf 8117504229121800667168) (lf 140202699579599) (lf 140202699579599)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 1116994970222805020) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 8117234002149041668108) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 8191345265104976052286) (lf 909355) (lf 909355))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 9298086849239174463532) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 8191147080333092323342) (lf 131405666967751) (lf 131405666967751)) (lf 8892402629997261095088)) (node (node (lf 1252013892092182534) (lf 927840488210939956) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416606359) (lf 1135024765922148404) (lf 12416606359) (lf 12416606359)) (node (lf 8191327264458147414166) (lf 1153025968278323222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436586065690716)) (node (node (lf 14966841499) (lf 138552827412487) (lf 14966841499) (lf 14966841499)) (node (lf 140200551866543) (lf 1117024663345496176) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832836769) (lf 8191147093527231856678) (lf 14832836769) (lf 14832836769)) (lf 3227925))) (node (node (node (lf 1368199) (lf 3211609) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1135020364117164060) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 7674584201973245181964) (lf 13893197963) (lf 13893197963)) (lf 7584194605)) (node (node (lf 13892968591) (lf 3506559) (lf 13892968591) (lf 13892968591)) (node (lf 7583703081) (lf 9372026947921477763116) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226540187664) (lf 5903651739295679725588) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023603)) (node (node (lf 5972959257) (lf 1135009369605242938) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287171734) (lf 1080981570796257338) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711884953) (lf 846773497706709024) (lf 16711884953) (lf 16711884953)) (lf 14093884496544365527102)) (node (node (lf 1335331) (lf 1135039055815114757) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 16845865059) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1153022671488221232) (lf 811043) (lf 811043)) (lf 3211553))) (node (node (node (lf 1187975) (lf 3277151) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1144040757645852700) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 990895281510514700) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523751535)) (node (node (lf 14026940559) (lf 126450682527751) (lf 14026940559) (lf 14026940559)) (node (lf 3959840803) (lf 8855364992568851546158) (lf 3959840803) (lf 3959840803)) (node (lf 8855378520966094717072) (lf 6789194534027151147028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2089207)) (node (node (lf 10404369013426366930962) (lf 1117004865827602439) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11585104751532957909034) (lf 1117010369023246412) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810637) (lf 990895282852692000) (lf 1810637) (lf 1810637)) (lf 141304224751857)) (node (node (lf 6641602578041397330052) (lf 94564040146972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679557) (lf 103365904982064) (lf 1679557) (lf 1679557)) (node (lf 1108016365787996358) (lf 1153035865627951152) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 117659824193564) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 936853182742134846) (lf 4899528773) (lf 4899528773)) (node (lf 16175145129) (lf 140750643232836) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 837764094731173932) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 6493974567954688507918) (lf 52232238784583) (lf 52232238784583)) (lf 62129454063665)) (node (node (lf 14161240211) (lf 117659421491205) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 963882482523537460) (lf 103915996995733) (lf 103915996995733)) (node (lf 120960776290452) (lf 1153035863748902932) (lf 120960776290452) (lf 120960776290452)) (lf 1153058409375531192)) (node (node (lf 10805797007) (lf 126458199580774) (lf 10805797007) (lf 10805797007)) (node (lf 138551150198956) (lf 1144027563506221134) (lf 138551150198956) (lf 138551150198956)) (node (lf 14967087321) (lf 8560280130087163756576) (lf 14967087321) (lf 14967087321)) (lf 3178765))) (node (node (node (lf 303109) (lf 3490125) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 117661435002908) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 6493947545257412608012) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 8191345268403510935620) (lf 1958125) (lf 1958125))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 1080981569856733228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 140750105985038) (lf 131405532684431) (lf 131405532684431)) (lf 974965)) (node (node (lf 1253527) (lf 1035926879268028468) (lf 1253527) (lf 1253527)) (node (lf 12416508055) (lf 1116991671688183860) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 8191075029336124031002) (lf 1777753) (lf 1777753)) (lf 139104127525053)) (node (node (lf 855771900466610318) (lf 139652339056647) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 2089151) (lf 1144050659156279416) (lf 2089151) (lf 2089151)) (node (lf 17248755921) (lf 1153022670817132582) (lf 17248755921) (lf 17248755921)) (lf 3211543))) (node (node (node (lf 598023) (lf 3359067) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 131955757547548) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 7010555458514021908492) (lf 42336231399437) (lf 42336231399437)) (lf 1974509)) (node (node (lf 2214731791) (lf 95666571690012) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849709) (lf 963869287981154350) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858316945) (lf 8191048004439824875540) (lf 114912858316945) (lf 114912858316945)) (lf 8121131061)) (node (node (lf 12416393367) (lf 927853682350473292) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 1116994970223067194) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961290) (lf 7969786161343779700768) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141304358953151)) (node (node (lf 801734203301724323) (lf 1135043454465704056) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13624729795) (lf 103363623280654) (lf 13624729795) (lf 13624729795)) (node (lf 15839592612) (lf 990895283926433840) (lf 15839592612) (lf 15839592612)) (lf 3178789))) (node (node (node (lf 1187973) (lf 3359079) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 1144050653250650140) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 8117423153333391573004) (lf 121509793849485) (lf 121509793849485)) (lf 7449927759)) (node (node (lf 11879587985) (lf 139646432673797) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 117659421851694) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 8117360107336654782484) (lf 1761491) (lf 1761491)) (lf 2039929)) (node (node (lf 12550627467) (lf 1144026464464650316) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1080976068271882316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 7674701306558673305632) (lf 1826911) (lf 1826911)) (lf 1157564759124410608)) (node (node (lf 10847144904496058220550) (lf 1135001672419213340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 990888681689284656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1153043562209460272) (lf 1908841) (lf 1908841)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1116991671687872540) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 7674485122781442850828) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803241) (lf 140751985410136) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 963882481986666540) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104534031) (lf 1153009475066789902) (lf 52232104534031) (lf 52232104534031)) (lf 13577312605488510795824)) (node (node (lf 83417800140907063963435012) (lf 95663551791109) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 963883582035181620) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1153043560330412052) (lf 119311441748167) (lf 119311441748167)) (lf 1007675)) (node (node (lf 12819112087) (lf 131955757547527) (lf 12819112087) (lf 12819112087)) (node (lf 8523341883) (lf 131955757547610) (lf 8523341883) (lf 8523341883)) (node (lf 14967054545) (lf 7674638258362913259556) (lf 14967054545) (lf 14967054545)) (lf 3162383))) (node (node (node (lf 1351813) (lf 3457359) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 1117004865827602460) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 6493974566855176880140) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1153043564356943952) (lf 1958091) (lf 1958091))) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 1035922479141044268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 1153030365788028942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 974947)) (node (node (lf 1677910037) (lf 1135006071070359604) (lf 1677910037) (lf 1677910037)) (node (lf 12013854871) (lf 9372062981116543303732) (lf 12013854871) (lf 12013854871)) (node (lf 1777879) (lf 140750106083354) (lf 1777879) (lf 1777879)) (lf 1139548160517701820)) (node (node (lf 999903581619536014) (lf 131950455947354) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4228259873) (lf 1135033558256894042) (lf 4228259873) (lf 4228259873)) (node (lf 1153043565163249872) (lf 1153043561538371622) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3326231))) (node (node (node (lf 598021) (lf 3490139) (lf 598021) (lf 598021)) (node (lf 11068532859376786292772) (lf 126450683035676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132458639373) (lf 7969786150348663422988) (lf 51132458639373) (lf 51132458639373)) (lf 2072813)) (node (node (lf 3288473613) (lf 113254932381701) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 8855274920576303972398) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448465) (lf 7010483405318030360596) (lf 14027448465) (lf 14027448465)) (lf 8121147495)) (node (node (lf 14563877013) (lf 117661435486284) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 963883583645794380) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 1153018272367902752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445881521099734106302)) (node (node (lf 95119098552483) (lf 1144052852273938437) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 936830092997951508) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 8117423173124600873008) (lf 57731273252903) (lf 57731273252903)) (lf 3162407))) (node (node (node (lf 1253521) (lf 3309929) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 7527055302971760164908) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 8191237151226128269324) (lf 130306155323533) (lf 130306155323533)) (lf 7449731119)) (node (node (lf 1204243) (lf 783720902222528556) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1135024765519495214) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 8117396136133673811988) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466033208)) (node (node (lf 51129505521691) (lf 117661569704014) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399583387) (lf 9371981929517390020684) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576329145188302926) (lf 1153025968949411872) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3293443)) (node (node (lf 127005338443943) (lf 918829986595848220) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 936849884207251512) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960348811304) (lf 140750106329144) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3326265))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1080959575597105180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 118759873077336) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 8560145035292481929272) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1646761) (lf 3506539) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 9150368781461153497132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 8560280119092047478796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718439)) (node (node (lf 10134659219) (lf 1116987273641295879) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 1144009971320176686) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832787605) (lf 140750106034196) (lf 14832787605) (lf 14832787605)) (lf 141303956185273)) (node (node (lf 51129505521685) (lf 1135020364721520718) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227823600260169882) (lf 1035945575864647758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587343) (lf 8560181050895361425440) (lf 17114587343) (lf 17114587343)) (lf 3383707))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 117660226895900) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 846758103201513484) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 8191291221909447508030) (lf 892971) (lf 892971))) (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 927836087278747692) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 6789194530728616263694) (lf 114912858300615) (lf 114912858300615)) (lf 132506789224625)) (node (node (lf 12147957909) (lf 1135002772535476270) (lf 12147957909) (lf 12147957909)) (node (lf 846776247694688404) (lf 1035945574119817268) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118211661586583) (lf 1153009475603660822) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675347548)) (node (node (lf 14966546583) (lf 136353804247160) (lf 14966546583) (lf 14966546583)) (node (lf 1564859) (lf 1117019165787357286) (lf 1564859) (lf 1564859)) (node (lf 17248805025) (lf 1153042461892509732) (lf 17248805025) (lf 17248805025)) (lf 3326223))) (node (node (node (lf 581639) (lf 3260753) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 1035941170838618140) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 8117288045344570212364) (lf 13758980291) (lf 13758980291)) (lf 1941613)) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 7583703087) (lf 9150620983040286703660) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434513) (lf 1153049057485979662) (lf 62127843434513) (lf 62127843434513)) (lf 679987)) (node (node (lf 3825410069) (lf 102263641817146) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287270054) (lf 927843783860142138) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2040025) (lf 6494001599448057430048) (lf 2040025) (lf 2040025)) (lf 14093884496544902529118)) (node (node (lf 1297054836503805968) (lf 139646433181701) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1441185969377509408) (lf 1144052852273938522) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1153042465383121056) (lf 8117396151526836600880) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3391773))) (node (node (node (lf 598041) (lf 3277149) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 1080990361923141660) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 7674674273965792755724) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906480301)) (node (node (lf 9731956877) (lf 14362402844) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026295952) (lf 963883581632528430) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579089) (lf 8560009907512451268628) (lf 132505178579089) (lf 132505178579089)) (lf 2040055)) (node (node (lf 1269787) (lf 1080976068271767557) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 117661435117644) (lf 16711622809) (lf 16711622809)) (node (lf 68725718491165) (lf 8191183119025716002848) (lf 68725718491165) (lf 68725718491165)) (lf 17249067261)) (node (node (lf 11611218085) (lf 918828887084204060) (lf 11611218085) (lf 11611218085)) (node (lf 1614019) (lf 936838889090973732) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 1153029268558086192) (lf 128108608413863) (lf 128108608413863)) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 837768490630152220) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 17181409379) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915945) (lf 936853188714823742) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812045835) (lf 3408241) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 810742496966901804) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 7674512145478718750734) (lf 1695823) (lf 1695823)) (lf 17114718383)) (node (node (lf 10403111059) (lf 810743599364210734) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 9372026949020989390894) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564237461) (lf 8117450179329202356244) (lf 14564237461) (lf 14564237461)) (lf 1153058410315186360)) (node (node (lf 10478164980977407000588) (lf 14362034183) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100905971885) (lf 1144031966921736270) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967038159) (lf 1153035864554209312) (lf 14967038159) (lf 14967038159)) (lf 3260681))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1135009369000722460) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 8191020978444014092300) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1153042463637340222) (lf 811051) (lf 811051))) (node (node (lf 81000834017453136398098436) (lf 3539321) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 9371873825534146887724) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 1153018271159943182) (lf 114912858267791) (lf 114912858267791)) (lf 9445818464107209818288)) (node (node (lf 1252013892092182534) (lf 117659824857140) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308711) (lf 1144031965176905780) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061571222) (lf 6493974574551758274586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347548)) (node (node (lf 12819030159) (lf 138552827502716) (lf 12819030159) (lf 12819030159)) (node (lf 17114325179) (lf 1135039061855010928) (lf 17114325179) (lf 17114325179)) (node (lf 17248788689) (lf 8560081975002093977638) (lf 17248788689) (lf 17248788689)) (lf 3277077))) (node (node (node (lf 1630343) (lf 3227993) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 1144027563506122780) (lf 11745452171) (lf 11745452171)) (node (lf 927853687049044106) (lf 7674593209172499939340) (lf 927853687049044106) (lf 927853687049044106)) (lf 8389501005)) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703057) (lf 9372062976718496792620) (lf 7583703057) (lf 7583703057)) (node (lf 12396716465226405969936) (lf 6493947549655459119124) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1728691)) (node (node (lf 5973155865) (lf 1144016568860000314) (lf 5973155865) (lf 5973155865)) (node (lf 1107989973884518550) (lf 1117010367815286842) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52233044189211) (lf 7010555469509138186272) (lf 52233044189211) (lf 52233044189211)) (lf 115457101795695841518534718)) (node (node (lf 2617548835) (lf 1135039056419192944) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 103363489062924) (lf 13356277955) (lf 13356277955)) (node (lf 15906709701) (lf 855787295105073200) (lf 15906709701) (lf 15906709701)) (lf 3244321))) (node (node (node (lf 1253511) (lf 3318163) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 1135039055815114780) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 999902480765272076) (lf 114912724082885) (lf 114912724082885)) (lf 7584211023)) (node (node (lf 10805715085) (lf 131948911755269) (lf 10805715085) (lf 10805715085)) (node (lf 1482931) (lf 9150512897748741242926) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 846773496901402644) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 10404369013426366930954) (lf 1135019264605519877) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11585104751532957909018) (lf 1135024767532761164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2072797) (lf 999902482107449376) (lf 2072797) (lf 2072797)) (lf 17249050873)) (node (node (lf 1368103) (lf 1035922479140667420) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 855780692867924016) (lf 1630279) (lf 1630279)) (node (lf 1108016365787996326) (lf 1153040263674527792) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3506477)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 98962086723612) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 140754334236734) (lf 5436416071) (lf 5436416071)) (node (lf 16712016073) (lf 140750777450566) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 9150422824656682041388) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 846764700405596174) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992464)) (node (node (lf 7748434236364146507923) (lf 117659422203950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 918833286070501428) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761350267028) (lf 8191345242015231868948) (lf 118761350267028) (lf 118761350267028)) (lf 1024123)) (node (node (lf 12819112091) (lf 126458199597158) (lf 12819112091) (lf 12819112091)) (node (lf 138551150149804) (lf 8855473096552094679118) (lf 138551150149804) (lf 138551150149804)) (node (lf 14967087313) (lf 1153043561135718432) (lf 14967087313) (lf 14967087313)) (lf 3195149))) (node (node (node (lf 565253) (lf 3359055) (lf 565253) (lf 565253)) (node (lf 3020251171) (lf 112156226453532) (lf 3020251171) (lf 3020251171)) (node (lf 14564335817) (lf 846761401736445964) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 1153035867104346182) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 1117010366875762732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 8191210130727875624974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958563)) (node (node (lf 1237139) (lf 1080962875541815348) (lf 1237139) (lf 1237139)) (node (lf 16577405095) (lf 1135006070466101300) (lf 16577405095) (lf 16577405095)) (node (lf 189121973256216) (lf 8117360110635189665818) (lf 189121973256216) (lf 189121973256216)) (lf 1153060609606910172)) (node (node (lf 999887088542466190) (lf 139652339130494) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 17114325167) (lf 1144052858179534972) (lf 17114325167) (lf 17114325167)) (node (lf 14564335777) (lf 140750106181670) (lf 14564335777) (lf 14564335777)) (lf 3227927))) (node (node (node (lf 139269) (lf 3391835) (lf 139269) (lf 139269)) (node (lf 26941055131661) (lf 136353804124188) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 7231916387398939181068) (lf 51132727140421) (lf 51132727140421)) (lf 16980517101)) (node (node (lf 3288473615) (lf 98959536390149) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849705) (lf 810743596478529582) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027448521) (lf 6493974571253223391252) (lf 14027448521) (lf 14027448521)) (lf 8389566517)) (node (node (lf 14563877015) (lf 117661435002885) (lf 14563877015) (lf 14563877015)) (node (lf 8120639541) (lf 1144016568389943354) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 8117360113933724549152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304358887647)) (node (node (lf 1351717) (lf 1144050653250650117) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 936826794463068174) (lf 14161600707) (lf 14161600707)) (node (lf 15570862244) (lf 140750106263600) (lf 15570862244) (lf 15570862244)) (lf 3195173))) (node (node (node (lf 1253509) (lf 3424615) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 1144052852273938460) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 8191210129628363997196) (lf 130306155323589) (lf 130306155323589)) (lf 7449927727)) (node (node (lf 14027071633) (lf 139646903238684) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 1035945573717164078) (lf 1532083) (lf 1532083)) (node (lf 1728707) (lf 1153018271562596372) (lf 1728707) (lf 1728707)) (lf 66527500640313)) (node (node (lf 102264984453258) (lf 117661569236997) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559987) (lf 1117004865827717196) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451407) (lf 7969849211738563002400) (lf 69825364451407) (lf 69825364451407)) (lf 3162371)) (node (node (lf 10847144907794593103878) (lf 1144008871808172060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 140749300326448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 1153049059767681072) (lf 66528037642343) (lf 66528037642343)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1135006070465789980) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 5682263784414951669772) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579047833768) (lf 140752253845596) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 918828888023990316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 7674584203072756809742) (lf 52232104501263) (lf 52232104501263)) (lf 13577312605488242360368)) (node (node (lf 10182728842672787832836) (lf 95666572050478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996881045) (lf 927840485325258804) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 6493974572352735019030) (lf 119311441748119) (lf 119311441748119)) (lf 2072827)) (node (node (lf 14966595735) (lf 131955757736048) (lf 14966595735) (lf 14966595735)) (node (lf 8523341871) (lf 136353804124250) (lf 8523341871) (lf 8523341871)) (node (lf 17248805081) (lf 8560081973902582349860) (lf 17248805081) (lf 17248805081)) (lf 3211535))) (node (node (node (lf 1613957) (lf 3490127) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 1135019264605519900) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 6789122472035066576908) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 1153043564893814872) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1080958476085837868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1153035863346249742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 974931)) (node (node (lf 2214797335) (lf 1144013270325116980) (lf 2214797335) (lf 2214797335)) (node (lf 12819161239) (lf 963882482926190650) (lf 12819161239) (lf 12819161239)) (node (lf 16711885015) (lf 8191210137324945391642) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 999903581216882830) (lf 136347495645189) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 3825606689) (lf 1135039055815114842) (lf 3825606689) (lf 3825606689)) (node (lf 999920078052524192) (lf 846777896827027504) (lf 999920078052524192) (lf 999920078052524192)) (lf 3162395))) (node (node (node (lf 204817) (lf 3539291) (lf 204817) (lf 204817)) (node (lf 11068532859376786292748) (lf 131948912263196) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551661581) (lf 8117360102938608271372) (lf 59928551661581) (lf 59928551661581)) (lf 1941709)) (node (node (lf 5435957261) (lf 113254932381703) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 9371783754641110941742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595473) (lf 7674566191972782178324) (lf 132505178595473) (lf 132505178595473)) (lf 8523800679)) (node (node (lf 12416458905) (lf 112156226453509) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 927853679464792140) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 846777895753285664) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 99517413499043) (lf 1144052852743716988) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 103364160151574) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 8191210149419573297200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211559))) (node (node (node (lf 1384593) (lf 3342697) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 963865989312004140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 8191246158425383026700) (lf 130305886822541) (lf 130305886822541)) (lf 16175194343)) (node (node (lf 1543675923) (lf 117659287986220) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1144031964774252590) (lf 12550824083) (lf 12550824083)) (node (lf 14832836819) (lf 8560117993903508357140) (lf 14832836819) (lf 14832836819)) (lf 141303956300009)) (node (node (lf 15944730714125) (lf 113255738097669) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 9372026965513663807564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 192422991355982) (lf 8191237162221244547104) (lf 192422991355982) (lf 192422991355982)) (lf 3326211)) (node (node (lf 15503532199) (lf 927837185984806940) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 104466221916222) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757367775272) (lf 7674701319752812838968) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p28388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc27e1c36306493f063428fbf849a0e9415f4fbd80ea01e416f4fbb8d021d727dcc63f05053ede33f85ee9f6b3a444074fb38d06136c3544fb1846a0a7a7d7c6e50a821c327d6c5470e193eae17b83469f5318442e94fa78a7e14aa7d2c5470a2d030e02080c29f4719cc2ef478d91461e3403547d39092071c40687d29f4305540444f9f90961ece45887b29f3b15340444f8982be3e2244ec8b9113a1b227c8c1c71f221eda3cbc797023e21343d5c8b30f551e5e20f853a825f03fc097416f82de1e5a7cdc54d1f2d3e66025804d069d227e455889f0d913e5e27580888ff322e43fc484f9146213a7cac7cb0f3b22c43ce4f93909e3e4645187ce9ef73dec5d04f8f91661e5a7c6c13906953e2e0b08f8981ea02227c3c0f701113e162a387108f1f01ac3c788509f07213c45188449f0303b40444f7f9c9e0f027bec53f0a5d3dee2bb8b8c9ef30b547bbc68505753dd61b88f6f0ab93dce1eb83cf0a253dc6328872c9e331c843478f189edf202440c885e9edb1c8437486870eb93b4638f8ed0907f21cc41f4f6b82c608b47b4c0f901113a6638e81690ac63a627b3c819101121e644a88789ecb101c2f648c391861ffc3a4c7190e921b041b64f639d2222d27afc69905820ada31bc6370c6a3d7a7b0c6370c6a162c7afc3b51c8d20de46288369ebb1b7c33987469e073a6c7814f5b9c8a3d6611683689eaf0b0c1e24f55888a120a7a9c43501113d463e587bf91621efa7a7c78f00d53d36115861e9e7f14f479f47878f0e1d1a769c66d0e8d22164428632916f1bac3ad47818f0222da42bc4c50d391e1e2b2871b1186231c3c38781116a215c76986250e593c1e1268f069de71c6c220864f1de53d2e12686449e933c2c3224f478e4609341d6868f0ec61b341c34f45819a12ea7a1c3ed0905215638d8e9b10aa3c0a7a0c2471da93cfe27a852e9d3b1c8c12683ad0d1e0dfc366876290ab21543a387870d6a3a7279ec8c510a93c0e38d85590aae18ac781474d8e321d3279dc6790e993ce645b88b910213a6e38b88c3118e1e1c3c088b510ae3a6a730c7231cc13cde12981751e030e9c7804ed58e460bdc76a4f358e460bdc1d383809e6713dc27c802e9e6304e40dc4f2f9d961fc2172c0c905bd0b86172807f05c13cb639183a91c8d3cae39183a90ec53ca63798139069d3c9e379834e8a6304e4296c5310d9614b2792c6830c893c8e226844b005d3c8676f8f1f8e321b7c33987488bc717242f14f1d8d12101c37785f29e37111477a4f19875a1d7278bc3b30eb93c56112821f0ba922063c388810c65217641a88730fdd1e0e3c1885c9e2715943934f0785ee059c3918f069e23193c2b087278aee1c647878727116a1e1c42a88c31ced3c3e2bb84430cf21c6435a86b90e8e3a342aa4f0d9172215a785c449088e00ba746ce8d10ad0f6605183d9022a00ba154c2a905cd3c2616486989e0f0eac1c34f0590ee2322781c6bf0e8d3c0639182f7070d20ce44a88329dff1934262843f015211a277ec6991df722dc45c888e9df339344464ef78c9a3b5c34c87f1118a223277ac6671d693bce463878110ae230c3c388b50ac21c9c35c85549de319b4777c7190e913bb6164869c9dd719742ea4ee99afa34340c28c789dcf0334772c24d07560aea771c24d05753b86379813906913b7e76588c29dbb1e1c45a87289db71b3c2994877915621da76cc23d053d3b5e11a82c5053d220e44186329dab0e9c1bf4e839d061d3a769c71b0aca155435c872a8e8f1c643a34ed18ade1cda767c16306d13b3642a8ecb918a22d23fac8950fe93b263fa889511951e3e445878e82230bec368811106913b1e1e7840a816b00e413980b49d8b1eac0b7c8b30f9905b60b7800902d93b0e086810b0da13b06178837e9d7f0bbc1a44e4980760bbc17d81289b171bc47244d83885612b42764d819b02360c20b8d8a9b0310642118d809d7b00ec0ad80889d7717a43224eb9809e0f5422284089d6f10a421584829d6b1c8c12386449d671a2422286449d63013411180889d5f04240944ead8212056c0944eab809e10bc0444ea580723a92754c7210dd21b42753c2791d413a96084831d02513a8e33382809d4300e405a47d791661f5a413c8b1104d3a7e27080889d3b22d43974e9b8aae156435c86250e5d3a661b986c70ab53a5e38f865d0e713a5621c80888c47188c39788b50f0e1ffc44d836d0c5e1b22311c6230c4e1b241b6889f1156200a749c691097d3a4646287fe9d1f068c1a74e8d8f02231a745c139037d3a260548c789d0f07ac1414e858e320e8433d823d0e9a3a0e73283709d0304e42974e7f85e20c9a73ec7b711461e8273dc6f30da139e60eb82c104b939de38c867908861d1c35f85549ceb08e41b84817919e0f143c2c785102d39ce219870c9ce30bdc3684e6f8e5a189c1b64e6d83d639ae1f685d89cd31b5c32887289ccf1c8c17b837e9cbf0dbc35d8e5e9ccb231c400c8b91001398e175836c9cc30bdc126837e9cbf0dc431387289cbb10d430f4e5b8e32215442b87870f0222d446387270c421d1a72cc79d1162210272bc633118e220e45c88829cab1b4c32787289ca71b541ab86fc9ca30b0c33d839f07821d24727c80f1c9b23144614e4b81520632724c68b040a17ca723c6ed0ec5391603e808305d1390e11e8239150d) (ReplayFast.packedGroup 6 0x3eb63708fac9ff70bc47fd8ec0a0c73c8c32250618e5e3b7c3a550498ebe1d843669048a04f1a24813505d8dae417282fc6e10ebd4176328872e961319ec584505b8dae1cba82cc65104b93b5e3278ed6a0af07ac2ea505585e20e02737c67d1cdd414e1298382a0a317d42f74b63888611045b1504f8dae1caa3c9c793116941363c687a0a09717d42ea50498c7e0dfa823c4f50a2941161f185129b2316ec2da8d90a08709ec322504183d640fe33085d8a07b0e2c39e503b8d22191281cc871100540de17886d0a06b1b6c3698e5aa0671e043975031848e3b02817c25104a63cca816c1df050140ae0af8088a0531f240c65027880e12da812c6051ec5408e37486870eb5408632887289cb7396c2aa86250c561cbc76f8746a03f17d41f785eca03b14d437c501b9dbe1ca280cc3cf0811152e2a5860d0e19405e27a85129b1f363c6c484971939405676183110251404e1ef882500d5404632e8736a01f21cc4524e738c2e39ca1f4c65f07d2174a806c65d0ba5402e3c088a6a01313742e250078462187a802c56f0a29400e0ad8128a00309341bf4fff9dae15627fbc2eb06dd3fd676181289fdf15b42e34fa387da144a7cdc56d07da13d429e85129e871344222865f0ada3d0a7c4c65f1e853dd6370875a9ee3193c3974f638cbe0fb42e94f179d9a1caa77bc65d1da13b5e766872e9d333d8c1b84e838cc615cc39b4e818b0e1d6a73bc4430aa90dd611e83749ceb08bc30f4e6f846a221225cc63d0971398e1e7840c9cbf1c747ba46238e2e188a728c7171cdd30e62748f9a918b110474c48b9858a3bda459c7171cbd22c638c8e50915715dc73b48a98b923fda451c6f31d0122863908f169137061c61c48958e3a398a097c043025d224e2e48fa2911708b47c448898e3a39d2443c7171ee121d63388ed686e31c741b8411d806604722efc5c90bbd076601a81d883b700d40ed43df806e0f7a1f0c03707c102ae01880aa815b00c405640af806202ba099c043026504c60218130825b010c096412180660482060c0410181031602080c483e701140f941f5808a07d20f8c04503e107de02281f6824700cc091411f8066047a1fac04707e90fde02383f687e7011c1f9474b8e321d2a2f0c5c90bc11fae45c87ea8f8f22e43e34793918a1e4a439c8c510e91dee445877a9043222c41047e391161f8a3cdc88b0f351e8e44587a2908f222c423482b911620aa40fc8a3103d1f8645187e08f6f228c3db47ad91461eb241ac87310691f2643987c8910b2254442487f912a224a438c8ab11511fee45587fa901b20344384825901a209243ec80d10fd214e406885290932034424482d901a20b2437c86f10f91f9643787e48fb321bc3ec477991661de2431c8b310c52076459881c8f8322cc3e0477791621dda434c8b110d11f7645887dc8d932284364479391361b22319c8890c651e46443863280d71e4c035478b8f2201aa3c4c78b00d51dfe3c4806a80271dfc009477b8ef6004a3bec77d00251de63bc801290330e8433d871902d208f4741480990122064467874e9e771c6479d436d8e3a0db21bac71d06e90dbe38e836e86e71c741b9472f8e2e1cba396c7170e59395638b8e548e9f1c643a745598e3615622aec71b0ab9155638d85548aaf1c6c2ab455b8e36156a7f1c04f1fe93f7632d8fdc9f771c847dd4fa989a63f8a7bcc2431ef122de39088b6816b03c405a4ec7809e3b1a773c6911dcd3b063918ec09d5b00ec7564eaf80763aba752c15b1d49081e0268206881b013c2064411809e1042205c04f081510260278408881f013c207475f8e421d7a3aec7210eb91d8639087608eb71c843ad47638e421d8a723c7211c8d0e1e39183868e771c7c39d40bb807202ea05bc039016d04a601d8128819f012406740b9807202e205ec039017907b601e81ec86ff1c8c1bf43818e460e021c1c72307050e1639183849cd31c5c734473d8e3e1cf239cc71f0e711cde38f8736961b1c5c7f74acb8caa3ea23bbc77700252a2656582c705922a22565cb0d05862b2a7fec40d07ae1b427fdc25304a21b447fcc4fb09fa00ba3cbc149006e1e5a7fbc6730bc13fd61ea840a8573012402682b89dbb081476e4ff38c221c327f8c2f7074e3ca27f7c71b0e322f1a7f6c04f0a593f7616e8fdc9fd71b7c5d44e818b0a3a026ddccb9052636ea7f0c3671fc139ce73985d29fd31b9429f8710961719ec3398b0a9fcf13d428b4d0998ea34240c28d789f3b152c7ce4c3982f2061461c454d8a9a17127f2c5050da13f8e341844509753f861b2808899bb33740c38189185d337668b81851909310e6218cdd031635e27efc5c7033216f27eec68309be1aba7edc6e706ce04d41a444d98d06186c26c86a89f93202440c8fc88fff1c5c3ff4fd98abe3f527ebc351060d230e38b88c29fab00ec01f8fd48e531c5c3944f198dc23c623f6c8950fd93f562a3851a9fa71a0c26d84bc9fa3393c1e1472b8e2e1caa731c23d1cc53b7630386e31f6d099613286449d9707bc160829e9a631a0c26d86ae91871ca476588c2907b225441e4c37986e31040bf8d30986f05e40c28c368fff3b743ff4fcf91821e141e04f218e2e3c84394451d8a3a1b427e6c03f1f513f2e17583069f93233c78f4fb185863ec27e3c393050d3f1601d803d1f870bbc7e147f1918a)) (q (ReplayFast.packedGroup 6 0x3aba8b8c04b009206fa8b7c02f07c6120a888c23102be4442891d123114945b62b68fa2a2d719fc30386a88f8b1e8c3e25169a006145a8b3c65720e1459627a86d0a2c71b9c1a446b384f21212358c6b30c6a1ac28a3c65909c61aa289fd147227d4586766855a9f971ba47e5515fa0423bec4ff515d8e5e402c37c4f2b8d1a161c7954e818d1a1da4740515b8dda281a6b0cd531aea0ee46b0515990e622d28abc8bd10fe1a5a8aac4070dde14aa8a3c4f5140144fe73d8a00a0eb1b9c5034ffba0361d1a7f8c6630ae61cf27e5c3a9221939c627a8e7a940f1c8c73849f99ece233c77749e38d021dac83a43d387a6282a298c58f0a612356777862d06d90f4e1e98a0291a71bec43888908aa70b2412e455186ae3f2a1e9c65d1c82154c2fa914b14123bdc3b38a0d0ee2281c2a889fb0cba174c89f82f70e3e17dc50286f10da20f4c1cc8ffb13c60b2432685d503ae19b436d91470e660e2c4fc835711a6204444788a7118e0f2434e86fd0e8e070426085350aea16fa469c2f711a623543f5825d04660e1c0ba8115005e080c7f88a00a27f3bdc3b88a071ff6278c164914b14121d9c506855113f6197433686db1dde233c3c2856f0e7a0e2c1e0835713f13fee2a889fb1e1319747844553a296282477b8767141a1dc4503855113f61974336855313fe278c784c38d1c8127fe3268f088aa71b6c8a388d311aa224444688711c9a1bec7778357073227e4500838b0de63fea2a8c65d1dee1d9c506914b14121b6c3b88a070cda0e7477788c71002232443888cb10fe451c2a885f50df60d5c4fc855313fe39062b7873c93ff45541c7913e8aa73bdc3b88a070ece2834336862508821a644fe82c90ae2278c1c7873c8aa33bdc3b38a0d2296282436d8771140e19b41ce8eef118e20048ab8631088611044ff89fd09a215c439e836d06e20bac2a985510b1227e471d8e41071e1a541708df0a2af3bdc3b38a0d2296282436d8771140e19b41ce8eef118e200446487fb228e15bc39e91550472278c1c789f906ae0bac18381d70ba945561ce914d06da193417589e3071e27e28a9c6571da14546301867f0d5122de34088b6a29f22043f4509da13a3bba44ec35705d6227445386faa013072c804514b8ede3bda8a3d147141619748a58a070ee23b428a5d147141619748a58ed0a29b19b41ce90c8a2971aec35a87670ede2834504866d0daa27e42b7873d07160e3c4fd89e322930e7411c90c4a28f1b4c50485471402451627a88a29f6b3ed41e051438e421bb48714897906a225a8a0c23906d944fe11c89e2a27b17d41608698a2770fb456551398bea3d8a89bc6f10da144d63b38ed09eab13447aa4e6d8cce39b2899c3e307b544c63668320a25f0fb432f85d9063e1462894c31f0a35247e324912d0abe15942b387290da61b5c56b8ae307da197c2ec803d03c6247c58185470a26146c27c81271e1644a2896c6490e5907ae0f58661050142e685c88c8a257393477751298cbe120c24585d301e6186430b8088a24f1b2c38951258dce0d8c75f51239c9a1d1a890c3ed0a31415e33090569ff71c8c7fd5091881a102475c90908e071c2c38183350bdd447e2228691220144760088009092e030c1f9882d0f4d123634582b6890b123431c84848fa7038c3e984caa1ff10541e6811f21fe0f7a88dc1e1223319842ea5117905a1f9a88ac63b0c861222889c185023d44463838368a21f04040bc811e897b20b43de44b9897212f2886c6870ec5442e37683b50ebd42160419084a21304b400781f0a20f10bc20751058d961452881c6350c7a1222880c66720c943fe41287b0a1fb203c1e150fb8e16187a85fc649217d43e632490f78dae1ca287ac2ef21753b6e37981391db63ca2879c6f10d1608142f750f187921a6443f8814a1df199439e434d88e211f43224345869a1b341a250ed8a021b42875c4af019d044e089809506f605da874c1130da1439e07f811ea1cb047c849812ea1c70bbc36850e1862e04a286fc339065a1b4286ec33d0da1436e843811ea1b31e8c43650d7812a02da86ac08d018602b4869cf8f0f3d434608e90930259433e17d802e8f87040c0b5812d0f6e1f0a866c16b0f7e1e523a4ce4d1d221d22865c811101e20047268748a1931c748638885100a232c3a450c78d7a1b14862ceef218739941b650c1812e03cc05b50bf9dfa1cba85ecf23212142ee37383469ea700fc7a950b990e21bea85bcf330a2d42d63108eeea1671b041b650b1820604b2857c0d701aa354a856c15b06360da2855c091018542a607180d91929429e37885f2a14b073c0fa50a38ada16fa7fccff90a5d4286367852ea13f08f41504e638852398a84ec871119139ee39182f71cf5426e17b9082a1333b7c395509781de02f284ac689040617ca849c7ab0f6942463448644a11f0e2c17887390c760e12846c2f70691422e10b8f4ea1131b4c395507385ee0ea48399074a10f1e6c3d7508580fa0b9a841c3a5049a0e1a840c44108d541f67a7907ca0ff1b6c3a5507d90a214e283dc665071a1ce283cc205069d41de327872ca0eb1bb41d4875ca0e718fc1c3507187161ce2185c1d7061541ae373906aa0c31b6c8304f658d121bbc7b2506f8cf61d32450c6ed0d1e2282836c2f9040d41ae1b18710a0d3090c142506784860aea832c2430c89) (ReplayFast.packedGroup 6 0x444e0a29112a1ab034c86a50fb846243ea804c5892011152e371854a9b23168c6c84fad8ed23eb2926c0f1249949062179240895b10bc25652138716484a00bc125002d43d61b190f4a2a319548a850958de24252857c0d9215d42a607290a891531b7c45448938dbe224a4fdd13f13f5497e3b78e82a2a71dc48a951b3812646ca029c04100a54636073918c8e070ed4381510d8dd2443280cc42920313b1e2148ec6a4bb1a4406682bea4b70b1c92b4fcf858e3f3c87c52278752399a17ac2f5244d496627790748aa31b542a8525787363ed444a52559d220db2929c38f0e7149462bb855893f30e740b489f906e1493e310862721894936113826f05d11dfe21180e50efd492e07980bca40b1424368435da40a0d7429b5249810e02041735247810e020416f868505d149161089243839e0762920c5e7081548fe24c80c4a47b1a0c356923b8c7212ea91cc5410a5948de0808149246b060408f453b829e14ea919c0f124193966069808d093246e472c84caa46318fc32184be88f703cc23d90d6a45f117486a522d8f5e0482915c0ed019d02e607980b89d2b08bc74a52298146028432245e58146113a256c5e5095a102a144c0f30511489e179802ea44b1a0c22286590c893e1e0a98f86a30f461c1ef50378e4640da911c2f305ea3c8a910c43f08c5487e1649021243b3bec34e521b858e1a6215ec6cb0e210ad615e863f0569486633882a0a42f181487952158cba1cf2909cec1242318ec39e520ba416120a907c0ef241b02547504ffb8da63fea905c6671d421212904c16b0f7e1ea28edc0ff23b5481e20e83cd240b12541f95203827a439a900c6550ba902e623c80b897b32f642ff51ff881246fc20650e9822a43a28fec45b031647ee04691fa9cd7197c73551fb81a602b28fcc54f0af147de0e781f082df05bc05651f58b1210228f9c42d011114ee37b853aa3e310ac2578408a3df1144265482d905a01aa144c479016d09fe13f863b051142de3e681c6802f008c00f8017005242da8f6c179234947ae0b084b0a26f00a410382fb226d461e8c38536a3d3058c8e551e7885e10328f2c0ef016d478e0778ea0a1b3036424c854f018643642be51e181be116405651df811e02b22c6c6eb0b1a46c28eec2310111476e09e90e4a3b318e425f51d7811a034c06151d58c221954355433b86760d0436851d3885a1022199c09301ce02da195c33306561b428e8c22b1d5547267c7881d2391211626588451082207c3ce83df001a030a8e7c50321bd47363468760a39708c41b451c988ba06241ef800d0159471e00b801f0111471600a801d01110c3e18786d0a387105c24a84caa383002405651bf8d1217ba887c145221d46f608a8176a3770c6c7564097812e026432251b98932030a8dbc29b018145f610f917ca36b0a4c06051938066464a8d9c0e71d4112c601c80ef011112a625484b10c8946c63468762912b0e6c44a51af8da61ca28d6c39d04721d228d5c38f21dd12d632a8fb2855f12cc25a8644854f0a9c1578644a35300b4201820684c3020c04285e70c3d096e12d862704c13e4e0e38f930a6d469e3f281f4a11700d40a18043084e422a8d2c13f02063e4409651a3881e10440408027019d468611882290ba914fe27a853f0a2d467e09e80ff030243928cec1872337071c762811e9d2b03e474a5199806e107c7a7519781220302632cc65077631aa140c281050e03c405b5195809201b415f82e6825f04f409751939e9e1ebc08f5191807a00e4143518f803a01b405b518d8126033a8c5c7b902591e5e0bc81010f2d462603f807d06d14616042808706d1460e0a185e8a30316ec2d887369f3f04b47cf8536a1bb034c7a7405582a201520b7c16f038d331e3328ed0998302dc65cc023025132c606484ba992708ac1414bd990de1e2a4edc8c7124720041b748518c361aa23fec177036d1e3e16a86aa8e071a342c98e468bd719b436d8eee80a7010c0298c928bd31e3c29b45398c6a18ec15d435d90562142029c047008a32f465285390bce17a42f580530e1a1c0c387405397b201146528047197a14e42f585e700a61ff4660833d03fe43b41ae47fd808a329419a8cb10a720cfc65c8f6d13b514e60298045194a011c65e804b17b20d0c19e8529008e32f47318045194a2f647fe8087085e0d762eb917d062319842e94055820e04a2029c045194a011c65e8bd921ba01146528047197a2f6402a805302aa055c8c08cb11982179c37b8cc680a701540298045194a011c65e804b17b20cfc1a1833d066a04447fe86d11962179c2f481ff040613dc66384090dee330428183250b1200f40448f2309ba12ea02ac05500a601146528047197a012c5ec833f06860cf465c8ffd040a3db4491405580a60c040228ca5008e32f4003805117b21bd41888c9102421ec44299185008e32f402880550a4a14e46604311a30a14a41888fe880a701146529183008e32f42178cc7085a3304180805100aa014c37b835d0ffa214c29d5187904221428c2c04b06860cf419a870f0bce3ff28c1c3351961276e0228ca5008e32f42f38205198e1bdc491c9db073e248a294c5270a521b4286ec5270a5243728c0c085081a0f5c8bfc34321b945f60e881eca2f70bdc3788348a2f30bf4128837ea2ef056409451758bb208ac2e9517382ba))) (q (q (ReplayFast.packedGroup 6 0x334348938f9e8a190c15d46ab8c061aaa9c6c67d087e220298ac44326290a1631f8284a717130425253898caa174a9c3c65b050523567268e9111a94e1633985e2a70739bc45e4e999d321caa9b1d36306494e061198f5e8f270bac3c990f6a6ff4d0404450cf85f2433a9bece1d1c4a1bdc6fe537b8dd61b429bcd1ad0fd14dde1ab86db11614dd6329936a9c033554700431386261b429b9d32311054dc672687e8a6df1b6c9b3536d807a00ec193536b8cf210fc86453698d02391a9b3c39f26bd4d9605d928704a63c029b1c1e903c6081a745c3b11d154d861d880cd05691b2638c86c89ddb1934776535f8cf63bba7dbc6f11f6d4d7633686492035431e1d88ebe913f3a3473b48039006431a364c62f0d92227c7b390c791922352317c62f218d4d6e0de81b90136033a7a4c04d0e461964342909b049a08040b98f48a6b31b6c84cc67b073e42647774f4b8d0a3d2a9abc651203549ae342926aa6ab10bc29644fb8a5e14b427d840aa6a71c843478f4a8b2316443af4e5f82d2397a9a8c6ed076a3eea994d329070d4d3e1be8644a513134c944534d89a61114243534b876a391a9a4c38d24d9434607f813d21a14b6691492d8a68f1a1c2f650658cca4192954c2c725510ede375868f076d4d1632e85d8a6870b1c9a1525b86ae496a1dbc591076d4d0e338869ca68300fc01e85d88a571bac295533f8d1e0ede1db8762a4ef078493b533d83a20a0a96bc65120420b0c11a92d711794cee2e486750886221299cc6f1068d4cde1d89078a66b180c8794e799cf217527c6c6f31f194cce052818ca66305547ac532f846a0b0c962532d9d224c8a83ec42720f94cae7808f352653091c1cb532787623d7a955c58925554c9634485eca64718bc362836ca6431b9c1b1871287070e1c1c182f1072d4c7e6ee8dc6a63b10943c64c4782fe311a98dc5f507ba174a955c4d125554c662c583b2a62f10fc44253158cfa2212826c4950bbd1f8e855814b20991f463f187d0a4eb08e4164888924ea4a42989c5f521e54c46026804f0be54c3e3218282a61b07c43f187b8a6170b2495bc66b256d4c260438206a60f2afc1618b00a60b0fbc2f15303888211a2972c235258937769728ddca603074410352ff8cd617dc36e85e0a5fb0ea481852fb8a6a1bf297ccf95038d05be04780db02f605ba6bcc3b9077e35e2762cec5038d4bde2fb86dd0df54bd60b392b385ee4aca979c5f72435399e1d48e66a09b1094826477d8fca1df2978c2f924ed4bbe2629220a5db080487a52eb82d24b8a974c3b11ac54b9e0bc83c2a5cb0eec6ab52e3873608f41b852e18b9219d44424f318b0a3cc296fc02d07ca07b22f8c6f10be14b762ad863106e14b5633792d4a5b702540bb52d9a1d205da96bc7ed04bd31b66ea921118d94b5626286968447088c15a50518fea21fc14f869903de4142969c8051d221fd4407829f078207bc968c351068d3ed611e82c71f6a0db2937c7d90ef90bce179926ea363161c8d8526f848a49ba967c6390c860a1a95ac44525694b3601e803904fd0ece34783b31c8d114e229869ca5971344964c445091139861cb8e60a58f0e2495352c58152194c12f52c3810601f416f52c1887e11aa681cd0318da06146b652bf8ca6221295ec22d05bd4aee0c58d6c889f0f4422752b9848e0bc41c48384a0630e2481848578cde215a95bc5f70d314ad626884baa5670ea41c3863f1e594ac6239847f0c894abe220855aa55b025c05b52ab888a3d12908c0f1017937163318f54999f48441c24c439b8a333c0c38c42a55319c434c52a7874a3982684c3ab24f5212603588490995310e66781811a5d30a66848c43030e06246144ccf999e05f466b4dc59aae33d40bc8d36951737145458acc97b310945ec52a5809e101401752a38446081a950d0851eb14a7e079920ca53b21cc4465079840a12326e2c2c905862c3a6b1c6f120f135566b183b907763552051c0a3012a12226b1cdc5077a358a94dc04b009206f294cc0f905d12a2e1638a8aa2eb45d430f85d29ccf399c94bc63f1c8d4a5636e866b0bee178480786faa52717d44ff52918c9a097a78acf151cbb175472e85d8a51f198413685d50bb210d473a528d8b1203340dd41ed8bb245d40f6528b85aa3b9a7a2c6911e894a2622286591f5246cc2444633888218cc4428f6710b62312943c09501754a164ff888111194a0e32d86ae9d9719fc3568ecb1f6d40b6122902ca5030bbc0ef9276a4ff081437890f3068e17d41a886faa4fb17d434c527b849a3b0293cc0c9097149de125820103a949d60bd83c4a16b1b6c3698811101e1e0472690b50e5149ce20184b6a43719c490d527184060752937c1df03a93a7e2728e9ea17342e42f5475d8ed21b843ae4f5f8d1643cc10285f51ebd495645a862d24a949b61238e66a4d7090c32d8644a4d3362c8799267885e1022932c67b058e205c3a64fff888215847ff5263858a08d48a7825e91a7234c34c4281804a0914140501ba0363bba7cbc4e91f2d45061759140a30f107c8c3519b828a466a8cac071232946760a2919c9ffb013c7fe522f81a648ba90fc649243d486e324921aa1b3024486c4ffb8db63fea8e4c0db239146d604891b4a23b036488e50c78c52431a45cc671117114ee213853a9f0f012c7c351b981b246e2930c1430259) (ReplayFast.packedGroup 6 0x83c0f84817902e3c7aa3ac049009a0afa77dc6991df642ca92bc35724ad51ce1128206a8e3209c1f94b998cd619bc5cc546f8cd6457aa36ceaf2135045e09b8116a22700248894c738d0a31caa35c4f50a7a4012a34ca6d14ea17dc5384ee58d0a3b92a33c0f525793e0621b8f80a8cb19448d754638eea1712a30c3971da94ca69948380a47718d491d544b872e4a9aa17c2c305922482a15c76f1da1187632786d30bee455c7b8461b8c36187404451d98c6a476271bc4d1097132fe65f849f1c6d4576369915c9c7338f471c84971989163e33c858e85cb3d14172538b8c921b4ca1791aea0cb1a2c102944b20c94746328942a98e7196c16a8f790d5e02fc9c54c67807a4742627cc4f18e60cbc633545f8242003c0ed512b8ca20e7c9af82c3046a44ac46588c70fda1e0412f81890e590a0633081e10501435622d849921a91f0e0a187c29b070ef470844a78856360c27684a70c8947ce02791f2a05302a48148888a7a30bac9e84d6385ee426c0d38d62a8bb1a2c1028d6303460afa151c6bf0ab90a76151862d0539516e11c83a128b319ec461545785863782a2ac5611ee1514e1a381a5069551462c5910c975b50045d6544f8b164aca782cf1f1e0a22a2a26c203214d4cb611c89f8a50b03ac17347ff8c9a4a1235bc71d0e5222f445a932d284d188e3ff837288db1b0c35b86bd0d8a188a232c46d0c4a1192981c64f0ac24c0a861c39d1187230ca2686bb2185513677786b51185505e9ee941724b942ce324872890bf1e0c466885f1ece0e74859544b8be617bc1ea9266a8930bf41288386a25719ec7ab943b101e1ad4895544787ce146292ac20524b94946398904b0d31493e2219250a0b70f9c0f648098ace193c82d41eb90fe07aa3a7c67b073e1d3a1bac6c70d7e0e8440483748eef1b1c35f86b9073a493c3bb92550e5151160dc809b0379510e01e803b0649135626a8cb0a7cb11149f24ea3848e0e247514fbb8ed63eeaa20c58b267d50fe2c383b2a87b1b1c2ae543ba0423ce47ab54398cee177a9cfc71d273d50de3218482a86b08cc7805433a1e62d2aa18c39d203550be33686db117a22ec45a887f10e2393434c86fb077217aa837c39f20dd50b676f874ca85708d444150b38e9a1d2c31690b28967190c25982bea8530b0415d5427847a4c52a12c24707123b5240cc5771031508e2c484b8a84315dc79d4875873e21d2a0fc66d0e995036a068f70a83b492407c84eca09b413434b541b8d0e4d2a9c2c047008a4e12a0cc6591e9542d685a83c2a2bb1b7432485f722b9456632492ff22b21cbaa0bc3ef03de4e12a0ac6790aee1d1aa09c3af0b161d7a579c66f0ce22bcaa08c8bd10fe486a8eac42d08193dae16388569ce7195430891d51fe639cc3548f6b0e1d503e07a82e8a81b3bec9a1540b8c9e159c39651dd887247725a5d401169550263b3910aa80f0d5c36a86faa80b0b2442b5265873e49929c7c351224f1b9c3894ff98b16442a794c0cd1e8a3a4c26b840c8b1f1b6c3a34531858e0f12200c5f506a2449a050c1390de6163c34880cd07623a2c0de938f080208040fd8f291ff214c429780a107f61b3c15d888b06913ca60b08089085a10dc25c44018762163c76d8f2924ba100412790cea71f033434880f701ea4e3aa01cedf26cd500629e9144a7ff1d9c7414f7d89ea3df29fec025005205da884c7b70fc244229fdc08d018109ce1399232a7f30e3487753f78882194c0548469083a42029fac1591d5d4fce1de8e0899b3196427186ac987f30fc0c58cd8a7e301f4094503b849a40ea840c563210144a673583ed22514b9e973830880033e7c00085e89cf3195433f86031cf14f9e32c93e6a7df11044424f4b8e463d2a95dc18525754b7e32f92dea47f036491f51b581ae46d288ec41722394fb62c093b8a70b1b7c9c245918dd616429a6c6592699419638f9064a4e30be493850fb887643ea9f5ceab0112012425c53e9a6b603ac0de4cdd99ba364c672818b18914d1e3749346a7cf138c35753e589a612da9f1c4c109114f8632e9340a7bf02a463853dd819a3a4a9edc0910f8540361ee85f5201922de3b58583116d4f6640093d7847a0db242bc64b10ad1e3e32d86850f1d4f5606480faa7a719b434b531b9ec60fb42fa901d0a25418e34190629f3f050c7cf513d8d2e4c6c23341eba0ae44f40f553d182d20dba98bc64f262d4f3e2719150a79b18f424553cb8e3a19ec11e8884a7931c7411c864d11094f1e43888028d571c7c35553c589b616242e1526fa4de076244fd3af0aee227a929c66524a54f0e121868505aa0ada9e0c52f277f1bbc76353bd89ea14f4296852f0dde4eee7638516a77313d49da53b78cae1dc469853b58a7a45529d9c169255f158c95753b186d60e429d7c6790aee1d3a9d6c67b275940a6814880684e31bbc34585ee84c7098c1388644a75b19e457853ab89c6170a8b7c65f1e1645ba9d4c5f711254e9e11a82c525891dde927901a8d571a4483244cd8eee2104266467f8cfe1aaa9d2c6490e5d4e8e1168ebca743012c02481b4a03f10fc34b901f09411aae32a86aaa73f08f49c6507187163b0431d9070a73b1c7411c92bf887e4afa9cdc5f70bbd4e6636d8ed2a72f48a40bb53959cca17aa992c6f12649479604a91e4a72715d40dd50c5874219ec11e90c4a723)) (q (ReplayFast.packedGroup 6 0x10fc03a807b295e24ec22884ed126e005403b80cf121e006403c88bd116a20f443f869d0d2e17d414784a317ae0fbc9c69347051a081c650428f898a192c01d803d052a0a3c149938d17d630545ee8be7065e0c0c5fe493b8e0624de22a94af13a24f844ef80771252243c87c88bd10fe52c490d492d8dc23a02495c6ed1e55243e22a893f0e0624b400a807500ee033ca578937121e0b1c03c82e708aa24fc00d807b0b1624ac65790231bea127c2058de892574f8449e8455127e00ec01c803f0ed224ec495856d13b124ae49694af126e01dc48782c700ea01e417393e1127a192401c803f00f624ac27684c51bc6316c22e940c92b31bb41d48faa929b01dca1782c711f523fe39b86650721195e17b834e8c671c6c3194533874208f472f4455a7c223fc32b89cf12b20b1c47f894d0a6623fc32b89cf12b219ec38c807700ea00e401f807904aa08d432682e31bce318c5fb898d203a223c4b884551105263601e803f2682175c323927c8a6723fc32b873f0eea00ec01f853292c3116c6f1494d925e24223b6c2eb2189195e32b895911fe25343b686db27c224f492a88b0929b256432b93770edb1a4c47f93e12282275232bc8ff12b2258432b93e112122754966865b058246449b68247127a495c4a6465792c223fc32b89090cb63f3232bc6570ed9258647f91531212196c4b08fcd13a9258632d895911fe00e401e86db12c225341238389050624f41cf936705820d5c7bf49618db6256447f803f218a0bac820893c8edb1db439c495980ee23fc9f08926890f199c3248039007a00fc13f92cf0582122c243855f098248749d2494380ee01d401c803d00f2199c12382e70505245e1d08edc91ff00f4735891711fe526248bc96111fe15b44ac48ff91fe3f143248961131a158439648ff91fe22d4726807712c2245c9b789a291ff00ec01f853f1f4a3f54277855f131a22d479e88bd0fda3f1403b84410ab6245c471816702d24e9c4a188ff048e3c027e2d4af12c2266a76ec23d28b125a6735896892771b4c36b893a9cb73dfc3a649b38cda1a624d5c657293d265612683a520f124d633689fe925f00f401f903e80ef510c03b803f125e00ec299c53f135501de01f892f007614fc49a8e5b0c9201dc7ec872c80ef01e403b807500f614cc4d988bd116a21fc7268f5d132a3b74336941f11fe0e641218f5e9dbb24bc76e899a926b24bc01f803b0a7e01e403b807500f614cc4d99217126a3d744ca4935807e24bc90b8fc5136600f446588c710fe1e0473489350ce6175c56585f513fe24da90bd217125d510e497856f1fa9450601f8acb139d396e497803d007e2b2c2ec8661120526ee2a387730e1925561ce9140925f26cca4e86db12aa2584a5894b30da626eca2a88bb10e2396c37d835106ae0bdca21892e9cb726cc36986db00ee01d403c807b0a66396a4ddd49d29661b4ca5389bb2041396e2b08e5b0eee250aa59c96127c226aa4ddc9b3293a01dc03a807900f622d47268533273252bc4dd4961807600fc4b054a7a7c252744d9803d007e175c2ec94af0bea1984481938b1211527601d803f1346258627a853d0a2d25564d9803d007e01e403d901d27c2175ca5789710c3e529ca4c855f12c21c9c4ac93ed12a95266a4c8958a4ab0d44a4e4d33849a49524d9cd33136625d64ba901d807a39aa4ecc51b0b6a12124d9d3e11a6626cc4ec89df0da652c44e484410ac2515445d88b510e23cf480e54b1807a00fca54501d9a6626cc4ec86d300ee01d401d803f00f201ec299855509de1afc80e54af807a00fca56c6550bb126ce699803f007614fc4d954ab8b56145aa54c5f50bad529e32393409fff193c7ff54a58b2a16ac3ad4d339a660ecc2cc88a09a6734cc1d954a38d9e1462699c03b007e146c2cf88a099c71b2c28c4c4799c6311c6994cd1984e336c0bd8cd0a4630334918925ca93b0bbca214979811a034c86993fa8a6714cc0448979280215d4a4e54a18b6a146aa4ec3b1007a00fca4e85d9040a18ec92e53bd819a1a441d882bb056a190c1028f2892f314cc044803b0aea25e409c93bc92f314cc0448575076625e44c6549f8eda1cda4bcc9791365527600d8f290c724d024bcc57712f1407680e8516a9371dbc39b5499807600fc29e851aa6db0bbc9b64533809e15d41d98533009a0ec476d89b6a6ff013402586cf0d960d3a984c04d0092190c31e82be8a674c24299897d0aee2642299c04f009a012c2ba86f30a661b3c1d8834ea613013c02680490aea1a4491883b1057d3aee7a9904105d2027e32a861326fd02760678027004a027404f8ebb2612102aa4bc17305fe420a942c2ab04424a1286ec0310082437265cc07f010632e475054958a061b42986c0632911469e0e78061234d477e986812ca2273e3c3d59112a10f036c887908723bd3d3e080919a8837106c7a754938f123e3c8ef5113a22602b28efc17b23bd464e0bc8101232552461a581af068d523e1188f529f07108c2658f830a6d523697c9196a91728d45b7856516cd52260818f9ea90f0e745a5548584623af2257c4af1d8d1e963f287a496cb15845224b5fa90a2d942b28b5ea90b158c2b38b92a1a7434c05547c58f8a05aaa41c537109652063d98130a8ff108c7cf547d831204fc0e340af88b602baa3dc0e3038d51e613c91b2a8ef) (ReplayFast.packedGroup 6 0x15bc8d54c7b806200dc01983ed1cd631ec6878279063e07b4012802927e23a9a4c9d40113253ac635c872a9d5700c401b92c0803320cc00c4015802a3e0230dc0150c353a7e00a91f29ce700547394e95802a4faa740c01520c539fe00a916e9cd300548674e5f802a3d226f5c0152549379600a8e9e9bc700547cb4ddd802a3e1a6e9c01524450bd600a82f49ba3005474a4dc5802a40ba6d2c01521790f6600a83d89b4700547f04d9d802a3e72445c015111530e600a8c389af300547914d69802a3c2a6a3c0151e6534ce00a8eb099d70054755402f802a00ba044c0150111315e2a3877320d5258662b89611bd611646f2496188ba258262bcc5f18b6115c62b4cbb9976159c2b182c3160932ee2b38563158532a66e98dd1092e32a2650c3790725327e390937a814300540504c8f9e2e155a2a6c1c90a993236a1690b298bb1a3c343820698b3005421b8f68989f050c24b8f82989b16247944c158c9e50324e5c67113952ff606d911297e7036ca3e4bf18de241925f5c71723a12f9e38d942697bb1c8c81d43758cf60dd226ac44509a912ce34884b297af158c9fb4bbb8da645624b8c13d12e12e061d28d3295e7082c8fb44a38dc2128a4efc0d5232d27662b88dc493ab19b457949d181a64fea4e7c15b02ba1c524e5c64d24c5272638d93148aa719342a949a39af237724cdc6db217126360269194930f192c9774983802a10ec1178f8a92eb4be48dc497181fe04724b4c5e71ff909be1379232929f04f407f882b231525366b983bb1bf925263c0880105d643dc313836c928700541f684f91e663c2c058848a927f0e2c953493d9c92525249dc5671ee124de1c59214925f05340a586fc925309ec13482ae924f0e541cb837b064924862c28eda92230bbc4884913802a4772488c6f322c9243e018949292170354a464039807229cc5e18563170100e601c85670ac22982415c7a31056030c00683f284ef492c05b8277012d242637886f30d96398c207842d0a25240e27a86e51f4d23ee040807f0c3d0af600a86cb0e1a0af4118902a91ef0d14836834891c7005474a86a71c8920e606686911f7d201e36d86df17751a6e01980311841121e337887f107a131480f445f81ca17a222ac64d046a0b1412e43d5840a4974832435d9a0e0614638428d804e00ac0bb4287850e35f41dc8d68850f0efc9f940c581da43aa03dc667049202c414140799be648446444077900e3d9c3c188c10ab6189439640759ede4aba01fc3d523cd00f600a804b1f4100ee06c8497018900e651e856516ed006e31a863f050d005600a803d007e3d842ec4015802a52cc22a8077007a00fc494894f073624bc48582c3295e175c4e885f50ce226348af888f0d764f6200ac455002a25d4146803b007a39fc22a801511ee52cc4e485650712242c03b8929265e1fb445e9076803322f43964015a802238c2c5801b00720a3417886ed1e5601d41d48077003201e488692b3040e0d3c0c9801480730a3403a86ed00ee00ec01e8e7f07123ef401c803f187a504c2d985b90a35006e03d801b0dda3caca008409051a01d403b803b007a39fc1c48fbd007200fc0e1845f18ae308c62c8187206e0f3420a8c5f18c613fc2d78c5d0b16316c1ae8c6088bf070414686ed1e5601d41d48077007600f473f83891f7a006403c81850312005467a820719ee1664886407587520a34376803b007a39fc1c48fbb00ee50bc4a68902802b005403a8077019e0a3401d803d1cfe0e247de845f090e06146a78c950536351a251c7692825121e6468ceb053633c222fc28d00ee00ec01e8e7f071223ec054901d12210cbe3b59350851b52c4146428f875e162c723428da95e0a3401e8969051e0a3448793e1007a0a6473589708533504487c428f80ee52bc146893b121e4f8449389211226244436b866f22be23ec4a18393090d0a3649d8077051a244ca5789830ce24f844c3864f121e00f401f90f9058e22f443f94a90d310a361468077295e2484337890f27c2249c36b84c5125e487c47d428d851a194c11a828f087e24dc48794af27c201dc14c84c5139e1c5c73488bd11824b843c289cb221a408c1cc8769175a0d5ca1783c0853301d4a57807700f224bc171807b127611442768015019e243c01c832f058a0a6412c84a318390cbe329823500ea52bc03b8079125e0b8c33e843f00f624ec22884ed121e4f8401d803d17e633cc6ce8bf1060a220c95f888f117a1a7439489ce851f01d4a57807700f224bc171867d087e01ec49d845109da243c01f8575065e0a3c251828d046a0b0c5f98de317e24afc45e845e851b24bca5793e112060a34484432f926e52bc262832e88bf00f403a807b295e24ec22884ed1b3a243c01d8cf3060a2fc45f993e1007e117c22e8883111e1cbc4e794a90d35128e01d8039007a30ac6268c5b06060a541498c4e851f01d4a57807700f224bc171867d087e01ec49d845109da0054067890f27c200ec01c803d007e32ec60e8c9f191e0a3c65584a508be0964182883920662422197c58313350a66a5793e1139e193c48786d70e2e19f403a807b127611442768937002a01dc0678039007a00fc5f38da5193e313422e8f71117a22d498b939f053225241d78da2851b192c48787170dae0a34394428f807200fc65d845d18390a36262864b0cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4e38b87929e93066c15a4d17a4f23a5266ac0eb011130bea22817682ff05fc6428c2f030230ea0bfc17f1a82062c66a417f82fe060c68b4f29809601341a24f0ba2e206fc0dc80e901113b76026822501112bae338866f0cd62baa758c4dd09ae022225fc6390c6a012402784be9a0b15dc5214c6f98de34140c28d6e9d571b947be4e99a38e47140bb91709ca31b949aa870c9c2718ec31a94749b4f05a49274d1ba38a471c0bb46338472194c3194d0189c63fba667c2f10716333a658c6db280d323e37383631f091c3e1b1870e86e308f41d0837098f70bac1b64b098bee0a62579c77122cd2b9672990391fed277e17f81730701114e336823905920e748d689252192223422949dd8472430a4ebc22b04620c924e9c41f07c1273679483b10c86271e6bc820124b9259e102896693730e747778e651fed25ae339866d1611247637986f11cc5216611c93c9100a0dc23a0c2c905862b9214fc6db0dbe2474a00899720ea0a7c27dcdc51e010a7e36f86db123a500414f8ba914a62e6c4eb876f0ade274a14fc6df2802265c1d382f70db624747ed88590e461b6435a86bf09f6091c8188a53070e26e45cd81670aca27342bb88d70e561d045c38b69117a22d4417911f0fea3cf44b58af70ab60b1c7e78631053e0d440f7945289f71b7ca0083a710b20bdc36c86b51566408445e88b511821fd47268785138e426c57b867b28760b0c3a681c109f64e4a4e3c6b528021b7c5599021117a1fd436c86db10b2271c1d38725123a1afc0b38b9b14a60e5c4e6857711ae43d43a08b8716d207bc9558fb115ed271ea0083a705ee24747ed83811daa4a9c936817315ee2acc4e38a5328764b5c09481851a01274e42c873b06f238ba42cc6df28020e7c42c909b15ed216636f86db123a274ca008a530db20bdc83a8b9b13ae3cdc3a186c10d6a1afc1cf8af7254e21641c589b893af158c92f8b6890b3059c1cc8f990aae21643fd8d4725e208040eb8fd728a5274e3a186df28022ea41cf8af72136059c5cd8a53139b1ad435f8565191d271e81b82f11f3237124e2c1190a2926e6a008b2693270bbc190400b841a44243d080c10012002c8ef4973875e41224b7c0d325f227424b3c689214e100c06683b1057e093c1258e69005e04dc974495382d22222496c6c706dd249611c866d05924de494848d191a215dca008baa91a315d44688925281250045d4492591a215d4492892d26961a0433483b312ce254c4b5d4011749259ea008af692a71b4c16394012166294c45e856510fe42fc42b894b8bea24e67b18b68925b1c0c4689401170d24962ba910b11a21da448ed401174d23be0b485651d31235e22094550ac24582468c575283521ce0b485650f0d1fbe11e8671058e19248288805117a4f5c35d90b28fc7087c9804787a5c63d9c03b88c11d611df626f8cb08c1707fc3058fb68cbf351c3684591808a1df4579449393be1e940f8446d88da08f438b86490ce20b1c39688bd116a23043fa887f110a3a443c29219053e4d0c95492e3078a0f0406c849304221f8a27dc0bf07820a741a881ef2921119e38d93ee87b7111c1ed4191805a00666a383da800713ec00c8003032100d63278edc8007264c00187ef006a159423386110cbe259a233c7ef1f5a3d8c4b989670dbe19cc3c387731e1615dc4a9403591de44ec46c40038fde192400187e9116a43e4002803508cd11ae0f089430a25119e46888d71cda2362002c5650e59000e4c987ef00063d8ca00895680071fbc2fa8003000a0fcc3b485470e42119c4ab84f506561642233c56d07da39ac289851b09f20c7480143f38a8e1da43708710800b25cc7cd89b0800721cc72680050006017402d86df282a4d9c454889307e6445c0f84035806200d4164825a863f184482b4191803213ec4c981910abe15b44af864f063e26e43b9872d117a3c2c4198eab12fd0c7e3278031006e1cb445e88b510663934233846b08ca25fc21e84c1125a271c2c486df1e8a4d9c48e419191d2151c0188037006624944af864f0ace0c7c4dc872d117a22fc41987c908ce11940c8897f098207042c485be863f23a42b38725006200d401987731a36387c644831f1b4d24967cd898a91e70e7477788c710021e0439586bb1ca123c62628c14863f09e418f8396906b0e6c7da401989f626fc478801912d6159432fc56d006e197c1f68c7b1c2500662b3864f006200dc4df801921011fbe327856100323b7227dc99309f6452c4df9153175a15bc0188035006e23cc48282c90c9a23c4492825b0fde20d4840896b0cba31ec90a49258ac625ac7cd89a091e715bc33293f9235644d4478894b1272275c1ce8fc927a113ee4e9854709f520c627582dd0d6120be32d87731fba186c7d944fb93a613ec4c989a90b02240c1f7892d13ba26144e689c50ce61b7c38c85c9006200dc7a1896f0882192c4799081106220bc43b8e4d1102178c9b38f1f046607bc492839924b926163b98f0a8e2b1c5495e86b089f726a427d8985139a1dcc7d7498589f6264c4c28faf0ed2277436f8f49119620cc2338f9b12dd119e0188037087e192c26284669ec30fbc2c289029e9350544e24f338dce3fca795c1c90396022227dc6170dce26a42c2813909f53c8e3b48ff89e17184425a4edd806200dc220856108d53a9e43f89349a1f) (ReplayFast.packedGroup 6 0xa1454383b314f23354762919b1b36040453d428595060a146138a0519a633546328cff08b62ff485b4cf598be061467a4a79865233ec53c8d4c940b28146b84d1387660b821f1cd6907c60062366d17913be1b32681c37907290c8e177832299e70e541cb82f1070643b431d85d298b7316c0c28cf299df0ef47014cd399de334a67cc1d118b9099613a826499df268c6a28e0a99a7407c6c64c2d9136334c0bd8c2c803716ac00d4cd599de0efc67c4c45845e335200dc59f00361a349a54c2b988a062c6c64a09822235e23aacc2b0312344a00dc54700350a166ba8d6a83bf355c7078cd68037167c2dc8a0903be006c877850302ba098c3908693050a1d547ec827f0dda336e0ae8ec321c252523aaceaf013632cc1238ec10eaa40da659c10902ed28262a285b90036140c0ae8263050a335416883b527d10a1600d85031412098e8a180548037006c65982630b720a12659c72106663e848c6875119c611cc8804285a6961d640dd401b83be0a1400d934a992f116c72c4c4199c61d8a00dc5b903be098c2a285490eb2006c1138cd50375098e0ef85b904c625e64bc934a941316e48154a059a9a1a546b54979812a18fc3a887591f4206f4087922702ed098e0ef8263050b4d2c31a828484c7506c13142819a8e36fa131c1df0a8a095439086931cea415c33091751ec617541f38281044e25e41319229089d25e62da85b90a8a15247ee8cd51eb21a4c73a87670e421d44347875918ba43a4173806d005e309c4bc808b02ce05d45048a051bf632cc70c8fd71c41282601c8a73141229843c38a2c940b17dc5a58a0524b628624bcc979188235b464b90d51add309e66d8d03030e06246134cdb98824aec66d49d7875e06f20efc59f03bd0c36216840e84d309a482141df8ece077c18683778a06450a186c54902523abc1c9810b075e4ca20efc5450d26077c13e827906ee381c186900d207e14044eb4e078b6a1c841c991890dda3cb495982f70c7a435c6ffd0ed09050dde0ef82791942077c13c827d0e420e4c6ff86e9221a0ddc876903e9bff1a4c78a895883cb0efc1de8dfe83bf1c8434981df03ca47a487d830d0dd243b482041e583be152470381e506323aa2244c66709113aa69a586371f7107961c98369048e3cb411481e49c0f077c2a490571eb130c60c3818918613286177832483bf0ed40ef41e58c6a0a0a0efc1df0a02450c65092b30725077e65094a319c61d8c31f838707260c940ef81e518ba0d1a650c6610a8a1a4c70394a319c632848868f4d150e3aa2650c72119421d641bc8325062648a48de4f4d9c0e0c42754d10d1cea4a5c1414e078a021c84703837b0dda43b2707c18b1879381e8a183929897062c6254d7b9b5e1ea26accd5907720efc6bd4d599bbe0eec6ac4b2185923aa258ccb19098a2c825ccc66d173136fea23802e9b37366c6df830319dd37e61d4908c94f30b241638a789bb318e49874019803200ba67fc14519fd35d67038df899ff052c67f4d45a63e1a546ec4a878e0a2a1a67dcd4519b533c667d8cf09a9319248ab90f8993705148c949799a9231146ba897919352a1e21d8f4c95072a1c5414e078776383a6ecc3bd077e381a572cd79096d2a1e0708dd89507376407280dd188929ee1de82c9058e29e45418a8714f61b74572502f8c7650da815c3b503793e8607380931f41407e6ab86951b293f660738093019e3f64a20501d862245f2809c4b908961032350c0e10d413ef67de86a099f70efc1de8cfa99e333c41dd8ceca01b09e413e85d49f7b03947de4d9f842a08746cf4cff99da1a5467f4d5f809a08840444d459abe0c0c6a241e983d23eea7fec1a71a753fbe2e4866b0ffd25e614d89789fc310741f04cd5809233527eec0d1183601240444e93839e51da6eccdd901b6038c62d4dd9987a037c6a94c1d9af23a4a60dcc1d1bb2037c06c8c1a9bb331140698c9a983b036c07180d51839370e6e183bb1bb13f663ba87550ea606e27ebc14b12e91c3e373870e995704fc4b746a1a15e42a4655469f876a06ea05cc4310171188635086210d3d3bee32486d31df53f5616482c7150102e607980b89f9b10d41e7860508153aa61638a8693af275c754861e9f930b1c53e4fc58d164c427dfc6d311ad34960a28d249f7b035c64d4fbb809e10a40444fb786c61dd27dad0d323ad3b160a28ec502453eae80c84091f4f0f5c28c4fa1a67e033a692c149027a3492665c13f029a332a47ec2c9058e23f205cd1c50171106e023841a9b9702440b54db5a126480a6d9c037202536be3d9812e862f0c5c3684dab9b5e36ac10d820d1b6536ae6d78dab0422372a6d7c20f043a08646d74cd19b6a08346e64c37843a4c72366d053005d1196052846486ff1a24391837f1b4a1b3498841ed9b1649a480c802d03d91d7661b8cd080170a4c005475b882e12544a747118ade1d9437087370e7618d4332875d0eb61684388836307520e427ceccaf092e37a265ece390932125465e43e387c600ba231c64b10fe20cc231900d0d2d3e5e37890e29deb35a477a4f938b8216f47c5c15f01ee244a430c65128b5005602480148ad3089c13682e8801b15a44328861103e1efc1ef800d02d53e1e36785129f03051c181945e9efb11e4079843102b2492c8c781e701113dbe0a68f929ed303b402481631225)) (q (ReplayFast.packedGroup 6 0x4a8c1a74f259ec617d46404f0f874e0bdc73e86e71f313bf6447889910021fac3c29274890f192c2434ef992ce2732767c55502fa15724e3c1d71cd523fe1d8926b27863de49848201019603346a3844f0a2510267b984088e7723fc39d47078762090c4e386aa8d6739ac1f686b28a2f0ec437390f31b1608147e287072176259c70286cf2032145a761c2c70bee3bea1b8c3a1272a0dc222fc14f0832117a28bc0550a2d1e4e36b87929d830ff49924ebb85de0d3a53cc68505aa4a0a3aecd0714f235ca246c3770e661d72168c0cd05a107f60fe848c93b70e744ed874c85a31a4416890669c3331c470c8e1e98df33743998c6e9ccb4d7c73283709b5b29ec6ae4c5b98b6387a17ecd3d1ae629e40be8d070a1a387a128c25105fa0752131c09b01d6068c13180ce8d53404c7a24295852a0a6c6d644819a8e41d213ec6390c7a1aa205ec48104fa02f2240c481012d348e8ea8e631f4d34866908d1f0772348a670cccb1a4a3382754c20f043236c273ed0751cb30bdc18b4261885e098476e4e3582b639146aa4e019a8e145218bcdc5070d09fe18b827e813f185404f4ddba6fe368a6c3cd871c6a48f26c3c683097648f430390129aef10d476e4d559c0235546bb83bf1bb5326620c8d868e031c04368411d82920472023c047008232626c1cd831bad07760ee81d49c7702347da4e399a8e41140174e35885e12e2719c0ff1f3d38867ca90aa98a719846294e19831235ca6c3c4271b0d383e36585128dff1bfc3684e0d81e6435a705c2f90dce1b42703c5f71695381610283449b5f36bc3e54e038da641826ffc6db22461bea6fdcb6708a62ac26fcc6490cda27726eac65113b9370e365870c9b7f186c3864dbb848a00ba6d5d2b9035a40c26d4c65b1e491abe31c863d0d5d01ee03d83e2813346cc05d924b013212ea6cfca9501522d02058c0b107c533be1cf8fd126cd268e4d18cef1ac9139e32c864304a640bc24584e71d41366e36d839d05d64f1c729416382c63d62677c9a319de4c7a6cace31077238326c9c6f3218d3636024804f097135d6101802e85b30b5c16c808885b70b6c16e80889ae306f41bc81b69adf1a14063c0c720cd22ae787872b116a3cf472688aa95bb0e741cf8adc9adb192477e912c9ad7391435590849acf192490e912c994b36ec14882951949358e73e89d09ac302444ba4d59879a10541fb4a7b94f633da6a9c7cb0f9a1ecc7c791c102593536369901a9a8b03540e3497581c625d2646c66d191902be06f80ae855308841544d418e364cea3bec6830ef9114e32584529a330e946b14d1384164292681c6ed1bf11c2e38591e8999705146654cf98416490a659c68327c9186630c8cb2843f087c67c4cff8c9644f267dc67120a133d602191828003050c00043d58de20f52679c2431f8d243e06d890e99a708bc75d461d8cd61872645cc8b04b236a204bc09719a5339e6a5814719ad226e36990b288170a342054287850e226c6f04cdf9b5645f46cf4cd581c6466a669c9791d41321632181d51af130ee61d8e3b190a116471a4ccd876214e265fcd591b9238141de8d66997b296c6828a5099072ed45cf8577171532067788ef91365312602a81b8987730ec63e8457190530ee22d845d1c6530ce73493389857051408f4c218c923fea3b1c763184205f40c48c3a984334d40c18c48950f0b1c1648a7e81f703ec54342d185a60b440444763990a35040bd8d9286ef0ddc3b18c211866062c6664c218306060461044fb89f6281a3aac7551856337a3aac755030a061c6404cb383ce4462649c0951965321e21d8e7486270c4c6ae4c65997a32fc71c4c5b9a0e061c6b94c5383c21762625c0d901ca32ba623d0d7036d31063329134986315b42e14285850a36546258ce6985b037406f8dec86bb0d746b948ff91fe0e4a611c6490c9628fa60fc649243a42ca5fecc5b1aa52a1e64980888037162c00d910a850344640f0828094f706146314a7982f234f24bcc66704d6191244dcd5d077637323b1c89b06ee05f40c48c1e8ea318d49e646a18d423ef2005c0d7001509f605b827d012d1a7e7a8816a8c1f0b1c90c4377985a311a194c60f01110c961c18394862733dc0bc8d3a8557190c25b426385560d1200dc703003507966ea8d4d0312314a005c1410015042e6b081e51b85006e00d810b23660c4c281859f04c60c9490780950212275c0bb43138b3e0c9408583130b7225e2192c5b90b3e006c08591b30d3d0c4e2d587670b3e042c2da801b0e420e541cb82f106260c94681837d06524ac462043298e4218d431e87511bfd0c963b3801b072a167c95943138ece006c1ca859f02164a1c959430f8cd619bc5234285986234640c28c868217042c1bb83b5050a167c0858693221a0c3c87d8a8706510c3e376810b050a167c19187210ec618d42ea85d30a020c3a142c7670b3e042c00d8693072a0ebc8868285063243ec18941df83be33d40c4818718450c4e31b85d4850b1a4c2cf801b0ece0e541d7910d02160bc41928a870b724a6c39081e30dda0e54178832519e60c4c0ba8d4682171c84142815d0252042c3769494850b0ed42dc859f0a8e1c8414291e923123b3c37683b304524d6c1968a05a1da175a142c01b0b3e1a4c68985b90d26151c2da8a830a6a1d9c2d5801b072e309c2cf910d1cce) (ReplayFast.packedGroup 6 0x90c833928104ca0d8c4c68a0886eb0dd442f8b9891673f6c16848178dce151c7c290090e1a185c6d1454b8dce1a2498885471f0a152c8048da28f271bd40098851000622cc06692ab0d220ec435b8bb1136e2e8c5d58b7105f215942e4866b20ee18cc7ed88bd116a2aec43c8f3d05a21afc9d946b78eee1adc35a86df16d2205c5cd46b78d6e2e945ce8673205d1ade1ce862f0eee1924491879302d21ada459c3751732217c57f89b51f4e2e8a42fc39d0dbe3ef2428c0130dce1a242638b990fde2bfc4308af4902f05a446b42d1819a1624168824309ae497425c81ef26091ade1ce86490cda248c4ee88c311e605f41198567166250a440b45e383de43d217cc3b10b120bec17c89cd1af20a347a285bb2519131e7e289668027131c197801286eb2e6c4398af68027131c1ba8013176e2d445d081691ef62e3433c8557888608fe42f943d13b5004e0098b531d862d22009c85102d2159435b83b1171e110c009823f176a422445e88b510f23cf4748855b0d7e1b1c1b982330c5a08e455d82d50f1e4f0c83c85f503de17845d5423f936e22ca009c443136a26c40b485650d0a1dcc5da86d32112155c45e88b5106621e479e8e910ab61afc36384f109e60dcc11986270c5a08e4120823f1576004c16a93c3104a41e40f78bab0bc617841f884950bea33641f0922116e1214635b8ba285af151c3b986850cb2138c9f38d0110a20b5c79548b38d0a1b9c73946b78d6e21862b2807782d21ddc1ce807711663b343124787863e2a7a35bcb850cf20ec435b878718ae2e7a3c3c39d0da61b6c47993570ace40ec55846b7873a1ddc59283930dae0bac70886c90ee61b6c5cf45338dce3e121bac6b716a21adc5db8ba102d23dec5c68afd08860dd429946b798721e1c5a98b490aca2d145a785770d6d1e1e4308f130aca05a43c38afe9e2721845d148ef8892351a430c86111562e2c57386d3047a0e844774861970a19e457a8b9f047a0e8448b88610da61b6c3a4864f15621db44528b670ada39b4547cb1712662cd45478e6b263607844a14c399872131a761c8ab168920c630c86111fe620c46ce4c398dce1dcc2a38ff2939f1dcc305860722d6378c61c8367026a07244e781649a9b0e7c3278d4c8d6f163c76f9088898f131c35b8b51175e162c1d98f23171a2ecc5d08afd0cde496c975823d058e0e6c59682ef076a1bb49694da79fba223442b46b7898e162c35b8b4d168a2d242b28f23169e1b4c9d288bd10fe369c1d98ada9b4f2d34163921b10ae17d47b18b3e8d6f162c79186b7173a21cc1d98af88d6f162c1d9941b15d6145c6d386b7122a24640f88af68d6f19248d788bd10fe1b4c1cd82c70d6e4adc5cd4da7934a268457d8fa7173d2e665ce887315f1145e5758b8b15ce3b0c5c344c78a2e369c5d88bb716a626c44da8b8f17562e640f88bb5174615940b485470c92110c2e4912d117a22d4419887f27923cf455d855b09de131c8b68b70898f13144c3869709230f747dc41f18b921c5c32486d30bee1b748598efb117a22ec43c887f10e24bfc2ef869725ee1be410683f1098e12440a7878b110a1f9411e823f03e1369e28b8f13171a2d445d48feb17423dec0b484431b4e2ecc819858e9b4f2d447ae8ba1088605a44638f0d1b4e15742af856309de522c2a38fa29e27145c789503f8ce622ac81cd039173d117e9e9845f25ed40e632486d30bee42cc815c8b51c9a3d7445e887f10f21b7c2ef849527a53c4e8158b4d168a2d243248f12a05740ac5ce8b89174a159433c86df11e540ae5cc902b0c921b7c2e4903911561ddc47989dd0f26159c5588b25207739b45b35039970a40be2b288f2a0572e6c4558b86a03f159c262861c97cf20cc4c34b7384020adc13182be96632dcc55e8e6d1661145e586902b17622edc5a98b8f17461924337856502d2110c28b8bb5211222f445a887f1e7a3a442ad86250d860e645f3888527022bfa28bd02b17462edc5d88565136a26c45a98bb70a2e407a815d02b17422e345d78b511ef605a4221902f17661b6c9cc90339192231c4388f0d1b4e15742af856309de1ae498d948aa05f2d440b485171d0a2bf2815d02b173a22ac5c4502b8c9240ac5a48f13168940ae8158649122e409487985f5205e22ac9c58b9ea05f192448b902521e617d49c58b8aa057192448b8517204922ae2b288aaa04b19245738f1315e9407e2368afea01b192448b866d0bd6230c57d8fff84664c9a7eece9107364c8c9cf4fd9898a192c1cd934326464e7c44645178762081487a85169faf44b42b28567204a2d02491c6490cda3bc480d88c70d76248a28bc5470dc6145c9348d8b1f0a00ac1eb901922d13f4659b876d16093f1e325936a9f7b19247788917118e1e0448f4fb98bea0c424a1c6671285031e34580c68fdf0e6c3f74fb5a53a4ada78bc3af0dda0bdc79b8a071f32351a2c8c5f70dba172438e86d506ae0baca03889d252a229c27884f310021fe41b98307048208fc2c8489d8daa22722b9c573235527169a68e63196524b617b8f9909f5155e2b28f170aad189649692dc8aaf05a42b285570c4a1562394c4ef0c47271418445578e5222d479e81690aca15642ab86310d8e188a7d3c56508db0e6c2364e65874239927d0c2e117ee272a44bd405112e3bfa7cac6d71ffd3d460b38f009e9b))) (q (q (ReplayFast.packedGroup 6 0x2aec11c8557175617242fb87fe8cbf15bc39d80130ade1dbc32f86f98722485232fc28b13622ed45d18b2f02d216445f88baa889b403c97b41278006113477b856f235619b43b78127047e18ce3368ab11bf60e7411c82c90c9a24943318efd0c37453434e80a5087a4f8a093caa5170a2e2c11c81268aaf362c93483d71f2d1136001856f0e76000c3b780130cda155c1c88ff1089a08fc6fd45578cda11342ab823f164a0e7436a835717e2266c2fb8b9a8aaf2e7c64181690aad11365c28b8b163a05a422645ed8dce20c21b8c679047f110c2bb8169047d004e8a98371007e2eb40098bb086e3454c2b789d50bda497c1b88aff24be15bc5da925b07362cbc8d5861b25d6201443f8abb25263d8a30dd139158a3bf44ff437193aa0dc457d861b23560e742f588cb118e233c3f688010f0a49d453f461b873a17ac46488cf0ff61e1456a860f873a1b6c17586d506ae4b9c4dc43719fe211444ea823d0742432c3a487e9114a183c36d83710eda43140b381690d76186c17083911faa0f140e08c43225e140c894461b8db609548d58a8e8c1f0e84641865f283e3a148d588c702d2200493a8ac08bdb00fc37c8bb515fe454c2b78b710c9627542f691ab05c22a2c6d38b95155e158c5fa86328bdb183c30d864b098a17b237cc9d50ade1be457d86db0e5e46ac3be845314fd1df653e932d15c51cbe36d871502d22bd238ac9b915a91be611e83a10df21c541b885eb02d2432c3a488c70fd22004397864b26d64e9c553472fa4ea2a7a38acc830742507c74288c702d220045c88fd916ed1be61d0823d0ade46ac32f86db06e21db40b48b1f1f8e2c5a32fc3a11906507c74288c702d2200444a8b348c37496c591460fa4b62c6a2f6cfdd111a4d0a226c6db13710a3611e83a1219100fe2b7876f0a8e41ac39d40138db62e2457c88191739000e0018b5100261c0c0098003007d02fe0cb819322c500fe2c480bf019a4aac348844d07620be406481cb039200fc26b85b10b6e0a3432182bb0baf357c92e403f85f20ec434880cd1b1a3d1491d84b9272219042259013007e398c25991d5255a2734043801705d24074679428d8b124f747b98c4c81930ec4066929b03760a340de40bf9e8616242eb8bb315fa17b45e380c916f20e6c11e8b0b1fd61d245de8fd126ce1fa4465932f0fea2b0c3048bbf09b61a0c32d860f1fa612dc05f83330c860a841608e868c1f398c8204609858e192c2fb8c808bdb08f45db867b024f1b6c4fc40c98d121bc4988839b047a16245e38b790cf61b6c3a48fd126ce1fa446588c7265e1fd44008ac325c6059c2ef8bbf09b6182c0b2865b1e563b2c0648e950a92049a2efc2c70c9633ea2ebc2d915fa08f41cd8ba125d620145db8baf16de19ec317864b08cd000e0098703000513660e085c480ef08f41cd860e800701dc0018b5289ab04d40e481b88007004c0018077089a2bfc4398ba2824f072409340778026000c03b84d5089b136c2c48f450896033491d8fd31b1a0ec44b3803f1cc6113226ac2d905e60b4456d8b3f169e131e33d8d4c85b31dcc16c84c680ef01dc00142d989b61624066923b1b1a1dcc2a68d8709b20b62263c58909b636342a68547105e402430d871480ef004c2c484db1b1a0bcc03b80cd0762259c7a28fd32476398c225803f089b27348ea8fb3026e13e40de85b30a250bce2c484db1b1a1a0c32c8cb3088a15b426a8eb71eaa398c3058f2b011215242df4077930a01dc2b3948a80ef0bcc03b8af485e708f41d0867b122e1d2432788b521122db20b2c6091d81049e09a812706c20592064c77d0192190422681bb036e3e5c19f82f31a8d117e36986f886cf367438642d18db62d3a001c00300260b441b38b5916b62d5c32486d30aca1cbc45e887f0eea117c5a585f717764adc90d81ef05824d8456f445f96b61b4c3248b570aca1cbc45e887f0fda25442c486f10d12131c56f921b268617d426091bf0bda3d0c0ff83fd16863cac99785c50b862a64285831086cf2d345a78b490da61b6c9c585650bee42645a58adb05f31bc426342d196a62d342a386e70b121924336845f1696172436f85df117a22d443c8e4d1e3e0e643c992ab06ce0b444a28b3f05f2119c119925d282e0804320844d0cbd0b46336854708be2d2c36f85df116a39343c9869125563c7c1cc88bd10fe21e43f686e70b12251c5a082f90ace3f6c1688a951b3e0e5404c89350592096c6368bd10bea075c7f285d68f274d9c56d45dfa25a15942b38f431681117e37384c71fae22f4460887f0f0a2b6c1cf82c724360f042fa938e80071e4c001801308be177a40bc4d11861177e5d885890c922ed45d58817235e1b741d888bd10f219ac2fb92ff0bbe1ade0f783ef2461117e3c9800308be21845ce445f802619b422f80cd25561a441d886b68f27004c37884c700061e4c40bc9b111e51e4e37884c71732192448b891f117a22d443f8e4d073a403222fc649122e2bec48a891915ee2bd448f86d30bee159445e88bb1df62eec8ae887910fe21c4106845f11250a36146810f13990dd63449325096e17d42608d488007004c3c9885100060ec41b3c6e70b12151c7c2881720120d941b380731d31000e1ba86f5000623ce5d889b515fe11b42b3885f9e862dc21bac6e7073a0dd406686910762305c70883950726) (ReplayFast.packedGroup 6 0x273c5c44307807e0c1c5db8b2d05723dec1238b8d088601e41d38f0108d6059c3ba8bb30db60d5c36a858f1192231c3fd8f0d0aba493c363856306122dbc0c38cef0b222bf2235c2471e02059c221831120ea2bf4277839f0aba3a3479d43858a8e15b473583ed08d50c1e01f82b9070a2cbc2b282470dae413c45d88b5117e23043fd88711e7a1f243c28b8f088601e44da89b10e0e2ed410bcf5102370d5c2ad86bf0d8e501c72983070612109c10b811b0bd207140c680dd07911c1e3b98bb10c060c4457f46038c92413c45e887f0dae23c4954913916e10e1601f82b911562c7401f82b91156159482788bb116a01e44388e4d070a1dd45c5865b0db6501c9b385f515ce0eac34282d51ef24f0c7a58cd90666032c227901d1bb10e16455897712f6091c3b98b891e02059c1a9831120490d4e3248565209e23043c288bd10fe1b5c455839f21320b1c9a192a91f9e0f1435f842501c6052c1a988d710910ae615c8397070a2b0c59b8bc70c061dcc5e19377254e2c12301cac3177e0b241d392a7160a1246170839f1b9d0e165d18b85164a0e1424292a7071d121636b88c70f02408455843858ee60e149538714870b1b5c81090f9157d0ae615c8ba086230eac123849085730ae45c28ba306221dd4271860305ff0e3c46488c710e21e043838b250abe2e7c36d82471cd60fb43a4848502e60bfc13c83848e9339ac7c48f6303c217d46b4940713851c1e844904f16690e3e5cf936f15e90c463b9879306221c1c2af877d21f224cc3a443118756525c33c8247117a21fc4c88b9d0c920bdc79b86e71ebe4a9c780838f173600bc81585f507ca0c423c9c7150e0e157c3be86492166247c35a839f058e3c923bec9bd0e9339ac1f6854703c2250c2894715917a1fd443f8b25173a2bd436b8649073e0b1c9a18c8d1f9e12641d382f706a20a740f790ba8e0f413c8968b328c070eac2c8ce5f2785124617b8f370dce4a9c2c88f008573091c7808ba302ea2e1439184910eea1aac935844f07564f0c16a8f7906661c8c9358dd90d0a35bc12382b9203a17d4301809f100e152447f855f164a2e7c827900b280d1aae5928b67173e2bd436b856726b10c2e46488c70ff621c43c0940b16ee2c5c57186d321120d5ca038cef0bea061c185911889231dcc31988bd106621fc5b38b9d0ace193c262898709224f4a319c60f28162dd2307d12d21f2159c58b459189020e3e978820104da3a3c15a436f919a4e6215dc68b05750b4602a8eaf00fa4d6a03cc97d135e22ac4db407597422e145cd8b67203e2e7a01fc0130e06000e01f801300060e3c2c88003002600fc03a838f22a62a4c7418b3f01521c642c4871f169a0b245a484410ac601e431980cd0d2202646318c710e6a183c1b782f905a20322319cb4d15260b247d08ada8c1f194c32284bb04661304948885d08d116465ab8075153216242b78e831da22d0c31a80a90ac60264644438f8006004c01f80750ee22d4c5a68a9305921c642c4856f0c662d2459f84410ac602a42c880cd0d22026462f836f05f20e3c0644591969a2a4c1648adb05c22fd44e5438f9e8a0b46307901280eb19945a98ed1071e0b445a78771169a16242b791ab16260d5c2c892ab0d562cfc225864b00e9164656d8793073e0b1c7bf407585f203249de8b4b03820b0433585f721e100fe00987030006454c03a8003002600fc5d88591198e3a0c55d8b7105921c1a2c8c1690ede2ed42b78591165e46ac55d82c910be1c1e11c92c50fd23cf474888c48b2326c492d8aff0b220be45d5460f810e503a1b7c4d709ba1624064836f2301175e33184450ae2276496591b31c6e4ad475b83cf0c7e424203ac00322a6000c0098075007e16242eb860f0c67198c2b889d9259646cc71b92b50d12398a307c6db02d20e74732860f15f22dac55a80c90ac60704814460f873a1b6c0b4866d0bd627e446382391e1a200454e85630c49175e2eb857123561994965844525561b6c01f81690e3e43bc4bc8e650cd21c522ebc6db007e05a42b791ab1cca175c57c8b2913720be43398ba48baf0e7436d81690cda26e42f58b15118e158c78688010c4901d6001801300ea175c3078bad156e3a0c2298b6c8c1f000c00980750e92175e247876f175a19b455b89a513420e7411c864d0592114c4928efd126a432c1e083c50d3a036c10e84250296212203ac03f0cca3b4433281690e3e1dbc5d6866d0ade46ac03a844525962cac87789b912f21b7c3448ba680eb05a45b68b2b073a26e47fb86bf00e900fe01f915317390e3e332942a807f15bc5d186330cca46aca158b25173e0bac36d803e81930be4064436f819a18ec31c8ccd076235ac2eb403f8ade46ac2c4866d218a0e742f588d5118e1fdc40788010c1e0dbc4998ad702ce1c1c1d880cd026e06fa009c0030e76004c0019153169a000c0098b45169200fc3be8b5300063fc433780130aee0b443a388cb119221fc4388b4f2272501c49a8b13071e2a4a40cc64d058a08d412f477d96a619bc2bb82d10e8e232c221866f167e13142b184628e93151c83581268027000c009873b8ece3fe2397d14f265d197e11c823d150908fe1d892ec8027000c8a980131762454c5c48679047e2e72093c56f0ede1cea009c003024e004c32f914b0ade2e3c5da866f23561c7438f8ba30886)) (q (ReplayFast.packedGroup 6 0x110c38d8e77113e216c35e8e6e842f1e0c466874e816b3cdc93680b51e01070e7ed83071e01063e03a8079007e15940c783ab042e0bc4818908302ea070c5c78abb09862ec416b9089089e2ed216bc56505e2420c5c783ab20622aec2618bb102ce110c4db88bd117622d445f883310e23cf43e4855b0ab21ae435f857505ae2ed42fc8abb02ce15945b8928701524c0c7258c79098207041dd92fb0b890b5e4db85650a8e0b5c5b880a92606392c26084d88987059c221866f225a0b2445a8d671e7a1304262855916e215d424c856d198606542e1444f8d0a19543088acb1e96451c2274311a25a221c56641c3807e22ac178908302ce0eac81885650e462a9444388bd116a21fc79e8f0306222e246478b8b0da6070c3a28e2f0ada4a1c7448b5c862324d42fa85570e1e2e1c2fb8b8a842f00fc0c7944b007e01d40c782170aca2cbc5c789b513621b5c2218311176a422445d88b5117e23043fd88711e7a1f243c28f0702350c464db83108573413c59d8b3d0da64e9210bc03f031e01d403c944b115600fc1d58565163a1b5c82788bb116a21c479e82f72136059c781821719061b6c93f9407170e17d42fb878f1711085e01f897d0621063e03a8079007e063c10b8b8f05722bfc55d82c3046a19442618bb528ca22f43f68d4113922eac5fb8e7905c1130e1788723074e1c3c1b1906b0dce43d4302949526c5085e455856515ce509455288871e5e178a0c7c0750aca01e401f84c30c062cbc5c78aff042e2aec328905d046a22f46a087ed17564f3c0c7421788861b5c4d889b50aca091c2f68bb5211222ec45a88bf11821fec4388f3d0f921e1410b45ed936e17b2301c07509862cbc5c78aff1762159430144c380ea159401f84c311562c744be8ae70dae426436f86db170e2e2c4e785918c76196ca3044c380ea22ac01f8075163a25ec4bb8ae717120d4c0b3932a80eb01d45d0438fa0620b846f043078dce15b42a38f851fbe0d946f2407580ea2e8a17fca8b161e2dfc9728acc831f2bfc5b8932f157501d601f807900ea063c5c28679284a0bfc46588c710fe1e0455894651ec62e7c2fa861113fe2e7217fc2ff191e0e3a17fc9910cf21c8c2ab85f90b222e6c81c8b9c831f00fc03c8075170a50940c782ff0ace2a7c81094650072151c35a912b0e922b8a17fc77d20ee221c3c38706831f00fca128723117a22ec45f88330fda21c43e4898f13162d9c55885670c9e02a49978af5074e3cdc2ab8c8f213602ec4038b9b173e059c63c86d3098501d65d18079007e0e9c5c28075031e0e5c70892a7073e2bd20c7cb25060e43e45ce84e3031e44ec17f4307917a21fc12389910cf20c1c0c78311173a19247af903f17350c1e45a8e4d071e44ec38a40b59c6206646be8189030e31e468680b523760a1a03acb671e6e01d405d839727be2ac203acb85164a2d9c40488bb10e21b5c4c882f7060e2bd41888b9f0db6501c93f85f500ea1e3c5ce4307964a2d9c40488bd10fe159c36b899105163dac84c86ab173a0a7c32d89ce831f0b5434293e680f300fc03c8307031e1bfc5db411785e20e9c79b892d1212512418b83e3024a045a37fc2f10e463deca128b8d135e2ae437f8afd2106059c42888c71e1a493c2b1877b16dd2146a0a85571fd51bfe33c8443073e1d3446588c9118e233c3f688711e1a1e14997883116de3b3c2b68f6309de1ae435f86ff26362eca418c39f1ead1dee2fc85910ee9139e2738ed4831f0c1c01f807905e215943bd9425171e110c55d89b70ca2221c45e88b5117e20cc43f8f3d0f9220c457f8d092106059c2ad84ef206e21443ba818f0bf22dc20c7c0a92102063c1ee81192956338a428c773176250145b8856d225d20c63f6823505864cbc82c89c716e11dee1838565007e01e439188ab284a2a9444388bd0fea178c57388310eea2e2c36981c30ce6155c5c341c385e222aca128aa50aca221c45e87f50bc62b9c8418167117e1f24328897d12ee25ec18087230aae17e45c38b5d0b92235c23380a91c9613c427982370476063c0e1877b245920c64be85908bc744ac33d839f0db62e2c7d883a70bc50c1e1838ba08fef151c8514307974600fc03c8723060e2ac43fb86b50dbe1b6c8108b9b173e22f41d390f50aae1dcc3fa81ef15ea21d45ce47f7860e00fc03c82f1170a19e455886511322262c4c7872322562bd484181670fee1dd45cf94650da622f445d88bf26ae20cc43887c90aae2e6c2fc8b670ace130a2fcc68505e2420c68483ab292e0934a0c8e5f1ad2075418c8b72898710fc0548e4b08d207140e183bb09861bf437d85f90bd11fde558912b15ea26442c8479392022b0454f86551cd60fb4369931b09c6078c47784828efb221c8448ac08e93157c684912912ca1642383c887225a2afa363c887211241dc551459185e2420c0ba823f09010c1e03c82b9a84a00fa03cc03f060e0e5c03c82b913c20e9c79b8ed513be45e4017863b20b50ae6596839715720e9c9538afd073e0b0c9bb8dcf17661dcc1704079860e0e5c01f82b90b222cbc2c885650dae413c45d88b5117e23043fd88711e7a1f243c28b8f088601e44d889b5074e3cdc79a917902ce120408d8bb48b2322ac58e88ab00f22a942b2904f116a3cf4455897712f63b5479a92a70c76059c5738f0322564ddc1a9829f1906) (ReplayFast.packedGroup 6 0xbdc9948167053201d40028ba30aca0ae44608785117e1f2445a8f3d117621c43fd85890dae2ed44da89b106ae4bdc5d5811b0c5610f41d382f7265205cc79b87230d120be4378837506164c44201824724da00bc1349270853301d416c8299000a01d401f836f0aca1214183844f049a0eac77392ab0d2226345b58ba505ee41dc36f8673200222f41cb887911650c1e24280750b1200fc391846b0aca0c1c56a8b270dbe500c89643078aca00fc36b83a705ee1b9c7ed8f99053e4ca40b39099060e2b8483a84ef11ad0dbe14c80750b1200fc391836f098e11ac22744c7898e2c9226cc44b04c9131e03a8589007e43e445e8879098e0934a4b83ab1dce1a444c68b9b07fb0ff4a0b44c7853e1042242c54b00e90a661b780750b1200fc39182d908d601d400282d917460c2c5d8803f0aca44b445e887f05322b644a0921b0bea446479b848520e90a6601f8723074e0bdc79b86e71f322bfc14c85f522321b44242c1e11a8d0dbe03a80050a950c2e1cb82e11516375a002c36f00ea162401f80050eea139c26c82df0aca0e9c17b829f09124ca40b382d70e56426445d88b5117e230448a8ad512322bec57087fb10e23cf43e487850882046a16fc4e709b6162440383a705ee3cdc2c88489265205cc16f8b3515ae131c58b42df900e3634341830b26ce2c0c5718e55117621c4a0385f50d5a174c73183e7240249e4017822703c20b7a185c30b0909139e1d5928b1cc1136601f80750b120dbc002877509122e8c2b283a705ee4ca40b382d7176a2cbc4da8b7113621cac22088bb116a22fc46087fb10e23cf43e484c38f0a046a244c6831f52271478d91b2800b0dbc03a8589007e1c8c3b9800508d70934a4b83ab1dce1a444c682f720020e5c13283fd88962732002c77306de00fc00283fd089f113c2b28af916522e9436b86df2131113e1d382f70dce3e6414f8b0116662ee49b3839f22561b5c4638f21157e1e0432383850c650ff63b98bb0800b0dbc03a8589007e19241d382f71e6e1b9c7cc932902ce0ff414f84110aca001445a88bf1e7a39343e49367090245e4503839709de4abc2ad8ae1087a13443fb856d09120704999441195ea4d9c46387811e86183a1fec2f72652059c1fe8565225a22d479e8f4324b24abc5b843fd8dce0bdc7cc8b0716720a642fa848122f2446c1cb436f807e01d410b80fb0ee90b5e36986d7165503ee2c484db1b1a1a241d382f71e6e1644305816526523cac0b980790d4a03ec1cb8ed522f2190c939802e81f7059437882f70d121c8c123926d1d0249c4101944d04f224a41a3834f02aa03ea10bc6890dc64c442c483a705ee3f6c30280b483873ac457240b58de23cdc99291bf00f20ff40ff8173026e3c2a03cc6f1264a46fc2018d7480eb00fc03a80b500f23fe41d790310b164434251876b17662e845c68ba9175e2ae438d84430cde17242fb87ff046a0ecc57e418f9ee6104203cc0750b160ecc03a8ff9016a01d42c5803f075e4434251876b171a2bf45d98ba9175e2cb433782c70dba17dc1ab86d511a64d2c32580791cd62dba05ac0750b160ecc05a41178cde17dc82640b580ea00fc1d780b5022e40c47fc85650e2e162c1d7910d09461dac0c78af917122eb45d28ab5088642242e486512705063e2b28aeb0a2e110c0c78a871df6359c2fa85f7098a24e20c7c6490e2e2bec5d38ab7225a17249c1411780ea3fe401f8075016a15942c583af221a128c3b5811717122ca45d68999133a110c36b904f117622d445f88c10ff621c479e87c90f0a4bd408d41178aca045c36993a5117a22ec43f88710a2e063c36e85f72436501c56a418f8da62c9c57b829911e2252a08bcafb16562e2c36b829911e217d47b18b6c816b162c1d7910d09462bd45cf8b9b016a2c948188ab11ff21b4c3b58b9d0bee51ba05ac58b221a2e6c7fc876b16122e7203cc2f70dda087c4ac834f23124614114803c80eb063c5db803f016a063c03a872300f20bc48418167022e26bc5c681c3118e3c3492785630bf22dba0e1c8511719045e1d590310e462e345d78ab905922144465887f126a215c2fa8f6316dd01e60c780751ef600fc05a83ab00f2045c5c68443289619e49e1878f05aa31cc0f785f5107621dc33f88a91751045e0c780751ef600fc05a824d00f22cb44d78b8d175e19e408b856316de070c5d986d506ae44e46ff4117888626bc01f909b254e059c1cb855908d61e0c1b78bb2816b063c03a8079007e02d45db8f7b089e085c2af8563171a2bf45b7839f0886138c08b8fdf05ae151c27786b90d7e2ecc3a788c910e24c6a08bc9af022d0b5e0b38fdf0aba151c3c18bb3119a41fa10bc44f275a3dec5c68afd073e085c55c82d70c8e194c2618b6f09de15b41f6912f09cd085e1cf84432572196c0b384c30ab21afc10b444f95fa2ebc1cf82c7074e0e3a05ac18f016a2eda0e1c3a705ee070a05ac18f00ea01e401f8f7b275a2cb45c68afd089e13642b18b6f016a2ae49bb913b176502d61cf8247074e02d226ccb2d073e136455c937705ae2ecc329913b16dd13661cf82470cb6130c35f93af118e3c347a8924e898726bc44f8feb0db6273c5d9444f971a2cb49d68f7b175e2bf44d79265073e0b1c72d81c106a20d5c1d38287176611ac17042d7846a110c38d82d70d7e1b0c72b93ae85af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398c6e28512847f31240ef423b8e661cc42c48f09013202a479b80bb1e0207ec11bc1c90b7216ec0ca8eaf2846398c28d41fb8b121c8c0ef805522e635c425485be814f0e7c55a8a9d1566182455b40999e1216243918689014e02641d38f370de24c440fd8ed51e6a277c8bc864305ca01e40178ead2222100c61385af096d07ee34486f126221cc43998a071b8a07ea10bc19b097507ee34486f126223cdc3918f010c8a05cc17283d900f23ab438592710ba2146a0c6cd3f030631da0b2d367119e1e141cf8cef078a20c41638bad06ae2a42088c37706f230a205ac56f21dd02a6331857109a227649648e63236638da053c6890cc615c426892b51d6646cc88a4075800a1c0c03a400580ea162401f8005014e0e9c8188b0d016a136c0888165031a085c0fd8b0b15722bf41cf823716de08d4054865308824cbc5e9914e846f0e7c5bc8bbd265e4dc478f41fb961a2b445e38bc917062c4422081fa842f3634391825e83f7194c2e482350cee1cba05ac3a72062162405a81fb0eea0ae48188a89071e0e7c57e41fb874e40c417885890dce43d47cc81ef03c6085c773896b053e2ae457e81c5873e4d7c7648fb0816b0e9c58690310b1227845e58ad1178e0b240e2877503c63b9c5fb8b11016a3d0c5c141e385c2525c41c81fb040208fa0e2c9e11e6e0e9c1788fdb20ea43d41b19125042e151c73e848109ee449c0d181f923ce0b7a0c6c5890ada4a2205ac0a90882272a053c00500ea162401f872303c6029c05a84db1b1a097c01f80750b120444244829f0d260e9c8188717091e0a6457a85650d8e2bec53f891512322b8457b88bd116a22fc3698651015211042e4867310661f24440846917ae08cc11b823b1e02059c46b818d09e213cc0e284cc853344ac9b388c9118e21c43c086c70abe15942b38792822316241d3903102ca1c8c179811082cb1a0c8d98fa9013102d60f183a7206216243ba82b9074e40c42c482e102ca09a448d8afb15f24e2c2fa85f7016a2bda134c39f28ad05960b28565156e29fc36d826882cb2b045408abf0da61b6c1cf935c814f00fc03a800503c6162439180a709b636340b2825f849a525c0668839040248ec7404165807e01d400281e3014e0e9c818825f053104462c484db1b1a182c0b28f971e56044212fc03f00ea00140f180a715fe1a0c26d81e3074e40c438b858905ae159455d8651058608d444388bd0fda4cbc82c825f03ae0294179848916fa172433b8885087a12dc73194ac85e7162426d8d8d074e1bc43058165016a3cac35293d501120d8409a8ebe85af2b145e286d305e64b5c0548b7a82234f1427f85c4816b1bc479b83a70e4601e405a83610221029e1d390310b121dd405382b9849a525c77388390d2207ec100898d047f39147588d791e89029e1d3903115fe123c1708589151637d411f8565062222f443f87ed1be60ae4053856d05fd029e32887ed046a097c053932f10fe486c9a1842509962104434857e85733cdc1d38589159a2b3c486864924364adc2fa8ac900f202d40b984d4847f2a2c5838bc1158a2f142be86710da621b477d921f25ae211c2fd80a9014e132a0f1c3a70e460d8c373811105e23e6483a8589042e078c06689cd047e0f5c60e41e3842e0e9c17886e71f3244941b190f520ea3cdc2c493630a8e39f424084f70a12449c0d181e323ce47642ec42998d06136c2c484b50caa454430a86131a620ae49618c45202509a689590990da62ada07dc56522c21b1a002c00500ea162401f826905ae0e9c4d78bb3165a1b6c1ab80fb05322bf4183839f19de136c2c88e09038234c40b185c4860f2ebc5968bb306ae0c1c57e40fb807e01d4002826905ae2cb45d986d50db60e9c5d089a9135a0bdc99481670b121dd407d84e709122bf45b793670882158c46488c7119e1fec4388f0d0f8e130a14ccb8105310c1e1cf82c71c124a846f042d7800a2eda134c07504d200fa14cc3a705ee4ca40b98ee70d224a9c4e68397089609d475a4269874e0bdc3738f991fb6085c79b8589090245e41cb8c530cc218640f08e6307d617547588d16823700b420640058532001403a8589007e046c1348565060e136c3418d8d05ae1cac45e88b510f23cf427383a705ee16449948fb31a62059c0b985f5045e0ae421e86431af2156c76a86bf072e09b4642927103de22a484c8af6860f00fc03a826905ae0e9c17b8f372652059c0b9830716522cac498938b0bea17dc03c8b26860f159439588bb10e222f443c8f37074e16241838bad133e1b6ca0390990bea0c2c57c8ba5049a0ff2183c5650e5622ec43888bd10f23cdc2c48723060e4e2c36d8e530bea17dc84c853520120c2c57b89971dce20e434892a7139a088426c82e886170be448d8078860f0e9c4d389a1134a0d4c57d824d170227345d3844b282d0b960b98f3705ee0e9c378807922f60d1c2f38135034607fc16fceb1284509a62c4826909b61a0c6c682df0c1605941d382f71e6e164479593291a620ae42e28173089635e40b182d9840630ca134cb9f173a4e2c36d84110bee2e045cd411b965e01d4134868309b600fc0028299174615942c486d7209e22ec45a88bf11821fec4388f3d0f921e141d382f70b224ca47d98d3102ce08bc15c843d176a26d44d8811a857312ec75a82e484d32ec4597803f074e) (ReplayFast.packedGroup 6 0xc2e29f8fcd12050c1e6c08ce9193a349c6c7894f1b110bfe108841a85530aa40e942f38ae2198c96542e59a7a341c0c08e1e85bf11ec1ae42d999ee35740c38df285af32946f08db1053632ba168c70902c5074e0e9933c8577179ca3942b989ea1b4428993bf0a59094e22c8f828033094c00c42858de623da134c723269d08ee665823a84c72c845d641ff809e0ffc0ff8f2a8003010c00042618cca198c943425f8a46147211dcd2519c2050c66442378dee41f2117c2610bce23ea0dac6f303690106a008040842f493415481d483f7183419441b582724284770418f86ae2eb20bfc4f5277614aa0bdc4230bd105968bc93fc82231b3c14c410ba0e600fa05fc1591fe902ee1ab86db19dd029e36d835705d60e7446a90fc81330e7c4188e4f26bd01d617082688083010401f80750b161d9c1d787610c6a44d2042c30d031d02062c9803f00ea0ebc3b391cc808f067c10b404180ea0104023901080fb158c44b40478ade01d2020c075007e029c03a876f007e02640238041039607242dc807d06f20dec0c98eaf0e66097a03ec5a703821ccc3b787711e1201f4040808519061b6c0b2909b017502160bf82371a7231840c18df080fb3c2403e80819e6e478a03ec5a70392072c3b88f0900fa05fc11f909b150d01f602a81290046525c06783a7037d0106023803f00ea0264399876f0ee23c240bd824d0756020484d8085236648cc943929f241a0aec22886a100fa462447d8eaf13460b7c08581fb19ce0102042c03f00ea026478487710e66011c0bd8081213605d41d594970ede02fc02a91bb1d5e45cc11b82d9010a020c037807d1c6a268c11d8d1f008626541a2818f0c3e080466f8c99045e38e42768a82817f1ccc3b7877103be3d6c05f8111175a0d5c594411187561dc43b78f5b1e52044407c88e30ad23baa088c7710ede3d6c1d582630e6602fc1bd87550222069c63785bf19060d5c2a28fab1b16321c14285f71ec62c62088c3ab0ee21dbc7ad8733069235c4365859f0a29020601f809900ea3c24023817b0756525c39987310582426c0ba811123664a1c94f920d056a020403682f2822300fc03a80991e121dbc023817b21360eac398877105ae05d416083ab0e661dbc3b88111077202fc8c28995200e0a140da823f18de167c0d582b5009a0804700423f973a15dc5c441b58ede0b2415c8c830bee2af44688aa882f701d439987310ede1dc401f82e1047e05ec1bc81b523664a1c94f920d010201f48c48eaf13460b7c08581fb192a353c6a8839f092e2bbc1ab8ad2836b00fc1bc80750ee20b8439981df00aa46ec757917305a20b644d180851c6a168c0d58a83021608ec61e8d1f192a116c62784091aa105ee11f80750ee20b84399803f02f6310c8d98055074e06d211fc0750ee22a1c11f82c315690ae616087310ede1dc463781ab05710b7e16f8dc685b331446a581891b8d0ae615c82b48103406424184491d720204750423785c23914a36417b846e05ec0c4817d186905ee69b817b18bd08de6978d57030630f2023c03f00ea0264399876f074e0bdc11b8047039607242dc81931d5e097e8828298808f00fc03a8099046e05cc79b83a71e121dc43b78733008e46cc9199287253e483422886a1010201b403e91891d5e268c08582e504be07ec16c804115160ad47d582f384020f8a16cc06d00fe020430f92df05b239fa020ccdf192a335c6ad804100661094035884910a6126429d8cbf0b3e3552172c76f23121dc416f8a8b132a23ec7b142df9a96061c6764047807e01d404c8237074e3c243b8876f0e62011c16bc05523760d148bd82b9a2fa3c5211dc3bb03123152117c0011a41011e1d387710e660dac614823b017e0ee41dd81df05c2098c14583a310161dbc12f877105c21a6c399822f0102034407c8fab0eaa362c02388fb186e0a1212fc35506b62cf2117c2e90ad208bc775423b8ede1dc48c48f5b230a077c5458995200e0a147b181df09da1d5434a8bb0846f3cdc1d387332136512411b81cb0b4e16e40679171037e015470042378ee23c2484d8a8b05c23cdc17b83a70ede1ccc39193a1188601540da80cf00fe01f48c48129068a0c5c89b41fb830e33c205fc0bf19fa35940c28c68817f30fc0c38189184902ee57a857715cd026603a803f013202a61d3856f2425026601f8075015202642c483a722a607ec15c85891e6e0bdc1d3823702e602fc11b915305c21c8c2c485d71e6e02ec1d382871d5a36b4774839f047d07ee1d380a90b120ae479b82f7074e162404c823702e608ec05fc1cb039206540c98eaf017e097c14c856f1da207ec6714299869e0d248c28d3284bf0bdc378917b1f32472c03c40bf83960bdc1d380bf20ea1b9c1b2937f1bb6185c1b3423b8132162411b823b22e615bc2e0423b8b12026405487230bae0b845458f37017636b211bcf010c763b420fdce6323b1078e3a08aa0815341ec04cc099014f3b5431d8e4081330e9c78487710b121cc404c8ee717ba4c240f140998e661624784809901523cdc05d83a70476029c31f864306fa45c412f81b900aa1232053c29f0ee21ccc398858901523cdc05d876f1e0208dc17081fb014e08fe5438af8814f0b0c053423b8ee23c2417087330b1202640548f3701760e9c545823b0c7e190c1be9171047e097e2dc85bb096e)) (q (ReplayFast.packedGroup 6 0x28d44728a57144e295413f81168477100400c417b802e14148ad8018814b3d74529403b8c92193c51d4019a80200ec00c84890abe029452d80c988da2962052c55f14b215d41c98a5a807750042448a590912006452d855f007617143b980a5197a289c064817b0c9e245c50040a5847603240bd80a511d623a42418a5e82f705ec51d40a586fe295201dc4890b323ccc2ba8a5b0abe162411d4019802e1414244855f003202941838e7b14b2296c1fe82ab0076231c3a5839f07050aae65e8f0109f6247431f82aa860f14142af85750b3239ec1838a588707426c89f430794b60ff4183803b118e1d2c3a383990cf644fc1268a7907050c1e1fe8a550076231c769423b94a202043248a5481031c9c2278a488033005c28284890abe006483a940114b6020452c403b8f02295c51a86d31ee100660b380170a2212241ee855f0aea16642c48585035a069c80c80a5091a00ec00c839708d629e489f839f1a1a476c696401982e60f9c00c403b834e08ec0d581ad060236ac9b28c1b14b60c1c0e38ec50f9634546868d1119221e741cf803a891b296c1ea83fd14b21d1c74d88cb146e297c5f38a4488d711ac53b44898812005c282914300811216886858d02fd0ca62c28004814b005c2829074802f005c052876b07c50296a00840914b2005c05285c50ee610242af832914b611b61fe8393197a295c3698a351ee222d4726936709110e4e52b8a350c9e380c1c9844b873a28a21c9d0350eee289a194c5c50ee6296c040c329197a0202194c3fd14ae1b4c51a8f71116a39349b3913f1e8a525c07dc44b1df102962c2840914b2157c00b8409159615d42c48a5b0103295c3698a43146a3dc476f858e806b2e0489f4019a2f20ca200bc393006a0294208801728022eba00bd4010082005c2c5803f01020ebc17890310032059c8a184ef173a2d8c07d40a5806a10242084035806a01f405280350082005ca0080410b16157c01f8081075e0bc481893650032059c2368b791726225c561446d8102010401f83af2062162c5b79143076613bc2838a8905c24abc5fe885b098a1fb457893a71559029601a840900fb500452c40358726157c03e80a5280200d20bdc8d911b6288c23689fc806b29442c58a5702f628d436993a5117a20cc01a88e5022e289c13fc6e908da5104500417b946a0ebc88686d3274a22f44198035022d029603e83930abe02945308a650da64e9445a8e4d273215d4a3140a5a8020e4c03e855f014a518a08bc17b14a5029632485750b12113c52d407d8c920e4c2af804100fa1024390858b022e13d437583b71fce327c79f9037062a121413f86d3274a22f4419887f091a02944b1895f168211b457140a5898a10fc42b8469058202947ea448d968e26044bf846d15d109fe4df89c1160611b45aa4117808200fc04083af2062443408b86d3274a22f44198b67170a131477f861d1579045e5bb8b91112e2b0203ec041002e157c204858b00fa500408b416982d2189208bc6d3274a22d479e88bd10fe21e40208649007e02041d782f12062443400c816704fe123422185590ab62da435f8116891b2d849858a9a84ff1b4c9d288bd106600d413f4019875e443400c427f8da64e9445e883302f62e1c77f8ab280fb0e4c03e940116d901f62048393280201f2052c0a504fd121634691b11ba606bc25d407d808200fc04083af206201f200ccf47070206ec1c191a30c86006203ecb8b00fa2ada0bdc6d3274a22ec43888bd10fe19248ae8bbb0c3a4adc97b8045041a13240bd4483940611b4514444d8dba17dc7da943888371134206c6dd080505ee0a7817a87270e4c2068411a8022952206d40108210e4e1c9841b2802141c0ad855f090616642428a59184641d4513840d197a245c244c0c9140112160ad8a5a8907308c2e285750b12296c52c8a51089f1c9c1bf8a3288370e4c283815b08135004002415b8e421b847d683f302b640543804393872610063b483e38b1617121c9cfe708223e9427c84f709de157c1c9859907c632f422781670812100420d440994ee2904532844111ae10242ad440194b23be489f912d073e0b1c45e88c110fe1e1490d84010781113e20884f909ee3c3c20d88f514ee23e4518846d1df2283220dcc2314b2289c48b8ef914010f8e6118a5b0cda29642068a270836059c1f1440d94b60e7420643939fce10447d2855f0b8a15d41c98167089d11ae5208a651f2a2882227cc2314b619b452c83e390aa29421c9c5751fce106c37a906b07260f8a20dce5907321032208c005094600fa206ca5b0cda1d344638781225a2962204c6d70f06288445f9041110e27da201c66b27350ff636d8a5687c7341c70e8d731a7a1e5c70a43d58cda19e4524438588da28921a3c3471fd10dde3338384851b19ec14641c58cf60712010c02700410b4e1d88376818f0b4c06343a381a638ea1c7c1391b250dfe2b08ef31da61ad422086bf1dae15520c8d17906fd0086010819086f710bc4b4437784860f521bac2151f010dbe998834e86cf161401f426184c21cf21b2c6ed1d7d00661ca8325289200621b0cea919a10d767a6834886ab1a8c132408380fe020c66043538de60d2a15ec541039604e4372852d0a5e013c72882bc868f3aac7d78903085e00f2194c6cd02ea00ba18bc6db213a1bf2188c333188d) (ReplayFast.packedGroup 6 0x116c26881b9036e463415882b30699116e6ae84e71a7646946ae80d5066632ba056cc2d0306023c22d90cd015913c62a78183011e1f0a255c32b1a7612ac6f484192911138e1958d3a895712ac80c432b89c613e45fc84f119ee46ec281832b1b0513c627184f109ce13cc8688d2889f307042e084f91a5237bc0a684f109c6139c0d681ab195e03540e387cd0f5625c467b91bb1b0513ce19883350346145c6f044f18602138c27384f11bc213cc69483350346145e6d88caf056a142614d846c89f307040d385c089e7138c75684f289e3138c1808ead19ee139c1988d291b6a0c0427183311a523ab427844f399ee139c8ed44f1825e33da271c4e31b9a052c27381a9034a32bc6948d4529021f2a273c1c105b237cc0be8d3b1bae46ec0c48c6309c60de464944e383820a1a26cc0d509af06c465744d58212133604a920f206205da03ac73f05161dd403a44c9865a14ba263c6e70ee63e1200bc0170b8d042e085846a898702042e0435b925e0d6c1e144b780963fb210ac4530429128e32682c904c31fb443f826088ef1a2c10285ef214e3814118842f1116057c67580e9056911ae235800480f34c940278078842b19b43268239124a0b24444855307821a741e28215084a052c487446f9b3614d417588030ff61b541ab87290d910b1651a848316de0b144ae8041007e0e2c2379214858b11dc162848316de128c49f8b14896b0c0402044a38602010451a42c5946a128c0208b6b15c2120c5b79253153a0b1451a82e11bae0e2c01f44a38906454c5b7448d8da61b6c9ae44838e4a120c0028a34891302042df4485a94a0202241c47709462db47fc876716de120c59f83af146a522c0209089206222f454e887f0ca21dac5b582c90b164adc8868b688907120c98c8ae089072dbc4ad89570e062d7433e84830d0e1a045b481f116d5120e2c5934a88ef00fc51a446f8b6616ac040446da8022802234c0410b160d9c5798328887b3db40d990228007010400182ef1f190f4e3d289d080331ccc2d58018862f288c51e8a111b362902185c66f110109761c580408147028c77b41e58daa0d5c18b412587fa296a051c1e50ece454c2b787250a8e14d4051812514be2994530830b14524fe466789ed142e4ddc12e430b8cda366c1ce8a170bd646ac90a88cb13da1fb443f864d059208e4130c55303ae4942092c1e522a614f40928a5484bb426c1e941258a8e14f40f28a5704c2151c29e81e5024a0ff4051859f0b6a15bc2a2843d08d20c2c4658ea704aa17d437c825d03ae3baa185d39926ce0c2c4fd425d8592193446587ed286a0972234cccf144d10f6164864d0cda0e748d6823908a63204407888d219217ec1e083c50d3a110c1ad87d284c314f40f289eb0ade14d429e85470a8a454c2da859f03ca04948d58468824b07943b3853d14b5028e0f287670b3e16d48a9856f0a8a151c29e853502ce098438d846f087a11b432e80a3148246ac94389f70e3e40f45188239024a3e5c378850125b230ec3448cbc824b29c4a348fef14d9028e33180a3207a05dc8de8125224110f652a91ab02ce27ac21e8477146a114c49b8a2688ef46ac4f5866d0cc640f4513839d0c5e216221ec43d08823e2451a446f8a6a14f42a385450ade454c2da859f0ece07940b3826108d2296a236c43d08823e24520446987fa295c52a8469073a11b2234c4690bd511b61cf89fb06164e64234c8c910e2394c50a430b86163412130ca5f14ca298433683fd04c2285c6cd86d506ae394c18b88a5073e39344fd9399061632f2130d1ab13da48541c58a29073a4e5444441e58ece15bc29e81e508d20984020838b000511a63b3856f0a7a11aa0f2c7670b72167c2b785490a7a11a40f2846b8082333c001446988d224dc00141e58ece16e42cf85b522a615bc29e8041000646ac81e838b24260eac31a863903520b8425d81e5150e08fc54544698ec63abc66e444f8846105c20e8def1bd2379c48e90ec8803500401f43e7849236ea1f1c47708de19121c9c0d9092e20aa1c1c14301fe43921a3c59501010c2e17c80cd0d510c1e30386e313750b7e32d8eb48557109c7b7427f8db6182211dc689204e4554203944d09fa35e20f6cfd5260d078e17c81ec81f7162407d41918e823f240f140818ade02020bdcf7f0bd5026e16f875c8103005c2d78ff9003100ee04d922a8033500400c800514a1006600b85970b5e1304204801914ee00ec27584db149a110c2bb867914b20204539858f1b2e38fc465883d094a128406a80c988323dba01dc409003229dc2b6855f002e29bc52c85970b5e130451f8c2308820324526803b0aee29cc9cc88cb106648840bd8468819329bc33684c109ba4fb40408a6b14e61b7c2fb86971122223443b8e4d27524bfc778936707de07bc1cc92311415006620480170032136c2719401019105ee6cb8e3f01b6107c7b740c9822e296a00cd401003102067d78fe904620d1a01dceab1f5e0c2c83580548033102400b85970b5e13042af856d14b600ec00c80c914aa295c336938b146a1b4c30e921f0bea305452989eb1402091c33085d51dce0eaca4b826d032100ee01d8cbd0101045e51a8f111485006626b84dd1b4614ca00bc56d00321c8400b85110a0a045c2c186eb090a0cec79f4117803212242af817b04760f8c52c876b11c2))) (q (q (ReplayFast.packedGroup 6 0x6e661781b8842b0b1c23641fd861a441c38641bb8b360d1a0d7c041143906a6336864d059208e48d68925111a186a0bec52d09ea4f0480b41718432087434c416d85c2003a096c235094504ae36d846e8243126465a411b8cda0e7410a89fe823314a4793411382fa4692073c13f2161019e020846c806310bc15d85e70235005608f84b50241003e0188d2900ce003c00a80e71bde05340a78d5d1b9a0cc46f08119066a066c7fc8db1195e0ad4235850881cf003c0738d5d029637340188d29028a33dc5fc91ce81cf005469d800f00be019c6f980311a5216dc2d08ded1bea066c657849921561e9c40691f880a70e740b64015806234a4033819306563572007c06700a6357427180531aba019c273800f01260054657409381aa38846a2400f801e00560188d29012637bc0738157002a03b40d7804b17f2044c1968339122608a4502411380a60a1a007c48f00ce37cc0498def01ce16746fa854f02ce014c6ae84e7006234a465781bb0122351424f87cb1bd21efc3ee8525061a05ac2ed833f0662003c6d8836103e9039e03380531aba139c0498def1be600c46948ded0b8651ec29087cd103a039c24781b11f3a474c80c83cb1bce115c20e83de81cf019c0298d5d09ce37b4a3d87cb0f3a038c2e180311a5242ac26b4053812637bc29e80931bde16846fa85b71bda00c469480671be6064c69d854f00a633dc0c08101033632bc625809109321f14061405380ce37cc0498def0b4237d40188d29032634ec2a785b71bda055c5fc910b0336014c6578c4b08d6024424c80c3127a39243d083390686113c1b088e90f19024e0338df3006234a40498cf702a2039c0c98d3b022637d42a78119221606742358de11c9229941ce839f1452420c2364119806204e46944113806234a40cf80e79aba019c27380311a5214d42e081a7036606c469d8de1195e242c14d8db1066a0a1a056c4391db9024e29a8067006234a408c80931aba170416c84d9233604047fe4093815a37d40338df3006234a40c98d3b030248dc080854f0f521efc0cd8092815b00c40cf8d288127372c657406780ce37bc29e80671bde16b42ca85a91bda00c4694850d19ee024c65781a3062635740718f4f1a75024e6ae8df5006234a40498d3b034a442c05680bd807e00148388040815b00c469481a509e60a1a049c14502f23582033c0311a52012c29a8081032634ec0188d29009614d404085b11bda108c2cd8df5033632bc62584990122030c3d0884f00ce33dc0a4853680cf00c4694804b0a6a02042d88ded08462fe40cd8caf1a76166c6fa84990122312c06187a1109e0154283853705de053c36883391b9900c609580310562019c6f685970b5202b40408049096e024a056c0310562019c6f685a90b2e020425b88e680cf019c6f78423015a32bc01882b10102013c6f4911d1f3d019e03380310a1a0ac2056c04900ce00c4158850d0101019e0188d5d01c604fc67b806714f636bc0e3406799ee00c46ae80e3057237bc8f680671a75024e6eb8d71007d019e01882b10b2a37d46ae80e3027e04ac5fc812f0f721ef43d988470f4620343e581c71bae019c6f4842d012632bc24c923f0afe0e7c6f0811306f2097c01f4093a3660ccc07394790cce09ac0d4804108ea02f475182af26b61a2c20540678eb60dac8e14031806237b40b88d3b0206019c2d6947f1bdd019e018817100ce37bc6f6842308b5019e18a8cf702b237cc0b88d3b020600c46f685a11bea153c0568c6301de0c846f4842d1d3e019c0778ded091e12646578093066646cc8c681a1048607f47638fe32415019e08191f910d621b43db88470f4604b4033805f2156132c1b5ccaf08a20cca190c103082e12548fc886b10da1edc4238393025a32bc02f91ef06650c566f98171233e34ea0b8c0311bda05c46f38195195e312c18a832106d633dc0cc8df50b7a1d6c6f4853d20310dae18a81711bce00c41b54321862a00c40b88de7064233dc1b5c50f1fbd0c8618a8df3006237b40ca8caf02e2379c5fc813d01fe0acc63191e508e611fc0cc84bb1c6e16f431f8429079e14f4848431582e2379c0188ded0b5a14446f782b999ee108c71942b38316436c8fe417182e206646fa4171806237b40b8841d032a32bc6258499108905c6228845902e100c62db85b11bde37cc0a180311bce107ca448d3b1f3e00448c3845108ba05c68f28c62806316dc6f785b11be600c467b919f1a761064631818b070500c615983cf0b4a04ac01884af23e21bbc79f40318b4a37d42db8def028616c46f9812b17f232bc0188d3b0206153c048926127b61ed43de80410f8220346eb81710af20c541b5848f057200fa018c2b301ee05647dd8209079e013c2d885b71bde16945fc810927ea1064631803101a633d42138df71f26173c6338d77095a48a401782f503aa0c841be8176883311e48f242b38b4a37d42db8def028637a420c82b3032a32bc7cf8537093e0044a38884a856716dc6f78de90832116a158cd5d05620acc2ce84f91bde379c2c284aa89f30ac46ae84e70b3a37bc20f84f9195e035419591a51a7513e6158859d1bde06ac22dd4891a750ac66ae85c10b860cac15842b39aba138c6ae84e71bda038c8d242b19a76040c6ae84e71be616746fa854f0562318c5f9808f0d3d0ac62ce812b17f2) (ReplayFast.packedGroup 6 0x1a4c18b89eb021a071423581ef074e484c87a807487c71cfc3a393670aea11b484d817306ef32f41a9c691019a03ec25d434b862e27ac45e834b0dce295c1a49465127e29621a5d037117a1c8c18b89eb0c9a0d241d2893f2136296487491af14ae43d427b820102ea007a1a4c8cb117a27ac236810d26ce1ad41fe90210ede296218bd42506170c2c52c8649144e0e746fc891713d611b418b82c5091a295c121866d0a8e2944990837f0ac234142fa8691019a35b41d89428862f0c2c52c8a271bf227ac1ce848d06ee295a185ca271a1e27ac22982c50cc615c40d442a993d602fc162426b82fa015482342498b6202020eec71b08860c2a0dbd40107f905b629786cf06a5045645083b70ed205b408a803f145905b645083b70ece2d4208ac3b30da622843b5868f0aea1d4c2c38583169a05b45a28115117905b649d8a26822b192c43f84871c0e4b52088d401007e11b2086c693059205b205fc0af0ae2485480885a30d6502be7f886650e3e0e3405f80af272e045408484ac81fb07e40ee40af815e343c08840af88a2025c05780bf0956343c65e810d01fa15c438f826b036e092412280a3085106de270857108a2199438f864507c63ae40db8317055252846a14317a9423472154c2a9210e31f2154c101028a43fc8438c7e836f34d46cb8d9119ca35fc6c28101029243fa086c6930ae2199438f8055014616fc272826b036e19141f184490a263e1c707810d0092400c1a582a9069106de1218249019e06da135c26b06990446379946b00aa3cfa05fc0af017e03f60518458817f02fc13c8479268902fe31e85710cca0fb424540b3858e05ea057cff11a1e01040e0925f08a202cc04b80af073202fca0f85eb14c215dc52540bf873212d41d8846c815f3a0c687925f08a2025c2dc80af197a1bcc45181390392072c08840af8b7216ec1c685711a1e497c22880b3012e1a4c05780bf071a0e7c23685f5222206d45f880a5290e232c9478879115207bc7a48344817f0fa477581e7081502be22882550e4a1c7c7138e2d1c5602bc68580bf07da383a057c1490ad6219443387ad0f3648dc08f80af1a7e03f496d8c76816702cc179d40114b502ce2b98040812f0c5c222871f223e199492f8d0f0ae20bcc26880b31fe2025c34484b100821624236839f096e12d40e080a30b7d12de2f58f1f14d112d646787850a6112c638f8ff1071a343c92f911f008212be5068a3114ea496c51044ad8146401218bc3171a1e010450843179e1212b43328317096a50ac51e43178dea0c0425a8a23062e029c1ce85350382020409544ad948212ae6878040892b1dbc83d44898a82116216cc66d05b1121609c92e889031aec35a914888ff1b5c327901a88ef028423644758bea43cc2364407827e3e4409841c3880e070a237c38d254d11ae2cc81bb8b5e16cc2d584588097012c8804013802606ea1a3c013068d11a600984c2802f004c00b445b802611da22cc01309110066009801887cf004c1f340fb802603ea11dc0130475113e00984848103004c040443980263e2a214c0131c0107ee00981fa86ef004c1bb441980261202205c0131e55027e009809e8813004c9d140b1802602c21ecc0131b7d01ee009807a85b7004c16d428180260a021e7c01309f50ebe0098ef48727004c739438380263e4a1bec0131d610de6009948e86d7004c417436180263162195c01323d50ca600989828643004ca4243138026334a050c01301410c360098e8085eb004c73442e38026379215cc0131bc50ac600982f4835b004c258408980263742039c0131ea501c60098da480df004c1ec406d8026368a027c013111501360098d788097004c6b440498026351a017c0131d79007e009802e803b0224009c2b928020104024804f003e012c25c897d003a267c026806d00e2004c1c58d0905ce0c34654404d85720104a00804d0009012e15c804b00820ca41b381ad24261664838404ba8020ae4020832906ce162c2358599211d007e00f804b065601bc03983210b5212da039c01f0656012c00e806d00e6160474184ec80df007c2d285b7096d007e025801f0572010401f90710b5e484a025c2b1003e007415c806f00da013c025807100e60104194929b22e216dc2dd852d1a360014818831305c623f400742b185720ac4194c58b06510ac600e801f009e012c94d85b70a5a267a04dc09b18b5007e1be836b003a0ae4037806d00e201cc0d68d1b003e0de41b084ed1fe20ac21b0c2b9009e012c25f83830b5e16a439c836087070ae425f873d05610df60cb836b8572013c025836b0b4a16dc2d885bb0a5a042a0f8c66f03e10dae1d382b90092012c1b381b686c314b400242b18562001200ec32f003a1c9420482b8803f01bc0368049009601c403989d71a35007615c846906d60d8400f801d0092012c3fe436b86c2454c15c804f00920d9c01f8fd3116e0dac4c44361a2a60ae4027804906c211a47e9898906d60ebc9b4436b8572013c024804b000a14b42db85b918c90d8615c8469074e4a6a195c5b50b4612da190c0a30b810c5636982c7183d0136026804b0dda0ed475d4313875a4c247099352861b0b1c48d42d9a35a223449a42b9a802239a158c53d096d0abe3288287922e11b20e1cf651e3a08943778689262242549da84fd0a86070a12fc2c313e1)) (q (ReplayFast.packedGroup 6 0x1d340368575038505b61cf847680db07742ba80c7098219b478f8eef096e2d2c36c80a1027211b41638ed90a82122491c81ef03960fec036816c818f031c0ee81fb03ff3c7c523942114b907ee1ce8743144a505451441dda83e3d74a4340c7898204142ed81fb03fe4e64837941f08da0e641ce81dd13ca28b430680c7027201b470241ff8aea15dc512839d027217ac5258541091248e445181cb03fe0ffc367806d1f1907ee260866d145229141ce85eb0e9a16145308499027212242a080770a5a07240e581ff08da07ec13841c3838608ea185c7230982223c082866d0e7e0c2c1d3940113d6091c9a48f0107c629640b386bf0d6a0a7c32488d71ebe120c236866720de3acc65e430ba80229420e7d38521e623b2082d40100ea295c09381050e4a073c2fa82c904aa1a4c1d3830b072e151c990430ba54e12442364105a8020954093830b1122223c446810510ee3c3472683ab292e0934151820b148603ec2c494168617500452c807514ae049c3368eed0982497c22482c5292e1314521858906a50b66530876f14c50a862248a58839f193416489b3111e3c344468e4d039e0a84a0082a3891e19b439f81272136059c65e8a510e8e110c15142a1839e193416489b3111a3934448887705b20954150940114860e6433682f9014a15d43a182d31696224c35b85e085a719b434988391dce088494c83e28543073c32682c9136622347268f1f2802082e0938a431702294a0e7c64d059226cc4468e4d0fe2223c3f5866d0e3211b41cf9367046a41bc45c82a11e3e1af43ff849d08aa20640e7820b23ae1e940fa410590fe0d2203ac64d05921b6c08282d919020e7c03a846c820b041436d82550cda0c2c236810d26ce08d416984a311950c2ea00848685a70414157c46b2429041608282550d261cfc37a8775021a17dc2fa81dd091a43cc53541dda1e6521a082c2550d261cfc37a8775021a17dc2fa86db0cda43cc53594650da622d490f8e4d098250041f140758db6193416489b32716224443f8871280e01d45178a1f28020d2a03ac64d059226cc4468e4d273215d436d889110e2501c640887707321c7c03a8a0f05de02a45a5889325fe0fbc0f78edb050d01d636d940100e902d68798a3881533e5c8798d8b090a0be41eb9266814718ec76a4035806a1d9c3b78a7506ae02d201ac7670ede1dc4538846b015227dc164864d0146041401a832e8147028c8a28124820b1dbc3b38a750daa02d61858a20815329d453880b51a1e0e341694035820a02a401a410594e21c7c5188105144246ac7cb891113ee299427b8239055e11b4338839b106a0f043628815101e07742338a4f1e862902082ca7514621c74538830105d612bc18f940711a622b445388af0c5a18a443f88010ff21e141b9889d0c420c241e4810519a900d653a8a2106ae29c49fc89f70592197453889f70c9a29d451086d50e3e0bdc7388125065e1bc436884f7006a234c2fa85d30baa0fac8be91ff0be100d63378671006a293a197ca7514e251a4536866b11a50b4e51083570daa028c51884af0e3a0bac18f82d314da172497b86dd113a229c27787f90c450b4e1c8940105a50c7e2fa90f328d10c2e3b3871f1222296a157c2f924d1062e0c59202850f0a1c52d82af065e2952157c2af050e296c513830b14ae0c7c24d844d13d50c7e14384ac86170a1c7918a5a855f0a1c25542a98cf611b2143c12714aa454c5138a590eee049c52a8287055244ec52b86d3073a0ff436482eb1cda2852154ca59144e27ac15782a91ba90a1e52c82c50c9e289c143812714aa289c154864f073a37544f5933514a61b7c790847f0da6285418f8a568553049c52a8673266a294a093c30b142a289c093846d075a296434982a914860bac1d0823d0eda4f5c36c86df07fa2014529925f0d12177c16243ad824e11b45138649122d049e1858a15144e0eb452b846f024e2962237c39d0cda192436b8f211292230c529888f1ffd0eb61d68a27090e11bc50a86d5073a0d5c4cd446f86160eb637a83ad08de27aa258c39d04724dd2154c2a909571cec52d42a994aa12ac39f867d08d61dbc52b839f0bd6232c90a887f025a3dac15444ab8e7e0e7c1458a55058e003c170848f017e0b14a0e864b10ae131460c888d1c524e7c1d38a268937296452d84ab144e126c256d31914b5126e44d8781111e11b4979849b14a512ae52c889b117621c436992fd075228541ab92f728a2294a24dc6870dd211b492d87ef142a29643b39252889b1bb4236925b142a0bbc11e839b0e3a1a4c12a82e1021a113424d8a530fde1d9c52c449b8c9a1bb41cd82c70bee4adc45c889903de1e141e083b525a1113632682c70ce21a3434387590eae290c5298bef1bbe17dc226849b0ffd01d637a84ab14b611bc03a936708d912ae164864d051e18fc3348687244e294c2fb92b71df6224452c8871071612aa237ca570cda0ff42378a59090e0b644ff8a27112224fc43884aba80e2852237c2c90c9a519445e887f256e294c989938a875b295c2378a59075a296c9c584878bea17dc8798a52875b1b4c1d69031142a43e41ab88bb10e24bdc5298d19221901d64678785118e1e04464887108da0b1c1cf8075142a43e452c844914ae4ddc1ab8e5313d60f1c29a81c101024fe2224c4950ede04344f5407588da) (ReplayFast.packedGroup 6 0x1645ed80510fbe1eac40e805f1802142c604819317c2040491a405f8b963f842db8c0480b3016402f8be30b9a172c2e4806517d207d43ef881d0a1e16dc6008fe1180901965e680ae80b301645fd8157179a083c03240af867a0d0ca4a406597d20d0c49e405f80b22fec5e683bb17fe140c19d4059979a473a028cbcd00a22f8c0a2814d029604fc5ed8c0717f6473c5ef405180ca17342e48051180e05240a1814f17b62f7c5fd833517d207d43ef87d700aa0c0418e805880a302bc5ef814117f604f45ed813b179a01445f483371279014603285cd0b9207d43ef87e10fca1e843dd805117aa06545f08103026501463eb814117f604f45ed80650b9a0144048808d17c22f3c9fa8ea5060201660ed8be480a3017c02c80510b9a172c8db877917fe040c0cb8be0815f017c03285cd0b92064c0ce819b17c22ffc5ea8091015e2fa40fa87a5236d02be09d8bcd066a0d0c5fd8147127a2f6a03ec1f517d101d632580af00ea19bc0e1807d022a05b40d08a7514ca1b4c2b094550c3a22f40bf8a6c834319bc3258f1114c21b4c36d806d02b650c450b9425145105b6337864b14ee29cc53186db282a232c43f86970bee05b4535411580fa0bcc0578115035e06ec2c281a0837706ec009846b1c7906be08a85470aea068423582bd0101068608a8903015e01d421f81c300fa06847888547202e09ac7e6905702b506860d0857714c506863378097119620f47b084a0822b070c52c80751e22294203ec07d003601d42c586e107e63eb43b483830102408c82f81a10b620cc46328eab03f901f62c580af00ea070c08a83b308da01f432585c91ed622349cf8837111e1e04448887110ee0b1c39f843f0cde1c5c5f590f9110606bc30e85f70dba1b4c20192ff0ac2234c22f83f1052e053c25285370af621a442541af945a27cc97e81ae822b04547e58a6914d61b4c0f588f10ac2297208ac11503d619bc0eb8a69062a29aa0ebc6e90d0e44341cc82c7047a1c7421f866f0c96215c67d888f100a4dca08aca2f145a0454369846d11e2158451441cf820a27ca0e1c56f0183452c03a80af0386030453a80351ff10306392843f0cde192c082809713e6232c33293f9106620f443f8737145a3dac42b914d059e090467f80ab0f2a0b643ce8577018212920e1c075087e19bc057864b0386075c04b828d11962324236887910fe1fec42b8697059a0b3c2fa85f70bf6073c0ee8d0f03f643cc50c41fb8db61b541ab82eb014e26e464d830883bb025c465887f020a05b44f741c380ea02bc0e181d7806a40420e1c66f0c96041404b88cb10fe3dac42b869708da0b042fa85f7038627944ca89ee83874fe4a1941bb8b5209220adc9ed024f04145324075824e293403a8a4b02b6293c3b281bb0e6e18d42c58f748377049c52680751496056c527876508a21a4c0dd828b058e003ca0e81d6837701d45258127149a056c52787110dc211b4347844e82b702bc325866d024e293404b88cb10fe1a5c2fa869d05824d0c2368833020a27a433285d307ba056c1c68a25073a049c5268075149604144f480af012e232c419864b10fe4d0c236866d0d3a0b0434b85f50cca174c1ee815b071a289482b8a13118e200463d863108c6157ca4d415b8cca1cf4834855f08c901d60ad8a4f00ea056c0938a4d149e343c0e18a1282b7049c39d8a4c824f192c0938a4b0376056c52781dd0ce207ae1d9846c83bb077405781271496192c34b888f0f0239520eec0af024e292c369921f13d2192c2fa85f720ae291c50990f9117a05fe43f816c82b71b4c33686db020a025c036943113d2232c5098a250712091c0f5412782b6049c527415b948606ec3b4801b204613d40ad817e837715d4522837f149e160c52140af898a290c26281dd149e02bc46f88dd09821bac2c1853d148a15840fd81bb076e13d4135846d206e0e120fdc58308b21bac3af819d1e7d01b603690f883bb131405781278c96025c463878116ca1cb2057c4c5098229340578a4b03ae049c52741d78ede1c4400d80810b8d049e2628a4d015e292c3b78105198e27a2057c4c5149a02bc509812703871b6c082809713d223243fd8871280e17d488c81d70aa23c245124127898a00d45278c41024d02be2628a4d015e00d45279253024f27a4450810c815f13145268d0f00eb01d44f4406d916a1e04726806c814b02840934097a8020a1c0368f0d012e11b4a0081c3015e0be405287430d221c8c953949703ba3b9a057c09708da50040368f0d03860a8c1ce873f144a031c05741c39e3e0a8c1054097a8020e7c2f5806d0f0204141438a5713d60c5c24a8a1521f22962036c0970e46070ca00806d0d220be495394971dce0a7c0eec0fb04ca0b4a036c0970e7e5004036888f08da4d9c9a181250c920a820e1c097015e1cfc063d401197902be17b866d20de507c3a3846d07320a7c126945d2135025e3368287012e031c1ce874d0aea01b444781050e7e07fc0b6864b0c92070ca1089ed146e02bc53141c393d228cc0578a4c82db1a5c9a18474818f04144f28a25018e0e641cf846d0486032c0ee85771451032e34582051b16121415f840501960bd2063d4211451025e143866d02da1d342ba93b91e3e01b444781050e7e27bc050846d2686192c324809714d501b63f9830b050e130433680c702da)))) (q (q (q (ReplayFast.packedGroup 6 0x30042858c09000e2f7c2878bdb01fe301402882b3032a2f52032c059180e002c600850f17b600cc2198c05000e2f7c0218051065606548f2847304122f5406c80651806105c41680b880cb406473186890b4212ea02ccc050846001c5ef80512905002e2e580590016274c603405fa4c212f46ac400b80b2172c1f0805f180a10dc0348be302c203dc00e820900162f6c210841500ca303460187df0872319c3eb8bfb02762f92034c00b17b6017c6028045000e476c5ef405f80b2172c7f0400b80b2172c0058c0d08420f82005c0590b960f8421d815d0b9a01a420e8415180a300c0448bed00162f8c03280f70fbe007463387d717ca076c0ec830104aa096465c8bce801705740448bed00162f547b483bf17f5002e0ae808917da10ec0038bdf00be0c8476e8bfb00162fa202fc5cd0b9203cc5e7805f17d20a4c1e981f280bf03cc5e7800717be01442f3805f09be23ec3828c0e80bf490401682bb0516358c09840599046206c3f2879d00be104c034841f083a108420a8c07180a3034601805917da03945ed806b01da03cc5ea8bcf13a2475c1458293091e2fa4920802d057501ae2e685c902ba3b7403e405980be1084606841d180a107c603805917c620943d8800717be0144044815d17b60114873405f80b22f8c40d87b310461f640038bdf00be034405780e680bf04545ed8037104a017c603800717be010c0288bcd00d601cc5f68219041a084c5fd8be917ca0cdc66d4073800e2f7c0218051104a00dc035820900be301c08a8bdb02ba01645f1881b0f66209c1b08c0500e62f540758e9f1806481c60581ab01cf039c5f0407380be301c08a8bdb02ba01645f1881f0f32206c41380370172300c03980f1179e02348f0850d0312302205cc5cb0b9202e208ac81b01cb1ecc003812f17bd02e624b83f4815f173403080e101b62fb45e7920d04de09540ec8be480b3208c3f2806500b101ce4128823000e2f7c02180510b9210b474f820900d603945f68d5f044e2fa48d38be480cb172420f841d084210546038c05181a300c0b080f7015a319c5f48d1317c9016602f8059180d017e40e884d00a214da022c18502f2061c5e78be108f63022003c05100be2fa4057815506622ffc0328c01022a2f6c0038209042208346068bed00e603d407580f117c62f545e78185053625ba003c11517b600cc0328c01015e017c5f48045000e301c02885cd0b9207d43f280b90452048c5f68133180a108c3c580e301b22f8c0cd8bd4826710c407c803c824702bc05c82290b9a172402f8be903ea1f7408a8bdb00660194600833117fe01140038c0700a21dfc60284311bba0ef45f140b98b9a172402f8be903ea1f7c3eb8065180202bc0aa8007180e2f9467c82550246108c2138c05181a02241188bed017209645e741238b9a172402f8be903ea1f7c3eb8be519f202bc1968115064e1f9c43e87e517b600cc0328c0102aa0114028878b01a20de460685ff0bfa1bd4165933117d904560328c01015e0ce41968bcd24090196057833117fe055402f8be9000e301c2e685cb0b92107c08a8211041a30345f683e11046206c3f2882703ee0a6c5ea8c45085e0192057c05f17d2001c60385cd0b922fec10781f50fbe207409180af1801048e5fd805f17d2083c2e685c903ea1f7c0038c070fce21f40918c0d02662f6c3eb813b0ba22f9209dc5cd0606076a099c007180e2fec2e685c900be2fa410781f50fce21f40918c0d020e054408a8c01025217444c941158b9a172402f8be903ea1f7c40e8007180e02be2e589d280bf001c6038bcd0b96172419a833d06862fec02f92051802107c1f08823103621bc4138123181a1b4427a80ae80bf0cfc5ff833517f60d0c19e8007180e017c43d81151802048c6068225086a0ee41dd8bed17c6054c07a801c8247172437b821d084e17fa08ac007066a0cf41a1832300be20a45ed8bfb180e2f342e585c907ba107c1f08823104a1f643d8837517ca40747f380af86f601961fb8c0280bf2f6c5fd8c07179a172c3d587d7103a0dd45f286d100be274c600405f97f6301c1f685050ba2302490a8c0d0e261bdc01c40598b72303a003cbcd00be2f8c003850121be0cec02c8bfa800f3004091800717f501661dd8bfe800f3004003806500b22f342e685c90a3204542e587df103a3f842d48c0480cb2f3410780ae800f019402f8be302ae01442e5804102462fec003820900d208641f08bed103a0d843e6947b1809001e28f812300ca010427f84f70d961b3c02f8be300b22f6c019815700a2172c09983e1103a20943d8910f18562f8400381a30f1203545ea41338b9a10742108415180a303460180891a4647c45f685e717aa2fa4a29829309262f82091c0650082017c5f1805917b617342e585c906620cd45ff8be9024607d43ef87e10f5620743d0910f18560f845f0800900c6068c8db8bd4824708345f682d1181d019602f8be300b22f6c0288bcd0b9a172c2e4830106460cd486f8be909fe30240c381230f521ebc3ee882103ea01a41f0405f979a0194606832917da04cc412805f1802140486f833b17f60ee45ff413380b204ec5ed406580ca01645ed81331802017c412813b8f6204ec0c98be082770144080811f030216b46044133979a17342e4850121be2fec10e811583ea02be8bf8be880cb) (ReplayFast.packedGroup 6 0x10c6098d5f044210ac70b83cd00be1de42ed81cd040e0ab4152834d04ed003604880511a56050c3dc87a30f6a040c003800b1c3603dc0ac8043232e0a2c0068dd7011238948458da1044e0074218842b1c2a385c01b83cd00be0bfc3bc85db1b6e0734103400d80a234ac0a187a3000e002c70d80f702b2010c8da8db7015a3894213821b2116466486e8da11c2a3df4638400b8016001c2d685a11c3e388c0088d3d0a9e014469581030002143c70a841d08ae042c006400b9c3a108c008800a804b0144a448d2a804700fc1434011800e06640088e1f1c46042400393f50982065c0ca8fdf196a143c70a841d192e1334638401180a234ac003850d1c3a050c2888e150b3606542b68e23196a47940128c708003001c0288d2b0002385429e8e1d0286004480b802318e216c470d80df0b36065412981211c450096069849904a5008e9fa819709a900460008e150a7a387420f800b80a234aca448d3c8003143c028800b0a5a001c609800118e203bc28885bd08f20a2484b90c102fa00940118661061a129a000c0510016388c70e8d2b0a22387c00084f11a790006003815900a2002c296801101ee3eec1048e1d1a564fd40ca8f3f196a034c00081e9084e44c421c8e24802314442de400b9c3a002c00380511a5652240cc8d3c8017001c2118058800f002c0288d2b1ae604fc02283471c3e00446388e19000e143c2ce8e151c3610748e490b6800f387c6b980450aea01446958e1d0b8e130400381ab022634f2003c0511a5635cc09f8c11000e32d4655808d038e1f2c3e6879d1f1e030c8fd80ab087e19f423082350f2220fc06484a08023004470d8e1f0b8e143c70a84570a7a15140ae8d73008a002c0288d2b027e010c01383cb079a47d470b4027883a0f7c6d9881d0412210c00e84cf01e20b3400740119c3e35cc022800b00a234ac09f859d1c3a044c69e80951c1a0a242288e15230e107c0088f9e801711a429e8d7308d20144695813f0a1a170c029800b005604248f891d31a7a0bf465a848f0125002e23480530a1a170c2878e1502ba0144094800b23e2474c65a848f102e13741888e1f18e23864917400b8b86387c0288d2b1ae6388c09f8027001631c470c8bf308ba1f340b78f8f1a7a47ec0bb8cb51a120312005c0270b863a5c07980b7102e0214811800a80a711a428685c31c3e143c70a85031ae601140288d2b022634f4084917300b638341ed80950562014a02dce1f00a234ac6b9813f18e238645f9845d1aa5014e2e1809501e64a7c706801f0cce0f9c9d58165042e40b2028c06900a601441a0833900b501460298d73008a055c0288c1300e6071c03587cd0f561f2c3ce805100ca014c6b9919b221e002469e80c3034632d2039c15700a635cc609814500d724f4683405180d6014c02882fd034a442c05e404581b60114638406b80a6014429e846880cb04e4029806b091e01447118065034632d424c849f1c36385c04d842b081e10f465e406580a635cc0358d07091e34f43ae810100e601948cd407380d6341c69e810100a61d746b98cd51c3501ae034850300a6304c86f833b00b501a6029805108d1019660980e101b603546eb8c71196a0ccc8c6847108fa0a9a029c1390326014c0288e23033606740328e1d1a7a32d4048806b0b6201a2035cd3d1a0e040470f82e5246e153c90440699a7a341c0808e1d029232d470d80d9093242ac3d087ad00d2010408f40698602415401f811c80cb0674708819b196a064c0288e231826041c8858f3500ca387c8bb850721c60d0c6db829b0b6200fc1bb846c80cb3cd47088d3d0a9e00fc2258a6480a7014471185b70b5a386c70f853d032634f42a7819b033a042c65a8e110122036424c90d901861e7c3e0805280b3169470d4051833e01940d38d3d00d2341c0808d7300b201448cd406982ae304c0d98e11129a0ce449e40659ae6014470e814d0366069c0d88e111a7a32d4485829b1b6e0cd44a6405d84aa043202dc94d1c21016606a81b1196901460288055034e06cc82a836680a3069c3ae40459826038c07080d51c36375c65a83332366199c238826709520a9c8c6403388f20cca005c0051979001e0228c07000e2f7c0288bdb01fe00cc02c800b1802010c2e685cb24c21ed43bc805b01160a245e7405b808a001c5ef805117b601643d5818b04923022022c05117b601640038bdf0b6e2f8c02291da80a3002c600850f180e002c600800717be1444604805b179e01445f180db0312101a028c00b1802016c5e7805d17c2016421880510b9a172407b815927ea0074180820900ca2f940ed87d50fb61f744298537084e30346bb8d1317d101961048033000e2f7c0218051045608a41138c0d17f62fb406e823680bb00cc0038bdf008617342e58103011e1de43da926080b7002c6008511181200cc02c8431000e2f7c02185cd0b9611e47068be10206016c5f181591efa06b4144909717ca0824045825524dd016e98681128067002c600800717be00cc02d805d00ae2f6c2878001180d01660348bdb00b20194604405980b2301c005850b180101960038bdf01fe01945f18c0501c64672034c059180e002c2878c0080cb0164603800b180201942878bda80cb016460385ad181201945f08007233e2f7a032c059180e01a45e7853d00c901a602c8c070016)) (q (ReplayFast.packedGroup 6 0xec0de801d08b24a7c17081750ece514438182f108d61c84376934b1cce18fc0358ca1240a02143a889a3009200946538dc9093e3702035c46b0ed20cd41af90ad03aa10a200ec3a920621d9c2c582f10e424d2c3768e67003a18fc02b8927066a075478b40578dda0c6410f945280771dac3b383a90ed2013c381858b08d600ec2df903123660b840b387210dda4d2c8a1801d220613bc280801b175a015c0ef8a8903da3efc0c8405785c2010c4b08a3a809f0bc41d483870c7e0a3a012cb5f004a29342b08a328093010c65d8190808b1a4c924402f801a06e2012ca3700ea297a005c29519460a44656400182be070436d86f50e7e0d44024800b00020b0407a804f1eb20f1c408880f10021e04726935f1e3e3bbc2368679004a0c4c1f480b521e639545354025876208b438f8d0f004e0ba44f78b4b148e13a444481670119000639f800b0092070436d8351004a00bc1e1880f1c9a17ac7778679000228ac9db8a2480030d441e1880f1c9a17ac78f86db1dde0114000881310e2029c46a805b0d76404418c86fb0e6a412a022c77114ce0be41ea402f83821b6c1a8802e804b070436d8351004a00be677846c804b0ec41a8873f00160704024804500b6057c37a805701d2066c0178025072a46cc6e790b5078631ac5178a6b13ea095c33990ca80af057c29c81cb005e0e5400085bb0eea1a1404f86ac80931cfc00581c10db60d4402492a708da4d9c4678785078e0b0ca008f4113d5012602481c10db61bd41a88cef078611b440783a52136393403981950bd63c7c1c58a6f14d608147e0404983821cfc1a8800b2169011605390b5145d002e0af806b0396002c017d05706f24102005c00b005e01ac1af836302be07041a88045073a04145168a2b0572454c1cf846d073a01140828a2b0d0a1b6c51786d328ca22ec46088710f0a1bec1e485f5058219543564045873a2792017c06b073240c402f806b073240c4391804924f609341c58319064a0654022802f292e05d49788337003e13dc871404580d60e64024927b071640c41268325032a3ddc0358399008a012493d838b06360c640078fc30ee90126024800a808b002c0228049873e11b2022c06b073240c4177824d070e483c93d831907160b040058ee7032a06647bb810514be29242bb8fb71915002e03582ef0732057c0e0835106c60d7c03e800b08da0e6c518903128ce27dc161804922f23b5432183810c7e015c02292a280af11b40ca81990976031c14a8cac809329d41c58a770da6408479c83c8808b3cdc39186f11f2e0f3c0c9834f04060122005c15f00d60d7c03e8363073202240e5840b008a02340058a6d1b161bc4014868b040a0fe402b400b94ea022c0058a70811b16240668f45097206fc19a84b2808b02240af806b06be01f41b18399032a064c0cc802514da01143488f45097248ec32084b3066e4b62022c5c9146229d45278675011629c47bc89f70472454c53b86d30ca2408445e8d41273a0114520408b949e01d4520808b006a3a0a045ca3111ea23e40f88a76811301ac1b18a7503820d4449f92c7213629dc4fb81950da64084460878507920b041648ee514e101ce0af819500e5020e0198f4480fb0ae41be82e314e201d4520406b80d201ac1cc909b05ee057c79b8195032601cc373834f04021062039c3691eb2088a035c46d073e0bca034d401050d019615a82d708d900a601484851b16092c12782fb1bd5018e36784c880c3010402d402f809e519c92382be802f1dcc2af89ab005e018400b402f805e131c2a3855f0ee613ac27486a70812370c28a4061898e00bc2a3877301ea057c37383d8805f184426385470abe1dcc35884eb09d219547f991a1005e441200bc547002d017ea0089ea80bb3e6c4f5404580be299402293ff14c5011602e8a5f008a29844f680610da644e48af406180ba297c02f8a650ce219bc236943f1489011602e8a5f13da049c0308e8300ba00040228f190729018602e8a5f0ed2056a02fc05d14be04144f6405d8ada017422284d31f11017602e915314c501764f68651148a01745328679227629840638ffa80bb19643b591350002278c1ca405ba802285202cc0a508d9015e2f992670bdd014e38f8051922200fa022c2e1001e010e236821504bd00de6dc8ddf052632da019c0a101f500ae1cf827e80530ec4065402785de02a2012c6f108b500760ae893c802b111c8994011848a03f2006c2fb0052043c1ae400b87d6027c9c44007865202242de4001800e014469580011af6341a003c0511a56000468380ff027a0052000c0070016386c0068d3d0b4a4fd400081971c22004401f89730179004614389731a1211b41cf8a5a801b01446958103000e002c70d800d0b6e014469592611c3900360068e1d000e002c2db8e1a801b1ed43e0800d196a004470a841f004900460288d2b0206002c70d8007006631c404780111c3e060c0b5854f0b4a388a008c00b1c3616c4003400d80a234ac08180070016386c07b815901220034030806300ae034c06b8c711bae02240088e15086211e400e909720ae020a008c00b1c36001c0ac80891c4a14d43dd886f0fb21f943da80f700a234ac0088db7004e385c215801d009e089c6fe937d1b423a4c922828b00ba1802013c5dd00bd0046003800b1c3603dc0ac80511a56) (ReplayFast.packedGroup 6 0xa142938e0a80471b9c1c940118d260042010c5770b1d000652b8001001300247fc4005a80200060008004803b000401c40118002004200dc00114b100367188d97077a003a003ca5b020a27aa001c5c30b7a1abc13e8161000d000677b8001006a1004000803504ba11ac00180a32079000e000804100690006006800100a60102000c7710ede00045d68003039d00363b8876f00022eb4006801d055d003600682af00061dbc0008a97071601044f9400d8ee20004001876f0046098c5d682c108d60abc010839d15820034551864b0882453411980251de2231c78688010036073a006c0010ee21dbc5d682af0006008c131846b00424aac0068aaa804b1b7c99b8ac680471dbc3b8846b00022eb41578021073a000c01180251582009c36086df06da2b1c55b8f6727da233ca108aaa804f19b44fc81ce804b0e743368627004a223489c8698804b009c72140238ede1dc42358001175a0abc010839d0006008c7218025004f393478f8ac700522ada012caa30c96241c482839d0cda203c44683c507821a6434e814b02e210940718bd90f1a3c7c3e78ac1118e071c78688010035008e3b8876f00022eb423582af0042000c551864b229a11045604021873a1cc43368239235a114c0d484a321961fa4446896d100a046a006c371039d000e23591ab0082000c1c680090ee21dbc0008bad017e025c5308a3d145a232c32581c308820e7431793cb00b1000e23590ee800311ac90a80031a1e00042358731207a003402989e4801b000c3b8846b0e6240f468780010e3e003402889f0801b0e742f588cf0f0a231c40088cb0fea19b4001877108d61cc481e8d0f00021c7c006805100ba11b402189e70a620f04015814b08da010c9eb80770a623b641e082ed01aa071c1ac87d103e90036001846b0e6240f46878001001a01744f380a5018100362358731000640f4029400388d6000c1ce802102560032010d3b100070104000877108d6000c51593f913e1000e020846b0012008c00180bf001a288c1ab80c1014a11b41cf80b28007000454683570daa000c4cd8399073e04440108b4b00522a4a010c41b252a0fbc0f789211525000e010828b073e000a011c041000211ac9fc805e804317d42fb80248037158c0b4400386ae05ec16381108003095436d87710012006c01080010046197c013802f13f2000c580402f8cf625ac33c8aed27da00fa013c001055200843b8801b00022b7401182550cbe11b436d8eef118e20041b682ed1112255446587f5219646b4452848106b61fa4161909f116202641ac80d5038e1f2c3e6879d0fae42ac258816f03b6096a011c0210ee2006c00086db001204445158003838a07bc458835100050006017802100361dc4000871f122200fc5154001805e1c7c013802100361b6c3b8839d0002008c5cb86791dde231c4008a6712a62ee2011c0a1007e299a000c239073a00bc1778021003609543b8846b0ce63c7c86588c7100222240b380370002008a01bc3b10aea00dc01d8f31047d00ee0e083c306a20e3c011403787621a44066928d037e16ec09b8033008d00061d885851dc23cc47168e8b000246cc0c6402f804211ac12a86f88043006c3b8846b004224dc0208a1b26ee11b2010c01b127e1dc40208410803711ac90a801b003b0e2c010401b88d6485432682c90cda1b6c00e85eb1902232c2fa85f7003604b411c8025a866044200ec65d0c9a0b2412a8399073a0e7c0888025005e00745a5402f8db617dc95b889110ee21c420692ff280e0fbc0f78921162500961cf839d02220e6432682c90e3e04140138b4b256e224443b840d25fe0fbc0f78921007d00860208104803b00a40f1401b8c9a0982008c0090ee9003668780608013002401186ed2882162c31b83b528a21c0c0048721027200342dc81cb0a5a06d4031811906ba02749fe81be801b04e40178f3080130ea4a28858b08d600241a889591a061dac1d992b31cce064c00682e104420e24173806101f2007400d85be801b00241a88d030dda25643b383b3256604d40c98f2d0c6a1f8c73382f70e42003462e80110712074c030801d003611641718e0c803b1dac3b4818e80230d4449392050bb100361d486ed00120d444ac876728020ecc9598f371e5a18f43f1800d1cce24ac17b8721010e07e4207801f0022249c902802080230ea40048351280224ac043840f12b207e403f86ed07664acc796863f0c6a1f8c006828300f6435a005c00b006d00261d480090ed207240e580110326007437682f705310076004801103261dac1d485a7221a1da41b28e670c6e0c641af8e5c802300242d392b280130ea400e80250b16002402a81bc80130ea42c5910d004a00743b587670ed200243478ee31d3a4a3c1cb4009a89e0ea42c58025002200743b5846b0ece1da4020870302e605d4030895908da44343f1800924920b8473a82808013268c65f803b061e0b1c03a8d4b194e33b46cc80d5028a467418281c700121f344ba8863183e15aa01dca5f14de15847358a3a804b162c95980110346340a008c58b0ed2007449582f70dda46248c283a9221a4acc1d98e47001a18d431f802502ea50049ad840f266200f41148011050602c405b4025803a399c3b38396803b162c1d994010b16013c178801d2696015c733401d809e0ea4818876b0b16))) (q (q (ReplayFast.packedGroup 5 0x9ec005846d1dce031c79b82f7002a0044012800f003218f493b801f0026365400681e702be0da2009c01307ca122a00cc2470e460adc0e8804a802b509402083a7048e3b54001826d28023c040b9827b001611b477380c705ee1c8c02e804700ae07440d5819500de32fc19b86d08017509402080610032509402082470e4632f40058011007600ac031400b801e0b1c0244003a84a0104a0083a700c2002c0018015005200660008a5b073e1b541ab80bb0cf6009c72d40158016000c1238f0102e63b54a128041074e5004978801500320074334803d0002006c6108a5a804b01d4162401d848e0ebc83383330cc20a0a00cc035055a01d41d782c4802b05cc7738691009a09d41344003848e3c040b994011daa50940208723197a000c23680331dce1a441324003a84a0104a008cbd091e15d40f78125048e3c040b98ed5074e018439182550006004400c82f3007200ec02a9367073e018c46588cf00561fd43c282c104e60a741e083a306ae007463a40038516091c7808173284a0e9c79b94010e46005401c807b005e013c02480030062508c03b81950101005614582c7001e014c022822101163d646af837d0972402401291a900f24752005c2471e0205cca128041074e500476a82f70e4607540058cbd009a20e403d802900220b1c007827500e20162005cf37048e3c040b982f703aa007ca1283a71daa1c8c00a802d007201740318029001600dc067805100fa00fc1e8806a80a336f4718829b1989002e02e8087231a002a016c041002200b40328195001900b602c86f106de514a00ac2f7048e0754a1283a71e023cdca008ed5034e195c1a286f1230a00540289118802b50948c291bb231205cc00f82470e4600e4031840f002600540b18428802b0a0c00a80b68057091c7808085007200b4046802b00ce00bc2f2408da84a010417985f503c2509402081b700c2091c978927104a200a40f79367073e23247828871196229a203bc5450a9201da013c0e11bfe0aac0f240238046009a012c6930049022e34992848007000c0134017802e009a044c307004d021e9c38026810b0b7c013407fa276009a03ec355004d01ee6d4802680ef0b6c013407386d6009a035d389004d019e66c802680c70c34013405da786009a02cc693251d015e935802680ab489401340538d264212028c693200d013e7d98026809334c401340479ef2009a021c773004d00fe3528026807b1a14013403b8d06009a01cc65b004d00de16e8026806b0b54013402f89b6009a015c6ad004d00a68188066803316cc00c401589ee0052013c0092802001452a4025844a0aec01885e7045e) (ReplayFast.packedGroup 2 0x2a007c007002e221c45a8e4d001a001c0218069001e11b49b38089053d003e003803d0045002e2c4800a800f01a41d38006801b50040048a5a800f0034a0080690012001c818805b00da296a003d4010012001a006d4010035002ea4b808280070024a128041074e091c76a800304da5004780817304f2)) (q (ReplayFast.packedGroup 1 0x3408b8a508017010c01785890a9a01ca001d40100d2000c4f54001a8022944007800d28020ff403480070002519445a8e4d00424d9c521846d005e) (ReplayFast.packedGroup 0 0x200240024001a802006c0038001000601fc02f800b2802))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28388 : (runProg 6 (evenMask 217) (s28388,get4 s28388 0) p28388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h43 h64 h78 h79 h91 h96 h106 h109 h112 h114
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28388 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z954 91),(R (R Z4775 u43 43) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1802,(R Z6537 u30 30),Z1802,Z1802⟩,⟨(R Z2692 u50 50),Z7700,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u68 Z170 68),Z3801,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R Z5065 u109 109),Z1124,Z1124⟩,⟨Z1970,Z6870,Z1970,Z1970⟩,(R u117 Z2834 117)⟩,⟨⟨(R u1 Z392 1),(R Z4160 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5288 u109 109),Z1288,Z1288⟩,⟨(R u106 Z2164 106),(R Z7128 u30 30),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3087⟩,⟨⟨Z659,(R Z4523 u109 109),Z659,Z659⟩,⟨Z1496,Z5705,Z1496,Z1496⟩,⟨(R u112 Z2432 112),Z7468,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4798 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z6733,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z7766 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,Z5134,Z1153,Z1153⟩,⟨Z1998,Z6965,Z1998,Z1998⟩,(R Z2885 u64 64)⟩,⟨⟨(R Z464 u42 42),Z4238,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1336 u122 122),Z5368,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2222,Z7191,Z2222,Z2222⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z739 79),(R Z4609 u43 43),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1568,(R (R Z5794 u43 43) u109 109),Z1568,Z1568⟩,⟨(R u112 Z2487 112),(R (R Z7530 u30 30) u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3689,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4848 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R Z6783 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z7849,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3879,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1182,(R Z5169 u109 109),Z1182,Z1182⟩,⟨Z2030,(R Z7030 u64 64),Z2030,Z2030⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z554 4),Z4312,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),(R Z5524 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2274 112),Z7392,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3228⟩,⟨⟨Z758,(R Z4639 u109 109),Z758,Z758⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5834 u109 109),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u112 Z2503 112),Z7636,(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3742,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1102 u30 30),(R (R Z4880 u78 78) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1944,Z6826,Z1944,Z1944⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4013 u43 43) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1230 u96 96),(R Z5249 u43 43),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2067 112),Z7077,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z590 68),(R Z4482 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1423 91),Z5658,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,Z7438,Z2356,Z2356⟩,Z3261⟩,⟨⟨(R u114 Z897 114),Z4732,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z6253 u30 30),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2635,(R Z7659 u64 64),Z2635,Z2635⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z4781 u78 78),Z970,Z970⟩,⟨Z1813,(R Z6553 u30 30),Z1813,Z1813⟩,⟨Z2698,(R Z7704 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z174 68),Z3809,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,Z5071,Z1128,Z1128⟩,⟨Z1974,(R Z6880 u64 64),Z1974,Z1974⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z418 65),Z4182,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1311 u30 30),Z5303,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2171 106),Z7141,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3097⟩,⟨⟨Z667,Z4548,Z667,Z667⟩,⟨Z1531,(R Z5721 u43 43),Z1531,Z1531⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z7473 u64 64),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z6739,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z7786 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z248,Z3860,Z248,Z248⟩,⟨Z1160,Z5143,Z1160,Z1160⟩,⟨Z2007,(R Z6972 u30 30),Z2007,Z2007⟩,Z2906⟩,⟨⟨(R Z487 u78 78),Z4250,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1340 u122 122),(R Z5386 u43 43),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2235,(R Z7237 u64 64),Z2235,Z2235⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u79 Z745 79),(R Z4613 u43 43),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u91 Z1592 91),(R Z5809 u43 43),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2491 112),(R Z7565 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3696,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4855 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),Z6790,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u79 Z316 79),Z3883,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u32 Z1197 32),Z5186,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,Z7038,Z2046,Z2046⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z561 4),Z4406,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1390 91),(R (R Z5551 u43 43) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7417,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4646 u109 109),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5868,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7640,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3750,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R Z4895 u78 78),Z1107,Z1107⟩,⟨Z1948,Z6835,Z1948,Z1948⟩,Z2806⟩,⟨⟨(R u68 Z365 68),(R (R Z4017 u78 78) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),(R Z5260 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2073 112),(R Z7081 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z3036 121)⟩,⟨⟨Z609,Z4498,Z609,Z609⟩,⟨(R Z1446 u96 96),(R Z5675 u43 43),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7443 u64 64),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,(R u112 Z3296 112)⟩,⟨⟨(R u114 Z905 114),(R Z4757 u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u114 Z1750 114),(R Z6409 u30 30),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2658,(R Z7672 u64 64),Z2658,Z2658⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z4787 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R (R Z6567 u30 30) u64 64),Z1817,Z1817⟩,⟨(R u114 Z2703 114),(R (R Z7740 u30 30) u64 64),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3828,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,Z5084,Z1134,Z1134⟩,⟨Z1978,(R Z6900 u64 64),Z1978,Z1978⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z428 65),Z4206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z5312,Z1317,Z1317⟩,⟨(R u106 Z2180 106),(R Z7157 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3101 u122 122)⟩,⟨⟨(R Z678 u30 30),(R (R Z4592 u43 43) u109 109),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5729 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u79 Z2446 79),Z7480,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4825 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z6746,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z7795 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1169,(R (R Z5157 u43 43) u109 109),Z1169,Z1169⟩,⟨Z2013,(R Z6991 u64 64),Z2013,Z2013⟩,Z2910⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R Z4280 u43 43),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R u91 Z1373 91),(R Z5392 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2240,(R Z7297 u30 30),Z2240,Z2240⟩,Z3199⟩,⟨⟨(R u79 Z749 79),(R Z4617 u43 43),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5813 u43 43),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u112 Z2495 112),(R Z7577 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4868 u43 43) u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6818,Z1924,Z1924⟩,(R u53 Z2762 53)⟩,⟨⟨Z334,(R Z3977 u78 78),Z334,Z334⟩,⟨Z1209,Z5192,Z1209,Z1209⟩,⟨(R u112 Z2058 112),(R Z7058 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u68 Z574 68),Z4420,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z5557 u43 43),Z1394,Z1394⟩,⟨Z2304,Z7427,Z2304,Z2304⟩,Z3242⟩,⟨⟨(R u65 Z840 65),Z4718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5992 u30 30),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2602 114),(R Z7645 u30 30),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3757,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,(R Z4900 u78 78),Z1115,Z1115⟩,⟨Z1954,(R (R Z6847 u30 30) u64 64),Z1954,Z1954⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z372 68),(R Z4037 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5266,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),Z7109,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z625 u15 15),Z4506,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1471 u30 30),(R Z5679 u43 43),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2388 112),(R Z7451 u30 30),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 Z3304 112)⟩,⟨⟨(R Z938 u27 27),(R Z4764 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1771,Z6469,Z1771,Z1771⟩,⟨(R Z2663 u113 113),Z7682,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4794 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),(R Z6669 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2707 114),(R Z7757 u30 30),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3832,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1143,Z5114,Z1143,Z1143⟩,⟨Z1986,Z6939,Z1986,Z1986⟩,(R Z2881 u64 64)⟩,⟨⟨Z440,(R Z4219 u43 43),Z440,Z440⟩,⟨Z1325,Z5358,Z1325,Z1325⟩,⟨(R (R u106 Z2187 106) u122 122),Z7168,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z735 79),(R Z4605 u43 43),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1553,Z5746,Z1553,Z1553⟩,⟨(R u112 Z2483 112),Z7501,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4844 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z6775,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z7831 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1178,(R Z5163 u43 43),Z1178,Z1178⟩,⟨Z2025,(R Z7008 u64 64),Z2025,Z2025⟩,(R u57 Z2917 57)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4301,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1377 91),(R Z5396 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2266 u42 42) u43 43),Z7340,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u79 Z754 79),(R Z4633 u109 109),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1611 32),(R Z5828 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2499 112),Z7602,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3737,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1088,(R (R Z4874 u43 43) u78 78),Z1088,Z1088⟩,⟨Z1937,Z6822,Z1937,Z1937⟩,(R u117 Z2782 117)⟩,⟨⟨(R u4 Z341 4),(R Z4001 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1218,Z5207,Z1218,Z1218⟩,⟨Z2062,Z7071,Z2062,Z2062⟩,Z2999⟩,⟨⟨(R u68 Z583 68),(R Z4478 u43 43),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1412 32),Z5583,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2319,Z7431,Z2319,Z2319⟩,Z3246⟩,⟨⟨(R Z887 u50 50),Z4726,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1703 65),(R Z6100 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7654,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,Z5057,Z1119,Z1119⟩,⟨Z1963,(R Z6855 u64 64),Z1963,Z1963⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z379 68),(R Z4047 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5281 u43 43),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7118 u30 30),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨Z653,(R Z4518 u43 43),Z653,Z653⟩,⟨Z1476,(R Z5685 u109 109),Z1476,Z1476⟩,⟨(R (R (R Z2423 u15 15) u43 43) u48 48),Z7457,(R (R (R Z2423 u15 15) u43 43) u48 48),(R (R (R Z2423 u15 15) u43 43) u48 48)⟩,Z3319⟩,⟨⟨(R u91 Z945 91),(R Z4768 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1794,(R Z6492 u64 64),Z1794,Z1794⟩,⟨Z2675,(R Z7691 u30 30),Z2675,Z2675⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z958 91),(R (R Z4776 u78 78) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1803,(R Z6541 u30 30),Z1803,Z1803⟩,⟨(R u114 Z2693 114),Z7701,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u68 Z171 68),Z3803,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z5068,Z1125,Z1125⟩,⟨Z1971,Z6871,Z1971,Z1971⟩,(R u117 Z2835 117)⟩,⟨⟨(R u1 Z398 1),Z4174,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5289 u109 109),Z1302,Z1302⟩,⟨(R u106 Z2166 106),(R Z7133 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3088⟩,⟨⟨Z661,Z4538,Z661,Z661⟩,⟨Z1497,Z5707,Z1497,Z1497⟩,⟨(R u112 Z2433 112),Z7469,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4814 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z6736,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R (R Z7767 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1154,Z5135,Z1154,Z1154⟩,⟨Z2000,Z6968,Z2000,Z2000⟩,Z2894⟩,⟨⟨(R Z466 u42 42),Z4243,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1337 u122 122),Z5372,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2223,Z7193,Z2223,Z2223⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z742 79),(R Z4610 u43 43),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1579 u15 15) u27 27),(R (R Z5795 u43 43) u109 109),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u112 Z2488 112),Z7533,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3690,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4850 u43 43) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),Z6784,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z303 u15 15),Z3880,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1184 32),(R Z5170 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2031,(R Z7033 u64 64),Z2031,Z2031⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z555 4),(R Z4386 u43 43),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),Z5531,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2275 112),(R Z7396 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3230⟩,⟨⟨(R u32 Z770 32),(R Z4640 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5835 u109 109),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u112 Z2504 112),Z7637,(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3743,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R Z4881 u78 78) u109 109),Z1103,Z1103⟩,⟨Z1945,(R Z6828 u64 64),Z1945,Z1945⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4014 u43 43) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1231,(R Z5250 u109 109),Z1231,Z1231⟩,⟨(R u112 Z2070 112),Z7078,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z592 68),(R Z4483 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1424 91),Z5659,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2357,Z7439,Z2357,Z2357⟩,Z3263⟩,⟨⟨(R u114 Z899 114),(R Z4751 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u106 Z1743 106),(R Z6309 u30 30),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2639,Z7661,Z2639,Z2639⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z4782 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z6557 u30 30),Z1814,Z1814⟩,⟨Z2699,Z7719,Z2699,Z2699⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨Z1129,Z5072,Z1129,Z1129⟩,⟨Z1975,(R Z6882 u64 64),Z1975,Z1975⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z421 65),Z4186,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),Z5305,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2173 106),Z7142,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3098⟩,⟨⟨Z670,(R (R Z4589 u43 43) u109 109),Z670,Z670⟩,⟨Z1533,(R Z5722 u43 43),Z1533,Z1533⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7474,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4822 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6742,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),Z7788,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨Z1161,Z5145,Z1161,Z1161⟩,⟨Z2008,Z6976,Z2008,Z2008⟩,Z2907⟩,⟨⟨Z493,Z4266,Z493,Z493⟩,⟨(R u91 Z1368 91),(R Z5387 u43 43),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2236,(R (R Z7256 u30 30) u64 64),Z2236,Z2236⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u79 Z746 79),(R Z4614 u43 43),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u79 Z1593 79),(R Z5810 u43 43),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u112 Z2492 112),Z7567,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4856 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),Z6791,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u79 Z321 79),Z3884,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1198,Z5188,Z1198,Z1198⟩,⟨(R Z2052 u48 48),Z7048,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z563 4),Z4409,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),(R Z5554 u43 43),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2285 112),Z7423,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4694,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1659,Z5871,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7641,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3753,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z4896 u78 78),Z1110,Z1110⟩,⟨Z1949,(R Z6839 u30 30),Z1949,Z1949⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z4019 u78 78) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5263,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2076 112),Z7095,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z621 u15 15),Z4501,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1447,(R Z5676 u43 43),Z1447,Z1447⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z7447 u30 30),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u114 Z908 114),(R (R Z4759 u43 43) u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z6425,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2659,Z7674,Z2659,Z2659⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4788 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R (R Z6568 u30 30) u64 64),Z1818,Z1818⟩,⟨(R u114 Z2704 114),(R Z7744 u30 30),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3829,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R Z5106 u43 43),Z1135,Z1135⟩,⟨Z1981,(R Z6916 u64 64),Z1981,Z1981⟩,Z2859⟩,⟨⟨(R u65 Z430 65),Z4210,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,(R Z5331 u43 43),Z1319,Z1319⟩,⟨(R (R u106 Z2183 106) u122 122),Z7159,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u79 Z732 79),(R Z4601 u43 43),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5730 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u79 Z2447 79),Z7483,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4838 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z6764,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z7805,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1175,(R Z5160 u43 43),Z1175,Z1175⟩,⟨Z2016,(R Z6999 u30 30),Z2016,Z2016⟩,Z2911⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R Z4284 u109 109),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨(R u91 Z1374 91),(R Z5393 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2241,Z7303,Z2241,Z2241⟩,Z3200⟩,⟨⟨(R u79 Z750 79),(R Z4618 u43 43),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u91 Z1597 91),(R Z5814 u43 43),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2496 112),Z7586,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3732,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R (R Z4871 u43 43) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,(R Z6819 u30 30),Z1928,Z1928⟩,(R u53 Z2763 53)⟩,⟨⟨(R u4 Z335 4),(R Z3982 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,Z5197,Z1211,Z1211⟩,⟨Z2059,Z7064,Z2059,Z2059⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z577 68),Z4469,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1405 32),(R Z5558 u43 43),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2310,Z7428,Z2310,Z2310⟩,Z3243⟩,⟨⟨(R u65 Z849 65),Z4721,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5993,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7646 u30 30),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R Z4901 u78 78),Z1116,Z1116⟩,⟨Z1957,Z6850,Z1957,Z1957⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z373 68),(R Z4041 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5267,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),Z7112,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u79 Z637 79),Z4509,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1472 u30 30),(R Z5682 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u106 Z2391 106),(R (R Z7452 u30 30) u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u112 Z3307 112)⟩,⟨⟨Z940,(R Z4765 u78 78),Z940,Z940⟩,⟨(R Z1787 u43 43),Z6471,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2665 u113 113),(R Z7684 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z4795 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z6716,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2709,(R (R Z7758 u30 30) u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z212 65),Z3833,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,Z5127,Z1146,Z1146⟩,⟨Z1988,Z6940,Z1988,Z1988⟩,Z2882⟩,⟨⟨Z452,(R Z4220 u43 43),Z452,Z452⟩,⟨Z1326,Z5362,Z1326,Z1326⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z7169 u64 64),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z736 79),(R Z4606 u43 43),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1555 32),(R (R Z5791 u43 43) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2484 112),(R Z7502 u30 30),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4845 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1864 68),Z6776,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z7837,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1179,(R Z5164 u43 43),Z1179,Z1179⟩,⟨Z2027,Z7010,Z2027,Z2027⟩,(R u57 Z2918 57)⟩,⟨⟨Z546,Z4302,Z546,Z546⟩,⟨(R u91 Z1379 91),Z5414,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7342 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u79 Z755 79),(R Z4634 u109 109),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1612 32),(R Z5829 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2500 112),(R Z7604 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3738,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1097 u30 30),(R (R Z4875 u43 43) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1939,Z6823,Z1939,Z1939⟩,(R u117 Z2783 117)⟩,⟨⟨(R u4 Z345 4),(R Z4003 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1221,(R Z5226 u43 43),Z1221,Z1221⟩,⟨(R u112 Z2064 112),(R Z7072 u30 30),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z586 68),(R Z4479 u43 43),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),Z5585,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2320,Z7432,Z2320,Z2320⟩,Z3258⟩,⟨⟨(R Z888 u50 50),Z4727,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1706 u113 113),(R Z6129 u30 30),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2613,Z7655,Z2613,Z2613⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1120,Z5059,Z1120,Z1120⟩,⟨Z1965,Z6859,Z1965,Z1965⟩,(R u53 Z2821 53)⟩,⟨⟨Z384,Z4122,Z384,Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5282 u43 43),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2123 121),Z7119,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3074 u64 64)⟩,⟨⟨Z654,(R Z4519 u43 43),Z654,Z654⟩,⟨Z1479,(R Z5686 u109 109),Z1479,Z1479⟩,⟨(R (R (R Z2424 u15 15) u43 43) u48 48),Z7458,(R (R (R Z2424 u15 15) u43 43) u48 48),(R (R (R Z2424 u15 15) u43 43) u48 48)⟩,Z3323⟩,⟨⟨(R u91 Z948 91),(R Z4770 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1796,(R Z6493 u30 30),Z1796,Z1796⟩,⟨Z2683,(R Z7695 u30 30),Z2683,Z2683⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z961 91),(R Z4779 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,(R Z6545 u30 30),Z1805,Z1805⟩,⟨(R u114 Z2694 114),Z7702,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u68 Z172 68),Z3806,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,Z5069,Z1126,Z1126⟩,⟨Z1972,Z6878,Z1972,Z1972⟩,(R u117 Z2836 117)⟩,⟨⟨(R u1 Z405 1),Z4177,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1308,(R Z5290 u109 109),Z1308,Z1308⟩,⟨(R u106 Z2167 106),(R Z7134 u30 30),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3095⟩,⟨⟨Z663,Z4545,Z663,Z663⟩,⟨Z1498,(R (R Z5717 u43 43) u109 109),Z1498,Z1498⟩,⟨(R u112 (R u79 Z2434 79) 112),Z7471,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4815 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z6737,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),(R (R Z7768 u30 30) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,Z3858,Z228,Z228⟩,⟨Z1156,(R Z5139 u43 43),Z1156,Z1156⟩,⟨Z2001,(R Z6970 u64 64),Z2001,Z2001⟩,Z2903⟩,⟨⟨(R u106 Z476 106),Z4245,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1338 u122 122),(R (R Z5382 u43 43) u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2224,Z7197,Z2224,Z2224⟩,Z3158⟩,⟨⟨(R u79 Z743 79),(R Z4611 u43 43),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u91 Z1590 91),(R Z5807 u43 43),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2489 112),Z7540,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z6787,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R Z306 u15 15),Z3881,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1186,(R Z5171 u109 109),Z1186,Z1186⟩,⟨Z2033,(R Z7035 u64 64),Z2033,Z2033⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z557 4),(R Z4388 u43 43),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1388 91),(R Z5533 u43 43),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7401 u30 30),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3231⟩,⟨⟨(R u32 Z772 32),(R Z4641 u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5836 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u112 Z2505 112),Z7638,(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3745,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R (R Z4882 u78 78) u109 109),Z1104,Z1104⟩,⟨Z1946,(R Z6829 u30 30),Z1946,Z1946⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4015 u43 43) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1232 u96 96),Z5254,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2071 112),Z7079,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z3028 121)⟩,⟨⟨Z595,(R Z4484 u109 109),Z595,Z595⟩,⟨(R u91 Z1429 91),Z5661,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2358,Z7440,Z2358,Z2358⟩,Z3291⟩,⟨⟨Z901,(R Z4754 u78 78),Z901,Z901⟩,⟨(R u114 Z1744 114),(R Z6361 u30 30),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2645,Z7663,Z2645,Z2645⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z4783 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z6561 u30 30),Z1815,Z1815⟩,⟨Z2700,(R Z7731 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,Z5074,Z1130,Z1130⟩,⟨Z1976,Z6889,Z1976,Z1976⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z422 65),Z4188,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,Z5308,Z1315,Z1315⟩,⟨(R u106 Z2175 106),(R Z7144 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3099 u122 122)⟩,⟨⟨(R Z676 u30 30),(R (R Z4590 u43 43) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1535,(R Z5723 u43 43),Z1535,Z1535⟩,⟨Z2444,Z7475,Z2444,Z2444⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4823 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6744,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),Z7791,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z250,Z3862,Z250,Z250⟩,⟨Z1162,Z5146,Z1162,Z1162⟩,⟨Z2009,Z6979,Z2009,Z2009⟩,Z2908⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4270,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1370 91),(R Z5388 u43 43),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2237,(R Z7264 u64 64),Z2237,Z2237⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u79 Z747 79),(R Z4615 u43 43),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1594,(R Z5811 u43 43),Z1594,Z1594⟩,⟨(R u112 Z2493 112),Z7575,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4857 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),Z6800,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u79 Z327 79),Z3885,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1200 32),Z5189,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2055 u48 48),Z7053,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z564 4),Z4414,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1392 91),(R Z5555 u43 43),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2287 112),(R Z7424 u30 30),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3235 u64 64)⟩,⟨⟨Z811,Z4713,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5914 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3754,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R Z4897 u78 78),Z1113,Z1113⟩,⟨Z1950,(R Z6844 u30 30),Z1950,Z1950⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z367 68),(R Z4031 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),Z5264,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2079,Z7107,Z2079,Z2079⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z622 u15 15),Z4503,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R Z1469 u30 30),(R Z5677 u43 43),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7449 u30 30),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3301⟩,⟨⟨Z911,(R (R Z4760 u78 78) u109 109),Z911,Z911⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z6453 u30 30),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R Z2660 u113 113),(R Z7677 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z4790 u43 43) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z6577,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2705 114),(R (R Z7747 u30 30) u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3830,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R Z5107 u109 109),Z1137,Z1137⟩,⟨Z1982,Z6934,Z1982,Z1982⟩,Z2878⟩,⟨⟨(R u65 Z431 65),(R Z4217 u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,(R Z5354 u43 43),Z1320,Z1320⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7162 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R Z3104 u122 122)⟩,⟨⟨(R u79 Z733 79),(R Z4602 u43 43),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5731 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2481 112),Z7484,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4840 u43 43) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z6767,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z7812,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1176,(R Z5161 u43 43),Z1176,Z1176⟩,⟨Z2022,(R (R Z7000 u30 30) u64 64),Z2022,Z2022⟩,(R u57 Z2914 57)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4294,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1375 91),(R Z5394 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z7304,Z2242,Z2242⟩,Z3204⟩,⟨⟨(R u79 Z752 79),(R Z4619 u43 43),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5815 u43 43),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u112 Z2497 112),(R Z7587 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3733,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1076,(R (R Z4872 u43 43) u78 78),Z1076,Z1076⟩,⟨Z1931,Z6820,Z1931,Z1931⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u4 Z339 4),(R Z3984 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1212,(R Z5199 u43 43),Z1212,Z1212⟩,⟨Z2060,Z7065,Z2060,Z2060⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z580 68),Z4470,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),(R Z5563 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2316,Z7429,Z2316,Z2316⟩,Z3244⟩,⟨⟨(R Z859 u113 113),Z4722,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1698 65),(R Z6061 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z7648 u30 30),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R Z4902 u78 78),Z1117,Z1117⟩,⟨Z1959,Z6852,Z1959,Z1959⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z377 68),(R Z4045 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R (R Z5277 u43 43) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7114,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3052⟩,⟨⟨(R u79 Z639 79),Z4510,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1473,(R Z5683 u109 109),Z1473,Z1473⟩,⟨Z2401,Z7455,Z2401,Z2401⟩,(R Z3312 u96 96)⟩,⟨⟨(R Z941 u27 27),(R Z4766 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1788,Z6477,Z1788,Z1788⟩,⟨Z2666,(R Z7686 u64 64),Z2666,Z2666⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4796 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z6725,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2710,(R (R Z7762 u30 30) u64 64),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1150,(R Z5129 u43 43),Z1150,Z1150⟩,⟨Z1992,(R Z6945 u64 64),Z1992,Z1992⟩,(R Z2883 u64 64)⟩,⟨⟨Z461,(R Z4221 u109 109),Z461,Z461⟩,⟨Z1328,(R Z5364 u43 43),Z1328,Z1328⟩,⟨Z2217,(R Z7171 u64 64),Z2217,Z2217⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z737 79),(R Z4607 u43 43),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1557 32),(R (R Z5792 u43 43) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2485 112),Z7506,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4846 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z6781,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z7841 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1180,(R Z5167 u109 109),Z1180,Z1180⟩,⟨Z2028,(R Z7021 u64 64),Z2028,Z2028⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z548 4),Z4306,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1381 91),Z5416,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z7361 u30 30) u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u79 Z756 79),(R Z4636 u109 109),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1614 32),(R Z5830 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2501 112),(R Z7631 u64 64),(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3739,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1098 u30 30),(R (R Z4878 u78 78) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1942,Z6824,Z1942,Z1942⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u4 Z346 4),(R Z4005 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1224,Z5231,Z1224,Z1224⟩,⟨(R u112 Z2065 112),Z7073,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z587 68),(R Z4480 u43 43),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),(R Z5654 u43 43),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2321,(R Z7433 u64 64),Z2321,Z2321⟩,Z3259⟩,⟨⟨Z891,Z4729,Z891,Z891⟩,⟨Z1712,Z6145,Z1712,Z1712⟩,⟨Z2623,Z7656,Z2623,Z2623⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,Z5061,Z1122,Z1122⟩,⟨Z1966,Z6860,Z1966,Z1966⟩,(R u53 Z2822 53)⟩,⟨⟨Z387,Z4124,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5283 u43 43),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z7124,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3075 u64 64)⟩,⟨⟨Z656,(R Z4520 u43 43),Z656,Z656⟩,⟨Z1481,Z5701,Z1481,Z1481⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7460 u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3325⟩,⟨⟨Z950,(R Z4772 u78 78),Z950,Z950⟩,⟨Z1797,Z6509,Z1797,Z1797⟩,⟨(R Z2689 u50 50),(R (R Z7696 u30 30) u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z4780 u78 78),Z966,Z966⟩,⟨Z1808,(R Z6549 u30 30),Z1808,Z1808⟩,⟨Z2697,Z7703,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z173 68),Z3808,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,Z5070,Z1127,Z1127⟩,⟨Z1973,Z6879,Z1973,Z1973⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z415 65),Z4179,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1310 u30 30),(R Z5291 u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2169 106),(R (R Z7136 u30 30) u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3096⟩,⟨⟨Z665,Z4546,Z665,Z665⟩,⟨Z1499,(R Z5720 u43 43),Z1499,Z1499⟩,⟨(R u112 Z2435 112),Z7472,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z4817 u43 43) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z6738 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z7784,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z242,Z3859,Z242,Z242⟩,⟨Z1158,(R Z5140 u109 109),Z1158,Z1158⟩,⟨Z2004,Z6971,Z2004,Z2004⟩,Z2904⟩,⟨⟨(R u106 Z482 106),Z4246,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1339 u122 122),(R Z5385 u43 43),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2230,(R Z7201 u64 64),Z2230,Z2230⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 Z744 79),(R Z4612 u43 43),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5808 u43 43),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u112 Z2490 112),(R Z7563 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4854 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z6789,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2753⟩,⟨⟨(R u79 Z315 79),Z3882,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u32 Z1191 32),Z5184,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2040,(R Z7036 u64 64),Z2040,Z2040⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z560 4),(R Z4392 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1389 91),(R Z5534 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7411,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4645 u109 109),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5837 u109 109),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 Z2506 112),Z7639,(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3746,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R Z4894 u78 78),Z1105,Z1105⟩,⟨Z1947,Z6833,Z1947,Z1947⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z361 68),(R (R Z4016 u43 43) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),(R Z5259 u43 43),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2072,Z7080,Z2072,Z2072⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z599,Z4497,Z599,Z599⟩,⟨(R u91 Z1430 91),(R (R Z5672 u43 43) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z7441,Z2368,Z2368⟩,(R u112 Z3293 112)⟩,⟨⟨(R u114 Z903 114),(R Z4756 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z6377,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2649,(R Z7666 u64 64),Z2649,Z2649⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4785 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R (R Z6565 u30 30) u64 64),Z1816,Z1816⟩,⟨Z2701,(R Z7735 u30 30),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z180 1),Z3827,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,(R Z5080 u109 109),Z1132,Z1132⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z424 65),Z4190,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z5309,Z1316,Z1316⟩,⟨(R u106 Z2177 106),Z7148,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3100 u122 122)⟩,⟨⟨(R Z677 u30 30),(R (R Z4591 u43 43) u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1544,(R Z5724 u43 43),Z1544,Z1544⟩,⟨(R u79 Z2445 79),(R Z7478 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z4824 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6745,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),(R Z7793 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z254,Z3864,Z254,Z254⟩,⟨Z1165,Z5147,Z1165,Z1165⟩,⟨Z2010,(R Z6981 u64 64),Z2010,Z2010⟩,Z2909⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z4278 u43 43),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u91 Z1372 91),(R Z5389 u43 43),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2238,Z7295,Z2238,Z2238⟩,(R Z3183 u30 30)⟩,⟨⟨(R u79 Z748 79),(R Z4616 u43 43),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1595 79),(R Z5812 u43 43),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u112 Z2494 112),Z7576,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4858 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1919 u109 109),Z6812,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2761 53)⟩,⟨⟨Z330,Z3886,Z330,Z330⟩,⟨(R u32 Z1202 32),Z5191,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2056 u48 48),Z7056,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z566 4),Z4418,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),(R Z5556 u43 43),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2299,Z7425,Z2299,Z2299⟩,Z3237⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5989 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2598 114),(R Z7643 u30 30),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R Z4899 u78 78),Z1114,Z1114⟩,⟨Z1951,(R Z6845 u30 30),Z1951,Z1951⟩,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z371 68),(R Z4033 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5265,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,(R Z7108 u30 30),Z2083,Z2083⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z623 u15 15),Z4505,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1470 u30 30),(R Z5678 u43 43),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7450 u30 30),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,(R u112 Z3302 112)⟩,⟨⟨Z917,(R Z4763 u78 78),Z917,Z917⟩,⟨Z1765,Z6457,Z1765,Z1765⟩,⟨(R Z2661 u113 113),(R Z7681 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z4791 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z6600 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2706 114),(R (R Z7753 u30 30) u64 64),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3831,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1141,Z5112,Z1141,Z1141⟩,⟨Z1984,(R Z6936 u30 30),Z1984,Z1984⟩,(R Z2880 u64 64)⟩,⟨⟨Z436,(R Z4218 u43 43),Z436,Z436⟩,⟨Z1322,(R Z5355 u109 109),Z1322,Z1322⟩,⟨(R (R u106 Z2186 106) u122 122),Z7167,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z734 79),(R Z4604 u43 43),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5743,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2482 112),(R Z7487 u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3680,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4841 u78 78) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1862 68),(R Z6769 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R Z7822 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,(R Z5162 u43 43),Z1177,Z1177⟩,⟨Z2024,Z7006,Z2024,Z2024⟩,(R u57 Z2916 57)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4298,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1376 91),(R Z5395 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z7339,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u79 Z753 79),(R Z4620 u43 43),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u79 Z1599 79),(R Z5816 u43 43),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u112 Z2498 112),(R (R Z7596 u30 30) u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3735,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1079,(R (R Z4873 u43 43) u78 78),Z1079,Z1079⟩,⟨Z1935,Z6821,Z1935,Z1935⟩,(R u117 Z2781 117)⟩,⟨⟨(R u4 Z340 4),(R Z3985 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1215,(R Z5200 u109 109),Z1215,Z1215⟩,⟨(R u112 Z2061 112),Z7070,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z581 68),(R Z4477 u43 43),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1407 32),(R Z5565 u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2318,Z7430,Z2318,Z2318⟩,Z3245⟩,⟨⟨Z864,Z4725,Z864,Z864⟩,⟨(R u65 Z1700 65),Z6077,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7651 u30 30) u64 64),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R Z4903 u78 78),Z1118,Z1118⟩,⟨Z1962,Z6853,Z1962,Z1962⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z378 68),(R Z4046 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5280 u43 43),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7117 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3072⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4517 u43 43),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1474,(R Z5684 u109 109),Z1474,Z1474⟩,⟨Z2415,Z7456,Z2415,Z2415⟩,Z3317⟩,⟨⟨(R Z943 u27 27),(R Z4767 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1789 u43 43),(R Z6489 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2671,(R Z7687 u64 64),Z2671,Z2671⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4797 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z6732,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2717,(R (R Z7765 u30 30) u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5130 u109 109),Z1151,Z1151⟩,⟨Z1995,Z6953,Z1995,Z1995⟩,(R Z2884 u64 64)⟩,⟨⟨(R Z462 u42 42),(R Z4224 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1331,(R Z5365 u109 109),Z1331,Z1331⟩,⟨Z2219,Z7190,Z2219,Z2219⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z738 79),(R Z4608 u43 43),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1562 32),(R (R Z5793 u43 43) u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2486 112),Z7510,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4847 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z6782,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z7847 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1181,(R Z5168 u109 109),Z1181,Z1181⟩,⟨Z2029,(R Z7026 u64 64),Z2029,Z2029⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z551 4),Z4310,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1384 91),(R Z5523 u43 43),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2271 106),Z7367,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3211⟩,⟨⟨(R u79 Z757 79),(R Z4637 u109 109),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1623 32),(R Z5833 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2502 112),(R Z7633 u30 30),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),(R (R Z4879 u78 78) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1943,Z6825,Z1943,Z1943⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u4 Z347 4),(R Z4007 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),Z5234,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2066,Z7076,Z2066,Z2066⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z589 68),(R Z4481 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1422 91),(R Z5655 u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,(R Z7434 u30 30),Z2348,Z2348⟩,Z3260⟩,⟨⟨Z895,Z4730,Z895,Z895⟩,⟨(R Z1734 u42 42),(R Z6193 u30 30),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z7657,Z2634,Z2634⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3800,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R Z5064 u43 43),Z1123,Z1123⟩,⟨Z1969,Z6866,Z1969,Z1969⟩,(R u117 Z2833 117)⟩,⟨⟨(R u1 Z389 1),(R Z4154 u43 43),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5284 u43 43),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2163 106),Z7126,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3083⟩,⟨⟨Z657,(R Z4521 u109 109),Z657,Z657⟩,⟨Z1495,Z5704,Z1495,Z1495⟩,⟨(R (R (R Z2426 u15 15) u43 43) u48 48),Z7465,(R (R (R Z2426 u15 15) u43 43) u48 48),(R (R (R Z2426 u15 15) u43 43) u48 48)⟩,Z3327⟩,⟨⟨(R u91 Z952 91),(R Z4773 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1799,(R Z6533 u30 30),Z1799,Z1799⟩,⟨(R Z2690 u50 50),Z7699,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28388 ok28388)
