import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s24853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144026463994478620) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 9298276008120105762874) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 7969687076654419230742) (lf 1794259) (lf 1794259)) (node (lf 8523735135) (lf 8560262142076933308496) (lf 8523735135) (lf 8523735135))) (node (node (lf 112161729937549) (lf 13690830878) (lf 112161729937549) (lf 112161729937549)) (node (lf 31339772698647) (lf 136355548954736) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060556427474) (lf 8117288053041151606810) (lf 122060556427474) (lf 122060556427474)) (lf 3309873)) (node (node (lf 2214797335) (lf 8855419034664868462636) (lf 2214797335) (lf 2214797335)) (node (lf 1135011022429913260) (lf 7674584201973245181964) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108807751488355205487591464) (lf 7674674284960909033504) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539303)) (node (node (lf 1335331) (lf 9298086853637220974644) (lf 1335331) (lf 1335331)) (node (lf 6107537483) (lf 8117261024846317568014) (lf 6107537483) (lf 6107537483)) (node (lf 974899) (lf 8191345251910836518950) (lf 974899) (lf 974899)) (lf 1144016568994218042))) (node (node (node (lf 1335435) (lf 16643981340) (lf 1335435) (lf 1335435)) (node (lf 11745419407) (lf 138552156323916) (lf 11745419407) (lf 11745419407)) (node (lf 52232775720983) (lf 8117306065240637866006) (lf 52232775720983) (lf 52232775720983)) (lf 3383707)) (node (node (lf 1140973581) (lf 16643981342) (lf 1140973581) (lf 1140973581)) (node (lf 31339772813337) (lf 5682236762817187397644) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909938767) (lf 8117360110635189665818) (lf 52232909938767) (lf 52232909938767)) (lf 3440955)) (node (node (lf 1269787) (lf 8412535048407959912494) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8560081960708442816524) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 8117459193125526880288) (lf 909411) (lf 909411)) (lf 3375485)) (node (node (lf 1026919682362613922) (lf 9297996782744185028662) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912724033677) (lf 8191093037137563779086) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495)) (lf 16643981319))) (node (node (node (lf 1630343) (lf 810742494416699422) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 139651802185806) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 6936804516513626652694) (lf 135804653068487) (lf 135804653068487)) (lf 3293463)) (node (node (lf 14026940557) (lf 8043564137036567134252) (lf 14026940557) (lf 14026940557)) (node (lf 9150418326558640242840) (lf 6493929530858903093260) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 139652943790294) (lf 8560172040397571784730) (lf 139652943790294) (lf 139652943790294)) (lf 3440975)) (node (node (lf 33537319477275) (lf 8043744282121173909550) (lf 33537319477275) (lf 33537319477275)) (node (lf 118211393167559) (lf 7969885229540465754124) (lf 118211393167559) (lf 118211393167559)) (node (lf 1679533) (lf 7305703376888051138596) (lf 1679533) (lf 1679533)) (lf 229381)) (node (node (lf 7046766631) (lf 126456051843126) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 7674674275065304383502) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781975) (lf 7969885253729721565240) (lf 16577781975) (lf 16577781975)) (lf 245788))) (node (node (node (lf 5033287691) (lf 1035923578652311582) (lf 5033287691) (lf 5033287691)) (node (lf 12550824099) (lf 131956025983066) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 8191246163922941165590) (lf 136903762043033) (lf 136903762043033)) (lf 3309863)) (node (node (lf 1482905) (lf 9371765739143089799212) (lf 1482905) (lf 1482905)) (node (lf 33539064438813) (lf 6051252709085342334988) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731273252903) (lf 6789140497428692369440) (lf 57731273252903) (lf 57731273252903)) (lf 3490139)) (node (node (lf 52229017165847) (lf 6863008549512073887796) (lf 52229017165847) (lf 52229017165847)) (node (lf 5973286981) (lf 7231799294908138962958) (lf 5973286981) (lf 5973286981)) (node (lf 7584161873) (lf 6936768496512700645414) (lf 7584161873) (lf 7584161873)) (lf 11543085061)) (node (node (lf 15637881001) (lf 8412679170193105797178) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226405969936) (lf 8117504219226196017166) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 136905708339384) (lf 8191345264005464424508) (lf 136905708339384) (lf 136905708339384)) (lf 11677319196)))) (node (node (node (node (lf 548871) (lf 1080977167783411740) (lf 548871) (lf 548871)) (node (lf 12684992653) (lf 8486430127586663841868) (lf 12684992653) (lf 12684992653)) (node (lf 14430134467) (lf 6125039690877872898070) (lf 14430134467) (lf 14430134467)) (node (lf 8523849849) (lf 8191345279398627213400) (lf 8523849849) (lf 8523849849))) (node (node (lf 81604190059559036492267526) (lf 1080977167783411742) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11437512780695877238806) (lf 139654620758136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 6936714446720102334490) (lf 122060489244826) (lf 122060489244826)) (lf 3473717)) (node (node (lf 5972959257) (lf 131952938975276) (lf 5972959257) (lf 5972959257)) (node (lf 1499311) (lf 6936723446222775697420) (lf 1499311) (lf 1499311)) (node (lf 136904835915977) (lf 7674692299359418548256) (lf 136904835915977) (lf 136904835915977)) (lf 3457387)) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 6493974567954688507918) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 8117396151526836600880) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13825531982))) (node (node (node (lf 1597603) (lf 1080989262411497500) (lf 1597603) (lf 1597603)) (node (lf 62125695688745) (lf 9298194953222417596492) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 7969741119849947774998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 2214731789) (lf 1080989262411497502) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289750364200) (lf 6493893502061884063756) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 52232909873183) (lf 7674674281662374150170) (lf 52232909873183) (lf 52232909873183)) (lf 3326269)) (node (node (lf 32437673615379) (lf 102266258800686) (lf 32437673615379) (lf 32437673615379)) (node (lf 115462010077379) (lf 7969822179145682452492) (lf 115462010077379) (lf 115462010077379)) (node (lf 811051) (lf 8191291205416773091360) (lf 811051) (lf 811051)) (lf 3473789)) (node (node (lf 30239724199971) (lf 8412634131997808754742) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832738501) (lf 7305658328797149446158) (lf 14832738501) (lf 14832738501)) (node (lf 8523800663) (lf 7969930285327948841008) (lf 8523800663) (lf 8523800663)) (lf 17046757502))) (node (node (node (lf 1384583) (lf 963864884028997662) (lf 1384583) (lf 1384583)) (node (lf 8855234388183685070992) (lf 119861129461846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571222) (lf 8191183113528157863958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490079)) (node (node (lf 7674638256168252850316) (lf 6862999537914772619308) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104750433446215706) (lf 7969669056758351577100) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 843875) (lf 8560181047596826542106) (lf 843875) (lf 843875)) (lf 3260753)) (node (node (lf 51131384569883) (lf 8412697177994545545262) (lf 51131384569883) (lf 51131384569883)) (node (lf 127008023109831) (lf 8191291194421656813580) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 8191147092427720228900) (lf 7584211023) (lf 7584211023)) (lf 113258757996574)) (node (node (lf 3825606697) (lf 139650191573046) (lf 3825606697) (lf 3825606697)) (node (lf 122609439662223) (lf 7305757407988951777294) (lf 122609439662223) (lf 122609439662223)) (node (lf 2039929) (lf 8191291218610912624696) (lf 2039929) (lf 2039929)) (lf 136347495153692))) (node (node (node (lf 84671925944459) (lf 12080021534) (lf 84671925944459) (lf 84671925944459)) (node (lf 93091568025198314593337380) (lf 9298194960918998990938) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 8560226081394077073430) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 30238650327059) (lf 9150422824656682041388) (lf 30238650327059) (lf 30238650327059)) (node (lf 68723570810925) (lf 6936696424625011425292) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805324288199) (lf 7969741125347505913888) (lf 135805324288199) (lf 135805324288199)) (lf 3514795)) (node (node (lf 52228882915343) (lf 9371765743541136310324) (lf 52228882915343) (lf 52228882915343)) (node (lf 7047159881) (lf 8117243010447808053262) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488242360368) (lf 8560081975002093977638) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 819750793317302277)) (node (node (lf 1417261) (lf 8855419042361449857082) (lf 1417261) (lf 1417261)) (node (lf 132505178595473) (lf 8191327224318187470862) (lf 132505178595473) (lf 132505178595473)) (node (lf 1024123) (lf 8191246189211708604484) (lf 1024123) (lf 1024123)) (lf 12214255644)))) (node (node (node (node (lf 286739) (lf 14630469660) (lf 286739) (lf 286739)) (node (lf 61026184060943) (lf 119860458373196) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777875) (lf 7231844335302459260950) (lf 1777875) (lf 1777875)) (lf 1729451534465302640)) (node (node (lf 113811198713999) (lf 1080981565829988382) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577405111) (lf 9298276032309361573990) (lf 16577405111) (lf 16577405111)) (node (lf 68725718605853) (lf 6936723453919357091866) (lf 68725718605853) (lf 68725718605853)) (lf 3473719)) (node (node (lf 12416393367) (lf 9298239971626505338924) (lf 12416393367) (lf 12416393367)) (node (lf 139650460467374) (lf 6789194529629104635916) (lf 139650460467374) (lf 139650460467374)) (node (lf 136905372803273) (lf 8560136014899087638560) (lf 136905372803273) (lf 136905372803273)) (lf 3482023)) (node (node (lf 55528357437477) (lf 8855464075059188760628) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140421) (lf 7674566188674247294990) (lf 51132727140421) (lf 51132727140421)) (node (lf 16510501042) (lf 7674692308155511570480) (lf 16510501042) (lf 16510501042)) (lf 14630838362))) (node (node (node (lf 565253) (lf 1117019159478976540) (lf 565253) (lf 565253)) (node (lf 11879702701) (lf 9150548944137946316878) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 6789194535126662774806) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 5436088337) (lf 1135039055815114782) (lf 5436088337) (lf 5436088337)) (node (lf 136901614297269) (lf 7674485122781442850828) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418591) (lf 7674692296060883664922) (lf 69825364418591) (lf 69825364418591)) (lf 3227973)) (node (node (lf 120409073868939) (lf 8043699246124900122670) (lf 120409073868939) (lf 120409073868939)) (node (lf 11953832472922519257092) (lf 7674692288364302270476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2072817) (lf 8560262115688654241824) (lf 2072817) (lf 2072817)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 9371864823832450269238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232238784583) (lf 7231916388498450808846) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986667575) (lf 8560280138883256778800) (lf 7986667575) (lf 7986667575)) (lf 94560953024540))) (node (node (node (lf 1646737) (lf 1080958476085461022) (lf 1646737) (lf 1646737)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7969840199041750106134) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 1466515) (lf 98967589650476) (lf 1466515) (lf 1466515)) (node (lf 12685107355) (lf 6493947545257412608012) (lf 12685107355) (lf 12685107355)) (node (lf 13134604255219359170596) (lf 8560226083593100328986) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3490135)) (node (node (lf 51131384569869) (lf 131953073193006) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093574) (lf 8191345237617185357836) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 7305757420083579682852) (lf 7449927727) (lf 7449927727)) (lf 1105950)) (node (node (lf 11879653543) (lf 9372026953419035902006) (lf 11879653543) (lf 11879653543)) (node (lf 999913480378695822) (lf 8191201123528620867598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8121032793) (lf 7674728343549600366652) (lf 8121032793) (lf 8121032793)) (lf 819749693805658140))) (node (node (node (lf 81000834017446539126980612) (lf 1026920777309929502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416622771) (lf 131956697071716) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961242) (lf 8560289131788860375062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440943)) (node (node (lf 84023517546404981246148614) (lf 112161729380396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107381) (lf 8117288045344570212364) (lf 12685107381) (lf 12685107381)) (node (lf 135255501365446) (lf 6936768493214165762080) (lf 135255501365446) (lf 135255501365446)) (lf 3457381)) (node (node (lf 10551960966121102950414) (lf 102266661453876) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 15638012103) (lf 6125012664882062114830) (lf 15638012103) (lf 15638012103)) (node (lf 132506789224625) (lf 7305757421183091310630) (lf 132506789224625) (lf 132506789224625)) (lf 1080959577141149742)) (node (node (lf 33538393350157) (lf 131953878499386) (lf 33538393350157) (lf 33538393350157)) (node (lf 941365585509941392) (lf 6051225692985136201750) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072701) (lf 8560262135479863541828) (lf 2072701) (lf 2072701)) (lf 1026922976333217820)))) (node (node (node (node (lf 1204359) (lf 1144034160575987740) (lf 1204359) (lf 1204359)) (node (lf 11142328842320922066958) (lf 125358016593996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1777861) (lf 8191075027137100775446) (lf 1777861) (lf 1777861)) (lf 3260675)) (node (node (lf 7600842263877932630150) (lf 1144034160575987742) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577388711) (lf 846761398985261082) (lf 16577388711) (lf 16577388711)) (node (lf 16980353243) (lf 6789194537325686030362) (lf 16980353243) (lf 16980353243)) (lf 3277113)) (node (node (lf 1777817) (lf 98967723868206) (lf 1777817) (lf 1777817)) (node (lf 1515697) (lf 7674638245168773726220) (lf 1515697) (lf 1515697)) (node (lf 8855486620552901755048) (lf 8117450185926272122912) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3252619)) (node (node (lf 125906229436579) (lf 7527109351664846848054) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249052440094493458444) (lf 8560009904213916385294) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8389566517) (lf 7305793455477668479024) (lf 8389566517) (lf 8389566517)) (lf 16107044869))) (node (node (node (lf 581639) (lf 1144046255204073500) (lf 581639) (lf 581639)) (node (lf 16174686383) (lf 126457662455886) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 7674638250666331865110) (lf 135804250415303) (lf 135804250415303)) (lf 3162391)) (node (node (lf 11879456911) (lf 1144052852273938462) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 5682272791614206427148) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612367) (lf 8560136011600552755226) (lf 140202699612367) (lf 140202699612367)) (lf 3342663)) (node (node (lf 119859250946186) (lf 9298077843139431333934) (lf 119859250946186) (lf 119859250946186)) (node (lf 1026932878649893058) (lf 8560136003903971360780) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876173) (lf 6494001601647080685604) (lf 1876173) (lf 1876173)) (lf 3506559)) (node (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 8191147080333092323342) (lf 52232104501263) (lf 52232104501263)) (node (lf 16712130743) (lf 7969840217733447778360) (lf 16712130743) (lf 16712130743)) (lf 112155286552604))) (node (node (node (lf 900812294652559494) (lf 963865983540641822) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 12148170899) (lf 8855473100950141190230) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 8117450180428713984022) (lf 14564384969) (lf 14564384969)) (lf 3309861)) (node (node (lf 14161207443) (lf 6863008545114027376684) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 7969687071156861091852) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 8191345245313766752282) (lf 128108474179749) (lf 128108474179749)) (lf 3359067)) (node (node (lf 18144022454295) (lf 8855464071760653877294) (lf 18144022454295) (lf 18144022454295)) (node (lf 5436416071) (lf 6124994650483552600078) (lf 5436416071) (lf 5436416071)) (node (lf 1974385) (lf 8191246171619522560036) (lf 1974385) (lf 1974385)) (lf 138547525812254)) (node (node (lf 12416524453) (lf 9371864826031473524794) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 8560172033800502018062) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905775456441) (lf 8117459208518689669180) (lf 136905775456441) (lf 136905775456441)) (lf 11543085084))) (node (node (node (lf 112711552868493) (lf 1116994970222805022) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 131956831289446) (lf 12416622757) (lf 12416622757)) (node (lf 122610379350227) (lf 6936696432321592819738) (lf 122610379350227) (lf 122610379350227)) (lf 3178801)) (node (node (lf 7896026202252887867526) (lf 8412643133699505373228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139100906021045) (lf 6789140486433576091660) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243941) (lf 8191147090228696973344) (lf 62129454243941) (lf 62129454243941)) (lf 3408231)) (node (node (lf 18144022470673) (lf 9371783757939645825076) (lf 18144022470673) (lf 18144022470673)) (node (lf 14564335817) (lf 7231817309306648477710) (lf 14564335817) (lf 14564335817)) (node (lf 958547) (lf 8191201136722760400934) (lf 958547) (lf 958547)) (lf 12214919222)) (node (node (lf 11068316686594672508940) (lf 8855464078357723643962) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1080978823225868432) (lf 6936669408524805292054) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 14020088513050675216444) (lf 8191327255104513048646) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 13690830876))))) (node (node (node (node (node (lf 548869) (lf 963883575726948380) (lf 548869) (lf 548869)) (node (lf 11879686285) (lf 9372080998813587701818) (lf 11879686285) (lf 11879686285)) (node (lf 1728707) (lf 8117261029244364079126) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 8191345275000580702288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1171471) (lf 1080976068271767582) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968695334) (lf 138554572243056) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 999920078253867162) (lf 8191075029336124031002) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326257)) (node (node (lf 3825410071) (lf 9150566939844758159404) (lf 3825410071) (lf 3825410071)) (node (lf 1532087) (lf 7969732107153134878732) (lf 1532087) (lf 1532087)) (node (lf 136904835916005) (lf 7969822190140798730272) (lf 136904835916005) (lf 136904835916005)) (lf 3309929)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 8191048001141289992206) (lf 6107553867) (lf 6107553867)) (node (lf 811091) (lf 6936804530807277813808) (lf 811091) (lf 811091)) (lf 13690830853))) (node (node (node (lf 1597579) (lf 16912449564) (lf 1597579) (lf 1597579)) (node (lf 96768768655502) (lf 139651667968076) (lf 96768768655502) (lf 96768768655502)) (node (lf 48934106488855) (lf 6789149499130388987926) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 2214731791) (lf 16912449566) (lf 2214731791) (lf 2214731791)) (node (lf 66524279136309) (lf 5903597691702104670220) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 8191147086930162090010) (lf 69825364451415) (lf 69825364451415)) (lf 3473723)) (node (node (lf 32437673631771) (lf 9297978763947629002798) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 6936804511016068513804) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 8191246169420499304480) (lf 909387) (lf 909387)) (lf 3391869)) (node (node (lf 1026919682631049378) (lf 7600977392753112088630) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14832771277) (lf 6494001589552452780046) (lf 14832771277) (lf 14832771277)) (node (lf 8121147479) (lf 7969885249331675054128) (lf 8121147479) (lf 8121147479)) (lf 16912449541))) (node (node (node (lf 79791760605869320014184452) (lf 837764092583575582) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686381) (lf 9298185947122674466894) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068439) (lf 7674674279463350894614) (lf 135804653068439) (lf 135804653068439)) (lf 3490077)) (node (node (lf 11879587985) (lf 95669054717996) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 6936651388628737638412) (lf 1531963) (lf 1531963)) (node (lf 139652943790286) (lf 7674737332057157451802) (lf 139652943790286) (lf 139652943790286)) (lf 3457359)) (node (node (lf 51129505521691) (lf 117659421818926) (lf 51129505521691) (lf 51129505521691)) (node (lf 118211393151171) (lf 8117459182130410602508) (lf 118211393151171) (lf 118211393151171)) (node (lf 1135039062795190444) (lf 7674638258362913259556) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 229383)) (node (node (lf 3288670245) (lf 131953610063926) (lf 3288670245) (lf 3288670245)) (node (lf 122609573945543) (lf 7969822180245194080270) (lf 122609573945543) (lf 122609573945543)) (node (lf 16577781943) (lf 8117459206319666413624) (lf 16577781943) (lf 16577781943)) (lf 125351036698652))) (node (node (node (lf 9597722763) (lf 1080959575597105182) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 7969930271034297679894) (lf 16711885001) (lf 16711885001)) (lf 3375405)) (node (node (lf 12080840850) (lf 7527109346167288709164) (lf 12080840850) (lf 12080840850)) (node (lf 68723570860077) (lf 6125039685380314759180) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798918) (lf 7674584212968361459744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539291)) (node (node (lf 52229017165839) (lf 8043600170231632674868) (lf 52229017165839) (lf 52229017165839)) (node (lf 7047028805) (lf 7305586271203111387150) (lf 7047028805) (lf 7047028805)) (node (lf 7584161841) (lf 7305703377987562766374) (lf 7584161841) (lf 7584161841)) (lf 11543830572)) (node (node (lf 3154485291) (lf 8855401027962940342330) (lf 3154485291) (lf 3154485291)) (node (lf 132505178595533) (lf 8191291195521168441358) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708208312) (lf 8560280145480326545468) (lf 136905708208312) (lf 136905708208312)) (lf 12080021532)))) (node (node (node (node (lf 155659) (lf 14362001436) (lf 155659) (lf 155659)) (node (lf 846773498580074636) (lf 8855365009061525962828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 6493974572352735019030) (lf 14698569923) (lf 14698569923)) (node (lf 8523849841) (lf 8560280160873489334360) (lf 8523849841) (lf 8523849841))) (node (node (lf 81605370651179753903570950) (lf 1117005965339246622) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416639155) (lf 139654889193596) (lf 12416639155) (lf 12416639155)) (node (lf 1810525) (lf 7969732114849716273178) (lf 1810525) (lf 1810525)) (lf 3522869)) (node (node (lf 5973155865) (lf 136350985551916) (lf 5973155865) (lf 5973155865)) (node (lf 2089143) (lf 7305658327697637818380) (lf 2089143) (lf 2089143)) (node (lf 136904835915945) (lf 7969840204539308245024) (lf 136904835915945) (lf 136904835915945)) (lf 3539307)) (node (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (node (lf 51132458688581) (lf 6789122473134578204686) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023635) (lf 8191183127821809025072) (lf 2023635) (lf 2023635)) (lf 1080977169327194190))) (node (node (node (lf 873787397950750854) (lf 1117018059967332380) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11215841098488869093392) (lf 9372026965513663807564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215052822) (lf 8117315072439892623382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293449)) (node (node (lf 3288473613) (lf 1117018059967332382) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289750265880) (lf 6789041407241773760524) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451359) (lf 7969822186842263846938) (lf 69825364451359) (lf 69825364451359)) (lf 3350935)) (node (node (lf 32437673615371) (lf 8412553062806469427246) (lf 32437673615371) (lf 32437673615371)) (node (lf 1613893) (lf 8117396131735627300876) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 8560226086891635212320) (lf 614443) (lf 614443)) (lf 3506557)) (node (node (lf 56628540203047) (lf 8486421108292781178934) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832738445) (lf 7674593210272011567118) (lf 14832738445) (lf 14832738445)) (node (lf 8523800631) (lf 8117504237917893689392) (lf 8523800631) (lf 8523800631)) (lf 1080989263955099748))) (node (node (node (lf 1646727) (lf 981879282806915102) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 8412697199984778100822) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 8560117995003019984918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522847)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 94905178115550791936065562) (lf 8117243009348296425484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811043) (lf 7969930273233320935450) (lf 811043) (lf 811043)) (lf 3408215)) (node (node (lf 33537319477261) (lf 9298140893534214635566) (lf 33537319477261) (lf 33537319477261)) (node (lf 7896134315035445444742) (lf 8560226075896518934540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 8560081973902582349860) (lf 7584210991) (lf 7584210991)) (lf 119855827861534)) (node (node (lf 7046832169) (lf 8855464076158700388406) (lf 7046832169) (lf 7046832169)) (node (lf 122059751022790) (lf 7674692289463813898254) (lf 122059751022790) (lf 122059751022790)) (node (lf 8121131097) (lf 8117540271112959230008) (lf 8121131097) (lf 8121131097)) (lf 138546786844700))) (node (node (node (lf 42334217805837) (lf 1080962874132037662) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 9298239996915272777818) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52233044189211) (lf 8117540252421261557782) (lf 52233044189211) (lf 52233044189211)) (lf 3522861)) (node (node (lf 47832447049751) (lf 9297996777246626889772) (lf 47832447049751) (lf 47832447049751)) (node (lf 68723570810909) (lf 7231844329804901122060) (lf 68723570810909) (lf 68723570810909)) (node (lf 135805324288167) (lf 8117315077937450762272) (lf 135805324288167) (lf 135805324288167)) (lf 3375461)) (node (node (lf 52228882882575) (lf 7527109350565335220276) (lf 52228882882575) (lf 52228882882575)) (node (lf 13490512069) (lf 8191029986742780477454) (lf 13490512069) (lf 13490512069)) (node (lf 16175145169) (lf 7305739406784581795878) (lf 16175145169) (lf 16175145169)) (lf 819750798753185838)) (node (node (lf 26941055131685) (lf 9371927876426256826426) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579145) (lf 8191345238716696985614) (lf 132505178579145) (lf 132505178579145)) (node (lf 1040507) (lf 7969930296323065118788) (lf 1040507) (lf 1040507)) (lf 1144014369366392860)))) (node (node (node (node (lf 548883) (lf 1080983764853276700) (lf 548883) (lf 548883)) (node (lf 11142328842871013457958) (lf 8486484170782192386124) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1810643) (lf 7674566193072293806102) (lf 1810643) (lf 1810643)) (lf 211114689265776)) (node (node (lf 113811198697611) (lf 14630469662) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802102669463) (lf 846753702403866636) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718491165) (lf 8117315074638915878938) (lf 68725718491165) (lf 68725718491165)) (lf 3506487)) (node (node (lf 14563877015) (lf 9372026947921477763116) (lf 14563877015) (lf 14563877015)) (node (lf 1548473) (lf 6936768482219049484300) (lf 1548473) (lf 1548473)) (node (lf 136905372803241) (lf 7305793446681575456800) (lf 136905372803241) (lf 136905372803241)) (lf 3391859)) (node (node (lf 55528894341157) (lf 9298185932829023305780) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 7969714093854136991758) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389599349) (lf 7969840213335401267248) (lf 8389599349) (lf 8389599349)) (lf 15301640197))) (node (node (node (lf 122887) (lf 1144040757645852700) (lf 122887) (lf 122887)) (node (lf 11879702697) (lf 119860592590926) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 6936768487716607623190) (lf 122610110881991) (lf 122610110881991)) (lf 3293453)) (node (node (lf 5436219409) (lf 1144046255204073502) (lf 5436219409) (lf 5436219409)) (node (lf 12416639145) (lf 7969633027961332547596) (lf 12416639145) (lf 12416639145)) (node (lf 69825364353055) (lf 7969840201240773361690) (lf 69825364353055) (lf 69825364353055)) (lf 3342661)) (node (node (lf 102264984453258) (lf 112161863598126) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758931139) (lf 7969840193544191967244) (lf 13758931139) (lf 13758931139)) (node (lf 1974477) (lf 8191345248612301635616) (lf 1974477) (lf 1974477)) (lf 3408255)) (node (node (lf 8486322021408760414342) (lf 113261912113206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806791) (lf 7305703364793423233038) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114800375) (lf 8560289146082511536176) (lf 17114800375) (lf 17114800375)) (lf 95660598870044))) (node (node (node (lf 1384601) (lf 1135001672419213342) (lf 1384601) (lf 1384601)) (node (lf 12282405043) (lf 136353804124246) (lf 12282405043) (lf 12282405043)) (node (lf 1549287205854838808) (lf 8117414151631694954518) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277089)) (node (node (lf 1728659) (lf 8855247897879028072492) (lf 1728659) (lf 1728659)) (node (lf 103916399648923) (lf 6789095450437302304780) (lf 103916399648923) (lf 103916399648923)) (node (lf 13134604253569890156580) (lf 8117540254620284813338) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227993)) (node (node (lf 10478164998020239958042) (lf 136351119769646) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8486466157489704943750) (lf 8560280119092047478796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735119) (lf 7674692301558441803812) (lf 8523735119) (lf 8523735119)) (lf 125353386082334)) (node (node (lf 12416524455) (lf 112162668904506) (lf 12416524455) (lf 12416524455)) (node (lf 122059683840142) (lf 7305793436785970806798) (lf 122059683840142) (lf 122059683840142)) (node (lf 8121032761) (lf 7969876248729490063420) (lf 8121032761) (lf 8121032761)) (lf 918828887084204060))) (node (node (node (lf 81000834017453136196747268) (lf 12482723870) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12685058227) (lf 136354743648356) (lf 12685058227) (lf 12685058227)) (node (lf 104576584825608357357895706) (lf 6125039693076896153626) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457327)) (node (node (lf 84023517546408279848181766) (lf 8486421102795223040044) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107373) (lf 8191075021639542636556) (lf 12685107373) (lf 12685107373)) (node (lf 135255501365414) (lf 7674638256163890004000) (lf 135255501365414) (lf 135255501365414)) (lf 3506533)) (node (node (lf 10551960965571011592206) (lf 8412553066105004310580) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14027399365) (lf 6493947546356924235790) (lf 14027399365) (lf 14027399365)) (node (lf 132506722107568) (lf 7674692302657953431590) (lf 132506722107568) (lf 132506722107568)) (lf 1135002772669693998)) (node (node (lf 33538124849165) (lf 136351925076026) (lf 33538124849165) (lf 33538124849165)) (node (lf 8855378520966094717072) (lf 6125012669280108625942) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566557) (lf 8191345268403510935620) (lf 8389566557) (lf 8389566557)) (lf 1080966172666970140)))) (node (node (node (node (lf 1335431) (lf 15301640220) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 126457528238156) (lf 11879702695) (lf 11879702695)) (node (lf 1810629) (lf 8560009908611962896406) (lf 1810629) (lf 1810629)) (lf 3416479)) (node (node (lf 927837190414786694) (lf 15301640222) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16577388695) (lf 999883786316136474) (lf 16577388695) (lf 16577388695)) (node (lf 16980353229) (lf 6936768489915630878746) (lf 16980353229) (lf 16980353229)) (lf 3309881)) (node (node (lf 12416458905) (lf 7527091332868290822190) (lf 12416458905) (lf 12416458905)) (node (lf 1515681) (lf 7969786150348663422988) (lf 1515681) (lf 1515681)) (node (lf 9150634525732254580904) (lf 8191237162221244547104) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3449251)) (node (node (lf 125906229502117) (lf 7896044233139708969014) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249052438445024641036) (lf 6936714440123032567822) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852564533) (lf 7674728336952530599984) (lf 7852564533) (lf 7852564533)) (lf 16107044871))) (node (node (node (lf 1171591) (lf 1135043453861691420) (lf 1171591) (lf 1171591)) (node (lf 132503030849681) (lf 131955220676686) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415255) (lf 8117360108436166410262) (lf 135804250415255) (lf 135804250415255)) (lf 3211543)) (node (node (lf 14026940559) (lf 6641611587432091074604) (lf 14026940559) (lf 14026940559)) (node (lf 16711622837) (lf 5903633720499123699724) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579599) (lf 7674728324857902694426) (lf 140202699579599) (lf 140202699579599)) (lf 3375437)) (node (node (lf 981886983751221386) (lf 113261375242286) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 8117450174931155845132) (lf 1630279) (lf 1630279)) (node (lf 1876141) (lf 6789149506826970382372) (lf 1876141) (lf 1876141)) (lf 3539327)) (node (node (lf 2751782949) (lf 8412697182392592056374) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465414) (lf 8560081961807954444302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114783975) (lf 8117414170323392626744) (lf 17114783975) (lf 17114783975)) (lf 113254932398108))) (node (node (node (lf 1138699) (lf 981880382318559262) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 9298239994716249522262) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 8191237156723686408214) (lf 16711885015) (lf 16711885015)) (lf 3162407)) (node (node (lf 12013756563) (lf 7527091331768779194412) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504365) (lf 8117261023746805940236) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369543845) (lf 8560280126788628873242) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 18144022454287) (lf 9150666020136072118318) (lf 18144022454287) (lf 18144022454287)) (node (lf 5973286983) (lf 6493929531958414721038) (lf 5973286983) (lf 5973286983)) (node (lf 62129856913457) (lf 7969930278730879074340) (lf 62129856913457) (lf 62129856913457)) (lf 139647037456414)) (node (node (lf 15637749925) (lf 113262180548666) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 7674737325460087685134) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905775325369) (lf 8117504244514963456060) (lf 136905775325369) (lf 136905775325369)) (lf 1035922479140667420))) (node (node (node (lf 94567664820362) (lf 1135009369000722462) (lf 94567664820362) (lf 94567664820362)) (node (lf 12685058213) (lf 136354877866086) (lf 12685058213) (lf 12685058213)) (node (lf 122610379350171) (lf 7231844337501482516506) (lf 122610379350171) (lf 122610379350171)) (lf 3211569)) (node (node (lf 963870386017198214) (lf 9298086849239174463532) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058221) (lf 6936714439023520940044) (lf 12685058221) (lf 12685058221)) (node (lf 66527500755045) (lf 8560081971703559094304) (lf 66527500755045) (lf 66527500755045)) (lf 3424615)) (node (node (lf 1297054836638023696) (lf 112162266251316) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15638077641) (lf 7305604285601620901902) (lf 15638077641) (lf 15638077641)) (node (lf 958515) (lf 7674737338654227218470) (lf 958515) (lf 958515)) (lf 12482723845)) (node (node (lf 11068316684945203691532) (lf 9150611983537613340730) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 7231817313704694988822) (lf 1728595) (lf 1728595)) (node (lf 16980353213) (lf 8191345269503022563398) (lf 16980353213) (lf 16980353213)) (lf 1035940071326973980))))) (node (node (node (node (node (lf 90119) (lf 13825064988) (lf 90119) (lf 90119)) (node (lf 12684992677) (lf 7896134317226884448332) (lf 12684992677) (lf 12684992677)) (node (lf 1728659) (lf 8191048005539336503318) (lf 1728659) (lf 1728659)) (node (lf 17114783967) (lf 8560280156475442823248) (lf 17114783967) (lf 17114783967))) (node (node (lf 25840603766799) (lf 1135019264605519902) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512781245968695318) (lf 139654083887216) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122060556427418) (lf 8560009910810986151962) (lf 122060556427418) (lf 122060556427418)) (lf 3375413)) (node (node (lf 5972893719) (lf 125355869110316) (lf 5972893719) (lf 5972893719)) (node (lf 1532079) (lf 8117306059743079727116) (lf 1532079) (lf 1532079)) (node (lf 136905372803303) (lf 8117396142730743578656) (lf 136905372803303) (lf 136905372803303)) (lf 3359083)) (node (node (lf 2885984291) (lf 119858847760436) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 8559982882616152113166) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7305739412282139934768) (lf 811059) (lf 811059)) (lf 13691314252))) (node (node (node (lf 1335443) (lf 17046683676) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 8855464088253328293964) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 6936723451720333836310) (lf 52232641372183) (lf 52232641372183)) (lf 3211529)) (node (node (lf 3288473615) (lf 17046683678) (lf 3288473615) (lf 3288473615)) (node (lf 66524279136297) (lf 6051171644292049518604) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232909938719) (lf 8560081968405024210970) (lf 52232909938719) (lf 52232909938719)) (lf 3506491)) (node (node (lf 50029859676187) (lf 9371765740242601426990) (lf 50029859676187) (lf 50029859676187)) (node (lf 13356277955) (lf 7305739392490930634764) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 7969930276531855818784) (lf 909355) (lf 909355)) (lf 3416479)) (node (node (lf 1026919682631073957) (lf 8043699250522946633782) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 121510062301325) (lf 6789149494732342476814) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 8117459201921619902512) (lf 8121147447) (lf 8121147447)) (lf 16912449543))) (node (node (node (lf 1187975) (lf 918828887084204062) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 9298239990318203011150) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 7969822184643240591382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408159)) (node (node (lf 14027071633) (lf 8855220876281263800364) (lf 14027071633) (lf 14027071633)) (node (lf 11585104750433446281258) (lf 7305586270103599759372) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139652943757518) (lf 8117459189826991996954) (lf 139652943757518) (lf 139652943757518)) (lf 3211601)) (node (node (lf 33537051025421) (lf 9298122879135705120814) (lf 33537051025421) (lf 33537051025421)) (node (lf 127007486173379) (lf 7969930265536739541004) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 7969786163542802956324) (lf 7584211047) (lf 7584211047)) (lf 1105948)) (node (node (lf 3825541157) (lf 136351656640566) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 8117396132835138928654) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577650871) (lf 7969930289725995352120) (lf 16577650871) (lf 16577650871)) (lf 126450682544156))) (node (node (node (lf 10403029131) (lf 1144009971319816222) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 138553095848026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711884953) (lf 8117504223624242528278) (lf 16711884953) (lf 16711884953)) (lf 3440941)) (node (node (lf 1237015) (lf 7600896322462261133356) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 6493974566855176880140) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118798886) (lf 8117306070738196004896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277149)) (node (node (lf 17044242358287) (lf 100067638165556) (lf 17044242358287) (lf 17044242358287)) (node (lf 5973352521) (lf 7674521152677973508110) (lf 5973352521) (lf 5973352521)) (node (lf 62129454063665) (lf 7674638259462424887334) (lf 62129454063665) (lf 62129454063665)) (lf 1026915279751708677)) (node (node (lf 3959791659) (lf 9298122885732774887482) (lf 3959791659) (lf 3959791659)) (node (lf 114912858316945) (lf 8560226076996030562318) (lf 114912858316945) (lf 114912858316945)) (node (lf 1121531562716496056) (lf 7674737355146901635140) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 918834384642424860)))) (node (node (node (node (lf 286731) (lf 1080981565829988380) (lf 286731) (lf 286731)) (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 6789122477532624715798) (lf 14698569875) (lf 14698569875)) (lf 8523817073)) (node (node (lf 81605370723237347941498886) (lf 1135020364117164062) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107957911) (lf 9298194966416557129828) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 8117306067439661121562) (lf 68725718605901) (lf 68725718605901)) (lf 3408183)) (node (node (lf 1253527) (lf 138550008840236) (lf 1253527) (lf 1253527)) (node (lf 2089135) (lf 7969741114352389636108) (lf 2089135) (lf 2089135)) (node (lf 136905372803301) (lf 8117414157129253093408) (lf 136905372803301) (lf 136905372803301)) (lf 3285391)) (node (node (lf 97867676287139) (lf 138550545711156) (lf 97867676287139) (lf 97867676287139)) (node (lf 42336231399437) (lf 6936696425724523053070) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 8560118009296671146032) (lf 2023603) (lf 2023603)) (lf 14362402902))) (node (node (node (lf 106501) (lf 1144039658134208540) (lf 106501) (lf 106501)) (node (lf 11216124826914795094032) (lf 9298276018015710412876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038389123694614) (lf 8191102048734865047574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326217)) (node (node (lf 5435957261) (lf 1080990361923141662) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289616048152) (lf 6936615359831718608908) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 8117396139432208695322) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 50031738740763) (lf 9297996778346138517550) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150531) (lf 7231970430594467725324) (lf 55530505150531) (lf 55530505150531)) (node (lf 13355992208999971373098) (lf 8117540257918819696672) (lf 13355992208999971373098) (lf 13355992208999971373098)) (lf 3539325)) (node (node (lf 88858040197222780681601030) (lf 8855355989767643299894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990906280989720716) (lf 6789194530728616263694) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986798679) (lf 8191291214212866113584) (lf 7986798679) (lf 7986798679)) (lf 1080990363466727526))) (node (node (node (lf 1253521) (lf 11543085086) (lf 1253521) (lf 1253521)) (node (lf 3691421747) (lf 9298140915524447191126) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 7305757412386998288406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178785)) (node (node (lf 1237139) (lf 7600869300864496861228) (lf 1237139) (lf 1237139)) (node (lf 11585104749883086422042) (lf 8191029985643268849676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 8117504225823265783834) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 51129505521677) (lf 125356003328046) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486430125394151096454) (lf 8117540246923703418892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 6936804524210208047140) (lf 8523735143) (lf 8523735143)) (lf 245765)) (node (node (lf 7046897705) (lf 9150620988537844842550) (lf 7046897705) (lf 7046897705)) (node (lf 114363102445710) (lf 7969840194643703595022) (lf 114363102445710) (lf 114363102445710)) (node (lf 8121131065) (lf 8191345261806441168952) (lf 8121131065) (lf 8121131065)) (lf 139646432690204))) (node (node (node (lf 80999653353768227677749252) (lf 1135006070465789982) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716799950764785700) (lf 9298276025712291807322) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 51133398212635) (lf 8191327228716233981974) (lf 51133398212635) (lf 51133398212635)) (lf 3359023)) (node (node (lf 84022336846697872777953286) (lf 7600977387255553949740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723570745373) (lf 7674566187574735667212) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608413863) (lf 8560036935707285307424) (lf 128108608413863) (lf 128108608413863)) (lf 3391845)) (node (node (lf 10551960966121102983190) (lf 7600896326860307644468) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 14027399367) (lf 8559964868217642598414) (lf 14027399367) (lf 14027399367)) (node (lf 16175145137) (lf 7674674288259443916838) (lf 16175145137) (lf 16175145137)) (lf 11677319173)) (node (node (lf 33538393350181) (lf 125356808634426) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579089) (lf 8560289127390813863950) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007707) (lf 8191291225207982391364) (lf 1007707) (lf 1007707)) (lf 918836583665713180)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012562409111580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328842871013457934) (lf 9150566957436944203852) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728709) (lf 7969714098252183502870) (lf 1728709) (lf 1728709)) (lf 211114689233008)) (node (node (lf 783705509597364358) (lf 1080983764853276702) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388647) (lf 990874388038123542) (lf 12282388647) (lf 12282388647)) (node (lf 1567320846287601692) (lf 8191102050933888303130) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3522871)) (node (node (lf 1319065) (lf 9298276000423524368428) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 7231916387398939181068) (lf 1548465) (lf 1548465)) (node (lf 9150666052579048063176) (lf 7674728328156437577760) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424627)) (node (node (lf 88253503491431971867082756) (lf 9298239976024551850036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140365) (lf 8117288046444081840142) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121131109) (lf 8117414165925346115632) (lf 8121131109) (lf 8121131109)) (lf 15301927012))) (node (node (node (lf 188423) (lf 1117024657037197340) (lf 188423) (lf 188423)) (node (lf 132503030849705) (lf 8855419053356566134862) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653084887) (lf 7231916392896497319958) (lf 135804653084887) (lf 135804653084887)) (lf 3162383)) (node (node (lf 9731956877) (lf 1135043453861691422) (lf 9731956877) (lf 9731956877)) (node (lf 12416639129) (lf 8117206980551277395980) (lf 12416639129) (lf 12416639129)) (node (lf 122610245099727) (lf 8117414153830718210074) (lf 122610245099727) (lf 122610245099727)) (lf 3227975)) (node (node (lf 119857170497674) (lf 8412634127599762243630) (lf 119857170497674) (lf 119857170497674)) (node (lf 13758963909) (lf 8117414146134136815628) (lf 13758963909) (lf 13758963909)) (node (lf 1974445) (lf 8560280130087163756576) (lf 1974445) (lf 1974445)) (lf 3441023)) (node (node (lf 8486322024707362447494) (lf 8043744286519220420662) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535523106831) (lf 7674638246268285353998) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712130791) (lf 7305757431078695960632) (lf 16712130791) (lf 16712130791)) (lf 98959536406556))) (node (node (node (lf 1646745) (lf 837765192095219742) (lf 1646745) (lf 1646745)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (node (lf 12691900403601495359512) (lf 8191201127926667378710) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195173)) (node (node (lf 10403111059) (lf 9297969755648862617644) (lf 10403111059) (lf 10403111059)) (node (lf 12550824091) (lf 6936669403027247153164) (lf 12550824091) (lf 12550824091)) (node (lf 15638241477) (lf 8191327230915257237530) (lf 15638241477) (lf 15638241477)) (lf 3277145)) (node (node (lf 85837127663781805736280076) (lf 138550143057966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 5682272792713718054926) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 7969840206738331500580) (lf 8523735087) (lf 8523735087)) (lf 131950455947294)) (node (node (lf 15637749927) (lf 8412634134196832010298) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 7674728318260832927758) (lf 1712209) (lf 1712209)) (node (lf 8120901689) (lf 7674737350748855124028) (lf 8120901689) (lf 8120901689)) (lf 927836086473162780))) (node (node (node (lf 112709673787531) (lf 1026922976333217822) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170917) (lf 138553766936676) (lf 12148170917) (lf 12148170917)) (node (lf 104576584816600607743361050) (lf 6493974574551758274586) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506479)) (node (node (lf 819738705199775878) (lf 8855355984270085161004) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16980091067) (lf 8560009903114404757516) (lf 16980091067) (lf 16980091067)) (node (lf 135255433986214) (lf 7969786161343779700768) (lf 135255433986214) (lf 135255433986214)) (lf 3539301)) (node (node (lf 1318945) (lf 8855274923874838855732) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 6789095451536813932558) (lf 14564270277) (lf 14564270277)) (node (lf 974965) (lf 7969840207837843128358) (lf 974965) (lf 974965)) (lf 12080021509)) (node (node (lf 11068316686594672508964) (lf 138550948364346) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1080978823360118928) (lf 6493947550754970746902) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8389566525) (lf 8117504250012521594950) (lf 8389566525) (lf 8389566525)) (lf 1116994970222805020)))) (node (node (node (node (lf 1597575) (lf 15435874332) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 131955086458956) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960776290500) (lf 6493992586751244533782) (lf 120960776290500) (lf 120960776290500)) (lf 3514795)) (node (node (lf 927837190347636870) (lf 15435874334) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9076626847213796245654) (lf 990895278759051324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 138553297944780) (lf 7674638252865355120666) (lf 138553297944780) (lf 138553297944780)) (lf 3359035)) (node (node (lf 14563942553) (lf 8043600166933097791534) (lf 14563942553) (lf 14563942553)) (node (lf 1450145) (lf 8117360102938608271372) (lf 1450145) (lf 1450145)) (node (lf 9150666052579047833768) (lf 7674737335355692335136) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3187075)) (node (node (lf 810742502202319010) (lf 102266795671606) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12249052440094493409292) (lf 7674584203072756809742) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2023543) (lf 8117450194722365145136) (lf 2023543) (lf 2023543)) (lf 16107233392))) (node (node (node (lf 1237127) (lf 1144050653250650140) (lf 1237127) (lf 1237127)) (node (lf 11879686313) (lf 136353267253326) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 8191147084731138834454) (lf 122609976631495) (lf 122609976631495)) (lf 3227927)) (node (node (lf 10805715085) (lf 6715398563727063498796) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 6051207673089068548108) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088654) (lf 7969876230037792391194) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3457357)) (node (node (lf 981886983751221386) (lf 8486430111093989425198) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687948871) (lf 8191237151226128269324) (lf 56630687948871) (lf 56630687948871)) (node (lf 2072781) (lf 6789194542823244169252) (lf 2072781) (lf 2072781)) (lf 3277185)) (node (node (lf 3288670247) (lf 9298140897932261146678) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465358) (lf 6936804512115580141582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783959) (lf 8560136028093227171896) (lf 17114783959) (lf 17114783959)) (lf 117653515780124))) (node (node (node (lf 1006739467) (lf 11677319198) (lf 1006739467) (lf 1006739467)) (node (lf 12282388643) (lf 9298276023513268551766) (lf 12282388643) (lf 12282388643)) (node (lf 14564384921) (lf 7674737329858134196246) (lf 14564384921) (lf 14564384921)) (lf 3227943)) (node (node (lf 14161240211) (lf 100067101294636) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 8191048000041778364428) (lf 33539064504349) (lf 33539064504349)) (node (lf 127558718357668) (lf 8560289133987883630618) (lf 127558718357668) (lf 127558718357668)) (lf 3440987)) (node (node (lf 52229017165851) (lf 9298239972726016966702) (lf 52229017165851) (lf 52229017165851)) (node (lf 7047028807) (lf 6789077437138304417806) (lf 7047028807) (lf 7047028807)) (node (lf 7584210993) (lf 8191291207615796346916) (lf 7584210993) (lf 7584210993)) (lf 810742494416699397)) (node (node (lf 12416589993) (lf 8412643141396086767674) (lf 12416589993) (lf 12416589993)) (node (lf 101553901283135817486237712) (lf 8191246159524894654478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136904835801273) (lf 8117540273311982485564) (lf 136904835801273) (lf 136904835801273)) (lf 1080958476085461020))) (node (node (node (lf 112159850864778) (lf 1144016568389681182) (lf 112159850864778) (lf 112159850864778)) (node (lf 846777897163571364) (lf 138553901154406) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 121510733439131) (lf 7674566195271317061658) (lf 121510733439131) (lf 121510733439131)) (lf 3244337)) (node (node (lf 963870385950048390) (lf 117659287601196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 7231862344203410636812) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642343) (lf 6936804522011184791584) (lf 66528037642343) (lf 66528037642343)) (lf 3457383)) (node (node (lf 1297054836503805968) (lf 7896134304032744914996) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15638143177) (lf 7674539167076483022862) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 8117504232420335550502) (lf 974947) (lf 974947)) (lf 12483354682)) (node (node (lf 11068316686594672459788) (lf 9371972912422530613306) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107619411) (lf 7305604289999667413014) (lf 6107619411) (lf 6107619411)) (node (lf 16980345020) (lf 8117540284307098763344) (lf 16980345020) (lf 16980345020)) (lf 1080976068271767580))))) (node (node (node (node (node (lf 286727) (lf 1035941170838618140) (lf 286727) (lf 286727)) (node (lf 11611185293) (lf 113263388508236) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 8559982887014198624278) (lf 14698602707) (lf 14698602707)) (node (lf 17114775774) (lf 8560289163674697580624) (lf 17114775774) (lf 17114775774))) (node (node (lf 43433863667727) (lf 13825064990) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437512781245968597014) (lf 138555109113976) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 120960977617050) (lf 6789140494130157486106) (lf 120960977617050) (lf 120960977617050)) (lf 3424565)) (node (node (lf 3825475609) (lf 126455380754476) (lf 3825475609) (lf 3825475609)) (node (lf 2089147) (lf 8191093036038052151308) (lf 2089147) (lf 2089147)) (node (lf 132506789404873) (lf 8191183119025716002848) (lf 132506789404873) (lf 132506789404873)) (lf 3391851)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140427) (lf 6125039686479826386958) (lf 51132727140427) (lf 51132727140427)) (node (lf 679987) (lf 7674674293757002055728) (lf 679987) (lf 679987)) (lf 981897977524863054))) (node (node (node (lf 1597587) (lf 1035953265466703900) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 8855473095452583051340) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 7305658333195195957270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913)) (node (node (lf 5435957263) (lf 1035953265466703902) (lf 5435957263) (lf 5435957263)) (node (lf 11511025036863824265240) (lf 6124958620587021942796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364451407) (lf 6936804518712649908250) (lf 69825364451407) (lf 69825364451407)) (lf 3522875)) (node (node (lf 50031738724379) (lf 7527109347266800336942) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 7674674273965792755724) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 8117504229121800667168) (lf 811083) (lf 811083)) (lf 3441021)) (node (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 14027432077) (lf 6936723447322287325198) (lf 14027432077) (lf 14027432077)) (node (lf 8523800679) (lf 8560181059691454447664) (lf 8523800679) (lf 8523800679)) (lf 16912539772))) (node (node (node (lf 1253511) (lf 927836086473162782) (lf 1253511) (lf 1253511)) (node (lf 16174686353) (lf 9298276019115222040654) (lf 16174686353) (lf 16174686353)) (node (lf 8191327264458147414166) (lf 8117396137233185439766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473695)) (node (node (lf 14027202705) (lf 6715425585324827770924) (lf 14027202705) (lf 14027202705)) (node (lf 11585104750433446281242) (lf 7674521151578461880332) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 827491) (lf 8191246166121964421146) (lf 827491) (lf 827491)) (lf 3244369)) (node (node (lf 51129237069837) (lf 119858445107246) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023044291) (lf 8117504218126684389388) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 8117360116132747804708) (lf 8523751535) (lf 8523751535)) (lf 126452897726492)) (node (node (lf 7046766629) (lf 138550679928886) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945487) (lf 8191183109130111352846) (lf 122609573945487) (lf 122609573945487)) (node (lf 9372063017957162926262) (lf 8117504242315940200504) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 131948911771676))) (node (node (node (lf 10403045515) (lf 837768490630152222) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (node (lf 1117012018962432152) (lf 8191291199919214952470) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3457325)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538661785629) (lf 6789122472035066576908) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563297027211302) (lf 6789149504627947126816) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3318163)) (node (node (lf 52228882915351) (lf 9297978767246163886132) (lf 52228882915351) (lf 52228882915351)) (node (lf 7047094345) (lf 7969669057857863204878) (lf 7047094345) (lf 7047094345)) (node (lf 7583965233) (lf 8191147093527231856678) (lf 7583965233) (lf 7583965233)) (lf 1035922481355735084)) (node (node (lf 3959808043) (lf 119859250413626) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595529) (lf 8117540248023215046670) (lf 132505178595529) (lf 132505178595529)) (node (lf 136904768684216) (lf 7969885260326791331908) (lf 136904768684216) (lf 136904768684216)) (lf 981884780365135900)))) (node (node (node (node (lf 548875) (lf 1144031961552699420) (lf 548875) (lf 548875)) (node (lf 26941189316623) (lf 8855401037858544992332) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 6936696430122569564182) (lf 14564352197) (lf 14564352197)) (lf 8389599345)) (node (node (lf 81605370723245044590043142) (lf 14362001438) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12416639127) (lf 9298276031209849946212) (lf 12416639127) (lf 12416639127)) (node (lf 51133398229021) (lf 6789149501329412243482) (lf 51133398229021) (lf 51133398229021)) (lf 3424567)) (node (node (lf 10805780631) (lf 139649520484396) (lf 10805780631) (lf 10805780631)) (node (lf 17114292399) (lf 8117315066942334484492) (lf 17114292399) (lf 17114292399)) (node (lf 136904835899561) (lf 8191201133424225517600) (lf 136904835899561) (lf 136904835899561)) (lf 3457393)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 7231844330904412749838) (lf 51132458688525) (lf 51132458688525)) (node (lf 1728691) (lf 7305757426680649449520) (lf 1728691) (lf 1728691)) (lf 1080981567373705302))) (node (node (node (lf 303109) (lf 1080990361923141660) (lf 303109) (lf 303109)) (node (lf 11216124826914660876304) (lf 117661569302606) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 8560036930209727168534) (lf 122610110882003) (lf 122610110882003)) (lf 3195149)) (node (node (lf 3288604689) (lf 1117019159478976542) (lf 3288604689) (lf 3288604689)) (node (lf 12416639157) (lf 7305550241306580729868) (lf 12416639157) (lf 12416639157)) (node (lf 52232641437727) (lf 8191183115727181119514) (lf 52232641437727) (lf 52232641437727)) (lf 3195205)) (node (node (lf 120409073868947) (lf 7600977388355065577518) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 7305757406889440149516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974501) (lf 8191327234213792120864) (lf 1974501) (lf 1974501)) (lf 3359103)) (node (node (lf 6715398561535624495238) (lf 9298077847537477845046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 6936768483318561112078) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 8191345257408394657840) (lf 7986798647) (lf 7986798647)) (lf 1135033558995271782))) (node (node (node (lf 1384593) (lf 1035922479140667422) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 7674692293861860409366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211553)) (node (node (lf 1269907) (lf 7896017206044386557996) (lf 1269907) (lf 1269907)) (node (lf 12685107379) (lf 5903651734897633214476) (lf 12685107379) (lf 12685107379)) (node (lf 13134604255219359170628) (lf 8191291202118238208026) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3473751)) (node (node (lf 51131384602653) (lf 126455514972206) (lf 51131384602653) (lf 51131384602653)) (node (lf 8486466154191170060422) (lf 8560262104693537964044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 8560118002699601379364) (lf 7449927759) (lf 7449927759)) (lf 245767)) (node (node (lf 11342766245) (lf 9298239977124063477814) (lf 11342766245) (lf 11342766245)) (node (lf 122059751022734) (lf 8117414147233648443406) (lf 122059751022734) (lf 122059751022734)) (node (lf 66528305946681) (lf 7305793462074738245692) (lf 66528305946681) (lf 66528305946681)) (lf 783720896249823260))) (node (node (node (lf 81000833945388945089052676) (lf 12214255646) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 126459138850916) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961290) (lf 8191345243114743496726) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408175)) (node (node (lf 84023517438318590189256710) (lf 7896125292435443646508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11658900734477227950124) (lf 7969714092754625363980) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 135805189808295) (lf 6789194540624220913696) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)) (node (node (lf 10551960966121102983182) (lf 7896044232040197341236) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14564270279) (lf 5903651735997144842254) (lf 14564270279) (lf 14564270279)) (node (lf 16174948529) (lf 8560118003799113007142) (lf 16174948529) (lf 16174948529)) (lf 11678048302)) (node (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823360118984) (lf 5903651740395191353366) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1007675) (lf 8560226106682844512324) (lf 1007675) (lf 1007675)) (lf 12482723868)))) (node (node (node (node (lf 1138823) (lf 1135026961187029020) (lf 1138823) (lf 1138823)) (node (lf 11142328842871013425166) (lf 9298140910026889052236) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1810649) (lf 8117288050842128351254) (lf 1810649) (lf 1810649)) (lf 3162371)) (node (node (lf 927820697673220230) (lf 1135026961187029022) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388631) (lf 999881587292880918) (lf 12282388631) (lf 12282388631)) (node (lf 14832853197) (lf 8560036932408750424090) (lf 14832853197) (lf 14832853197)) (lf 3227961)) (node (node (lf 1515673) (lf 6715425586424339398702) (lf 1515673) (lf 1515673)) (node (lf 1548449) (lf 7305703363693911605260) (lf 1548449) (lf 1548449)) (node (lf 9150666052579048063144) (lf 7969876233336327274528) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506547)) (node (node (lf 99517413499043) (lf 9372080995515052818484) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132458639373) (lf 8191075022739054264334) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389566565) (lf 8191201142220318539824) (lf 8389566565) (lf 8389566565)) (lf 15436144742))) (node (node (node (lf 319495) (lf 1135039055815114780) (lf 319495) (lf 319495)) (node (lf 11879702673) (lf 9298140911126400680014) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 7305703369191469744150) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 10805715087) (lf 1144050653250650142) (lf 10805715087) (lf 10805715087)) (node (lf 16711622839) (lf 8190993956846249820172) (lf 16711622839) (lf 16711622839)) (node (lf 140202699612375) (lf 8191201130125690634266) (lf 140202699612375) (lf 140202699612375)) (lf 3260743)) (node (node (lf 119859250946194) (lf 8855355985369596788782) (lf 119859250946194) (lf 119859250946194)) (node (lf 15369609413) (lf 8191201122429109239820) (lf 15369609413) (lf 15369609413)) (node (lf 2072805) (lf 8560289137286418513952) (lf 2072805) (lf 2072805)) (lf 3473791)) (node (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232238784527) (lf 8117360104038119899150) (lf 52232238784527) (lf 52232238784527)) (node (lf 16712130775) (lf 7674692312553558081592) (lf 16712130775) (lf 16712130775)) (lf 102258473943068))) (node (node (node (lf 1646761) (lf 927837185984806942) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (node (lf 1549304248486395928) (lf 7674728322658879438870) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3227941)) (node (node (lf 12013723795) (lf 9371756731943835041836) (lf 12013723795) (lf 12013723795)) (node (lf 103366643826842) (lf 7674539165976971395084) (lf 103366643826842) (lf 103366643826842)) (node (lf 15638241445) (lf 8560262112390119358490) (lf 15638241445) (lf 15638241445)) (lf 3293529)) (node (node (lf 10478164998020038606860) (lf 139649654702126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4899528773) (lf 5903633721598635327502) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 8191201135623248773156) (lf 7449731119) (lf 7449731119)) (lf 136348502523934)) (node (node (lf 11879653541) (lf 8855355991966666555450) (lf 11879653541) (lf 11879653541)) (node (lf 44535523156041) (lf 8191237152325639897102) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775456473) (lf 7969885255928744820796) (lf 136905775456473) (lf 136905775456473)) (lf 981879282806915100))) (node (node (node (lf 112711552835723) (lf 1080966172666970142) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685090997) (lf 139653278580836) (lf 12685090997) (lf 12685090997)) (node (lf 104576584825607806998102042) (lf 6789122479731647971354) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522863)) (node (node (lf 963853893275631750) (lf 113261241024556) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399665325) (lf 6493992581253686394892) (lf 103916399665325) (lf 103916399665325)) (node (lf 1908841) (lf 8117360113933724549152) (lf 1908841) (lf 1908841)) (lf 3359079)) (node (node (lf 18144022470681) (lf 9297996781644673400884) (lf 18144022470681) (lf 18144022470681)) (node (lf 15638012101) (lf 6936669404126758780942) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 8117414160427787976742) (lf 958563) (lf 958563)) (lf 12080701492)) (node (node (lf 11068262641749675245580) (lf 139650460008506) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1080978823360086160) (lf 6789095455934860443670) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389369917) (lf 8117540278809540624454) (lf 8389369917) (lf 8389369917)) (lf 1144016568389681180)))) (node (node (node (node (lf 1204363) (lf 16107044892) (lf 1204363) (lf 1204363)) (node (lf 11879702671) (lf 136353133035596) (lf 11879702671) (lf 11879702671)) (node (lf 1761367) (lf 6936714444521079078934) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 1187857) (lf 16107044894) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 5534662810227242549260) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 7969786158045244817434) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 14564139161) (lf 100067235512366) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 8191147079233580695564) (lf 103366442483872) (lf 103366442483872)) (node (lf 9150666052578913616040) (lf 7969885240535582031904) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3219847)) (node (node (lf 1026915284316102818) (lf 8412553067204515938358) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027432133) (lf 8117306060842591354894) (lf 14027432133) (lf 14027432133)) (node (lf 8523817079) (lf 8560172052492199690288) (lf 8523817079) (lf 8523817079)) (lf 16643981317))) (node (node (node (lf 1368199) (lf 1144052852273938460) (lf 1368199) (lf 1368199)) (node (lf 132503030833321) (lf 138552290541646) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631447) (lf 8560081966206000955414) (lf 122609976631447) (lf 122609976631447)) (lf 3277079)) (node (node (lf 11879456909) (lf 7527055302971760164908) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 6124994649384040972300) (lf 16711622809) (lf 16711622809)) (node (lf 122610177982670) (lf 8117450182627737239578) (lf 122610177982670) (lf 122610177982670)) (lf 3490125)) (node (node (lf 18143888236557) (lf 8855364992568851546158) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 7674737324360576057356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072749) (lf 7231916400593078714404) (lf 2072749) (lf 2072749)) (lf 3342721)) (node (node (lf 3825541159) (lf 125356540198966) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929432590) (lf 7305739393590442262542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114783927) (lf 7674737348549831868472) (lf 17114783927) (lf 17114783927)) (lf 119852807471132))) (node (node (node (lf 1812045835) (lf 1026916379263352862) (lf 1812045835) (lf 1812045835)) (node (lf 12282388627) (lf 125358956118106) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043081) (lf 8117459187627968741398) (lf 136903762043081) (lf 136903762043081)) (lf 3260711)) (node (node (lf 1482899) (lf 9297978762848117375020) (lf 1482899) (lf 1482899)) (node (lf 68723570860085) (lf 8559982881516640485388) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 6493992592248802672672) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 18144022421519) (lf 9298276001523035996206) (lf 18144022421519) (lf 18144022421519)) (node (lf 5436416069) (lf 6936651389728249266190) (lf 5436416069) (lf 5436416069)) (node (lf 62129856716849) (lf 6789194543922755797030) (lf 62129856716849) (lf 62129856716849)) (lf 837764092583575557)) (node (node (lf 15637815465) (lf 117660227125306) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226540187664) (lf 8560181040999756775438) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136905708339416) (lf 8560262131081817030716) (lf 136905708339416) (lf 136905708339416)) (lf 1144008871808172060))) (node (node (node (lf 112161729912970) (lf 981896874993221662) (lf 112161729912970) (lf 112161729912970)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 7969714100451206758426) (lf 122610245066907) (lf 122610245066907)) (lf 3260721)) (node (node (lf 1253401) (lf 119858310889516) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 7305649320498383061004) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642341) (lf 7305739403486046912544) (lf 66528037642341) (lf 66528037642341)) (lf 3506535)) (node (node (lf 10805772432) (lf 113261777895476) (lf 10805772432) (lf 10805772432)) (node (lf 5302231115) (lf 7969687072256372719630) (lf 5302231115) (lf 5302231115)) (node (lf 974931) (lf 8191291208715307974694) (lf 974931) (lf 974931)) (lf 1116994971229945914)) (node (node (lf 103915728511141) (lf 9298239979323086733370) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761491) (lf 7674539171474529533974) (lf 1761491) (lf 1761491)) (node (lf 2089087) (lf 8191327260602071187536) (lf 2089087) (lf 2089087)) (lf 1117004865827602460))))))
set_option maxRecDepth 524288 in
private def p24853 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba435f46498dd21922321c6e90c851bbe38887088dcf1c4438746878e361a1a359c71b0ddd1aae35586b28d731aac39f46af8d561ae2340c6e70e05198637386808cb71b9c33046598dce1962316c71f0d5d185e38e86168c571c7432d45898e2e1622296c70b0a59010e31680428c4b18ac02146238c4a010a30cc6230085005630c80149c57155471546a78d4e1ab439d86028db712ac09682c70b0e17ac164852b0b02149430187330e4a1b6c23b42cd8bde0b32163c5ef058d0b2e2f782ca8bf317a42fc44738bda11ca23bc5ed08ed11be2f6846e88e317b423844758bda11d2268c4c709a1134e26384d29dc700f47714ead80763ab2738c03d1ce13a4601e8e909cc7073c7314e6583aa3992724c1171c9106be01f81ae836300fc0d841b3807e06ca0dbc03f036d0d3e020834e86a701041a9434d80820d321a5c04106950d460208350836b00fc0da40998076026204ec03b013903de01e80f681f300f407c40fd807a03f207dc03d01f5026e01d809a812b00ec04a40978076025a07ac03d01e93c8e0968e3d1c1d3c8618381368c2f185c00a4f1f81663c6278ec5b30bc13c6e74282189e330d647774d8388f604da6b0cd611b060a046194f178a9a139278ac19303e93c4e53284ab11453ad62db85051d693c462db845b0bc53c3e08981110bc53c3620085909e172e3c608816518f53c266408c1702ca2e52783c017003204d2782c4630bbd1a7626485510b5e06ac27246218c421a72781ce8304253c0626386eb0d0a134413484f7053e1782333c7110ccd38560f38e149dff141477ec5b509e53bee11282129df30ff425184708d871c443614ef784ca1642162c5ef03ce0b12378c2690d131bc438886889deb1bbc38d86649d0b19cc3514e339c66162210bc5510b5e06ac74282168cdb1cc433646038bd6180a779c2b70b721782778c45b0889194e38886f087bf0f7c0bd86c90e1a194a313c7190c4e010a777c3df1d8f3b1c0214ecf80863b3c0ca4eed8dde1c6c39346398e3a18e2389c7250e261622775c2df11cd1946328817c9dd312343c24ee79dce29042508a569dcf128c2538a2e9dcb299c51984ad14913b8e08980f48c9f1a5c33e462f8c9e18ba770c7350d1f1c6c3474edf8b361c5638d87150b1118d638e86349d0f169c2a6844b0892127c19d86031d0e138a76ec6bb0d453b6e38f862e9db30a0473b4ed7818a016276ac175063d3b4e08c85e28ae315c418f4ed18f2a0162767c6550c493b3670c868c9d970d6c764c4570c53010c31486d49d8f3b1c31346d38da63b1e38c86c68caf1c6432b4ec58176016208fc11f00b104e622d8448826f04e400f81369d87091c12280589d83079417182c89d7f0b2475c84769d7b070c0ca4ebb8bda09440968e2308e23ae635386ad0dc53aae2d88eaa8d9b1c6c36645178802145a75bc0c700b138ee2f78127091e38ea37ec6ad0d4d1aee38886fc873b131c37586bb09a607cc1ce4eb5869213c2759ce2f0e413ac61288eaf8bde0b12756c0b9012d3aae07582889d530cf42714ea7883a3a96199802a9d470f8c1e64ea186ee016274fc401092e121a74ec62900851a5e38c86968daf1b5c34dc6e70d353a6e1fe84288c43188433147098e1214b2391c3651ced186e30d87229d1b3a3436646d98e621b6274cc5551c6d3a5e0988e2d1d2b04c416b4e9380a201540bf4e9181aa03f2747c403080a00aa226c2630b21111e226858b088d3a3638d873489cf13242734e118b7a181a382c6210e0a14b2370ce111c6d187630e86e09d171c9436d4e89804e04d2743c6fb0e691af638886bc8cef0f641bf806b0731187e30f86769d0b1394741c6710df71c6c37d4e8183ce084a73fc1e3044e084a383c7070a5938ae2f681e7024e38ac3014e7d83ce09441664e7b8ace15846d94e798db21cc439046738e2219ca73bc2ab00861a64314c70d0c5139d60e78187034139ce01f81d1043606ba327c71f0c9d034e06980d10b2139c607a85c501ed39be29980809cdb094c12f80e29cd716342c784449cd310bc21a85909a3b347468f83591a4934761ad83651a39399e08b80589ccb13b41b88e569cc7061c0cf4d139a260d641ab8d149a2734741af8d129cc314e429985189caf00fc72b4e5f819e038a72ec1c9054d396e0678e59822e038a72bc1b300520d3a72ac441087a1642729c36d07860fda728c04106e20162727c5630ace34aa726c0dd080204d2725c5bb0b213926067827901c5391e03d8e458a8201f232ac71f0ca9390e0e7803f030e06ca720c0bd01862c4234fc21b007e07440da4645859a05cc34f87250c8938fe2f48e3d08e60b1c36c857b0c421c842fc4e3d8bd21a7435286210c3a1c8437084710af217e271dc2cb0b0e11d271cc2bd057e016271bc5eb0b56180a71ac37b00b138ce38a871b0d4138c62f58e251c36180a717c7310d390fd6200848087df0fbc02883f49c5b163c244440d881a1222715ce1b0591384e263859b1c2538a62e285909c4f10042434e258bd6048c17081e50591388e09682cc9c4303ac0b64e1f880e12d42404e1d880e12d42444e1b8e663866392869e9c2f01ac0fd4e15849e0b12709c19309a5384629687330e0f1c943834e0f8bda04b4164472f8e621cba706c4870b1e0b5a206c40b081a00aa28bc4990901145628a80570a2d) (q (ReplayFast.packedGroup 6 0x24fe7e9852108f60c0c4e184b5060a24fc399861b09162a0c40f8fd99ea63d0c4c44fd7817a02027eac10f01f53f4e1838a849fa302dc04d4fcf80ca04d27e6c18f1c2d3f2e03381349f8702d404045218a4229827dec5550c0509ae343826a85f30be47a1c25505ad3a1e5428fa9147528ae4c48a71032624224cac5b91f8523d606a80f691a70d047a147f381d60a1236dc1e71c1d1a9e12d85908a4326542908e8708d2122c260849b0fe614fc36d8a2b1f7a11cc2bf85230702275c3fe88f505c21a9a36dca850dc61bf429f83ff13e23e844e185c50b22207c12986db1c4a234a36dc2dd0db53a1e7e5848b09363a1c092881e9d0f11cc1c08a1c945728ac74388389f97187439c830313862a1471b85551f8b0c144a84fbb86fa147a7c8c1930b361342522c52b059914864ca852094170b7c38549e38b723e42290c4690a4213045418fc11f3126567e2827f08d2122c4ca83071f96291425d89e3025a126c50549e38916278c1fe8fba948b17c43f98a449f9709fc23489950bda1b8c37e8fc904a204b473e870f03ca0c3429f88c49f930c1c4f84a458916282c239849b070629127e3c1e70e1d3f1618589c29f870ac42f14fc1856e3c427dfc253056209f27dcc19304d13e4615b85e294173e4423984bb14153e861288fa08a4314845414f9d83563aaa7c7c08706fe08647c1c61f0a59296633e8697055914862908a6092b70b940938f828a43227c29089c309161fcc40f8f8f13e114864ad8f7f1386256c4ca848b1f3a29642908599131114862f48989103e2944126812507fa14842384a5993860c141788255057609f420b80e11f5e03ec7218a5112a229e40758a589eff1824540495b9386256c459848b1efd3ede2e0859092b7256c5424f9d87fe16dc788845b08920afc22680f49d7716647ce4a59835630b24adc9951f6e0c341838e8d1386384452c8fb90bd2122c7de86e30dfa27c40968e7d1d76164c4ad4fbd89163eee3f984709f730ff45284fb7932a38527dac4d90a313ece2da84f49f6309441728f729f5f16d47d24fad8b6e3e927a9c5991ea53eae1728e3d0db524fe71b8fa90aaa24fa7d4c5531c6d3e9e2d98fa58576178a52cc5af0b6229627d1c10d01e926564ca8a829f431b8c30e86fd0e721c3c2928e369f371ce471b4995932a3e6c26045218b561b7430e87150e72148471b4f9f8b8213ca7cec2e90bf13e6e7ca8f99950218245424f9792ea207a3f9c12d024a1fca7cacf110b6e0afc15d8f329f2713dc2794f9188e611c41c083fd141d282e1c1838114153e3e12882e51f053e360f282e31d613e2e043855704293aee09682511d7526564ca89c3091622c444a8f7f860e21dc18688631efe1f1a7c4c29f1e213dfe2f4812705ca3dfa76ac29f1da93d2e75c84729d773aec23885291e953e1e07585b11d350ef61c180870aae0ef24cac99514c13e1612882c69f0738f41634f81822603ea4cac48b060e17b44e1830d103e04944ca8a8312a23dfc4f8499595060b944f8497592ea265416e89fe92eb0bac17289749eff38f473e4f7d87fa079c75d4f7b83a606d27bcc04f00a605fa7bbc3330839193e327822e9eeb01341fc4f7382460b1a7b8c2d1026d31b6636815f17d13dbe08780f49edb07941644ec784aa16421eecec707b93dae24784729ed3190c0aa4e8d8b76181a363ce8d08511ab635686c6884f177c27884510676109a7b3c40108393d9619d84f48da30c941a545898da216227b1c5bb06de0df42784f618b7613d427881d50a3d3d7e1ff841c9ebb0ce420e4f5b83aa06ba7acc18b035d3d5e069827101c53d5606a8e709e9f3d3c3844f5385d617e2355c3310d56010a7a8c401066a125c20e4f4f8c3a1ce43014f4d893217f27a5c61d0b113d2603380949e8f118c2f14f458bbe3d0e0f085189e83116c2ef4f3f8d9a1b7279ec6610c491a9e35386da9e77093c1634f3984ca00840994f3783261c9279ac06701393cce06980e29e631894330822c9e5f066c13e4e799cf217e2386c1cd037e1c3219bc401092e0cdc20e4cd79956174c66b4f2d861a1312795c0f10c721862794c067012d3c9e11b823300b13c9624b83f49e3f079c17285f91d660b2278cc0bb013510ce21984669e2f0ff42468f01870211ba77cc1c91ced3b060eb81a49d7f077c28c4ebd848208f402c4ea981aa03d2743c125070211ca73fc6250cc208ba71dc1e70599388e0ef851c9c2b16cc30346c18d821b34213473f8172026a398c325069d185e30b86188e4b166c780471f8bd63a1a38ec0391e3d1c6e01c8f188e3317bc75f46458bde191238bc3811c75085e26482168e2316b4754470f8bde388a386c4c91e2d1c2e2f78e148e1317ac77c47038bde3b0237bc02f1d791bb62a58e7e859317bc16444cf898e133a271c4c909c506560178194866300c41984071805a01c2039c02d00e501b6016806c80df00b403740f1806a03c2077c03501dd03ce01a80f281db00d4076408980660222046c0330119022e019808a811f00cc04741ad806e06b219fc039067d139626484e48dd31c9437646c98e621bda00ac70d0029197e386865e8cff1c3433f46b78e1a1b2235ac70d0d6d1ac638c86b08cbb1c6432e463d8e3218f2356c7190d691a5635686948d171ab4345466b8d5a19aa325c6ad0c951b4637486d08d7f) (ReplayFast.packedGroup 6 0xb9c57d505b89f2416c7b2c4f90d390efe36186730a96021c7c582190ace069c7b283bea1cb093c16e8f72a037093c16d901aa027166c35186a10ca61a1c26885d304d13e3e2ab8f8e88af042c22b44558216115238fc5112025000601a8000882b132438f440f80a21052001c35b00050a9e0e282a684df0d5c1374073837601ca201c40f08053d662c68f589fcf04247f3464b8962192a710c4b11c4139c60668e709ffb0df47fe50158b5e40524adc49112b5438e128901a9daf00f476b506581564192835c0a720d541ee08a900c8a43127c2904fa189563e827bfc60b1efd1b9608986e483b3047483b41a183b20682836c10d20f5419e1bb906c80bf04fc02f47118a9e1c427f4c0a11fd13f960538fe49fc702cc7f14fe182223f82386c5a70e193ea62598fa89cfb17bc73e406380c6419a80cc1cf20311b461b586d0a1c316ec81d50df82be05845e350c784b2431a1dec4a90779437625384728337094c157819aa1b71434779411f83ba047a86cc1df0a3d1b9621d80f8892b030404044158b1641c420e84391fed03c60598567092a0f8435b86e4802710542c840038072108c000c0130006000431f80f0a1af00d408286269e533a7c26146b181760f1c79443318216189a004c0310d62189c0048330a1ab02fc855462f81723d220bec62f02f9434e08e900ca1a3299c3048a64a19f177418f50cd823a05fa7b0cf610a29432e2db844e9c6b077c71a50c9818a0fe21d0c0c10741431e12b802aa18b00a40cf50c3878e430605d83f09daf043c76b50bf84a20a247668eaea17b162c2f150bb8c6a18e4045800b01d93fde0288ff6a173152c10a50b78c1a2a0a325ce210c961cec71b50b585c61fba859c16f0c921ce2858c023004e102c0998486a15f0b7416350ad817a42ae032807a9bff182c40f4df997d237fc1da8df8a153150403d83ac851f044414780f4a14f3de418f50a581422c4a851c5390a2942860c181aca13f00c41af8e9ca13b0c8c1ab8330a1370dbc02c504fa09e29e284cc11502fd425e23d8d83060e130284ac55907dd415e0609056a1270f1c05d8096a1230474847c0bd02fd03761e2809681b7037406d508d8b86146a49fc11d127d422e2118452a1130dc41a7508786fa119a842c8a52107228c30488a09e5b3cb404d508180ba028404540f7a01203da83fc2970536164283ec36f069502d603180b500f90e861d0807ca0f7033407b428b85220a2c2c8446b88d605a40a387bea0f31004241475b8eb6016283bc37908cd41d600b8058a0e70e5c03750718b6e16d41a7426f80720c8c35541a184de0682837c2771cb51b5e21b906888af115c36b82aca0db136419c44958bee125281fc1cf207d41ae02e839300e141a608988f4a0cf02d403d493f817a0162319c4bb1c2101ce0398633127d41960f78070a0c700dc21fc625054f1a6c15340d9887e036407b506181aa3b8a04cc0230131417e1e4834aa0bb121c26040038d6a3a74001833e9c6b031c71a505b89a21ba437c5049a092206a82cc0b500c60252036c0351cfd017e054805f00d9415e1d2807c9d9f060c7675055802e011403e50538c861a92413c4fd09fe209a828c10d019a038a1eec3b107b9413e27d84fd14e11a167178684a09b02bc73f504b803e038a41ac52b08e91a06340862490630dcc19c482b905620d427c8830a093207427c881e9e7b3cf411544ad895a221a823c4b3145d1c761da871ca08b01540298518a0871b8c37e82c6a083031c1fb46298c52114a22ac2ab0dae1152356c6ad07b540fe0c3819ca07b0454071503b89ea3d6c27850398232397a81bcb371aae07bc6cb5035816e3d22819c45b1f5940c62e0902f87fe164278bcf17091a39e2816cec30ae51c462648710888b0d242e084448ca3189c32846a78b721a9a0cdc19b05f609f2815c0ab045601b476d867aa0531c14331502783b60692812ce590bc5408e17e85fc8807162c20185df20430ddc19c44298af615d42bc868f0d9a0a14214829f08a2178a80fc5bf203b094c2c8501b83ca3aba3e7c1e50f9d40660c381aea02f163413e50158d3a06ac380869505113d662858f5909e9035e06b811301ee3b8c21882972015404e2898058a0230fbc1fc900f81760f4a06bc0d701b2402a806c0c502fd402e2eb8590a013036406b85909c8f018c05a8e469ce3043407a8e711cda1642803c133060a02527d9c5191f66147a802c26105ad400e002806ea00300b405686189fe30ddc2998ff09fff14bc28d4ffd8a3a3fee02984669ff3031c1fc4ff7809a119a7fac0c107ed0046076801103593fce23385b50b213fc626a833881b7036c2c8465983120682149c27501c50a36149828d0b2118ce32c86329fdf019403e4fed94aa3fae3058a569fd3017404646af80c602d404b4043891a12443fc40139d3a010c31f86af01e2004c19f4fe786ca02c47774fe5814a028c6794fe38162029c5c44fe1851e03ea7efc58d0b1e11227eec1e704291cc61b58730927f060c0ca45218a42126449f4fd984b638a27e2c26305ad24fe49f8a829d0f16e4786493f927e3f4c290847b0916294440f85a91d0e0bc4179898912123aec390872f1f7a3f12743c5a9060a25447de87330c36122c7ec493f8a420c1c24584b5127e0bc41798a831312242475d87210e5e3a1c7edc3031385))) (q (ReplayFast.packedGroup 6 0x3d253ac251058916561928338866b3864745859482f3107419a8178948b049c8574595948a11da134c59504a20a8c0c9901b05b609a435048958956226a152c1231129055615285ff216e14cc0aa417981c201620aac2a50c12208c0aa8a65024e28841c0848f1e263e844514155854a17fc85b8533054a182441185ff216e05548cc91c482ab0a9430484010bfe42dc0bc85a50d421a9434786430c92404c51f85351442208c486806b1146048c45182e10bfe0944161827f02aa38c42a68a7d2316295475c8e2082ab0944161827f093e1204245815502ea058453a50138dfa1cec15286091f52228a7d0cfa108e53ae6075817514eb0a1414f91ac8b9b12ac65b42a58a6214fc152860d103e0b8448442a58c1a0a9429f85310a7a2424530881f143a438c75c91c0854b3d340bcd01305b217fc30491c3216e0bec486882321c61a9430e817914ca47042998a2082f3404c30490d1147e0b648e182fb121a438c3528643104605e470f91910916125c8dd8a2082f3404c30482d923860bec48690e30dfa1cec35286490d421a3c351865310461e943d185ff216e18342d2825114aa472424f86031146155409180eb1c4205e40bb82850a5e0a942e685d30a6629d451084cf23620cbc79851c98802243487186a50c86208c7928481091228842458121237701ac0ab50d185b2182480991c305f6243487186fd0e761a8c0f285ff216e16942f785532376180c868849f1e4a28848a784c70a5e29d28e3c6fd0e761a9430e83fd0946180c2918476a387182430690131506182480991c3238b14d448651c3a0260b0c0f48300a383123c09383812382160c23a51c1824e07942f783812202180423951bf824e444e2479112a0270bfc17e860d05b2094429889091312438c80991bd8a6e29c2809c193202546ee2a984a70c0524063068900a36307948d89198a37346cc18f51b78aaa192a8dacb2319fa04fc6534f699ed21a928d9c04f009a0b028d8c621224946be739831ea35b0c7c8d5c239062146a62e08448a34f0b9c0f18227224907e60f382e100d6089c757862103f146960f391a0a277049c449483584a217b40969187227620d288bc4b9222e456a8d1c279063d46868ce8eaea33f0b8c7c6919d9d6617e2134c68704d13e3e2648f8ea31f0134124434386860ca285bd18f216e2a2a8cdc1ab0edd046e08d817e84d709ac3934fb7880e3eda8ccc2e121c5465e0d586a10d1e0a0a8cac0250265462e20384b523163872367d00901f9139e27386ce9e7f3cfc4fa519389fa3b7673e8edd0d39464609188a2a31f17243078f989f1f06ac7c74f3f8c1227da41ac83505993a6e07584a5024a3a6c79f8470a31b17bc0f2914ea31717041a4844520c2113a8c4ce83043138ce0ea81b48a4f14ac2938e330e1d461e128812d226146163068824a2570b840f2912aa307398c14e5181849e09b2344c68904d91a16342826ca0a7048c712905302ad45fe2a68e309fb3101c7ec517d8e723ef28bdc6b707b545e671786eaa27304b42f78fc722621a8489c8476a2ef155c1bf8704a2970e0c8a551758946223a8b9c4ff14dd45c60968e3d0db545be5108a3f07b22a0a8b6d16d12f5097e73a822284bb097412f516d93120f644bf516ba1fa121a8b4c5bd0b21459e20384b7091145963978662a2c70d242e0903aa2c312c4524515f8c1a207a823c635011d12b682384b10959411e823888ea2bb45748af84b3095628ca8afca67095229028aec8a51126129c443515b8972181a8acc4b71c21455e44384bb111d1a2e345872ca25744ac1654819825a048c40c515589ee0a7c2f247f38b621fca8a9c5b509e145462c685e4a29f0dfc377514d82ca2faa8a5c5570ddd452601f804109e9451e0d6865f0c7d45160d586ec842b05740ad846f0a5608528a1c187036116862a284fd0b42139277bc02700523bda8a0c6fb0d3944fe264854f0ddd097e12f802aa27b14ac164513b8d4211d489cc5270e2922660938898a26f084c74184e4a26b16ec27951339d0a3e2a898c5ef0dba1b8c38a86fd0a520b3238cc12d0e3144be69b8b9902d6306a40bc123025a205a896c023004e04ca895c5850ddd44a667b9127976e057c61d512580d607e2608ccf918ea059c6054b8f971e05ac6084b93982a05ac5c95123971a303c0b58d0ea24303541474b95972a305c0b58d32a1bf437c62a816316bd437e0b0815f17a1341e86f8d07181a05ac5c550dfa1be31240b18b5ca23f2bcc551816b1575447612a82f705ad446e0b18b5a9c5b38b416b511989fe2a4288bc58b091144566548b27027e3402682ccad1a0a04fc5955113870211d2888c0bf0101443e1bb851ea21b2f3c686815f18a544268848cf09d13008c744510b98ea05145725109962604fc64d510780820d1c0155105818242aa881cbbb0772369a771ce6b1dc6113a0a9c48b02a5139e35d84e695272a4c87e8a98a2030e0429686ef0dfa1b7c38b50ff8c3a11ca87ec06500fd43ee0f38251035643e6141821321ef19cc34850f59e6a0b5a086c10d01f513462cb84d0a1e7102c24050f1805601048704f8387063e0c7c54f65a1d24012781c1ab1e063d92877c4c70326078c17387050cc6385a876c4fb0d3943ae1b8834aa167155425980872166180a874c021004a04d2814c22703c640a40fc50e780d6) (q (ReplayFast.packedGroup 6 0x15d64858575010a27cc18589c504a220844ad849f1c2247744504575a3d2185c540808513e605c430e85750af20e042998a1e8af30b8c0f284750af2161c8d0518b82e218748f78472a2ef2084248808513e6049c17282fb0be211a409b8cb51dab150424e4e25a37e208270fc63314792cde0f382c88dff14d47bf469387fa44e233ac4b1147a387c529466da40a185e3058a8882e32cdc54386171efe2a240b883bf861627120b8c08513e645dc4a981e70c2e2cdc5438f7f1512389416c866d15021bfc34986750d4a084c53d85bb1d1a127c45091d514c6476425b8a3d14a6021c1df8f8b0b6203ac3238225050a3b540b842138a961a740d58563042545de30b8b37150e3dfc3954e25966e2a1c30b8f7f151238947e6c30d12a5389633686a5010a0b144f94b37904219a4352808513e6389429f8b37121646644e24e2590421a9404289f3131643944504b37810a27cc17e8253055e14fc29e827d12163f3450f466d810a27cc12889c50cda0c2c544466d8b02185c54087390a8e180c7bf849f150e19b428b8a629527165c3d0c48d0bf11cae1868a888c2f14d448586170d4a02144f9830d10422a2471288a08c2f1a9404289f312a6185c4e28e7d1142048c41046178e721a9404289f306162a242aa861714c619b42ba8e3a8cdb16048f786028c2f02144f9830b1512155439c86a50e5614d448586170af616042988603150e127c17187030bf2048424584848aeb02144f98127104107de53a81ab1d0a084a042d1ed03ee19b47a181f70cda0c0c4e2898b049a0c144a9808514f606ac80281b70b5615548f9890b03c61e8434782890aea228439b867304321bb40b28a81152632423d0c30512a615543d04a938a620ba454347a18e6a15d23cfc1e1058102160fb866d010a3d0c4c54681a03206bc0e9827c8a03076c0cf408583ee19b418289530aaa15d439b865323e6242c59b8a731f2213dc04284f30b1a0b5a042cb3714e6166c8f9890b03ee19b418289530aaa15d439b86530326134c7c883630606271412687350d1e19cc45084df0b5640143d0879f034e06bc54986ed05120a0c0dc80850a02040c3404b378a5e47c48fd4a93860a254c2aa91f31216078c0d382190ce61cdc2ba466d860a2a4c390872f0cda47b2549c2f113160bd4543882103ee47cc48591f51d76287c2488e9f14c519b64a985550aeb07dc18188a1138a3ea471b8a3d096212ac5298e1d14c507de41091f312160c1c54481f700d62a4c50f41f7a3e615d45318131025e0b4459b818f06060c1480c8307151217ac0fb866d152714cc8ff8a808cdb242c4a981e3138a20840908a1f21fa2a4c70b8b092412198c0d58b2322ee29ec1408a3d1586462c74841f7a3e6242c182895303c60c1c5448303138a16ac59b818f0aea298c41088a105da48045438a1f0a6201ac540822703ee198c397866d23ce3ea437684b1147a06ac529918b14f52cde16a82d10aea298c410812f026247cc4859203143e43f40358303060a271459b82e71316481c13e4b37938a22849048b231f462b0c59b80eb05023de45298b09206206d2904c28f06362cda903c57514c604bc14791f31216208450f806b21fa0b44098830506362cdc1768f4d150d2cde4508ae9158603ac0b0815f14a62cdc55684b50139480e90192058a662a02901c307151247fe30591fea4030bb48ffc53d150d45f65de815f188115d68f691ef0ae918f629e8a1e8aeb20840908575150e14f450f848f070211cc30e87390a622a042a383030c7a180a2bad1f312160bb424885230e4217e42bc857508e20c1430e917d12a5148e36c872f08e611c4291857f8afe180a8fed0e9034543761c190dca3f714dc54351f98a5e2a028fbc53b14e547d62498f52a3e714d429f8a8723e33dfc8f651ef895622828f6c307151147ae29f8a86a3d3124441051e7860a3ef44a9463d8b56271230bc1e51d5e0b8c2988a86832b0c2c4e74007838608ac33e86570c4e001c0ca432f806e18f20f5c5ef03d50cb6197832d0c2d452e1fe812d08ed3c7e09184931e3d07ae254812d0706452c35186df1f8e161c23b4185838607ac0c281948597048c16551e585e20c428f1c3050fc10f7e08480b107bd478606781329aef36545e7820f1aed477e0f18706a297079c8a551dd894a294a898d13108ed476e24882e51c7d4646172919089cf139c21648af89f222ba8eac307061a0c2c4f9895323aa27128ecd15b14c5475e0758644a3ab04b473e51d3897212228e8c0b701293d3e2518f4e951f13f427c8a8ea39f14342b9426d8d0e09b28e6c36f069d472e25c8480a393019c099503f8656107209ec067027904e61ff81389d9f0084012813a8cbb13041e543c18d860f0231ec1bb1d9d004631e865d002107fe0ff903ea38b03ec07a85b72011470e08a8e5ea38343f416b51bb803e46c602680e28de30b9c37851ad81662c72373c6e70d4506861c086ee831306240d05063805e418a8cbc04f0a3d1bc67c881930de146468ce8f8491af0b7417088d6a31309448cb8a74a2670de41f847cf83ce44cc505471583ce1f3a294c6dd0dc61c5437e8529059543460f3913314e942be0eb831ea02709440ac82cc8c43188470b4fcd83ca0b847e64f7384a23dca75cc1ab231243b2735c61f043138c62de8591089e39ac710c1132012) (ReplayFast.packedGroup 6 0x1656020803b1a522e5c1da8d228037130c3d485950f52011c022801b0092012c3c88789088635643d3853f204614dc5d08763033e1ddc76881931ab935663058ee90a661e725d0c047008a010400d803b0092012c29f90230a6e1d8c0cf87771da2064c6ac83b51741110e020803b1bf50a364278847067a212207dc4371f01036608880d9051a03d407d844320112d061ac8365168148661299214a42f0fdc29983f0a42b17148174a6d9d26119a516c15901dd285650a883b14da123c5164a15942a124c2468814a42700b405686248c470d7c01880b1020e188a908c02d01421862907c06508f604d2778c3ff0b6e3bc2906c255206101ce6c78d411ac607cc039520b9516124c4124f418b6e3d020fac1e3044e07d2904c2db049e064c2cd826d0e4d0bde17b827c956b02940558ab482fb04140818dca80bf04fc0be805ea40f024c034520587b2276a901c4f709f2177c2da89ee823f016408f81df0bc133fe6808b8b076a33fa50ac7ff09222852900c03107260d7c3554aa19572057c55051ff8b320b7c8d251fb8632082a8fcc4a50d2547de1fe8834a3e7183c04251f1a27210a435051ef87fa11d27dcc30b058107de0f381f68e4b166c7dc43b983261c94717901a87630ee45ea8bd707622f4a880c5ed2201188617081930c42406a7edc25103f1366e1ca8d9a871f0ba42638193071e384c7ed8ebb0e52199c8f786ee9fb70e2c1cb8fdb0a590e3e17486eb0dea1acc382866b0e4e07ec1c78ebaa3df0e340fd51ed857617828f5c1a71dfd47a62da85050bbd382e2ea85d31c153cae01a8f2aa3cf0d2428d4edf898e3b7a2c4c3fd0b123e1a6a4c1f11a9147760b48165183147665cb816716ad410e0968787a08611c23a5c0eb08511d260918952889f0d3422745958b2a12ac25987868b2b1d24253874a86d70dac2ca409981760db41e28099069908ae107822aa3af15941b38f30a097013c029904b00f537a6208859087730ee46f683b51bd10ee61dc83b71bc90b362d582510599451e191833e81db451c07651d58baa0212369c36507b61b4c229465186b619428e3c4230c5146360f08e66a057174c0424a43863617824eec60b138d03c61ca80f0930306f40f8820f205523e652188f905c62772198c35b066125b617185f8919b25b44c082e31199462e2ac851891eb0454847410f821e23d28c4c98b089545e62e88084a0ef046483b5177829e43de2fb88228cbf182441140438086208c2478a208557040c14090f70556197c34c5149874a125289ec8fd00d6283287dc21f0c5d43de0df82810359226627d80849033183c45947cd903222643e650b783ca4682309c6b90c25280e0ea81b2907f20fc17582dd140520fe41f82df0fed426e15d8ec4a07f16bc2a890fa9fb719ac0fd4fcd9f2245e480d4fc983aa06c2707c3831c1d193e17d831e8553193c1544fa386fa3eca7ccc5f11d893db6245903e9ed7075c0cf483d907a183c41f4ec5a16e0212714c3791d8909ae13585f884bb09747144f6987ea04da6fdce0317d60ed46fd4ee381d630b2751c407090129ee2de840714f53896020803b1d45387e2dd914895130dbc1bc83ca950f14148a94a7383a606ba531ca63093e145c5414a6393e23f245398a6294f700f4020844e94e72a1424f8a731fb6101c13f8f9908b6262c2244a738b6e3dfa531cfc9150a2944258889e94a716347714a458d3a27ba51ec47b0981287e7de8e1b1c7527ce1c786ee938b14d4040498b819a3e8a1a1c04121350cce199834292a70b840358f690dfd242e0e4904c91433aac87b8218904309448eb4645810e1912395c24f14891bfe1708f6c8cdb44f471f452587023daa0fbc55103ed11de17685f8859b128c1fe91c7066a0b3439981718a4a180a042c171150e14f450f8171150e11dc531866d121602144c5849920450216410808513e60b840f28171150e406c35186671c2e064c29b8a728cdb05c48f543bf86da0d3a0cdc401091105c60b889c5147a05c44e2830b010a27cc450882102460b9459b86fd0e5a19b40b889c5077e242c410808513e60b9424991f50bf2262c2cb819b14e505c61df890b010a27cc41088a102460b947b986fd0e5a1bfc4a98171091617e42cb91f68dff1cac1df86ff12150efe450808513e6208409182e50e061bf439683bf15123dfc2998a1f092617e42cb852f14e528f618489528ceb16a425886028cdb19b450f43bf810a27cc41088a102461c0c37e872d0d46199c0f282e5077e287c24991250bf2165c539830d12a6089c8fc43bf88ee298c24b8fcd010a27cc410812302e20efa31ec0eb217d05c604289f303ce11dc53181710c9239f435186fd0ce61cec33a8a890c7a28f40438557043206ac53d8e8d093e12dc0b980eb14a519d623b8a630aaa3ea433a8e369503169c301463da396162c8ec45758b5e462223bc575150e208431e838108ee2a2404289f3024e123c8c544778aea2a1c04289f302e2187429e8a1f08ee389452944779c3e15d4543853d143e0e0429b8a73098e02144f9853f121607942988a8102e218742a4918d0d46228409684a908ee161c1664e2587fa3892707c4a908e5185e26386ee8af3079c7c58e851c1d15d68f488a1010a27cc2ba917713160b7c127812d0af21c8471782c68af302144f9857522ee262c16f85990bf1)))) (q (q (ReplayFast.packedGroup 6 0x194099428d851a476a1ddc4b101d61b1c1d843b7817e09221d9c33d095e2f721d8c4b11c6d0cc601782df23010cbe017875d0eca1d7c2cd824f0d1200bc018859b09a50aa68b28602851b3bb401780310b2e134a137c4b91c2906462d6833d0a9e12841c183fd0d820eea0c2c04314c905be08291c6821f15547a740f181e2043c6d583931b39043e1cb8d9a81e32c7458c83911629029e1c98aca80e7153432540718b1a178a003c31b063a0c5c0ba8121019e3c44003813306060c1418382d5206a09f480c8eff00e241ec2b9850d014e01cc44340a78a6a0f342808029211101ce49d8a2f136646dc5204071819e001c099830506060c5c18d82d504fa0c1c7268135022a0c74133908f203240d4788810f0b9241ec2b98071007201cc0788359076a2d6c5d68aa91746029c0df82ad0d36484a078c0390b92361c61c8d6516322ed480581bf02060a0401680a11b520d6c73b40739dfe0ebc28883510ab201cc078818502de02940558ab0830b06f40e48d6c82df15640b78b271b6e00b40f8900b045e371433e835b21ad05be01c85110a1a0ebc2e4855902060ab434c869b0cfe08bc0f48501005213147928339076200c41ab862481e3310c5638c4f039200b405581f1201608bc63183310cf901ce01c85c901660d641da8073030a05bc5ae8a9f01e2402c0858b66830b06f40e48ba482df029c01c85c901e22a9c555900b05022acc211845481e300b40f88e7e814f0414081900b178501ce5af8bbd155a2e9c0e48103005a3b62038d0191dfe0ebc788907b0ae614441a89035021e17242ac807301e2029c0598071189a2cbc6b88db5201600d4016828102061c8c6eb40a79baa03c45ed8c5d014a2cfc6df81f1020629641174071875e3bfc2e4855907aa02cc2b9851106a2029c1db807118c22b14613847b041e317c0a887e080e303c401980b300e22c94585900b02060a041078b410ed23cc2038c1f100e103c60de81c91ad501c602e802d006602cc117867d0cf63b6c03883d721ae39fc80581031b81029e5d48bbf155e2d8c0de828103e20aa2039ceff1e22043c83d857301e214440398351014e2eca078c5731b4214441a840739dfe17241ea85730a220d446c28d63186e2c5c80581bf006e0a04081802d0e46368a003c31b1e22043c08a8531063a0c5c2e482670ab205d409080230042005c02d806700ca14bc29a853323fe3efc80b8fa50bc210447638417083241ec28985050e3e42247b481b3013e0f3424f84c5044617fc0c8800701e205bc6d28da1162e05441ca807282df05bc60e8aa9076a2c620b7c26f11f22d6c5db8bad15522ec44728ba281e31f9434b8359076a0ecc55e828d02de191c1978185173e05440784185838608bc33e867b0d06195c76d86b90dee06148328611099639b2197caa715562a7c5528103065d2af60f881ed15491a5e55e869703e207b457f4abd9b862c942fb815110451a5e0e4822f0cfa1a0c34b86b9055a184408185f718bd1f963ea88f91bca36fc6fa8d7b167e31741cb815105021f9247cc26f16ca2f045ce8bab17aa040c1ab832e8fab07c40f68b0084df0a3404388c2800f1f54137802d11f2313c6ea8db71ae62f2c6e88d530206083c1ab81ef000d23e601688f9189a373c6a88d711b6a2f24081835f03de083c00348f986b20ed45af8bbd17362e9c08181ef065d1f566c88d8f076a2eba0c8c09f032223dc3ea8d6113651f56137802d03de354c6a68d51183e0724081871a84df2b0c5988b2316122bec597810306b20a047814191813e23e43ea819103e207b457c8abd160a2bf457f8b010392040c018826e8323027c60e8ac115ee2c5c58c8e41163a2c54081802f032209be1c8826e983b07cc6a18d3d1a72351c6a08c1d1a7e23960df8395020607fa3eac8e511f60b943ea51ffa0f6477e29785010ae5476e2cb85f88e27131c2cd824d0e253ade1bc8eb6a29f0ffc73843df86ca0f7a814c12723b53ae62a88eb894db152c814411d823a29b202fc0a900bd08ae052822a8c430794310438f8bd20e3a8a3c24f23fd0cc601c8330855706fc155512b8bd2477a529c58f14a50cbe017832e9e9f16a47a746f18b361bc274dc5b11d353e1e2528f8681bb02ec06e50a186ae451a17bc25505ed10260dd90a08667102419950cb89720f4a694c3ff1a5129ee25b8a7aa0c7045c08c85e69f0717b47c150538bde44aa781c1c320c53ba617090529d370ff474d4ed18a8a3c0a736c5e9229d000e082800283ff00c4137406f84f607fa002c393001218c40378005001e48026fdc20121a935764b982e70fe135660918b3697cf182c3d347959cda37a23a8ccd317ce059463544cd82b62da200dc01b007601041e644438c1a021200dc01b0f5100761c98d188037006c3c48443098a101c3a8801d0f2a34a426680849a53010401e845b1a4716dc22544cd8c1214dc3d3401d803a012c26683391ece116c042860d0f3a18245f1c5310f4d1d4620387890aa61d442598047008a010401e8049009614e47688be3089617142db85c10ef202143cb81551c6e1cdc35d90ed0efa0c143b74be388b614cc042860d0f392e5e5f0815f18c9110e3a884b3008e01142218b9702fe16525cbc4b300762e5c5f18f250f0a0e5482a8ab69743010401e840721952e5e020803d02be1e4663083b518cd) (q (ReplayFast.packedGroup 6 0x239c419c0e70a8e3d3a213c53d01da406c0c98f9121ce109a3f5c0fd0a6e14fc8fe442789ee3bcc29b853110161fbc82487e907fa039c2d584268fab23fc52f8811032647f487343b985b60ee23b2c909103e28ac873471381ce04da2a4c7d50ec915162a585490a8a24f21a0c5b706920d047a2465d826e039c280c50122c2224a280c4ab22e9132e81b84cb03da07cc58f44cb9a922c1a155c2ab01fa396a25ec95107b224ea1bdc31904450aae29885370bce178c2da90451cbe03f629b85fd0a7e0aec24c84cb202e105c2f3850121d20aec2fe84cb082e179c2da85370a62405c0ed85191d260be415d85fd0996105c2f385b50a6e14c480b81db0a320dec29f853d0a023c440149089030216e406f80fd1cc616cc2ce84990b920c7c3bd820d0cba087c25e875d055620cc3ba87eb098e21144328a110e262202432c3d9147228cc52088f70a9a1ae2422ca791212227c8bf8a849067207c400c7f907b220123f5c89b14be1c4c4f6470f84a2079438747e5898e1ae23e9c3d911ed1e8e2da85188f0724144c882e710511dee0288057049104e62db81388eeb27c43b6d20513a51da63b485670ac633423b4cc9d0ac232923b2cd5303de2cc23b0c1ef16651c1e2b18dac8557372463382ab1afd1bb62a386b985c21c1a243c031005e00b457e40ed81da1ccc243853f1c32406c3b087d2890f03b439b86530dda09343b4848713321d9477944878ca614c418183050a6e26b448d89a90d72121c4d547698a7e238c18188da8ddb14fc37688f08ecb13dc7c8853713a91bb63768a1b01da1bb43b287370ca6121c3b447658e6a1a3c29889d7144e0c0c4d687650b6e0c1450788831f3a24da3b2c537144a1cbc79b82e70ff91bb607687350d1e1cdc32985310b6a14dc37689d7144a039c1818f91135a13dc2f084f3053e069c14146ed943216d407687350d1e1cdc33986531f2213dc77985e1053e13cc0d386ed0eca269c141c5ab05051d9607389d9061a249a076c0ed01ce1d942988a1d13a6288c12782db20360c3471789330eda089c1858a1b03ee269a076c7650a621dd412782db20361a8c3508e2f0d761a3c50e85470eda286c16480ed0b6e283433a888081db127c2988a1d0a8e093c28b849f0b4e28442518a0d1f8203b44d3476d8b6a1db23bac531143a274c2a382f50bfa0c0c4d385ab0c06126450884ab11011db679b87698a6e28623b2c53f11e11d8687288448ebf23b4479871111dd1d767738ee48e63009c0148264894f129c47b47238b5638aa389c12d19061c26602815f17051c1e0f291008e0b2664126896a8d8f0c4c78846c19f223bd470b43fb8fb21ccc74585ed120a14f447883fb11ce0c0c46e85ab0d82444c389812105f22342360c08507fa23f42db86651e223e94222c2bf1e650fee1c08085024e46fc86e870908e60fec47b88fd093e3d043328f11088a234c778469b85ca239a34bc1ab0aa2079c1288f1b0e1d1a2e04e809b00421a0e02781ae8d030ac42f0448789f23e42196c4010932121a073c30301ce0c1c4e440e7860e039c345898e81cf1a0c12a90230a7a14fc17c853105ea14dc1838f6523821a5c0dd88a514ee2094511827f060a09547b28681121e01ac07341bb833e0ae485740e784fa448418c80df083604d402d806701ce2a144ab890f044e03a6560815f1551039e5518ae315ca2aec5758ae1006602940c181bb01d2039c018832c8d2f3de418d819f04f91a2e29b8683060e299c34b83030a7a14fc29883070bda1a2c47089d113620e0418289250a9643bc3f5468b8a7e0c1c487868b05ea17b434b859b098e14f429f853104ce1a0c1838193060a3d940d18a850d8220043f0838103c6152c82d87050e0e20cc375869a8d83288c17385ed0702439c03590fd14da1a2443246b38d6606ba34dcf910cde16d434d46b98b6a194c3398f910d371a6c7c946b383a607542f0469b834e1bb2345c53f0d161a5e1838a768d171a6c34b83070a62021412682a3150a1a2c412469b860e0c0c4e44697860e243a345c4ff0de11a2609282e719111a0e17a8f4c8cfb01547ba466987d202441e6466588b6021231bc01104fa095c0d744e3820a0d6c84543e18ace02cc1f040ed82723bc422d80e506760a148aa84e2811322fc476808710890046129827c801b072c8eb400b837a004431b808900160034076465783ae09f2323c5ab0b6e116c78883ff1e820a7c27b828501ca1052308c5b50a0617822a7c36d078a43020b8c12702e114364ac8e991395132e20b8fa4858f16d42848f0482e31ce435282c70b0e05c2213c5b5084d0e6e299849c8593153454041718f0e0b242c081708663073c8a1432f89d6390a165c731079906862f681a0833b038c012819c83f73a3c19441f5865e0b640fd82f305e21e8c14681f50f2614bc3cc41f5805e1dd43b08ebb0e52199c0fa83050ed907ee1988541065e0b643d1876103f607943bd41fb805a00bc0fd86630cce38bc39482cb0bf10cc619782d906620bec3c187a30ec21dec016802f099600b401886630cd2199c71786bf0e520e6c2fc852b059715ec3bd874105961d32198c32f0f061e8c3ba877b0e8216648fa868b06610cbe16c802d005e14fc17e82f50a6e0cbc3bd81e503f6199435980310eea384c3c944cb83ca07ea250c5b30bc5115606083f287af) (ReplayFast.packedGroup 6 0x22a612b8259218e441c1944895850210fa26ac4d50a8512f62ac84bd1265220e0528b9090fb2df4438c15f17fd21960198b6290bf02940558aa282df00d40b7484582c6057c638483382be2b32417c159188520b606083f89053159c5a5480f8ab23b123f8c0310d551fae577814518fd1f965798c83028a343a3eac2750b2107063ea81c1039606f46b741c18faa357c0e08d8c8fab06fc0e681c91ad11f0e1d1867c8f0708740e881ae8ecb16a41dd473b84c6294a391c5c108951c661c087188e2b2e3463c8165181d002e107800a8ceb1c4c33a815902ba2daa389c7130cea4762389cb6f17de05ac64145759472276c49d8575136500161af8004878306ac257833d07811bd62c691ec8b87170c80e42cd825a0b32238c3fd094a11c2379c0ed01091a46200849923950f0604385571d562284348852b07811bb601d8e288dc3087c39f46df86e63fe236ec4d9218a419a360d14f20d9075680c81d50c6d1afe4e186898546021233ac15b23b91976029918e8b032dcc63a815f17e9100e8728e1b0ce90aae01082aa87f701ac5828b0107222bf207ec18b036503b607e82fd01da12641968e5b0806179c1fd8f668807119472f43b991ba03ac47e42a990d221cc4268fcd113503960728f0902b2057c5c040ed81da16cc07e82fd06263b4c79940ed81fa0bd409b83b90982109c076850101fa0bf48288c0481db0ee42138581055214f407684c101fa0bd409b85310a7e14041898317195e320c201865d0cd71fa43e080eb1015197654d865d1706057c44f889310e61bb4426465d9f86088456e8c9500d60a0446e4617824e21da2e6c7cd10f916062dc80fd05fa278c2328f328aff015c1fc450d80aa038a201c53d0afe288a154c53d01da15fc07e82fd05ea14c429f840312521fbc4b8899d13e2239c2a582a8880714f4076857f01fa0bf416c853f0806143446e87d911fe1c8c461450d81fa0b640f28eaf0dfa1cec28687e11d321fa2286c0fd05b2079475786fd0e761a8c33382fd0a6214fc70b8537145614340fc81931231143628681f9129915fe07e82fd05ea14fc29b8a77131e27dc4128621121d157e01280e282e3093c0b844038b020b6412782510fc6245c4b48e2b12c50fee07e853d0a6e408417a802705fa14c4201855f07f616d482280e28abf10644f140ed81fa0bf4076455b81720162280c4a70f8244ec43944a7894e1fbc09289e6894f048c0968810884f14044528a57094a299a1fdcef720410ee636380fc8557007c13241a18dbe1b8c35e86670dfa0e64892855f20a505c6126899c82af00fc0ea805881fb17f424c81570a6e297c0b8865d0326055c21382ab01fa17f429881a105ce18841dc89e90ab6129c29586c087730b5c2c682630683105c81241a182ae20420b8c1570a7e23fa0abc53f02ae039c0b881a1095621320d0c53f0a62055c073830502e2068c18181a08347151c2aa88c4834314fc0d086030b5623720d0c5fd091614dc298853f0b920fea0b8c171098e0aac0ab853f01fa14dc80281a3060a039c213865d0bfa122c0c983b906821a243f083810aaa078c0d086df0e6e15fc237434182ae109c0b883050682039a1dcc15701ce12ac0b88305084e0d061c085ed0cba21743e0855521dd05c60ab82ab0606039c32e842701fa17f424585370a6214fc4828171112a039c2a3830506821f0c42f88710553469c2d582a88683039c2a38305070217b440d82e700d6049454c847314da18747cd892082e31e0c41488a9024a14842e64157884e0aac07e85370a6205c41a083b902ae27f44fc830d125621d41c085ed0fe235740358125153229b20abc3b9068205c421383810cba17f4245853705b6406c352861d0c86185c035812702ad185e4168e15093e1f0c096847287730d040b885ed0cba109c30b824f203618841dc86a10b3a16cc2db8edf07fa203a30bc171084e0e0432e84270a62185a1a0c1710682197421385370a6227b41c086178fde27c42adc06b05ce064c2fe848b094e3e4437986f50d7e19ac1cc856703f9129e2fe841724050d0632e84270bfa122c29b8531049e0b6c0f2901b0d461af43338341098e18847e683b91e2a06842da855b0a9a20ba1a0c1e50702206c03591250732159c53841718bfa122c32e84270702185c36e834102e2128e29f87d882e3049c16e90ff02e10d06251849f0a7e14dc29884a711fa3bc422d83411e211b7629f88e68c2f14fc4738427070219742fe848b0a6214fc127861712260c3470a88c5093e21447e3812d1e95185e29f890f0a7e109c1c0865d061a385424f86170a96230a30bc53f0a6e24142fe848b0c2e11cc093812d0f61185e2f686df0dc6185c37e872b0e29197607e853f11a203f44c2842701fa14dc298865d13121b741c085ed130e263c3f18971098e0c3403582e114da246236ec547130e1f8c3f289708cbb109c07e85370a62039c181830513120e042f68547130e259448c8869098e078c25586e0857b069481382bd0bcd109e07e853d01db03b44bd42ab884e0aac09080fd0bfa122c298865d13121c4c2a38f4f08b6260a32ec42701fa2612213c4270556116c32e44278fd60aac29f85fd0a7a43f409080fd091614dc29880ed08b61f541c084730dbe1b7437186530d9a1bf43b288452036109c4f68833149d21163ec88fd0e56))) (q (ReplayFast.packedGroup 6 0x156429d8463082216cc08c85910cb2294c1058ebf1c3e3af257bc76d03ce12f232cc27503b6196254dc5b30a76178483784110b2206248fd4a8d86d60f324d5c9ab1871241e0a68a808e33079c38c486d85f63ce2433c65d063d0b4e03282d3026521062d98a4287cb26cc043891e868b21b442082e310cd07ee29e8912816b41dc20c83ac80f70ee446e88c3202a241a03bc0b51d3e12fc03b811920ee106420b8433079a391c1d640778c0a02d474f84bf0ab201dc1e183c707ca0e9c20c846508c614e47998b0b01a637a403485e104ae07ec0ab80491f4501de20884170832119423183ad00ee14e40318f331616034c6f4901f079a178412b80411cca01ec58382230689217e42e82271099142e057885e80f7013c2858b0100f50d16728851900ea0d14878488393ea049c532400f9106003a47bc1c51a7121c615d827c8f6f1edc47b815b10e123de5be815916c921fe43f88f6910b364407885f71109297e5cc8c8502ca306a4d8cbaf193605946194897a3e6271a43fc56302ca31a2416c30d049102d620b80b48ab7313c5e581651961133643f849310fe123c44b40b59c4e133457b85fd15d62bdc2fe84cd023a010c52f8ff70ab21efc51580b500fa02040118021061a0c2c25f81af079a14ec8e689b12269133657b85fd08c611944168e270b66010c54684cd06161f0418c8f8101ca156c2f044cd861a2bdc18f85dd05763f841838a8116261332546c31d00860c2c0bf8fd5018a02dc3e0887d0ace3334632816517c121f65db8c3b02ca3282416c46508c616cc57b85fd151a20b45158e27030920b62ac882d10fa433c58a4a8d88ca2bdc2fe8e2715ee010c0bf831d018a02f454d856715192c5e57681511a112c5646d876902862a02589d0c301c928ae5198a2b1a19002e0058daa96173ccc1388de8960f02fc08f4b01804647323dac8db0ed205643da88f98ace23e23dac8db1256158c3da488d80862a02445c88d0c1e222a57fcafb15be053466d4afb827e050c5a948f3829a2b5a414c8f30ac620a257bc60514a5010e0c280429357158c63447c5861a26aa3dfc3790cfa119a3dec7d312251eee3e4860f0f950f663dd83d90f7e1ef40c887c495d747cc4114a8195ee2baa4d4cf0b1352056c0ac8b6090fb02fc82a811e8fa7160457d87d3150221f257bc56715ed2bf61bc83f88f6b1ed43b44afb8ace160257ccbb50ac62f9257bc5611b612bae6d585631c092a060ad81590ace2d923e9c5670f6d16062c087d302b605645ad47d397120594605475f8fa61d7a3dbcc131722059463e47b582b231a23d9c3fd208513363d987b70f96451c3da40e5950203942668f0895c7142c02c48db9c9e236a570ccd902b231ba544cec713ad28961e7809500462a248e68a2495ab2b54552cae1029e2a92570cae502a233da56acd9519e205345894ac58802472a55ec1ef19c52ace1ca8ac2951b2c746ca8145194121164228a8d16d92ac68798e88801731946e38d7d17c2040c0054a5984aa4702519ca3314b22cd409f8cb4955f05240a88ace946705040a78a3290ff2214248887e9557053c0a68b308f73238441543d98f760f643dc4aa99d4a07ea553cd271bb6052c5a34aa582962c72021c04310212a6e0c28ccd1bb605145a34a1188f612720c2c185092612445084a99983634dc0b38c84910f22041ec888680170a040054a8f951223ba01cc03500712a360b08bec9503039460146ab8d5605840ac8ca294bf015c7fd4a59829a050c56a4a539bd209cc4eb455b83be156a519c14b15b528ae57881451901289e3f1882305be1fba512d011079501e61eb8e2680ef01dc03c90a8941f0a4c10549fd9a122bb40a88d268527046406982931bd120ae41589fd1672053c5a949fd829605346f1482b95ea34440a88d34904f1564413882a93b30dbc1a849d782323cca235c71309fe2bd469a8b991a6e11ac64248f7993a23dc5da4327864e3bda4e8c84305be214a0fdc1fb0055272e8818db291572a3c88c8a8c852b22ac14a40099a2a349c5768d011826002468081c519c521960808107189500e601c886493630df428f8f6100a610ca4d6c1b9036a0702477c34f079500260818397001122ae05788ee852b23bc05980ab15d909960c5829504c9229e453815902ba31c2453cc0702c2337227fc4ff115613f4453443386de10ca457c881135a224a27fc4ff115d26b624688a2869b3bdc1a649ab8ef61974233493d806a24f24d4cb7902be2fea4c8c16316a900de01a803691cb31740ac8cc2910702bc472400f801e2392355cbf502ba30f2318cc4902ba2fda313c1c303923382007c0b31105002600489910062189c318839720e6003c35549918c62400a4b4c9691b3e0d5c6d3496986c60d746cc4963838a07346a54959a42218d47f44037807200dc613493d806e00cc5ac493780662da2495ccf3193a056461c4927986a0e4c61c4925a3e62552490c37706d63eca48bc633101d244e8f988a291c3238404240e981d22b922adc03b0ab523e62b08c3e91ef059461c48f39642158458c48ef91de02a40588b1891df2b940568cf2918b23145c480a115c91a062dc868091db057c0b08bb891cb3f947f18bb491c313f48b948db99e6158467d48d39712302c0b58cf8918b02a40518aa8917f23fc42688dd121e239c47883811f41) (q (ReplayFast.packedGroup 6 0x57c63b426993ee263c48789c904d229da42dc8a30c12229242cc85919ee02ac5784859815e02a458e485786f2430a429c37d06f215ca427c155138d08ee01d804107a108d611a823b00b1212e091882290930e048144697810e1a5a422d1db1209209e70d8fbc8f7f00848ca444f89e6113a0e3c315038d1db6520860b147d1c4e5ca876d18de057c5f54709924e2b0233ac67516f6057c5fe467582b605645b141f98cea1c4c38481611321073665d815918ad071e20b81f88383071c0e681c11cea34f23afc8f9135510de06587be83f3116c0fc8437101e16f452944378ab214dc28a85c114a50b4e41387c083f310dc422909108b60b4c2de843b010a391c30681f9114910de21a82d388b6211484883ff08b21d7c16984368ebf15640608ff50ebe245a422c317108a2a0441488db029a211c22d843715d60bd428b8136908b1564423884508b638444074845908a10e45294847886a294a21bcb15086e1f02422c53d07de403c57e47b595da2af4679443791b61da43da815d086e143a413c82509562042002c0ad0009200686f912287e73dec1f94675824219d239dc25b0e751f1603391e08f7f0404516422b837a08aa3ddc1c912c51b760ed86dc8167155c7c1400d81660032135c59904d51ee64ee89c88edb05840b18b6885a7164406d82d28d4f1a9c8e2475f8a7a0bfc0404707804601fa373c9550c16255a357c933091e251a355c0c507ed189e510860b144513866308c7109c230b22b2cbd906ba2f4a2a2cbe70f51143e73d87071c0d142e30588a489bb20943058822899b389c2604395872a380c5a883931be512f63138cdf038a33ba1eace4708a90e5e1ea8ccc872b0e5459e839116910e561ca83971bd9115622a84bd0286053456e44bd9906051c5794149897a0524641814f19b105260a081491a6512f66878cb702863782235c1070202311a22acb5119b204fc69943f3a03206dc12b827c87b32a9c5558b1687ab32842b28cda85970b54188401d803a2bc2114ce9f07dd07fe170885283f70b2c1d6413b872e04ea0eccb85041e325a0cec19d15c205740b08c02833b320460b81671a6502d65678abb02ce2bca03bc0bb1e9100260048077061a02d470a905920ee0f3a05ac4170012385405a8077001238542ac850a832305345504077a0da06442ac80091d1a1aac03b85dd0dc21f1429d853f0979064618e80768113033c7e740778322156435580091d1a428c04480770d5e41b40fc81fa8323002420b86ab00ee3fdc74685591fde02047fe90790a7e22341bc84548113424403bc41708321aac0048e8d13b211442ac906d061a01dc1c290a30a7a3c9429c83ad07aa076478c830700f604dc235854503f2222c373850f09fe272c189822915f6219466481ff198101de004830d20da105c3558e8d023211442ac8089204614fc29b85fd0a2e397c0718515003e027418b807708d60f540fc83d909fe064457d8ca48113002420b84190d563a3408c85590eda0de40ec808907e63ff4027906d1d1a06743af90790999067629d84dd0f72468c0ce44cd88d615140fc84cd09fe2bec66d47b98a76137413d819c8edb0024186906d0d563a342ac876d1ffa3fdc04d81f912251db600486ab1d1a15647fe8009061a3f4420b845100ef41b474680770ebf0c1c7b4407790522a0483c8769028e01da373c82b0ac62b52044c37901111b5e17181f68d57002470a465985760c7a0c8c191044e143a2eec37d1c4515a60cd849c8a173a343df830d0a15143e28788568323212442788470322212a2b0c9f505ba26322a2c82702da1eea287c85b10c2064442c450b9fee289225ed1f3122622ac0b641f980f2158c0b6c845225d01de03b83d8827b229c54c40778ed201dc43f8af88277367c2b38dee811302ec1f9407980f2234a03dc50b118901e6476911b187901de2b085671cf630fc0b58bba80171aac608400980ee046406780090016038c20880791fee150485540798b663b1c1eb400b8012105c05a80770b6610442c882d5001612e409b400b882e002420c83ad0ab2118c82085b314a641ec08c8b0b063d002603b800900163fdc7f7400b8c0a002408e811908ce3d8c8438419082e294c14985fd09ba1ee4575400980ee105c06781190b66002403280e321fa2c2c14982f700f204ea004c5b300ee033c20880090b22002c25c82d50279002e03b800900ce033c79a830f026500262d9800b0ab2196400485428017105c52985fc801301dc58085dd09ee19642318411083216cc20b80cf02321b5c090849f0ab2140c28785370b22294c12582d509ae2a6c80e8133225a04dc07e9075239a12e404f83ef0016089418e807b011200245839177172d00264fe8008811301dc0908417160213dc28185370b66294c32c84110b22092c16a8a9b026e12e424f86d70832177426b901d0a1e03f42318119019e04cc83a800b044a01ec400830d0eda12f457b8e3b0d4619cc35d8f8b0ebe07e4503407b910e0c342a2885d10e615a43738e3a801715641f7809f044603240ba800b0112159c2a4807a811315641f780f102da2ed46a18b191b2207cc044416d8eda12f457b8e3b0d461a9433986491f1605b44d180eb1409002e2ac83ef110e002c42f8884960f2f2c0af8c4e8013344c0044b018b66178415d8a9ba07201da32cc0771536) (ReplayFast.packedGroup 6 0x70680e86ce832f072c0e0417b8faa082a0a4c055009a0fda030c061068904c62dc901c815f365c5e8820f1af1028e2ec85908117056c0ac8b5e80c3274416d82e910f5017e2fe805f084e01841fa405f814601840458e0d060a0c0c0a4882510161d0c3a087e910221f842d483fd0aaa180c39b87350e6619cc3668e8b00be33646998e0908de042429587c101d6056c10a842d043202bc0de865080bf052440588231c1a204418287e10aaa0c0c3f485a90c061ccc1fe810d0f8207e407583bb1c8e301460c8acd152e11b4084912b00bd022e05180610242097c6f08d3302623c9404541319a66378409083890262022e0458de1011205ea098c0cf1bc204c4879906d00560c0c637819721fa2d440a5866a832f065c29a909b05ed0e266998de103f6397c0268fef02f72d4429a817a84bf028c030825f1e4a3d94067838900ca019c502838d0f820e76451849111250e3640090f702a2053c57943899d1e3a9a12fc06107ea010a0fdcaa1071a2a9a0ddcaf310662ada051c061014606ec24284268377028c03081bb196e41e428041bb814601840a487c121ee41b40ce417b82962b22051c0611ed1023e2568a57114a12bc52040618bfa133403087c506063a4412f806103f613141e487c506060ebc03186b1011e37746868c531bb62cd46ec83650162108c271880b11fa1b54035917a811f13141e48063011e0c143178aa50146158445140a381460bb447e83b911f2052c56540a3921a29544e381f101d62b2a047c7c1060a0e22045c08b060a136c17688ff11fa243c08788c2811720944058811060a043c3f0406184be07ec0dd8997098a0ebc12f81fb073a229445187c1111e21342f582ed1bba343454e8c53179e0424051842302f6376432683c30c6a376c840808f01160f7c0308a6c873b07ec12f81bb060644341828389071a0e7417683b9182e052c5608aca873b243452a89c712aa03ac60b814b159643f486a8533224e089c541438d95420bac17688d08713127c411882510161fa43ec87e10bd22af42d480eb03c615547de8533152a1cdc39790fd0ff214bc3778acb10360e341c4859707391586176884c837713141d7906d03760e7c6ee8d0d179e443408480a302f60c44326820d208d0e7e4ee839f05da1a6a1cfc90d05c227d20ddc27f098a0ebc260847f073e28941578011019e2b5409980210a5e06ea26dca6514aa2a2c08789548717289c1c58560873f377468681091a1a314c5e7910d0146272c0bd438b944e0b941758970870f255c3048954866f2ba40a38c7883f7133454d81fb093e097c19b8e910982131423f838702422bb41828abd1d8a0e2c2698ec71eee3d447b3839f20e20f34317892689a7397c72d8866870f14cc182838b024214bc1c3438b8716231424982ed141a269c44080eb15c2303a1c5c90d14aa228c51089c700d603ac55d814f15850e1e411882510161f643e087e90ff21f8440d85e90b5203ac2aa8fbd03c6131c2cb87370e721bbc32989f30c920e2c1c384d3158605cc56381ed010615bc0744337860607ea159c9d3144605544d341fb8566097c26084c50f46033c36f80e11d8a0aec18884c11ece131426d8337073e3d4479381fa89b7130448b84d522a2136a36fc0cf0266019c010912d1d8a397c155805500a63c342da907103660c4411186df07990ace46982b295ab40742dc8ec493bb208c85a87d891a7130426287a38a6614bc7b380cf11a5097e12f84c10a6a3d9c0708927047a090418c8ea113b9097e260825f0a6a2b5411e812f0a760c6476285e30bce14343d14aed94aa208c4518a8b1506271c2a380eb0c96053c570c14d15852b5672d831e84bf2a6c12f824304620c44159c9e31d89097e15987c504bd2b264118abd9bfe2092159ce5f00aa01341594a9b89822a6c55e8ac1a1aa43f42998926957b2a6c23f853500ca249c05f823d155705e403e4aa78fc60ba43ec4aa1921a208c173898c95372a8454d90aa954301947228a9b809a397a54cc0cf07ad28b64c6898f0c162622512ca2d144a0ba47754a2d931a25c417188d0944b243416d89f4940f041450343a7874e1252503c10b18191d860838101188907ce0f98d550ec2364a502c137132f0c0c748497987ce0fa473345e5a20a15044fe45438b161072277c4011d3e45aa0fdc0cf07ae04cc0338543079a088c0fd84ef1cca179236fcf67073e1b7a26dcf671cbe136c13e483f907e25e4172899693fb03047f749ed80a2465a4eec5e71d89272e85d864c93232ca45648281161907ce4c88b1b03e635124d5cdb91aea0a04628499183e207b458142b3863e0acc188496382063052493c6591d8915fe33e91b30afe0b022b8c77b1ff1097e118820b0a76097a15ac3e707d238e42b885e685670ad4159805891930bb446448cb85be0b8c465491791a6131247ccc171a42108c69648ed84a60ac47df85b92305234e1b590b1026620c403383cc918b23c424987d887db1824042417d88d605f460b43eb87da0fac02c48ab899a120a427c84f13e9229e05d9132911b105c22a488b9e7e1824427c84f15152216511806b121d188654289f102aa270a134c26902aa269c46e89650c4226fa378c97111ce27b44ce817105461bc243fc9c705462632432c0bb242d15962b2836306ae2f7a430cc6f229a336242fcbf716ea))))) (q (q (q (ReplayFast.packedGroup 6 0x15ca0a4c31f1532046c23f847b225a052429e90391cbe015449341498236052423d830103d20a5413482d90f7e44b43a084b9096e0c2c18686051d223cd481c8e5f019e015407f886d040a0d2c29d8013090e00e48708f61135a0d8c50287390aea39fc67f890710512816042887f23e628120a4c26902361d0425c81491cbd27761f2886e93af070c69d48d7865a0c02256c4ad02351d0608d874111ae470c81c8e5f225a11ec23f831f00aa249c1348ec4924f14dc7ae48d78236235c749811521320cb48068045016e249c25a8ec5022a038c013902d079a1fe44b1c4e92111249e08d832d1d8a131446b811501c6034484c8045201a046c7498f79205a3edc7ff48d782360cb4762831f0a6a0c023b0c8d50ec2258c68148d18392070c6a6488789d20f32416cb31027e32c23a0c82d238614f43a0482d9d3e046a3a0c31f0a820c022bfc887113d055674f87408237046c18c81548713071c00442a9818642620aac11b062a0c740aa813705520cdc20b87eb07120c34302865d1e650e2682882250986130476283ff0a7a14dc2bf88d707111fae29f8ed4828323443f5814b02822b62154c11b02aa02fc1548997209611064168ec48553080c08d415582360c540aa425d8ba6335c5a7813f1a61055608d82472132090c7378531026e0cdc20b82e711a2021428085d5194d046e0aa831302aa0c6c08d8155022e277452b8137066e105c72c8405003e00640139051098613042bf8ec50a6e14f412e83890a2a136a08dc15513ba04dc08d82698a6a275a08dc11b236614cc18582a90a62127419b411b82360cdc0d8c53107350556134804d01c628cc134804d0882297c180853d140e038c0688405004a414426184c1124e14dc18b857f009e04dc0d88309012205541c441b1862206c42e2829c94bf09a402680e301a20c7c06280b70bf6130c2608a2b9caa0f32503c44113ae09a418f82a90bf718143fc42a9818a15cc05b804f00a2130c26083cd0a5e479a134c9dd026e426418f82a90c0a09a43858a5309ff04dc04285010baa281c66942a9a132110418f830120a2277409b84c309820ffc493857f145609a429b87170a2a0e2427f84db0ac60f1c57f8a5e84d3110484c831f0bf60c020aac1550b02158c134415582aa0aa21c4ca790abe17145428389082928ae2209099063e275e29883008f4717543d189d6888328ac026844114af038c519c60501a528ae4ee853f0a82061424e8441026e414484c830b0e161c5c186853512260394502809b0ace0f1c3264a27a3aa281e5038ad9029a31fa503c143028e2bba220c4c30982110417f872288830c7c08a817f201a038c05b83cd0882034a502c6bf1311244e489889e93bb281447a89dd132e412c180831f022e3ee24eec209140d1ef63de89dd01ca227a503c8f5140a0c7c72c830b003e46cc7224a05940a14fc4cb4a058e461d04459c5331d891c8e29a8ec48aff0d24391425d84ba15fa27fc51509fe2bfc69a8c85028e2bd20aac4ff010a270c459815510ed0e1e1c3808483c3078428f8055058127ce2e88dbc91af021430689f714ce243c51188d70ca115162a2879c93bb2a0c2488a608abf188404241b5836a06dc029855e93af33d42ea8cee93a316dc85e844a939b24341f6890e939701342424833921e1824486426984d2021221ec441087a20ca4cbc53d0e81223e1ff888e9303340c0a68b2892ef25dc0a58141157125de55d814517dd25662768fc8924f10d44eb4917a0a204e247fcdbb195a051459548f9982e2b2c09f8c028b4f167c2d585a691b723e446d8ae691fb009c07148f98282052c56948db828a31da413c1c3039206f469d479f822e1e7a3d1cc9f027e2c6a2d3c5a713990cde5158a33155e0cda230c36506b237da1b4c0bb104d0d8e23083691c020d8c6f546cf8d9e34941b08d148d9f0d941af8d1688c30d9423042e78d9e0b9c3d148d58212281a468cd0b11a232ca413c3c5104d11861af83671be10da61b083691bdd117e230845f00b100ce01a803316bd14262848ae291a70d941af8dd291a304fc59948c9966232c409f8d08918b05040a58ad6911f414420b844890cf0d94314483386e20d32413c36d07ed1fe608a8f328f773acc8ed47a385ca2322367c2e70d9e25da173c2e705ba0bac4754743807601041e9474180fe46ec0404739962233bc0a68d888e2f1c5c39c814d02862b4239ccca1027e2c7238bcc7519ee051c572470b9a0a1c2c0a6814315a51c2e63b814715cd1bc6885814102962b4236fcb11193204fc67746b98926476a331c029069d19460f291250cc61b647178716834307940938651091e0e0403581a088eb0e0435c82e10aee11d2367c2dd05c22352359c2511f0a3b341444529870247ba23ac5830afa161429484748d630b742f5469b8a7a269a335d1f313e114a62f785288ca30ff48df45c38802170a267c5970dd2186c2678f6d0bf109a613486f088670464219464d9a4e333409f8b46871f07941c745eb904e1c2a2b0c60b13e1138e71290548317062c35944db8ed2236c09f8828895b0cb476244859e4a3fbc0cd446f80662562236c25112b50f7e17a8ec4877716342f0438d84860e7a0cbc7bb032e353c0e18d8c87130214470904e868b124c50e425f98f2059c6074215971a05a463c41cb94e646ba02ec05d1301) (q (ReplayFast.packedGroup 6 0x9f227fc06d063d09761578010829301b40a480f51e860972275cadf0296321212ec53301ea01b40a48337063e14d415782710a62104c24585910c0a13aa0f9ce6908660f342624149819e0f7c03680f50a620c7c1388e49022e0ae412e853502920c1418381f31f963c1c26184c112f228aa0f9c06d1ece13fc4158085106617440f944ff8ad60ddc00d805900be032425a90f4829304dc896872280db0c5c036411b89d21452036c06d01ea09cc17e811b0826164430288b28237046c0a4806309fe0c5433a80f505fa1b041d38e270f79052627f867501ea09dc17882fd0e163b1430286c11226294c51380e51c4e052227fc53300db0c5433a80f504f609cc13b82f105fa046c24f806d0c0a1b0452985910826100427f81499c8e052227fc18501ca224c44088731092228a12ec11910a639a4233406d80da1304261849d1caa39a40a48063092a0f320a4c4ff0e1501b63608e270916105c20d8ec50ab205247238741010a0a5424390851e7e048c12e8c99195644545698c8717ee23541b281c303de01b212ec48704ba1e8c2ea81c915b2332c6008cbd191631fc1af803503de41323a0c3c71e320c24275c085109e20cc79f885b0566164c8cf806b1dd227220a4c4eb010a421479f85d502462dfc600815f029119d607a82f104e604dc23f85910c0a03d417e8ec50a6603d433a82fd1d8a03d41788273062a04dc23f8591086a44b46c187238de23d9a33ac0f505fa3b1426280f505e204dc6c187c50a5e19d42b783cd06d610cc7b3467581ea0bc413987c5098a04dc23f8591225a19d41e689630ae519d689686f1026e360c33a8f668de314bc2998ff1106215ca33ace6920ed17ee09f8b0e8ae3225c4e144eb851a4212132c9a906c20d5c33a8d1e84bb041c12e417d8d3219fc116411b85f603d627580f502fa046c2b883030a7a09922b8c53f01e913ae07a82f5023509967eb8081222246e207ac11b060e22cc08d830702fa099408d8e470e4603d2114c58d14a503d67eb808100fe013400f9085060646cc07a8229051909a629a853321f909968e1817d023613ac13482f50a7e0992134c11b060e09a2275c303023509a6762811b02fa0c0c168853504cb43548dc90aa82fb09940be811b060e09a225ec6f1221109a625e889e84cb09a408d8265022a038c13184d5862e0b5a132c26504d20cdc0be811b0a420c1c25ecec5095b110c073426582fa046c18382648753008401291b101290b3e1d484d482fb05f4183811a82fb05f4134811b059e04547e280e288f30cdc20b84618282475417342cf82fa09a408d82cf05ce0e6e7e28e5885cf236c8da42cf84d205f419b841723aa050212ec10302163052114c08510fe18244e482a3131d05f608d82f505e60c0c18282cf06260c5c18a817d082e41441cd847904d2421411484c5013a0a342c885c1036a3a7c12e4229a10a105c828839b0ab209a41d78e1d0a66106c2978f0d0b8e08a41e383c90ae60a542759027006e121c12e911505ce12f468e8d0311aa3bba173c2e71fce118464c8159186111860de89d685cf32ac0ac8c4484bb021443f85d50c1227244428990845342141348229051a0974042428d90be0a345c5816518190a360ad815916b909762ea825c845315ac443417d85b21564134870b0e2e414484281c905ce130c26083af0a66211c0c288f901ca05f401a83c7079214bc042887f04520a343c942e79c4e09a61348e9305ce11ec08d8305212e0c1c16a903509860f7c762853d219228aa220cd2b02962d2a134c11b05ce0f7c23d8305060e0b5426184c104d243ec762853d0a7e39542b883cc84d3396c134831e87bf14cc2988a1086c7031472942e7a386046c13482e70bfa0c1c76242e784d214c429a90391cb60c7c0fd836284d30b4408d426587be046a114c0850452118477780ad235908a66fe85d51b8d08164408493114505562e98cb88293217c8ea8c7e8237046c114832d0452081408d826502aa05241548337082e09a41738ec509723a7c0a0833709160fbc464916f23aa45b43ba824f04d509a608d8229065a052412390990452046c1328155040a09a418c82e7028247548da437b85fe17546de422984ca081408d81491cbe396c81c91c3153244b46c1847f00aa014c026822905ce11041b1c0850ada20ac17fc5d30ba236e2132c1490406046c1028149048242641328269048608c40a0853f2132081482881490236244c76284b901360c641c580850baa0b068be8cfc84d3105c71342658292090484c8d832072046c1218a991cbe015413280850a8208141ec912d08fe08a472d87bf047a08c48288ec5096e12e4302830b069645bc81d91af0c1e147448342658a820fe2114c53d124d081618a814883a7048c63c819797f2057c5bb4149832e052408b8a56832f074c0cb84ac83a7065c0a4811b022e100474f828b0f3e0c44160857300ae074c861837a832f396c0a4c7410bf6046c0cb8149063e08240aa4197823625d423c826902921d0425c831f061a181411488d7063e0bfc04e84170836065a04ec09d2376026a0cbc1e920a20a541028f330b22034c243853b00aa014c07f82650a3e065c49e84db06c6244c73f858093571afc43549758292389c08d426984d20c7a0a4d1c30291241e0428975138626ac4f98085138617544d5486d9ffe) (ReplayFast.packedGroup 6 0x137c11284fb054617542e982170d3a0a24380861f0c7a078c1778ce90ada1772177c15f184a30a417785dd0d52156430944fb99ce2e940af8c22851306ac144415b860e056c3be4289842e33b40af8c2e82b70c6418a830d06160c743b787791c3e1d1c14482e305ca1f840428289044a13ec121815a89f7079c3b3903f0356154431e86710ba645020adc0450092012c1248e2303ce00fc29d860f0f5a1d543d581ab09f63ae4676815b1db90a2602280490eb20a243a987728eb3011402487af0ea714c429f82488513079c12885af0356154431e86710cde1a3c37d8e19051238ec3e387590eae14dc87687528f8f00fc01d87c68e8f094470f803f007603b43a387af0eb21dcc2d781ab0aa2079c31e86710cde1a3c70c82891c761f1e8098165170d1d1e17287e105ca16cc0f387470b5e06ac2a8863d0ce21bec27284f70bc11d1e70f87468edf387c18682250f8e1dbc0fb87968f8f0c2c3bc46af9da63d1c76146ad9d023a14505434181a60d02348cf0f01ed19de1ac83930d5a428223bc593092611da31ecefb063d16861ff91688a5324cc183892901b614fc18581231186247c17081e51d621a8c35286bd0c3a1684294853112a11686076848b0d5e408c07a85168a5319dc49d86910c66251c294894289473d4c2918720877b00247d342ab8a62287210cc5b7205d036e25183af077a086474684bf0b760c34185830708020cb424c8e4b225a1efc06d9023055643c2251c7c1100a08642dd915b09460c2c37987e9077a202c10c830d0fc218f42d085a504a23a3424f881107fa3e1c2e591388b431b2c70c870f10210ef618387ef0c661f044028531103e1684096830d0fc2079c18587e91cfa0ef435145a1a2b2204210cc219103914b60f588108433086418587e88433086418687e0843314b431e80ed010a06ac0f3855104a21f1c8c985a109fa1c0480a861f0432059429f87b08f8f14c429f87dc8a5b16bc264863d0bde14c407681e5061a1f842a881ab0a7a1fdc04287cd0f8e14b41c0837f10261a4440447c784a2187c34a86fd04320a2473e81650f8d1f360d587cc8fef06ac3fe87ff0f9b168474191448c7b0c1c3f745ad83ce16b40d5863c8f7b20c43de464fa03218da247c2bb0c9d08fe247823e829f05440a7911e842b058c10a45cd8f9a1fdc2e689ea908f43ec18f409b813602540118a8e908712942578a34907b41f427a46c386620a7230bcf6b04f90ef604386730d860ef42b390b88abb049430b423f88ea157411f483b84be32da1a7d1170c663a3418683071e9210341a790ca881b44b4206464f8486193a41cc6750baa341a41bc2d1063d20ce0968e3e8d4f33542ea8cae82230ffc788813902221a9a2a3c08703ce2082201c547080511d6093847490630b9417688e8881b008c014840c87bf161c1ef479f88261e7c1388e4a8f930bb43e4481983ce078c421481585a22f423e4c2e510851f160df88f68f7b280417089148f47094c14e437b927a3bba17fc2ff06f6377a3c9c24d07811d0630788148e471634447458f98f631f41c98ace89ff163c27f45cd824a1732383c1232321028e08b8f57014519d633a8b9302c605845b3467598da34ba328c067200d179637087b684bf097c0ae816117f1163e7bf88b10c1a22d22c4c2f10cb10e961d280851072182441b43a5874a20f22bac7c90f96183c3e344ff916e206445c44ef840644420d0c2e1034113ae7ac915289cf16c42c444e384aa3c3223cc58f11510f7e2d684e682df0d6c0b743d988f63c1a1dac0850c1a29421d3c3c71e590e967bf860d10750e8617190b686a7011c022817e8667011c00c80e284d3076c13e422f8ace08ba11fc2e10ca107ce025804507f105262758cb8817f1b0403ac06d01ea05241348f43029202fc03a80f509fe07cc2de8271205d07ce299833303e601d40a48e4704d201b42989055138a0144027804d205a14d4436830d00fe008c0108f5b21c20d2c25c849d030a03941cf823e86670c2c03a423f9aee21720f9c23f029101d60f9806d01ea3d0c03a80bf02910b2e299911080eb03d41d085310292391c1a981f3074a14d47378045074e130c24e8075079a0ccc16543a7a4320c44737804f1c8e14c42458e9f00fe008411181b31f6e092c1cf80851e7e213c4458593216e243a1d2c0c1074a27121d0c06d01ea052472381f30982131474f89c500a203041e683a1138a03040288e47062214d403f8023069e088c2768572874309742e182070e0e0d3a1a9c14906a602fe05f82431cdd0d4e07a81f3099a052490c8311099a4864723823f0a6a39bc277804f09860f341118e55069203f211fc0c1074e15044e241f381ea0d4c12a814903e639a4044847f019e483c0328f5f0742006c1da90d5017e08fc55543b582920d4c067920f00ca03d40f982551cd23d7c1d0801b241a39540448fd900da0c141f984ff1c9214d487e818d155107ce067920f1c8e03d412a806d098a138c2f281f300bd0d4e54c81488597431c72a4149829201b418c82cb061611e43028307063208e4123824300da14c47a483df0ada15bc09b912d0f7e20ac1ec84b7097239cc2798353010a0e7c2e98bbd1b6a0ed42ba42cb82920c640368479063208e4123806d01ea3d241ef856d0ade20ac165827503e602142e985d11302372a165c25d0596))) (q (ReplayFast.packedGroup 6 0x55425c80c6824f02cc449815b0632026c05982c1075e049c30389130a7a14fc06d915711020684426412782b60c3418c809b042e02cc16085bb010a0bbc09380db0ae90bbe44e919310b90b0631985b30d5e128407dc009113d02ce10b809b02b60c6418680b30b6603b47888ed31e8e1abc2508ebd08a2002407d8e1522b6127c160890914a23e3435086cd1f0e2982160c2511222296c4ae8a6b0e1e16c407583fd23e103ee07682251506254451d890905c64342059c319062a0c1c18e80fb01660bbc0598315058102ce059830d0136085c07d833512aa0894319834f03ce09447e386a30ce63e2c51f434f84a2252c51b81e71f160e34337433581f602cc1a7833514c90f4e2dd84f4866b0d3c059809b042e0c3452a812d04a216c407584a507fa0cd434686cb050a3e1c04283fd094a173c89c8954871b386440b8e3a869f03ec18c8315060e0c7416082ef8bfa0eac09b846101b50b0620b85fc81f70c3418a809b042e02cc07d849f096e12e47a68955147e29540f380871096208207dc15506320c2c18e8e8d01f60f4a0aac30d21f6445c39f40fb862a14c4186830722b23a34059809b042e09440ad8319063a17940fc815501f620e420b8f6881f7257c5238a9107822972059d1f30616262c07d82170136056c18c8315061a0c2c183831d05823a3434f834f0e7e200417280b285830e3407d821701360c6418a830d06160c1c18e8225096e12e439f82ef05820b7c4c442c185821afc27d42ef893e0894121847502420bbc160868909f725fc868891885df17c416f82e305de23342a388ce88eb17c41468a2509f603ac23a90d1128513ee5fc808b181d11d64be82a314610e3607d82170136056c18c8315061a0c2c18e822502aa1cfc1c682e51316200405f8a3b21a225421e9c0851316341c41c85d30bba05b21c6c30d063a0c5418c815b01f605541858289042e026c18380b3a2b209443f081e7016629d41c68243103d0e362f8839e8167089435186a10ce61a3c7c5880310123e74059880682ab12e41a740fb8136055407d82e305ca0e34172874110250e3612187d681f705541c683070a0203ea1c6d1f314c1055604d8217061a05541c683d304a202148f985a50b2629448fc895087a7089431991f3147615e44a8438d82aa085c04d830d0bee17d41c68633010a47cc51d85a512a207ac2c18834871b026c10b85f70bea085417281550be22bac40642158b6247da0aac5f1060e0e3404d812d01f70c6418a830b063a02140aa8f2118f2329c5bb82150baa057c65b8cb301f62fe20aad0fb194e15b40aa42ef85be0b8c45d4217842e0f4c23a809b06160bbc12189b9010a21bc46e812d0b261c0c37e872d12da123426fc533134d0bbe10b84750be20bba10bc3d308ea026c0ad8319061a0c2c10b89c3044a26e4437891f09be0b7c171896511ba3e9c120823d08be002226fc579136618cc26f449986323c421e9c4fb1c2a13ec0ad8319062a0c34185831d069e4564746873f138221bc48f8085136e26cc1f284af178e175424c434fa22e211c063c3cf07a6031c1b6834e89f711d42f8809b061a0c2c25b84b909f6270c0048571044a3e9c437891f13661f3c4b244fb8c0a056c18c86af04860c3425c873f096e11d404d8319062a0c2c18e822510de247c04288dd13660f942ab82e31fba2e345de866f0baa38645e687031f02022a24cc3af010e0cf439f8be913b22f7223ac4750a620c2c4e344758616270c04d8315061a247c4e3854b0bfa1a6c29f80db0916126446e847513710bbe185857081370c2c183899d06320c1c04d82ef13e213e678884df8b66137a272c30713e9137e00485e285df056c04d8319042f16cc357409b860e0c74272809b13de3a3405f87ee827b0c1c43940b38ada44d204dc4c909ca090c18c8315061a0c1c18e8225013621cc05f813d0c66456449488e713b6279c0f180b2827b16bc3fa892911ce0bbc4ef409b860e21cc2728e1109be091c09e8315061a0c2c183831d013624a426f869f021a06ac18c831d09f6085c277c8390109085e11280832056085a04dcf8109de15bc04d44ef900217dc20b871289cb04f4183866a85130744327413d861a0c1c11282890b7627bc09e887b10aa14dc298853f10ea21dc40c8ed0827b0c1c14485bb13de16f42ce8319062a0c3418e813d048614c44758a01125a2794177c1e303561544075863d0ce21a3c37d82870ba6139209ec307051216ec4f7830b0d3e181418c8315061a0c742ff85e505de14dc28a813d113213bc4fc413d827a211c0b642ef844a280449689ff05de13f4041821689df13f427c89fa87570eac277428985121796185898a8513021418e8307061a0c5418c828913de0c2c30f89f510e63a34309853d22b61dd41f785e508f617f2309ce8d0c261aa429f877a8d5314dc86c913503a246bc80c8ecf0c6e0a3415189708c3f0c74183828913de3a3403a87ee8c271cfc05c80950792008481d4289861a0c1c494830b09be1a7c183831d044a184c50088790a6e27ec29884df0a2a226414444fb86320c7467384fb21f61aa2309c55103560c6418a8307063a184c43d853710ea43b4380861f0c7a14fc40c461383560c2c26f869f06320c5418e85ff044a0bbc04190fb042e184c2e986a99846056464746138ba6339a177c5510356) (q (ReplayFast.packedGroup 6 0x1106529825c87a7231c171896686770cec1e943b9825a0ff412882150bea1e1a1d5cd1b17ae057c62d434f862e320a196c28f073a03b407a9219027a14c41a7849b09160b9c24f832d094e021431082b30c1a27244fb8a670a4a1b8c37e870f0a7e22fa1cec0ed00fd0d3e2fe80ed00da0a3a1a6c0b721310b9e173825501da03d414742e785ea0b5a155ca8923110aa608e86a6851f03b406d8825010a14c48af41d998aa056468741498d8207e2040cc83196e052c56e86c1069d01fe03f834d2046122c29b82a1060e140409b85310a7a14fc0ba8e931ef2432428f82a90ed20aac484895313e101fe1a6853720460a841838501026e0bf4298830b010a01fc20b81410baa174417381490f3e145203fc53705420c1c280813705fa14c409e853d0a7e0214723807f01021254888830d0042007c4f6831f051e14a40e591350ed2160482781d8869f391c0fc434d860e03d4150813d010a04dc280830b0a7a3a341a78e931ef20d3408e8061063614c435390990a3a432405b8769079e210c528434d9d1a16f431983ff069a38c21cccf6f1faa16f4804438f9c4210ec7c0434f81ea0c3409e853d0a7e0c2c1508501026e0214360899703f20274030863300160e3c1a78c0515ba22341dc81f10d4e0c4c41d434f82c225dc5fc8ab9062605341a7841703390e3e5f78acf077244f403580eb134d0d3e0b086310baa3002150c517071a0a84298881e854302141c680db230904f609e834f05410e360368f4c869f0c2c10942e188b60022109c13d04260a86452860b0c1a1bcc45142138bfe084c45182a101ce21ca150c21311460a8409e87c101da01b429e853f1e9a2204426823f1125084e3e0830710e60b9409e91f3061a21742d9886f0542127c3e082c304a2079c53a895b0d46224c33986bb096e12e41098009113a3e9c16384011e1a3bdc1a584ea854304f43e082e111460d3c43982e5071a21740f3838f10de29d435186730d76182c452821305410e3e17088a3027a182c18588a4871b0b84451813d061a142a1a7c34f060e22921a7c2e11146182c09e42e1827a03b404282e10c1a2292170c13d0f8214fc183830b0a7a2134439886f061a22047ed885c85433a3444e413d801a2294186885d027a227c00688a5061621bc3e082a1109a0d3c53a86fd0e5a14bc44d85311146165c1c7896c854314d444f420581c24032006c89f0a6a00320fec45b1f5a245a006c5ff113e00342989084801b003444f40d785e20954438400d873a1f04426834f01da035c43983ab0e521c9c32986bd0cce1a1c006886905e2095415d830504fa21740c7853303c6385c440400d81da1f041a7874f0e9a064c7c884f71de614cc4378881040a09340358e170e4a07f429581e3054200341cc40d7909a17fc3e082e10a620e3406b852f11360eac3908e2f233221bc9048fc110d2130420081308757228c3e091db071f14cc10240d7909a14c445187c105c2035c43790e30dfa1cb41c791db073b14bc44d438f840a3c941ce40d7871a16e41c783ab01ae0fbe7df8a531f490eae86d838c81af0e3415882530b72398c14e8fa501ae3bca1c7c38d0a620b0c180838f056e436c76090a703490e3e43482c30a620c0442688a30f820b84297889b0326355c1c7853311010e3e300838e871b14c4841434f85da14c445140d581aa3dba13ac27500250cd62b587c2864f0d9480042ef808a012c1fc801a858306fc1408f2a852f0d940858624842f04648308f55052e37a20ffc01f0a1907de21080f2834309cc2c8415b86e22564276866282ab0f1c43241278dca10c42c840fb81d603ea08fc79116d503ee1269014818f0394168910c813716bc04d40b3989e2acc629409b8aa206ac89b406998ce37241408d7e80c302cc10b809b061a0c1c03480c701f6047c74682250a62018208fce8d044a049c076806081f702cc18c82430a7e047c07d84a11225047e29f824301660c647888912818f01a470880c700d202cc10b809b02b60c641868155048214fc48985b31da63d1c08f8fa682ab3a34112812701da3e9c0048863115a214436b88b0824f3a34042889f10ba21343e6889c818f01a474680b3042e026c1868307044a090c298812702aa1f240ff40698166056c18c831d0c0a01a435781a080d3181406380b30136085c128815b06320c54186830b060e08941608069066a218c448888903ce155c2d882ef03ee26ac81f90f9115a069c89a84f506e20c9c1a541f790d622242ab80ed0bc622c425f82df0d5a10040fb81a71dee20f445642ef866a218c1128289097e0bbc7a68f471f4e3c344588ebd04b2214417181f7115a13d483e8023082e04cc71343358012178c177c4bf1e9a244a034c0b306323c44489831d060e0c3418a831902b602cc44f8f11018e1cfc29b85fd0a7a168406d853f1b060eac2bf83ef01ea1dec464806908364364220847911c10b06186865d0c0a0c6476980b30a7e244a063c0c7061a0bbc32e853f0632056c05982c112250bbe18c815b0136085c05982c1048614c41288085114621342c983a109162b1429988ae82ab1ec417187ca80c30184093c85d03ee2272063c0c70632056c04d821701660b0412882431d860f9c0938154834302fc3e041558a6614c404288a3109a22bc2c983a0824f055425c83ce818f02cc0ad889f024e) (ReplayFast.packedGroup 6 0x6600c830d1049044600c882506161fa408887ef04a21f04147826103ce0a1440e8e8d0b76127c297881b0b2e0b1c40585b10d2620448ad88050aae021c45082ab050607aa163c019104a14bc40d84c702221fbc3e0863322b214b4402428582221fbc00c882506161fa43e0828f050a202c3199159100a1a5c40842858b5a0a0e29a839e82230064183882480331f042ff828f1592209432f80850032202c04285b71f820ffc3328f111e8247a415f84f7103a471420a4019904a12c420f828f159204443f7824d0fd20944166828310221f8411c82d30b6a0b1c5438505050a3c342b982bb00321cc41f4834a85a7098440e853505921f643998e191f19093615b85b913c63b4c3ca4111904a0b4c126849f09620444405424d86061fa42d585c9060a1f842aa82ab1f7a0a0c39b87350b0e092c12686bb0d9a086478687e3101616d415d82f101d61d94216881d07e60434611835b0e1a115a169c82506061fa416982dd0fc609348f182838b560aac7de87350d1e3aac1418f8910150b7618182d30fd20aec06b83051e22406436087e11016130477182ab834e06ac77f881c850b16d428285e084f309e414784dc84f309e42d982e10bc63e9c2224279851e2baa131c3c101d612bc19e83de84c30a3c41141eb901614d418580850b46164c3e087e90fb23e34075919f04a2079435186a1217e122c35d868f0d9a069c14285d30baa3e1c4088ac5100a12bc388842b067620720f0c383095204b40f585830aee15f42c2913083bf12948a541ad835a196c90941d1880a11320d1c1d10606068a0e8c0ed0959068e0d180ed01ce169c29881df03a229e418280ed0a620214073854d1386180c39b86bb21da25420efc5312379074653081cb895604f20d1c1a3039607840ef81d11f3d078629b81a307fe17042c8920d060614f429880ed060e09840f0841d0e460aac1a484c283c317040f0426183460ffc2e0859104c214dc0e583030a6203b422c845d1f7600fc0d78f9e8397068c1ff85c10b22098c130920d05ea0c0c29b853101da396418f830505aa3dbc7bc8e932076458c17381af0a3e0d1c22741a385ea14dc29e853101ce03b4183853f0bfa3d9424581cb04aa0c1417c8a590242109c26082ef061e09e426582dd03463d3c1da430f84fa0c7c7bc819e85df095418c861683970c140e541e186d6443c27841cb85ea14fc29b8f65039614c4269853705ea3d948e181cb85ea0c0c29880ed060a0b5c2c68263207a40ec0e584f303c20dc486c831e85bb03b448089028123012404886691cca088a145c38d0a2d036625f83ff08b63d04788828b23d203642258fa508790ad616e8f3a85630f540a442498b8a407211dc2db0bd508d67a083ff01463c42006c00d0819084e006850883e7003422f41d3801a0ad202fc00d00bd05fe00683ea82f3003411a4075801a3ada02cc00d127d012e006918c8093003438f4047801a40b2022c00d02f101060068e34807f0034793403d801a3af201dc00d1d8500ae006802a8037003402c4019801a38e200bc3811419003609e800d060e005a006c017008a00340248019060a092429f85448033005c023804502fe00fc006803b007a006400d85210fa60f6401f4019801a125200bc00d0082005c0768544802f387c3a28019002e04cc023804502fe01d2020c0410e8a003403f8478808300fc00c8017026600ec022800d0082012c2a2853d07f20f3419684c482bf0cb4260407586160c3424d403f807e08ec0068047008a00ec01e817f03e607e47928f06807f010401e803f088e01d43c684af0f1101d6022804b001a0fdc020803d007e111c3c680750f11031e6678567194501d601f80410032005c01d803d1bf2047c21180eb17ba021c0b28cc702660c0c182876a807f00fc7928047008a006400b803b007a04d40bf81f8807f01d4023803b007a012c1a981f91e0e119c53d803e80eb003403a81f3047501d601e803b06a607e47838ba10032005c099800d007e387c170830f0f5a1e3c3b883b30f1500fe006841705dd0036023804502fe005c00c803f026a003403a848b07e901d609e800d03a600fc022803b007a1c4c3a18075090a1d1400c801702660114020803b007a012c0dd849707e21e2408f859502be052c40a407589661e22006c4fd17c61d1401e8075001a124c3c28e251a521312006c03f08f6074c5f185590e8a006400b803b007a04cc00685350ec60bb406341d389fa1ea201fc4fd0f52074c3bc803b007a074c10981f9093e2f8c3a28045008200fc00b8075150e1e5c16487331c32186c7d8877d056201f43c2853523ea1d8c3bb82ed00d60c1417884fb16110ac60e98213007a00ec0fc84fd1c4a3ca20e9c303027a074c158803b007a07e4036874483a713f45f182b10666074c3bf86090f01074e3a2803b007a0b940e9433389fa2f8c02380450092012c275875a85630ac419944fd86161d140238045027a05fc70f8019002e0c34183813309371df4091849b09f71e5c8cd8778893700fc01d803d09362fcc0af8b7089db0c1c099449b807e00ec01e849a89d718243ab449b98122e1c0b28c72856316e41584495808a012c1fc853d0a8911e63ce91f30f4d0b0608182c08767021c020803b076502ce07580b288eb123441942b1807e00f415887a288c32e3c0b1816116c1)))) (q (q (ReplayFast.packedGroup 6 0x4fc09e85330b66181c24f8307025a056c36d86a50c3a11cc06c801682b70c1c18680ed01b225120abc13d0a6616cc303849f06160c340ad812d02ae38f459b8f851235056e09f830b060e14bc18680d9136a292c4a082510b2e46920abc38108e904fe076830d0a5e0c2c2d98607093e14cc09e813f02b6161c128816f02ae1c64491416f82b609442bd80ed061a14bc18585b30c0e127c299813d027e17e478b8721123a38bc6ac87e682b704f42d98607093e0c2c297830d0f66055c0ad89490b2e0e8429a88c082b71ecc0f382c523421a842cb874b1375055e185830d01da252c4de80eb0b66181c24f80ed03ce29d42d6801d0d42069c2148eff042a29a209fc13f135e24e47be8a16827f04fc48d9171134904fe09f89351262165c10a413f81d6079c2d68f23003a47ac50940d98b66181c25d80d881e7091c122831900a615b42f340ef81760e9a06ec8c5105903462ff888a8197104454440b194a6283a054c5ed09cd014e2318465003501360268052812f1ee44e1406f938e0fb44e4404d8be2013417482df11b1014e46f89a105b6259a026c3d312c1010602080750bcd009e15081a2804329fc3058a7c802717340098882803b16c485f40138c160a3a000ce470001000e487860b121900061a6801d0d82300c56d8c81066e004c133827b04ee3234656804d00020884345827f1e3233340e280a9020200d4016843f06ca009a000c04d003a0cdc0098277195a09ec64681c504ce32043608c0315b6000466680210006009e6698a53038a02a40808035005a10fc1ac8367198a336c110843902b5008600e8001199a013419b801304ee32b413d8c8d038a099c56d8c8101521b046018101006a00b413f822100a600840c0809501721c5c0f780270dee334c32a84190c4632fa029c01d199a320456d802d0f063d6c38b8cdb072e07bc1b3890a8003013400e8337002609dc656827b191a071436080bb078a000413f8221012a00840db90e123c9000660183c719b20f14662842501760ebc56d8c8101520404001800119a60d7408c815719b5013600e8337002609dc656827b191a099c56d8c810d82300c080803519260a040298cd314a601340378ccd078e0f1466c819d198a109407982a70c8101be037835f083232fa037c1c5015200b421f404d8306300c14081c5190202a4080803500de3334026835906be331465f84390da101be1bc886480a7300c6498281038a2b6c64080a9020200d4016800300a6333478c820d081218ac30c835510c9014e0c181c506ca01360d68f03041a1cfc650400395b632040548c03020200d401683af000633141e283c9199a33640ce828503ed004e00e8adb190202a419b86c1180600b40098023003e39640718cad00aa0464669804d00a6324c140806f0d82300c080803510ca3334433816f083e0d2c6624053803a0cdc009801f1cb232b402680e30232334c0298c810d82300c04b82210139025e0108adb015200b41d79207004e06bc666827f078a000c662406f875e009c0018ccd078a3312026c1bf038a07246498c8d00de3282009c01d15b6320405486c1180600b40098e5901c632b40268119012e025466980b1037e0724649821d194102c60138ccd01ba05bc6624027820200d41b2816f0c52331421083c919b1004e19b801d01a202c40138cbf0196004a013c01d0162424c6668c81004e334c56d80a90d82300c19580ef012e01342a18f3281df0ebc1e48cc5084619da013c01d0162424c666802715b63204054833714a610d420c8cbf06be0e4c0778cc5213a18b436283e107b632841d78eac81df0dbc82f401d869a0cdc189834d066e04fc03680ef003a178a09fc34d01631b0405840ef869a162c73883370162032e2c5806d0c0a16dc82e401d869a1c2c19b841114a6106473882350196040c13c801d04ea04fc19183570506107c21a819d01de18ec31f862d0d6a427419f8385075e229a141c34d066e106413c8a5304ea04fc1ab832302321bb40dc84111ce208d401a90770b660a0c42b84550906109a141c3850fe20c5442c427586d214cc2a7401d88220d3419b8a531ce208a408c801d027e10e41b78ff306a20f24058c19d027900761a68411066e294c73882350e16007420f842508aa181482e401d8c9a0cdc20c827906be0eb40188103019600d452980b115e200740568a0d0582071c21a828308aa09d41ee40b186be00c408180cb006a0cdc0588437058218fc1418275213d04fe690813f16850a3e2ae82a513d109d60e281c904ea01bc38b428586ca18fc31c8e9d064e02c457842838bf633aa13ccd19027e2cea13acce5027e2c1211acacb027e305a0f5cb4d028a37720abc37d02ad076e0628e9307e105ee15c90af04f9052621d902e80230ddc008827503b613642dc908c80ff0c1c1859159026e04f42538149046a0ffc00c807f03d608342de80611c2212ec07a902f04ae09e47bc8fd1035e23d40bd839f193632441078b7684f303d4138831e829345642de8f710c660c5c0a48273205d052600c823500da07ac106813d013a0522130c30713cd08d62de823483d70c3470881eb027a006425b84bb128e24ec09284911c1e1b8c37e830b060e247c7d8892883d70064130807f03d5098607681eb861a2552088c1e70c89006600c8279103d006600c81110fc1) (q (ReplayFast.packedGroup 6 0x4065c0816b180501de5d78567179501766378d8105023732002cd811b5e2d446f0805d037a2fac03b8c6f16a237cc6998e03020200120a7cf491e6a01dc02888ee827f1c4c0a78800820f0c1c29a853f0a76082c762810703120afc15d8e5f05ad041e29f853506063b142a0853b04160c7c78883051faa025c80c81071fda2942083c31f1ef23a4c0ba8305003204f4075810712a22a142aa84b10c9631540a28acc820f0c7c8648ec51e221d7c31389210a321c242da8567020e109c03441079c5a0b547864045862a00ee12182cb008a091418e8107023201d401d8375048e0d0c208853101e60eb409f80bf00c212041e580430eba3784699814b16a1011618e80f3017e041c1fa831501e6041c18e808500c2090c298805f0632011482881fb088e0bfc7af83251fe1011618c80f3020e0c74030805f07fe090c2988085048a091c07080451ebe00ec888818506ee20ac70585d11b9504fe22e84590075041e09e831d01e602fc11c81070c5e105c360831909dd041e18e80f3017e14c42998568814302fc00c402fa0e2178a016c13f005a38346298019020e2b2c10190d4805b00bc0508e0d005a396c41b40a198762da470684e3005a055c60b829108d602820abce0d005a305c5b4830502ae314c61d8acb0416052c02e90191855055e1838e0d005a305c29f82d502b6055c29a83a502ee13fa0abce0d005a055c60b415b840e21c2050c291188e07a413380a109c504fe7068c531c8e2b2c00c8107829600b460b402f9c1a30ec629802f03e22b2c85681ed1842392441b402f9c1a30ec0168c17005e041c0b78177027900be61d8e0d005a305c09f815b053e00bc0b7cc1716d204f40b18303060a0c1c3e887e10fbe083c10885ab050e3b8471b415b9c1a00b441b8e0c805f314c0a58e4915963084882802f038631942b3904d06ca0d7c0b7415798762da409f81e90a8227f4632853b040e308401781c30ace413438e835f02b5028613f82991cba30ac34c867f045500b647a8acb063a30ec067831b02ae0c5c6298c4716d2028483d8c65039207c4117867b1db619840168b69027e41ac14b816f98b21064635415b98b20dac62f4157816e19420a1c1eb19a504fe01a89368213042476540d989ea43ac27940a982ea03940a18190814b02a405290a481532ebc0558aac809b01342dc80d8809b0aec079804d063e001c00b820d1e860c42026c20d05e202a4779804c815340cc1788017041a141418882bb0b72094c05486910d8503661298de91f4902a62dc83ee809b005c188401d81e6162200bc0ed061a14bc183830b002e05d402684f70a0a007409e853501521fbc183804d0a0a03b4186852f0616005c0ba831709ee007409e8535015227bc4fa8929070a3f5c71988e705da01ac58481ab133902a606c80a90fc2124c09182e512a622f448287bb1f6102a6054801909261d22054c9050b2e3c7c3e880a90fb503664aa89c7015229f200ec307003a14cc4e9401d8a660072054c25103ce04fa00ec0a904a204f400e81e7009a13dc28280d90ff604fe2a881ab0d3a3b7480a870102ca39aa06cc1231dba286a054c30b09bd01364208016803b14cc1868932802f0c34299801d126604fc299830b060e005c8ac801d141a0364054813d01e603b40ab82d90cb214d402688cb04a20f045144157827a02a4299801722b2007450680d902ae0c2c00e84de82af16b450d413f8a660c2c186801722b2007450680d9015216cc30384b9027a24bc4d1813f0b5a282200ec0d901520c2c186801722b216cc30384b9027a007409f8a2f127628e42d689b2827f02a42d98607002e12e418380f301da0b6432c8535119a0b7c16d88fa803b0c1c07980ed027e0074263837f01b202a418680170b663c34125815703ce079429a88c282af17bc75786a3227e1bbc2ab894e81b30c2c186801722b216cc30384b90a6603cc28291531dfe15cc1b6834b07e200a4341401d8a5e007429a8904803b036405485ef06160c3400b9159027a14bc0f289bf149e25347c780eb003a47ac53740d9815214bc07980ed05b2196429a890505c60b6c4c940a9860e0c34494830b002e45642d98607097204f4786824b03163bfc4f780a90dea25c44ce89df0f26276a054c4f7133a405407589de802f005c1308157060e03b400b89f50b66181c24f830b0a5e02a40ad899f01b2165c78b899a82b7055c18380ed002e27d4054815b061a24a40c0816f15261ca435d8f1d09ee1414522418181520e0418380ed002e27d4246815b02ae0c34494852f0b66123c2f084f70a0a27bc26485510d3a1be430d912b108902a618380ed002e27d409e85330616266405487051f4e40cc2288a0d0fda124474d40a98a660c1c00b815b0a6a238c07689f50a5e27542cb84c7061626641868929027a16cc303849f030225ac0c185e708a2116c054418389ee14147c889ef0dd61b2434e41819f4e40cc22880a9815228320adc157060e03b400b89f50a660a7c15d89e713a616cc303849f091a05bc549815b0e42161c36c8f0082df16cc303849f0a5e25cc06c85991e2e27820adc5b30c0e127c24685971e2e09ac06c896e802f0c1c07980ed002e04fe16c8659027d055e18380f305b21964076813f8a6a289200bc01701da14cc0214017860e03b409f8157002e0364526401782ae) (ReplayFast.packedGroup 6 0x2400b819501d6061a07cc1e5030503b606280ec81e3006c06640ed816e0f3a072c29f0bc5034e25f818101b1003625c800c81171c540458196819704f44a88a3b14c207844f840c39a0220bc654402d8bee00b205ec86101da0402059c2530b720adc836829c816316d410985e0806b06fc01a40739e4a283202ec1ab0aa2098a028c00101c9013e8668051022a119c0278411022a034c3fc813101f2017420890cd082e02f420c900b009e0a4c52980c30162032c12b80b7018602f40628073002e141418880a79406088a039c3ad0032081c0398009143a029c4844073827a0eb404b807303d6000c053c1ed01e101ce52880b314390176521804f882e433405e80c508320eb420880c3009e04542c685db0b66175c2da85b9010215cc03991c301c600940d984cd012e120c02e4073a19a175c2dc858d0102105c20c80c3018a15cc2dc85b50b6602f41d6817502de13340908097027a01cc5068a5101e22a044148563027501ce2b983ad01d61d7c53c8a1d014e01cc0e740a798ca029c62c416f818603142d980bd075a02dc0b78ab1081e0f442b983ad011e143c1ca8a1c80bb010c213805c82df41e40b78043084e140466c4235947629e44a883c114a107b603583fb0a9207b459a8391165908be2ea8b328457272c0714075823201d2072c6c101c907de0fb8a3a83b311841d5402784be076465b4021804e0082001c0270005004e0138012812f009c04b421d804e28b210cc0270ad1085e01387bc842b009c1674211804e0e1a037c02700dd083e013883e8417009c4274207804e0e7a101c0271f2d07ee01381fa8403009c79f41f7804e1db2068c02701a107c601386e683d7009c31341e5804e1ee2021c0270085078e0138a1083bf009c1c54185804e06120eec0271429073e013920a832b009c0ca41cb804e3c4a0e2c0271505070e01387a4837b009c4c641ad804e2a2a0d1c02713e9064e0138a548323009c5104189804e28fa0c3c02714b5060e01389ce82bb009c1804159804e2432073c027093902d605a815902ba039a0accacd02b22b720c0c40b1ded05fe5f78147157505f600080e482f7009c5458027096229520b7c25505e20b5a01ac035020622520b6c17d0559036e8ad84b90b76003203bc0190bfe036c4e380171386107c1de8965002e270c2d9915b083e0bac03b85b300120ef4030816d0626178a0b6c445063d01de00b89c3061a0c747498fd10d560c5c4ee807682bf064c2cd82db049e1a120abc19304d9045e08b815720c5056e10c84c0821b0434042414f821a1bcc40741278922049473c8470822308041db410d8c1a036c307880f09ca183406d880f0616225c575813d0c1e048c0868e8d061a29f48c98924821b183406d8aeb101e01fc09e81230bde0b0c3078a550616225c07585a30012043408884b914ca04dc09385cb1801044630680db101e01fc1858aeb093e04f444b82510246183c52a80eb147e0c340888924829312942d885e9077217cc0934135861a24a2093c25107fa149c0ef83fd230d03b60b3816916d1033615d80c1804e3b1204dc4310491020606681270219009e0608027010204d404d853113e1026e09a80ed0542026c2988a608137036c01386f30b3e072c184853f0a6224244c4823b12a1009e076802701b614c407685ff013502060a79219055e0bf400c80db0bfe1bcc076813d084e140409b8149055202020a7c01901da0a2a09ac6f30c1a036e06d801881cf058455c40db81b6039c2988a8481cf036c07682a114ce039c4fb81350a7e08fc4874149854204dc0af400d861a18cc88b800d029e0f3c1df90ca827f0d3c65b4135826a036e1ce80da826b14f451140c185ea3d340d1409b8886157a02bc187039e14bc0cf401b81c214d4181800501820c1c12a80a10ae6012c16b85310a5e015c906850700be006c29990fd1422032400282550826164427483cb0291015e00280c1003a095405082d70ae614c428d837706e2026c20986c10b2214cc2e38a11088d012e02b804f0095030600e8005014215cc12a885302321044025804f0182392c43640c184aa0014050857302320b5c20b80cf003a03040338135027e0fd20a4c3051e69030612a80a105ae085c20b801d0a62030412a8005023215cc09fce69210d012e00d804b04d103061fa90850032022409f40bb8bae37a2050c0450031026e7af805e8077078c04d4005a0f60c140ad8f1904aa02ec74a80a106060434298830702920014262805f20ae14d400c803b011e03020adc3e907ce056c070801a82b709540b640bb8a620c1c050800501760f8c83d815a81770c1478c80a1060e1304181810d0a6241ec29980ba82db3de40bd40bb893a04f4021871281430c1c12a8005029203840b780c5017614c416b83031d5202842b5908502da45e433a416f81c209540b7900d02f505be070825505ae0c0c754800500360dcc1b683e7088e130c23d8f5e815702ac11641498292045400e4149857605220adc49d00bd05260a480c50039052600280490bcd0306842880100f206ec0f889cc800b0de412a811902b605bc20b8181003605fc06280c107d241dc20c8e690292168490c903105ae14c418283f307ea45740218b511bc234cc0a580048303095483d817a82b7056c03a416fa0f600720adc1dd0cad055e82285b51da5))) (q (q (ReplayFast.packedGroup 6 0x263a08fc13d0032083c248846900a6127c48b8426823704f400c8125056a1bf439691f5012a288a025c559009501962ac8064802b477c00a4005800a005202bc0570029006e00d8014802f005c00a40138ab2004a026c04d0029007600e80148233156410e40918122005208bc55906c504463788014821f21b400a41058ab2046a07cc559042903ce2b6801481b346ac00a40bf817e0052066c1b10029032e0e98014818305e400a40bba39e0052003c00700290126024801481732a1c00a4047808e0052059ceb5002902c677f80148147141400a40a18ad6005204bc535002902562998014811314bc00a40838a260052040c511002901d62b98014805b30f4651816517710056016830700ea04f400a802d0616270c0e2814913e101f618d804f0bc501d6528802d061a18cc00a84690195014e096805280c316340c5405f8b161102029ce3d0cd901162ec80a2805b2a1409e8015038a0064016803d824a12442558faa805b041400c813d1386005425585ff038a1244092846d0a461c847a98989030201f41828a51021e022200ac13d007a01140308a61002a3a7c5288f25093e048424b8ac514760c1c4f8830d0a8e254200ac02d003201d40e28015010a164c022813d0e0e27c201ec01500a500b67e9803d002b2984200813d002a0184183802d115614840cd402d805a470c01d801514c204bc0168e59106e0052025c37700963ed2016c06114a200545308401060e0c1404480151d8e16d41828a610586298c022813d01d629e413f80d72032018483682f1038a06ac6168c250a4200b200ac9f1027a0204530830d04de17fc2e480830c2a1cf40308a610b6629440f3804504a209fc7868a3b0f361e6411a805f0316155c04380d9104222841908129025606a400a408381020c344a8408180ca2a14022825100c207142d58a51027a03ac258801905ca3ec409186b30d4a287c04481a70c9205cc01d8083044501860308a6080fb3e640668f1080c3018403f81c51f3216dc0e884071d8e116c8124061808a01f422d85b700c23e94101406180c201fc542406180fa116c2db85df09ee3c34125807f00c212d424f8407038a020439a87330d1e133c53885030c8e29e2040ce370aa607da03ec07f00a5018603f81c500c204e47cc406184fe262a022c04513860c2c0304075868a0712030c9c31f820302022c04514c1017e2578a3a808b270c5288019061610040228989027a2a1425885a900a63a1c12d89f10d620c244a84053807a2a12022c131203e0302020c03b063d00fe01d8658807b3dfc0e2403b81420184060803d008a0c5418c803f00760c0c788805280770c6418a8061008a00fc044803d027a0304112809706220a244c580d7022201042f38faf09ee025401d816e8083030402091ed0b6e16d40a08095082e03ac0d58019185630940a88abe8083095405d403f808a0384184898b00be01040308097043e08cc11b813d01820c6401f8e5106fa27440a080eb079a1314047811f03ed017e02080610612025c10f821b046608dc09e80c10632179c1dd8efd03e6052c0408095028203ac1e684c5011e1382020c23300c2030418c804120c6018406082330632010433e8055008a01d47d78e6080a70c44836825d016601f4476403d807a08c40228061062a0c64060808900a63eb47d2899500e2179c7d78141202e025c79784f7031e02542a8869d0df21bec374873509a204f41d88a7680a7018411e80c10482014a01ec04500c2017c06080f90d0200f44f1405f808a0c5418c8241046208f4030831d04fe0a24188911d04fe262c09e80c1011202c40e280210356060c7d6805f028205ec0758a3d185902c67d78119016102560108a7880cb06044fb404580ca01840224065a0a203cc0ca8065027a0c5418e808b0172087c04a801f01c6045c29d865c832b1264032813d00c20c5418e90fb032a2004260847b2072017a0cac4991d2241a44f1408983e2254203ec611066101960ca81fb03be090411e831506320194029807101120b5a032c19503f6077c120823d062a0c64032807d1d2a014c038406583f6090411e805300c20c7418c831503be065400c807105ae019424b805e832b077c0798061062a0c6418e8195032e01c416b8e5f1e22045c02f853903c5065e0ef830301e604f4030831d043a006417580971316245c0a0817b01d6065a0cac1fb048208f4029414b82320d0a01ec37d0079051612a827c80cb0c6486a8dfb00ca033c099808905ee08ac78880f4807b046401e411183ae04420a0ca51020f3fac0c9410586060602056c3171c59019e0338026805f02b420b85330a8214e40ae8313060e0c14060809d0bce0f2c1b8811711fa00ba078c317015902d65f88ab903de2fd2056c0670d820d34013813c80cf0d3416c8e4700ce041c19b4067869a0b640568067019e04cc4238e5b032a03c2056c0ad07460862056c34d037e0b647238145016a052c3f28c7d015a106c20b86cf0b1e0504082842108a61b4c36a83af0d6e1b841f084bc816b1b0405a4145869a1b047238145016b02d409e41bf869a0b643608e4712ee041e03380cf026643ec08381fb032a03c44234197959a052c60c419580ce033c276418780da00620c1c053018106062b081a282df000c484404580320114060413b8966021430481888203) (ReplayFast.packedGroup 6 0xffc01d830500b207e4054844723520264058819d0032039c03382f1005d02c622383ff089204e402180950a72041402a40a9827a01640fc8e470016066c06980a9033a106405840d3827a01640fc800b060a066c78c83c50e760b5c0e380cd812a033405ec043033902a609e81f9033600640738067038e025202cc19b027a3de4749834d0152434c02c80b680ef039c03b40b7882e106405e80b1875a010a054c00b062e3f7c16b400b827a002c05481f900ce0062054c00b05ae163412a87f880d307942b3806880170c54014819b060e0c1418b80a900160332054c19b084e04f41588018814b0c0c004400b827a07c4836800b044e000a047c08f093e03b484c409b802e0ef4012408b9cb6470c41b40558a1e1da40b3875e80a3043404b402985f600a201ec30904a61b0c12e403181360e3a014c2f3001100961838008803f243c1f68158800b0b44002400d9e4a2212004c009238600240068e5b00810036004800d026e40e423d8f671cbe01540ae912d0a8214ec19c400d8012033c8e48e5f01fe40e472d9051001a04f47b48d070cea0c5420d807b00f207640e4803106c204f433a88390051003654c80098012007c104815c801300640129051027a022c0be8337014a0144006819b062600240c281cb012a00f40d640a580320094828813d011605f419b81f9015205fc189801900da04f40048f95099a0404250408ba0a200940ef8019027a105c05280b1011607e40ae831500da0c4c0f4807b0b0217241468761012e07243e9841b078626a401c826500623cf477c820d04fe13e418840b1804a41440ef813d00a2127c12f819b0fd60572052c0a500a2027424f819b061a4572052c025003241440ef813d011607e40ae831500da0c4c04b87d3212a13e47944051804a0064028819b08aa039c1d1802e80a3007c006c019004a029409e805102ba0c540138717001a025c05881230ace23ca059c5d714a502c60ae8025003204f400680970246159c63e40a5862a0064036815d004a04f40068009037a009c03f80970826011427c8f11035a100c0c9407f89b601d200fc02503be006409e801f18f2048c006402782aa07fc849401f803204f403f802503be4144013808b082603d400680410076048c72c8c9b003e391c022909301ba159c03a407f804a077c00c813d066e4144723808a804b077c18b8025027a01fc0b4816b20a22fe203fc1df062e009403f813d16ee059c8288b5e804b00940ba81df027e01fc01281df027a0c5c5e8816520a2315203fc02501e2006203bc043017901ce18d8f11009d018665a8cb30baa0772012c019063603d4012831700c213e400c81df00c20c7409e831100ca048c64d85671962434c4f14061849a005c188405d9e221312012c317003203d47498f790636077c09e802500ba045c8698ed7061a0c244e8806503ca041c09180eb17f101760128019061a0c740ef813d00ca048c64d8567196100ce6208ca702ca2ef2012c01901ea3de418e831b049a017403a80a3004a013c21790cd201602dc07e8222804b006407a831d0636017403a80a303be025c04a8fd701123de40d2824d004a0d3411140298012070c7644025841a3a4c7bc831d027a08840d980a50052009419c8f6f090e00cc4d8855b11a2234c79880ff01c5017686980538142179a01ec4f9021900360d1800980e601fc01e800913ce00342d9915b13b6277c09e830b061a01dc494805d13de3a34786806101a50036039807f0012277c01e89e7003204f407a86071d1a16fc4f78135133a017400689da801301cc03f805303be006409e81230162002405980f50c0e3a342df800d061a00ec072809702b9039609e8cb70f7e3a4479a81b718aa2f4405783e501d6250a059c073002e0026058807300fe002408685b30802178c02285de816304f400c812300e601fc02981df007a04dc4c28a49049e0c2c4dc8fb10d4202c434780170b660b8407287f2816303d404282a3196e0c4c65740738032077c0298073027a046c4fb806507da09344ce8171023e1a5409289d323ea1c8439782c91f5227bc4ed80b10166069c75589de824b046c0328094823f1cb48fa809513a5046e00c81df00e6046c1278599027a439435086fd0e5a47d4511853914ee055c2a0890e823704f4091860b1e761bf439691f50112025404b8a1902be23c2039c13d12e2263c08c83ed049a25947d886fd0e5a022404a89870d7225ea029c49f00a6122c03983f5093e00640c28427012a385408640738032014c245849f03be00f403f812500e6046c0c28a670c160252039cea31309014e24f805300e6049208dc13d1e4a07f41f6811e80e701fc0ef8019027a046c039412580fe127c4fb811b922e0fb2029c49f007a04f402989e713be12c425789f713b63a34006405383be00f400c813d00a612c408d807380e6263a08fca2323ea1c847178d591ee6255c18489c8823704f4257849f03be00f400c8e8d00e62614006897e80e7048c15a85992339014e24f813d1492260c02986fd0e5a47d4039405382463cea01ec019027a00f403f81df00a6127c252898313be166470a810d012a1cac50686fd0e5a1e82029c1df007a01fc00c8491027a014c4b889df0b32049a01ec019027a046c01e84ab0922049425189708237046c0a7811b023e019208dc9f70236)) (q (ReplayFast.packedGroup 6 0x7418840178b66105c2f1859104e20d02007c0030002002c00280bf001e005c1898003082e014a00bc003017e104c0208417008a032c7a084c4801f04f4006898b000a000c000800b017e104c245803b0b0201d4022828d0082072420b81f50ec2017400180bf00ea028c04080830176003c3db800d075e02541e68a8d01ce26a425a835f1cae0dea002c00d001604f40008003022a403474980050012008c00b8047082e3eb426280490621008e09e80050021004e001804500e9000600988f50001004e0118013000600a400540238006008c70880299f2a02fa011c0030046002c01e80be804b005c05f4001800602540008e2703090006006898b027a05f4000831d062e21f455a8005063623fc0048021002201cc3a840218216099c00180110baa01340174003821a000c01283070b660e2401a4003804a1b1c001802d002713340054003804a0c5c012802d001a262c2098021001206842db85b304f600a418a813d00561f4c00980650006452409180b480570034012802d0016104c0108009034216cc18885b7098a09ec1398029062a018c07783c90126088403f80f9031a0ca406f802a804300940148315005a00344c5800b027a0c1c1788305082e0c4c2f384f70062131402583c90752019c010404b8b02000c11381f08063105c0058413027a16dc6918f3300620cd43e9403d81361302016c02505a200b4012906f062a00f4021c0091f5e179c067800d23921efc053403d805a00247d3800d062100d67d2800880672d140f78d5a805b40e401282f1062a116c114800d0712033c09082d9027a47246f4859d0622088c0d381e500ca004c3594025804a00b401f8008805b0094016804080630f2404e402d8576396c1cd4025801a0c6c09e8005001213e40128f11009e01f42f3832f202d00961a6831d001a04f400282230621004e0f280eb020d003605283030616003409b800b24321302006c0a5001a0abc2e186c1002616e401e401386060042006c31700260c0c00482af001a0c0c004800b026e2654098847d00a9007e002813c802700a40368303056e16e400482531f4a004c1848591053a017c19886111cc50046008802500de0214100813d04163ec437e872d021a025c04a801f08ee0aca006c011001a0102012c10d002a01b405f803b00460044004813d061a04dc7498f790732025c18d8605069a426408a88f5018a011c08781d5012a13d40738043086600c401a802d02850056011803280230c2c00482af021a00ec1298085040204f40918015030e02fc13e8175012e426408a8057003e081c06286ff00ea1a9490a86c1210e0044321829d02a6150a00ac085021a002c09b8f25012e007c103801500d622141f68190802b002c004810d04a6485404b81371e4a43f4157801500822c8c08e822e802b002c004810d012e04dc79290fd080204f483f8317004a037c8e4400d80520434036800b1ee2008c00f806f010a082c1008f2501a2164c15981cf233d001618b831b001a051400291c3001500361828303203200140258051062e00ec18380151d2e02b48e881212386006484c8e4d1d8e167447a8175003e0844076800d015e0bb40d690b30311003600f813b1482021c0d6800d05da2ab200ac115000a012c028803b00163de4874900d033e005429c804309ae016200ac53901cd0016025810d0032012c18b831b000a051407a4005803201840258051007603d4002807500d243a400a4069803203d4028847f08f6025476386dd083a10d408e40618032012c07a825509a9012e18d8f1100960c6c027807109a9012e02580d72385012e182830301323de40d780d505aa0c5c18d803b060e470c83d8115000e0184027808f217a3ebc2f3804b083a01dc0348d671b16024461e409985aa0c5c18d91c31ef23a4c7b2800700c2035c786804f033216d48c585e681230a040f240218042079408c810701f607c203bc47b02b5019e2da903a80c316dc12a902e80b32a0403a405588221202024c09101020302019c137001500c6018803303ba01842ea8147166500d66238bc502ca32b2018cc53196a05945e74025a23e06ec0b08163153d008e09e830d004618142dd85bd060e16cc2df840101b6002c79a8e91004a00c41898481082e13ba018c0230b6616ec1838605001600942df85bd1d220c3406d8f35027a200404b8206804b00ec7498f7920f6043a011c089004a10041338ec7004600c402491d322ce389c2448e9f003204f40e081a10faa105c25080bf061a0d3484c8f7911ea076c04b809f0c6e121c10380330ab647544698d75006a3142024c0230092100430384b708f6013c20e404988023b1c2c8825900620384303801923920f5c05f85e1009203cc05080c88063100413885908047008c20d8e268047100404a8ec7004644b48104023812a181c0188023067200647498f05017d00c6200859104b23b1c099402f839205b2016c5d5042d004e089838f00620a6c07b400b8d82004c0058009040a00bc009831d001600240cd813d0636016402a88f5069a02dc033827d021a04e404d8fa513c6109c19780690059019e038810c80b3004c0cd813d069a025403b402f862e004e005819b027a07e4017803b00b2043409c80190136109c00983d50746031a02cc13d03360332017c0e70179002e0cd813d0016) (ReplayFast.packedGroup 4 0x190002001400f80018006000400380250029001e0058001801200440008003000d002e0008003001a04f40028137019e262c54c91c901b201ec00580790022002415d8d07004219d420b80548017000c002800d01b2000406791c90622088c0048a99012e0224731807b041a04cc02d898b225a1efc09b813d017e360c23f82bb007e40cc08881a1098a010c24385b5075e02cc8e681b3007206e400580e9045a19e431a808d0aca2a8c0bb8f30801701ec00591290e7225a40a68b891816040c237400b8072000c05586790c6a02342b28f3102ee2d5c0818b8a800b000c00082d1003600ec04540018002002c2098003000a02fc00b800f003a105c0138023098a1b842db80130bc5008e000800b0826000c00280bf002e003c00e8027082e002472385c9001a262c09e848b075e0f2404b80890172106c1a0858d05ae00ec1898305057a07d414a8761036a00dc011802b12561f14014402b806e1d8414a8003104e00ac01681cd11ca04241ab80331cfd00b614a86cf0f6a39fa015c827006e1d8400180298e363bbc1b2835f1bcd008e01b8761052a000c06186df104e1c6c77783651b810076000800b0826000c00280bf002e003415d801d082e038478885e70092131200ec003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24853 : (runProg 6 (evenMask 217) (s24853,get4 s24853 0) p24853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h79 h95 h96 h106 h112 h118 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s24853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4848 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z5584,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7183,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u64 Z3219 64),Z7835,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R (R (R Z4995 u48 48) u79 79) u112 112),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1349,(R (R Z5847 u48 48) u112 112),Z1349,Z1349⟩,⟨(R (R Z2342 u101 101) u125 125),Z7303,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3550⟩,⟨⟨(R u4 Z551 4),Z5168,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1551 u78 78),Z6800,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2691,Z7438,Z2691,Z2691⟩,Z3792⟩,⟨⟨Z811,Z5371,Z811,Z811⟩,⟨(R u53 Z1879 53),Z6928,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2922 57),Z7627,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4886 u48 48) u78 78) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u95 Z1172 95),(R (R Z5691 u48 48) u112 112),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2196,Z7211,Z2196,Z2196⟩,Z3341⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5039 u48 48) u79 79) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1397,Z6715,Z1397,Z1397⟩,⟨Z2412,Z7339,Z2412,Z2412⟩,Z3593⟩,⟨⟨Z599,Z5216,Z599,Z599⟩,⟨Z1659,Z6827,Z1659,Z1659⟩,⟨(R u53 Z2726 53),Z7470,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3873⟩,⟨⟨(R Z914 u66 66),Z5429,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1963,Z6956,Z1963,Z1963⟩,⟨(R u57 Z3001 57),Z7667,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4663 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4905 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1222 96),(R (R Z5737 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2232,Z7238,Z2232,Z2232⟩,Z3428⟩,⟨⟨(R u68 Z373 68),Z5065,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1444,Z6752,Z1444,Z1444⟩,⟨(R (R Z2450 u79 79) u112 112),Z7375,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3683⟩,⟨⟨Z655,Z5277,Z655,Z655⟩,⟨Z1796,Z6864,Z1796,Z1796⟩,⟨(R u118 (R u117 Z2789 117) 118),Z7505,(R u118 (R u117 Z2789 117) 118),(R u118 (R u117 Z2789 117) 118)⟩,(R (R (R Z4021 u48 48) u78 78) u112 112)⟩,⟨⟨(R u4 Z980 4),(R (R Z5489 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2003,Z6986,Z2003,Z2003⟩,⟨(R u121 Z3039 121),Z7713,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R (R (R Z4744 u48 48) u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4932 u79 79),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1279 121),(R (R Z5819 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,Z7275,Z2278,Z2278⟩,Z3505⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z5101,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1508,Z6779,Z1508,Z1508⟩,⟨Z2623,Z7400,Z2623,Z2623⟩,Z3739⟩,⟨⟨Z712,Z5313,Z712,Z712⟩,⟨(R u4 Z1833 4),Z6909,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2876 64),Z7568,(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R (R Z4161 u48 48) u112 112)⟩,⟨⟨(R u68 Z1016 68),Z5553,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2056 u48 48),Z7023,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R Z3100 u122 122) u128 128),Z7763,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩,(R (R (R Z4777 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4855 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u118 Z1122 118),Z5658,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u121 Z2123 121),Z7189,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3265 64),Z7843,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z302,(R Z5008 u79 79),Z302,Z302⟩,⟨(R Z1367 u31 31),(R (R Z5851 u48 48) u112 112),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2347 u101 101) u125 125),Z7310,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3568⟩,⟨⟨(R u4 Z564 4),(R (R Z5174 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z6808,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2700,Z7447,Z2700,Z2700⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R (R Z5399 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6934,Z1928,Z1928⟩,⟨(R u57 Z2929 57),Z7639,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4528 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4890 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1189,Z5700,Z1189,Z1189⟩,⟨Z2212,Z7222,Z2212,Z2212⟩,Z3355⟩,⟨⟨(R u4 Z345 4),(R Z5043 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1416 u32 32),Z6719,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2416,Z7347,Z2416,Z2416⟩,Z3604⟩,⟨⟨Z611,(R (R Z5228 u48 48) u112 112),Z611,Z611⟩,⟨(R (R Z1706 u101 101) u113 113),Z6834,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨(R u53 Z2732 53),Z7476,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3877⟩,⟨⟨Z928,Z5448,Z928,Z928⟩,⟨(R u118 Z1967 118),Z6964,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u57 Z3011 57),Z7673,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4912 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1231,(R (R Z5789 u48 48) u112 112),Z1231,Z1231⟩,⟨Z2238,Z7245,Z2238,Z2238⟩,Z3465⟩,⟨⟨Z384,Z5074,Z384,Z384⟩,⟨(R Z1471 u31 31),Z6759,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7381,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3692⟩,⟨⟨Z662,Z5286,Z662,Z662⟩,⟨Z1808,Z6871,Z1808,Z1808⟩,⟨(R u53 Z2809 53),Z7509,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4080 u79 79)⟩,⟨⟨(R u4 Z987 4),(R (R Z5493 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2021,Z6994,Z2021,Z2021⟩,⟨Z3052,Z7720,Z3052,Z3052⟩,(R (R Z4748 u78 78) u79 79)⟩⟩,⟨⟨⟨(R (R Z225 u85 85) u101 101),(R (R (R Z4945 u48 48) u79 79) u112 112),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨Z1310,Z5830,Z1310,Z1310⟩,⟨Z2295,Z7281,Z2295,Z2295⟩,Z3533⟩,⟨⟨Z505,Z5112,Z505,Z505⟩,⟨Z1518,Z6783,Z1518,Z1518⟩,⟨Z2647,Z7418,Z2647,Z2647⟩,Z3763⟩,⟨⟨Z720,Z5326,Z720,Z720⟩,⟨(R u4 Z1838 4),Z6913,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2882 u54 54),Z7576,(R Z2882 u54 54),(R Z2882 u54 54)⟩,Z4193⟩,⟨⟨Z1076,Z5562,Z1076,Z1076⟩,⟨Z2066,Z7028,Z2066,Z2066⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7800,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R (R Z4806 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4876 u48 48) u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1139,(R (R Z5680 u48 48) u112 112),Z1139,Z1139⟩,⟨(R u106 (R u74 Z2166 74) 106),Z7194,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨Z317,(R Z5025 u79 79),Z317,Z317⟩,⟨(R u95 Z1374 95),Z5866,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2358,Z7322,Z2358,Z2358⟩,Z3577⟩,⟨⟨(R u68 Z580 68),Z5188,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z6818,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2709,Z7451,Z2709,Z2709⟩,Z3830⟩,⟨⟨Z877,Z5404,Z877,Z877⟩,⟨Z1935,Z6940,Z1935,Z1935⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z7646,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4895 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1210 96),Z5722,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2219,Z7227,Z2219,Z2219⟩,Z3375⟩,⟨⟨(R u4 Z352 4),(R Z5052 u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1424,Z6725,Z1424,Z1424⟩,⟨Z2420,Z7356,Z2420,Z2420⟩,Z3635⟩,⟨⟨Z645,Z5250,Z645,Z645⟩,⟨(R Z1734 u42 42),Z6842,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u118 (R u117 Z2781 117) 118),Z7481,(R u118 (R u117 Z2781 117) 118),(R u118 (R u117 Z2781 117) 118)⟩,Z3881⟩,⟨⟨Z966,Z5453,Z966,Z966⟩,⟨Z1982,Z6974,Z1982,Z1982⟩,⟨(R u57 Z3015 57),Z7683,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4733 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4917 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1248 57),(R (R Z5798 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z7252,Z2242,Z2242⟩,Z3471⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5081 u48 48) u112 112),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u95 Z1476 95),Z6767,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2582 u54 54),Z7386,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3722⟩,⟨⟨Z672,(R (R Z5294 u48 48) u112 112),Z672,Z672⟩,⟨Z1816,Z6878,Z1816,Z1816⟩,⟨(R u53 Z2819 53),Z7524,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R (R Z4096 u48 48) u79 79) u112 112)⟩,⟨⟨(R u68 Z1002 68),Z5505,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2028 u119 119),Z6998,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u64 Z3069 64),Z7742,(R u64 Z3069 64),(R u64 Z3069 64)⟩,(R Z4753 u78 78)⟩⟩,⟨⟨⟨Z251,(R Z4960 u79 79),Z251,Z251⟩,⟨(R u74 Z1317 74),(R (R Z5839 u48 48) u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2318,Z7290,Z2318,Z2318⟩,Z3539⟩,⟨⟨Z517,(R (R Z5131 u48 48) u112 112),Z517,Z517⟩,⟨(R u96 Z1527 96),Z6789,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2660 u113 113) u119 119),Z7424,(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩,Z3780⟩,⟨⟨(R Z730 u31 31),(R (R Z5333 u48 48) u112 112),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u68 Z1854 68),Z6919,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2904,Z7590,Z2904,Z2904⟩,Z4240⟩,⟨⟨Z1090,(R (R Z5568 u48 48) u112 112),Z1090,Z1090⟩,⟨(R Z2078 u112 112),Z7174,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3158,Z7810,Z3158,Z3158⟩,(R Z4820 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4882 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1155 u31 31),(R (R Z5687 u48 48) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z7199,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3323⟩,⟨⟨Z330,(R Z5035 u79 79),Z330,Z330⟩,⟨(R u95 Z1385 95),Z6253,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u106 Z2380 106),Z7332,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3585⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z5201 u48 48) u112 112),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6823,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2715,Z7464,Z2715,Z2715⟩,Z3854⟩,⟨⟨Z899,Z5419,Z899,Z899⟩,⟨(R Z1948 u54 54),Z6944,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2953 57),Z7660,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4657 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4900 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1217 96),(R (R Z5733 u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2223,Z7232,Z2223,Z2223⟩,Z3422⟩,⟨⟨(R u68 Z366 68),(R Z5056 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1431 96),Z6748,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2441,Z7360,Z2441,Z2441⟩,Z3651⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5256,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1761 u66 66),Z6846,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u118 (R u117 Z2785 117) 118),Z7489,(R u118 (R u117 Z2785 117) 118),(R u118 (R u117 Z2785 117) 118)⟩,Z3885⟩,⟨⟨Z970,(R (R Z5481 u48 48) u112 112),Z970,Z970⟩,⟨Z1995,Z6979,Z1995,Z1995⟩,⟨(R u121 Z3029 121),Z7692,(R u121 Z3029 121),(R u121 Z3029 121)⟩,(R (R Z4739 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z4928 u79 79),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u121 Z1271 121),Z5807,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2270 106),Z7268,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3495⟩,⟨⟨(R u65 Z428 65),Z5088,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1500,Z6774,Z1500,Z1500⟩,⟨Z2602,Z7392,Z2602,Z2602⟩,Z3733⟩,⟨⟨Z706,Z5299,Z706,Z706⟩,⟨(R u4 Z1825 4),Z6904,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2859,Z7549,Z2859,Z2859⟩,(R Z4116 u79 79)⟩,⟨⟨(R u68 Z1010 68),Z5531,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,Z7014,Z2033,Z2033⟩,⟨Z3087,Z7750,Z3087,Z3087⟩,(R (R (R Z4761 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨Z270,(R Z4976 u79 79),Z270,Z270⟩,⟨(R u74 Z1328 74),(R (R Z5843 u48 48) u112 112),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2322,Z7297,Z2322,Z2322⟩,Z3545⟩,⟨⟨Z543,Z5142,Z543,Z543⟩,⟨Z1533,Z6795,Z1533,Z1533⟩,⟨Z2667,Z7431,Z2667,Z2667⟩,Z3786⟩,⟨⟨Z760,Z5339,Z760,Z760⟩,⟨(R u68 Z1862 68),Z6924,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2917 57),Z7594,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4344 u48 48) u112 112)⟩,⟨⟨(R Z1100 u54 54),Z5573,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2082 u112 112),Z7178,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z3183 u54 54),Z7824,(R Z3183 u54 54),(R Z3183 u54 54)⟩,(R (R (R Z4842 u48 48) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4850 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u118 Z1118 118),Z5586,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7184,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3237 u31 31),Z7837,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z281,(R Z4998 u79 79),Z281,Z281⟩,⟨(R Z1363 u31 31),(R (R Z5848 u48 48) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2344 u125 125),Z7304,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3551⟩,⟨⟨(R u4 Z554 4),Z5169,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z6801,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2694,Z7439,Z2694,Z2694⟩,Z3799⟩,⟨⟨(R u1 Z814 1),(R (R Z5383 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),Z6929,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2926 57),Z7633,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4485 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4887 u48 48) u78 78) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1178 u85 85) u119 119),(R (R Z5692 u48 48) u112 112),(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z2198,Z7216,Z2198,Z2198⟩,Z3351⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5040 u48 48) u79 79) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1398,Z6716,Z1398,Z1398⟩,⟨Z2413,Z7340,Z2413,Z2413⟩,Z3594⟩,⟨⟨Z602,Z5220,Z602,Z602⟩,⟨(R u1 Z1663 1),Z6829,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z7471,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3874⟩,⟨⟨(R Z915 u66 66),Z5443,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u118 Z1964 118),Z6959,(R u118 Z1964 118),(R u118 Z1964 118)⟩,⟨(R u57 Z3002 57),Z7668,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4665 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4907 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1223 96),Z5741,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2234,Z7242,Z2234,Z2234⟩,Z3456⟩,⟨⟨(R u68 Z377 68),(R (R Z5066 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1447,Z6754,Z1447,Z1447⟩,⟨(R (R Z2451 u79 79) u112 112),Z7377,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3684⟩,⟨⟨Z656,(R (R Z5278 u48 48) u112 112),Z656,Z656⟩,⟨Z1802,Z6865,Z1802,Z1802⟩,⟨(R u118 Z2805 118),Z7506,(R u118 Z2805 118),(R u118 Z2805 118)⟩,(R (R (R Z4023 u48 48) u78 78) u112 112)⟩,⟨⟨(R u4 Z982 4),(R (R Z5490 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2008,Z6987,Z2008,Z2008⟩,⟨(R u121 Z3040 121),Z7714,(R u121 Z3040 121),(R u121 Z3040 121)⟩,(R (R Z4745 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4933 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R (R Z5820 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),Z7278,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3527⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z5103,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1509,Z6780,Z1509,Z1509⟩,⟨Z2634,Z7405,Z2634,Z2634⟩,Z3741⟩,⟨⟨Z714,Z5319,Z714,Z714⟩,⟨(R u4 Z1834 4),Z6910,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 Z2877 64),Z7571,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R (R Z4164 u48 48) u112 112)⟩,⟨⟨(R u53 Z1027 53),Z5555,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2059,Z7024,Z2059,Z2059⟩,⟨(R (R Z3101 u122 122) u128 128),Z7764,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩,(R (R (R Z4792 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4869 u48 48) u78 78) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1123 u85 85),Z5659,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u121 Z2126 121),Z7190,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3266 64),Z7844,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z303,(R Z5009 u79 79),Z303,Z303⟩,⟨(R u95 Z1368 95),(R (R Z5852 u48 48) u112 112),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2348,Z7315,Z2348,Z2348⟩,Z3570⟩,⟨⟨(R u4 Z566 4),(R (R Z5175 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z6811,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2701,Z7448,Z2701,Z2701⟩,Z3809⟩,⟨⟨(R u65 Z851 65),(R (R Z5400 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1929,Z6935,Z1929,Z1929⟩,⟨(R u121 Z2937 121),Z7640,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4540⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4891 u78 78),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z1203 u32 32),Z5704,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2214,Z7223,Z2214,Z2214⟩,Z3357⟩,⟨⟨(R u4 Z346 4),(R Z5044 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1419 u32 32),Z6720,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2417,Z7348,Z2417,Z2417⟩,Z3613⟩,⟨⟨Z613,Z5229,Z613,Z613⟩,⟨Z1712,Z6835,Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z7477,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3878⟩,⟨⟨Z935,Z5449,Z935,Z935⟩,⟨(R u118 Z1970 118),Z6965,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u57 Z3012 57),Z7674,(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4680⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4913 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,Z5790,Z1235,Z1235⟩,⟨Z2239,Z7246,Z2239,Z2239⟩,Z3467⟩,⟨⟨(R u1 Z398 1),Z5076,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1472,Z6760,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7383,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3718⟩,⟨⟨Z666,Z5290,Z666,Z666⟩,⟨Z1813,Z6872,Z1813,Z1813⟩,⟨(R u53 Z2810 53),Z7510,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4092 u79 79)⟩,⟨⟨(R u4 Z989 4),Z5495,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6995,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u64 Z3064 64),Z7723,(R u64 Z3064 64),(R u64 Z3064 64)⟩,(R (R Z4749 u78 78) u79 79)⟩⟩,⟨⟨⟨Z248,(R Z4948 u79 79),Z248,Z248⟩,⟨(R Z1311 u10 10),Z5833,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2299,Z7283,Z2299,Z2299⟩,Z3534⟩,⟨⟨Z512,Z5113,Z512,Z512⟩,⟨Z1519,Z6785,Z1519,Z1519⟩,⟨Z2648,Z7419,Z2648,Z2648⟩,Z3775⟩,⟨⟨Z723,Z5328,Z723,Z723⟩,⟨(R u68 Z1848 68),Z6914,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u118 Z2897 118),Z7581,(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z4196⟩,⟨⟨Z1077,Z5565,Z1077,Z1077⟩,⟨Z2068,Z7031,Z2068,Z2068⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7803,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4812 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4879 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1151 u31 31),Z5682,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z7196,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩,⟨⟨Z323,(R (R (R Z5029 u48 48) u79 79) u112 112),Z323,Z323⟩,⟨Z1377,Z5989,Z1377,Z1377⟩,⟨Z2368,Z7328,Z2368,Z2368⟩,Z3578⟩,⟨⟨(R u68 Z581 68),Z5189,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z6819,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2710,Z7461,Z2710,Z2710⟩,Z3835⟩,⟨⟨Z882,Z5406,Z882,Z882⟩,⟨Z1937,Z6941,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z7647,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4649 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4897 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1213 96),(R (R Z5725 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,Z7228,Z2220,Z2220⟩,Z3378⟩,⟨⟨(R u4 Z353 4),(R Z5053 u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1425 96),Z6726,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2421,Z7357,Z2421,Z2421⟩,Z3641⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5251 u48 48) u112 112),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u106 Z1743 106),Z6843,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u118 (R u117 Z2782 117) 118),Z7483,(R u118 (R u117 Z2782 117) 118),(R u118 (R u117 Z2782 117) 118)⟩,Z3882⟩,⟨⟨Z967,(R (R Z5457 u48 48) u112 112),Z967,Z967⟩,⟨Z1983,Z6975,Z1983,Z1983⟩,⟨(R u121 Z3026 121),Z7685,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R (R Z4734 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4919 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1265 121),(R (R Z5799 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7253,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3472⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5084,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1479,Z6768,Z1479,Z1479⟩,⟨(R Z2585 u54 54),Z7388,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3727⟩,⟨⟨(R Z675 u10 10),(R (R Z5295 u48 48) u112 112),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1817,Z6879,Z1817,Z1817⟩,⟨(R u53 Z2820 53),Z7525,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4100 u79 79)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5525 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2029 u101 101) u119 119),Z7009,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u64 Z3070 64),Z7743,(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R Z4756 u78 78)⟩⟩,⟨⟨⟨Z253,(R (R (R Z4972 u48 48) u79 79) u112 112),Z253,Z253⟩,⟨(R u74 Z1320 74),(R (R Z5840 u48 48) u112 112),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2319,Z7294,Z2319,Z2319⟩,Z3540⟩,⟨⟨Z518,Z5133,Z518,Z518⟩,⟨(R u96 Z1528 96),Z6790,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2661 u113 113) u119 119),Z7428,(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩,Z3782⟩,⟨⟨(R Z731 u31 31),Z5334,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u68 Z1857 68),Z6920,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2910 u119 119) u128 128),Z7591,(R (R Z2910 u119 119) u128 128),(R (R Z2910 u119 119) u128 128)⟩,Z4248⟩,⟨⟨Z1093,(R (R Z5569 u48 48) u112 112),Z1093,Z1093⟩,⟨Z2079,Z7175,Z2079,Z2079⟩,⟨(R u64 Z3170 64),Z7812,(R u64 Z3170 64),(R u64 Z3170 64)⟩,(R Z4822 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4883 u48 48) u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u95 Z1160 95),(R (R Z5688 u48 48) u112 112),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z7200,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,Z3331⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5036 u48 48) u79 79) u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u95 Z1386 95),Z6281,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u106 Z2391 106),Z7333,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3586⟩,⟨⟨(R u68 Z589 68),Z5210,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6824,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2716,Z7465,Z2716,Z2716⟩,Z3861⟩,⟨⟨Z908,Z5422,Z908,Z908⟩,⟨(R Z1949 u54 54),Z6949,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2955 57),Z7661,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4659 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4901 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1218,(R (R Z5734 u48 48) u112 112),Z1218,Z1218⟩,⟨Z2225,Z7234,Z2225,Z2225⟩,Z3424⟩,⟨⟨(R u68 Z367 68),Z5057,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1433 96),Z6749,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2444,Z7371,Z2444,Z2444⟩,Z3671⟩,⟨⟨(R Z650 u78 78),(R (R Z5261 u48 48) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1765,Z6859,Z1765,Z1765⟩,⟨(R u118 (R u117 Z2786 117) 118),Z7490,(R u118 (R u117 Z2786 117) 118),(R u118 (R u117 Z2786 117) 118)⟩,Z3886⟩,⟨⟨(R u4 Z973 4),Z5482,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1998,Z6980,Z1998,Z1998⟩,⟨(R u121 Z3036 121),Z7693,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R Z4740 u78 78) u79 79)⟩⟩,⟨⟨⟨Z175,(R Z4929 u79 79),Z175,Z175⟩,⟨(R u121 Z1274 121),Z5812,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2271 106),Z7269,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3498⟩,⟨⟨(R u65 Z430 65),Z5090,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1505,Z6775,Z1505,Z1505⟩,⟨(R u118 Z2605 118),Z7393,(R u118 Z2605 118),(R u118 Z2605 118)⟩,Z3735⟩,⟨⟨Z707,Z5307,Z707,Z707⟩,⟨(R u4 Z1827 4),Z6905,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2866,Z7552,Z2866,Z2866⟩,(R Z4120 u79 79)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5535 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u48 48),Z7016,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3088,Z7755,Z3088,Z3088⟩,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z4977 u79 79),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u74 Z1331 74),(R (R Z5844 u48 48) u112 112),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2325,Z7299,Z2325,Z2325⟩,Z3546⟩,⟨⟨(R Z544 u79 79),Z5146,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1537 96),Z6796,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2668,Z7432,Z2668,Z2668⟩,Z3787⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5356 u48 48) u112 112),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u68 Z1863 68),Z6925,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2918 57),Z7612,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4393 u48 48) u112 112)⟩,⟨⟨(R Z1101 u54 54),Z5574,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2083,Z7180,Z2083,Z2083⟩,⟨(R u118 Z3204 118),Z7827,(R u118 Z3204 118),(R u118 Z3204 118)⟩,(R Z4844 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4852 u48 48) u78 78) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u118 Z1120 118),Z5654,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7185,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u95 Z3256 95),Z7838,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z289,(R Z5000 u79 79),Z289,Z289⟩,⟨(R Z1364 u31 31),(R (R Z5849 u48 48) u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2345 u101 101) u125 125),Z7305,(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3563⟩,⟨⟨(R u4 Z555 4),(R (R Z5172 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z6802,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2697,Z7440,Z2697,Z2697⟩,Z3801⟩,⟨⟨(R u1 Z817 1),(R (R Z5390 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6930,Z1924,Z1924⟩,⟨(R u57 Z2927 57),Z7636,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4888 u48 48) u78 78) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z5694,Z1182,Z1182⟩,⟨Z2207,Z7217,Z2207,Z2207⟩,Z3352⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5041 u48 48) u79 79) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1403,Z6717,Z1403,Z1403⟩,⟨Z2414,Z7341,Z2414,Z2414⟩,Z3595⟩,⟨⟨Z603,Z5221,Z603,Z603⟩,⟨(R u65 Z1689 65),Z6832,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z7474,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3875⟩,⟨⟨(R Z916 u66 66),Z5446,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1965,Z6960,Z1965,Z1965⟩,⟨(R u57 Z3003 57),Z7669,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4667 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4909 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1226 96),Z5748,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2236,Z7243,Z2236,Z2236⟩,Z3462⟩,⟨⟨(R u68 Z378 68),Z5069,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1469 u31 31),Z6757,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7379,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3690⟩,⟨⟨Z660,Z5283,Z660,Z660⟩,⟨Z1803,Z6869,Z1803,Z1803⟩,⟨(R u53 Z2807 53),Z7507,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R (R Z4024 u48 48) u78 78) u112 112)⟩,⟨⟨(R u4 Z984 4),(R (R Z5491 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2010,Z6988,Z2010,Z2010⟩,⟨(R u121 Z3041 121),Z7718,(R u121 Z3041 121),(R u121 Z3041 121)⟩,(R (R Z4746 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4936 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1282,(R (R Z5821 u48 48) u112 112),Z1282,Z1282⟩,⟨(R u106 Z2284 106),Z7279,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3530⟩,⟨⟨Z493,Z5104,Z493,Z493⟩,⟨Z1510,Z6781,Z1510,Z1510⟩,⟨Z2635,Z7407,Z2635,Z2635⟩,Z3746⟩,⟨⟨Z716,(R (R Z5320 u48 48) u112 112),Z716,Z716⟩,⟨(R u4 Z1836 4),Z6911,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2878,Z7572,Z2878,Z2878⟩,Z4165⟩,⟨⟨(R u53 Z1032 53),Z5557,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2060,Z7025,Z2060,Z2060⟩,⟨(R Z3102 u122 122),Z7797,(R Z3102 u122 122),(R Z3102 u122 122)⟩,(R Z4801 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4872 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1129,(R (R Z5673 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z7191,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3269 64)⟩,⟨⟨Z304,(R Z5010 u79 79),Z304,Z304⟩,⟨Z1370,Z5855,Z1370,Z1370⟩,⟨Z2356,Z7316,Z2356,Z2356⟩,Z3574⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z5176 u48 48) u112 112),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z6813,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2703,Z7449,Z2703,Z2703⟩,Z3823⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z5401 u48 48) u112 112),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨Z1931,Z6936,Z1931,Z1931⟩,⟨(R u121 Z2938 121),Z7641,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4893 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1207 u32 32),Z5705,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2215,Z7224,Z2215,Z2215⟩,Z3359⟩,⟨⟨(R u4 Z347 4),(R Z5047 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1420 u32 32),Z6721,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,Z7349,Z2418,Z2418⟩,Z3620⟩,⟨⟨Z615,Z5233,Z615,Z615⟩,⟨Z1718,Z6840,Z1718,Z1718⟩,⟨(R (R u53 Z2736 53) u54 54),Z7479,(R (R u53 Z2736 53) u54 54),(R (R u53 Z2736 53) u54 54)⟩,Z3879⟩,⟨⟨Z938,Z5450,Z938,Z938⟩,⟨(R Z1972 u101 101),Z6971,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u57 Z3013 57),Z7675,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4696⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4914 u48 48) u79 79) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),Z5794,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z7250,Z2240,Z2240⟩,Z3469⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5077,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1473 u31 31),Z6761,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2560,Z7384,Z2560,Z2560⟩,Z3719⟩,⟨⟨Z667,(R (R Z5292 u48 48) u112 112),Z667,Z667⟩,⟨Z1814,Z6874,Z1814,Z1814⟩,⟨(R u53 Z2817 53),Z7512,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R (R Z4093 u48 48) u79 79) u112 112)⟩,⟨⟨(R u4 Z990 4),Z5500,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6996,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u64 Z3065 64),Z7727,(R u64 Z3065 64),(R u64 Z3065 64)⟩,(R (R Z4750 u78 78) u79 79)⟩⟩,⟨⟨⟨Z249,(R Z4950 u79 79),Z249,Z249⟩,⟨(R Z1313 u10 10),Z5835,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2304,Z7284,Z2304,Z2304⟩,Z3536⟩,⟨⟨Z514,Z5127,Z514,Z514⟩,⟨Z1520,Z6787,Z1520,Z1520⟩,⟨Z2649,Z7421,Z2649,Z2649⟩,Z3776⟩,⟨⟨(R Z728 u31 31),Z5329,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u68 Z1851 68),Z6915,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u118 Z2898 118),Z7582,(R u118 Z2898 118),(R u118 Z2898 118)⟩,(R (R Z4225 u48 48) u112 112)⟩,⟨⟨Z1087,(R (R Z5566 u48 48) u112 112),Z1087,Z1087⟩,⟨Z2072,Z7034,Z2072,Z2072⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7805,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4814 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4880 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1153 u31 31),Z5684,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z7197,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩,⟨⟨(R Z328 u79 79),(R Z5032 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u95 Z1378 95),Z6217,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2374 u42 42) u48 48),Z7329,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3579⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z5190,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z6821,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2713,Z7462,Z2713,Z2713⟩,Z3837⟩,⟨⟨Z885,Z5413,Z885,Z885⟩,⟨Z1939,Z6942,Z1939,Z1939⟩,⟨(R u57 Z2948 57),Z7648,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4898 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1215,Z5728,Z1215,Z1215⟩,⟨Z2221,Z7230,Z2221,Z2221⟩,Z3382⟩,⟨⟨(R u68 Z361 68),(R Z5054 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1426 96),Z6727,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2438,Z7358,Z2438,Z2438⟩,Z3645⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5252,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u106 Z1749 106),Z6844,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u118 (R u117 Z2783 117) 118),Z7484,(R u118 (R u117 Z2783 117) 118),(R u118 (R u117 Z2783 117) 118)⟩,Z3883⟩,⟨⟨Z968,Z5473,Z968,Z968⟩,⟨Z1984,Z6976,Z1984,Z1984⟩,⟨(R u121 Z3027 121),Z7690,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R (R Z4735 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4923 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),(R (R Z5800 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2266 u42 42),Z7254,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3489⟩,⟨⟨(R u65 Z424 65),Z5086,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1485 95),Z6769,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u118 Z2598 118),Z7389,(R u118 Z2598 118),(R u118 Z2598 118)⟩,Z3729⟩,⟨⟨Z676,(R (R Z5296 u48 48) u112 112),Z676,Z676⟩,⟨Z1818,Z6901,Z1818,Z1818⟩,⟨(R u53 Z2821 53),Z7526,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4108 u79 79)⟩,⟨⟨(R u68 Z1006 68),Z5526,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z7010,Z2030,Z2030⟩,⟨(R u64 Z3071 64),Z7748,(R u64 Z3071 64),(R u64 Z3071 64)⟩,(R Z4757 u78 78)⟩⟩,⟨⟨⟨Z258,(R Z4973 u79 79),Z258,Z258⟩,⟨(R u74 Z1322 74),(R (R Z5841 u48 48) u112 112),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2320,Z7295,Z2320,Z2320⟩,Z3542⟩,⟨⟨(R Z540 u79 79),Z5134,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1530 96),Z6791,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2665 u113 113) u119 119),Z7429,(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩,Z3783⟩,⟨⟨Z758,Z5336,Z758,Z758⟩,⟨(R u68 Z1859 68),Z6921,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2914 57),Z7592,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4285 u48 48) u112 112)⟩,⟨⟨(R Z1098 u54 54),(R (R Z5570 u48 48) u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2080 u112 112),Z7176,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u64 Z3171 64),Z7819,(R u64 Z3171 64),(R u64 Z3171 64)⟩,(R Z4823 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4884 u48 48) u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R (R Z5689 u48 48) u112 112),Z1161,Z1161⟩,⟨(R (R u106 Z2183 106) u122 122),Z7203,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3337⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5037 u48 48) u79 79) u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1391,Z6553,Z1391,Z1391⟩,⟨(R (R Z2398 u78 78) u112 112),Z7337,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3589⟩,⟨⟨(R u68 Z590 68),Z5214,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6825,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2717,Z7468,Z2717,Z2717⟩,Z3866⟩,⟨⟨(R Z911 u66 66),(R (R Z5424 u48 48) u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1950 u54 54),Z6953,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2999,Z7663,Z2999,Z2999⟩,(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4902 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1219 96),(R (R Z5735 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2226,Z7235,Z2226,Z2226⟩,Z3425⟩,⟨⟨(R u68 Z371 68),Z5058,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1438 96),Z6750,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2448 u112 112),Z7372,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3675⟩,⟨⟨(R Z651 u79 79),Z5263,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1782,Z6860,Z1782,Z1782⟩,⟨(R u118 (R u117 Z2787 117) 118),Z7501,(R u118 (R u117 Z2787 117) 118),(R u118 (R u117 Z2787 117) 118)⟩,Z3890⟩,⟨⟨(R u4 Z976 4),Z5486,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2001,Z6982,Z2001,Z2001⟩,⟨(R u121 Z3037 121),Z7695,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4742 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4930 u48 48) u79 79) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1276 121),Z5814,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2272 106),Z7272,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R (R Z5095 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1506,Z6776,Z1506,Z1506⟩,⟨(R (R Z2610 u113 113) u122 122),Z7395,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3737⟩,⟨⟨Z709,Z5308,Z709,Z709⟩,⟨(R u4 Z1828 4),Z6906,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2868 64),Z7554,(R u64 Z2868 64),(R u64 Z2868 64)⟩,Z4125⟩,⟨⟨(R u68 Z1013 68),Z5536,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2053,Z7019,Z2053,Z2053⟩,⟨Z3098,Z7759,Z3098,Z3098⟩,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z4978 u79 79),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R Z1336 u122 122),(R (R Z5845 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2328,Z7301,Z2328,Z2328⟩,Z3547⟩,⟨⟨(R Z545 u79 79),(R (R Z5158 u48 48) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1539 96),Z6798,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2671,Z7434,Z2671,Z2671⟩,Z3789⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z5364,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u68 Z1864 68),Z6926,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2920 57),Z7619,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R Z1102 u54 54),Z5576,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2095 57),Z7181,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7833,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,(R Z4845 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4854 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u118 Z1121 118),(R (R Z5656 u48 48) u112 112),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u121 Z2121 121),Z7186,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7840,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z301,(R (R (R Z5005 u48 48) u79 79) u112 112),Z301,Z301⟩,⟨(R Z1366 u31 31),(R (R Z5850 u48 48) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2346 u101 101) u125 125),Z7309,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3566⟩,⟨⟨(R u4 Z563 4),(R (R Z5173 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z6803,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2698,Z7441,Z2698,Z2698⟩,Z3803⟩,⟨⟨(R u65 Z840 65),(R (R Z5397 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1926,Z6933,Z1926,Z1926⟩,⟨(R u57 Z2928 57),Z7637,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4889 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,Z5698,Z1186,Z1186⟩,⟨Z2210,Z7220,Z2210,Z2210⟩,Z3353⟩,⟨⟨(R u4 Z341 4),(R Z5042 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1415 u32 32),Z6718,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2415,Z7343,Z2415,Z2415⟩,Z3596⟩,⟨⟨Z609,Z5223,Z609,Z609⟩,⟨(R u65 Z1700 65),Z6833,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),Z7475,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3876⟩,⟨⟨Z917,(R (R Z5447 u48 48) u112 112),Z917,Z917⟩,⟨(R u118 Z1966 118),Z6961,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u57 Z3010 57),Z7671,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4910 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1228 96),Z5750,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2237,Z7244,Z2237,Z2237⟩,Z3464⟩,⟨⟨(R u68 Z379 68),Z5073,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1470 u31 31),Z6758,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7380,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3691⟩,⟨⟨Z661,(R (R Z5285 u48 48) u112 112),Z661,Z661⟩,⟨Z1805,Z6870,Z1805,Z1805⟩,⟨(R u53 Z2808 53),Z7508,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z5492 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2012,Z6989,Z2012,Z2012⟩,⟨Z3050,Z7719,Z3050,Z3050⟩,(R (R Z4747 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4938 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,(R (R Z5822 u48 48) u112 112),Z1288,Z1288⟩,⟨(R Z2293 u112 112),Z7280,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3531⟩,⟨⟨Z499,(R (R Z5108 u48 48) u112 112),Z499,Z499⟩,⟨Z1517,Z6782,Z1517,Z1517⟩,⟨Z2639,Z7412,Z2639,Z2639⟩,Z3756⟩,⟨⟨Z718,Z5325,Z718,Z718⟩,⟨(R u4 Z1837 4),Z6912,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 Z2879 64),Z7575,(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z4172⟩,⟨⟨(R u53 Z1038 53),(R (R Z5559 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2062,Z7027,Z2062,Z2062⟩,⟨(R (R Z3104 u122 122) u128 128),Z7798,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩,(R Z4805 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4875 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1135,Z5676,Z1135,Z1135⟩,⟨(R u106 Z2164 106),Z7192,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u64 Z3275 64)⟩,⟨⟨Z306,(R (R (R Z5022 u48 48) u79 79) u112 112),Z306,Z306⟩,⟨(R u95 Z1373 95),Z5860,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2357,Z7321,Z2357,Z2357⟩,Z3575⟩,⟨⟨(R u68 Z577 68),(R (R Z5177 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u95 Z1594 95),Z6814,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2707,Z7450,Z2707,Z2707⟩,Z3829⟩,⟨⟨Z864,(R (R Z5402 u48 48) u112 112),Z864,Z864⟩,⟨Z1933,Z6938,Z1933,Z1933⟩,⟨(R u121 Z2944 121),Z7645,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4608⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4894 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1208 u32 32),(R (R Z5718 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2216,Z7225,Z2216,Z2216⟩,Z3373⟩,⟨⟨(R u4 Z351 4),(R Z5048 u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1421 96),Z6724,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2419,Z7350,Z2419,Z2419⟩,Z3633⟩,⟨⟨Z644,Z5247,Z644,Z644⟩,⟨Z1724,Z6841,Z1724,Z1724⟩,⟨(R u118 (R u117 Z2780 117) 118),Z7480,(R u118 (R u117 Z2780 117) 118),(R u118 (R u117 Z2780 117) 118)⟩,Z3880⟩,⟨⟨Z964,Z5452,Z964,Z964⟩,⟨Z1977,Z6972,Z1977,Z1977⟩,⟨(R u57 Z3014 57),Z7682,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4704⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4916 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),(R (R Z5796 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z7251,Z2241,Z2241⟩,Z3470⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5079,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u95 Z1474 95),Z6764,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R Z2581 u54 54),Z7385,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3721⟩,⟨⟨Z668,(R (R Z5293 u48 48) u112 112),Z668,Z668⟩,⟨Z1815,Z6876,Z1815,Z1815⟩,⟨(R u53 Z2818 53),Z7520,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R (R Z4095 u48 48) u79 79) u112 112)⟩,⟨⟨(R u68 Z999 68),Z5504,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6997,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3068,Z7741,Z3068,Z3068⟩,(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z250,(R (R (R Z4959 u48 48) u79 79) u112 112),Z250,Z250⟩,⟨Z1316,(R (R Z5838 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2316,Z7287,Z2316,Z2316⟩,Z3538⟩,⟨⟨Z515,Z5129,Z515,Z515⟩,⟨(R Z1522 u32 32),Z6788,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2659,Z7423,Z2659,Z2659⟩,Z3778⟩,⟨⟨(R Z729 u31 31),Z5331,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u68 Z1853 68),Z6917,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u118 Z2901 118),Z7586,(R u118 Z2901 118),(R u118 Z2901 118)⟩,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨Z1088,(R (R Z5567 u48 48) u112 112),Z1088,Z1088⟩,⟨(R Z2077 u112 112),Z7173,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7806,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R (R Z4819 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4881 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u31 31),Z5685,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z7198,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,Z3317⟩,⟨⟨(R Z329 u79 79),(R Z5034 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u95 Z1379 95),Z6221,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u106 Z2379 106),Z7330,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3583⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z5193,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6822,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2714,Z7463,Z2714,Z2714⟩,Z3840⟩,⟨⟨Z895,Z5417,Z895,Z895⟩,⟨Z1942,Z6943,Z1942,Z1942⟩,⟨(R u57 Z2951 57),Z7649,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4656 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4899 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1216 96),Z5730,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2222,Z7231,Z2222,Z2222⟩,Z3385⟩,⟨⟨(R u68 Z365 68),(R Z5055 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1427 96),Z6728,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2439,Z7359,Z2439,Z2439⟩,Z3647⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5254,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u106 Z1755 106),Z6845,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u118 (R u117 Z2784 117) 118),Z7486,(R u118 (R u117 Z2784 117) 118),(R u118 (R u117 Z2784 117) 118)⟩,Z3884⟩,⟨⟨Z969,(R (R Z5474 u48 48) u112 112),Z969,Z969⟩,⟨Z1986,Z6978,Z1986,Z1986⟩,⟨(R u121 Z3028 121),Z7691,(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R (R Z4737 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4926 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),(R (R Z5801 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7266,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3491⟩,⟨⟨(R u65 Z427 65),Z5087,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u85 85) u125 125),Z6773,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨(R u118 Z2599 118),Z7390,(R u118 Z2599 118),(R u118 Z2599 118)⟩,Z3730⟩,⟨⟨(R Z677 u10 10),(R (R Z5297 u48 48) u112 112),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u4 Z1822 4),Z6902,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),Z7528,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4112 u79 79)⟩,⟨⟨(R u68 Z1008 68),Z5528,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2031,Z7013,Z2031,Z2031⟩,⟨Z3086,Z7749,Z3086,Z3086⟩,(R Z4760 u78 78)⟩⟩,⟨⟨⟨Z264,(R Z4975 u79 79),Z264,Z264⟩,⟨(R u74 Z1326 74),(R (R Z5842 u48 48) u112 112),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2321,Z7296,Z2321,Z2321⟩,Z3543⟩,⟨⟨(R Z541 u79 79),(R (R Z5141 u48 48) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1531,Z6794,Z1531,Z1531⟩,⟨Z2666,Z7430,Z2666,Z2666⟩,Z3784⟩,⟨⟨Z759,Z5338,Z759,Z759⟩,⟨(R u68 Z1860 68),Z6922,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),Z7593,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4288 u48 48) u112 112)⟩,⟨⟨(R Z1099 u54 54),(R (R Z5571 u48 48) u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2081 u112 112),Z7177,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u64 Z3174 64),Z7823,(R u64 Z3174 64),(R u64 Z3174 64)⟩,(R Z4825 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4885 u48 48) u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u95 Z1163 95),(R (R Z5690 u48 48) u112 112),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2189,Z7205,Z2189,Z2189⟩,Z3339⟩,⟨⟨Z334,(R (R (R Z5038 u48 48) u79 79) u112 112),Z334,Z334⟩,⟨Z1394,Z6714,Z1394,Z1394⟩,⟨Z2401,Z7338,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u68 Z592 68),(R (R Z5215 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6826,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2718,Z7469,Z2718,Z2718⟩,Z3868⟩,⟨⟨(R Z913 u66 66),Z5425,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u118 Z1962 118),Z6955,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u57 Z3000 57),Z7665,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4661 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4903 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1221,(R (R Z5736 u48 48) u112 112),Z1221,Z1221⟩,⟨Z2228,Z7236,Z2228,Z2228⟩,Z3427⟩,⟨⟨(R u68 Z372 68),Z5061,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1439 96),Z6751,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7373,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3677⟩,⟨⟨Z654,Z5264,Z654,Z654⟩,⟨Z1787,Z6863,Z1787,Z1787⟩,⟨(R u118 (R u117 Z2788 117) 118),Z7504,(R u118 (R u117 Z2788 117) 118),(R u118 (R u117 Z2788 117) 118)⟩,Z3892⟩,⟨⟨(R u4 Z978 4),(R (R Z5488 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2002,Z6985,Z2002,Z2002⟩,⟨(R u121 Z3038 121),Z7712,(R u121 Z3038 121),(R u121 Z3038 121)⟩,(R (R Z4743 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4931 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1277 121),(R (R Z5817 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2276,Z7274,Z2276,Z2276⟩,Z3503⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z5100,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1507,Z6777,Z1507,Z1507⟩,⟨Z2613,Z7399,Z2613,Z2613⟩,Z3738⟩,⟨⟨Z710,Z5310,Z710,Z710⟩,⟨(R u4 Z1831 4),Z6907,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2869,Z7567,Z2869,Z2869⟩,Z4133⟩,⟨⟨(R u68 Z1015 68),(R (R Z5552 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2055 u48 48),Z7020,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3099 u122 122) u128 128),Z7761,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R Z4994 u79 79),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1341,(R (R Z5846 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2334,Z7302,Z2334,Z2334⟩,Z3548⟩,⟨⟨Z546,(R (R Z5165 u48 48) u112 112),Z546,Z546⟩,⟨(R u96 Z1541 96),Z6799,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2677,Z7437,Z2677,Z2677⟩,Z3791⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z5366 u48 48) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u53 Z1874 53),Z6927,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2921 57),Z7620,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4412⟩,⟨⟨Z1113,Z5582,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7182,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3211,Z7834,Z3211,Z3211⟩,(R Z4846 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24853 ok24853)
