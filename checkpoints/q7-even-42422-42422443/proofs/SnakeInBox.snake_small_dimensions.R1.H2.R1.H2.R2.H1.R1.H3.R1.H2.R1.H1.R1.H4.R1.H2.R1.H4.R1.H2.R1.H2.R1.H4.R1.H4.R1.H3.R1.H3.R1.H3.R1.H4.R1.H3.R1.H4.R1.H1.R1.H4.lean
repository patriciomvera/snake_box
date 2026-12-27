import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s22512 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1026916381478387758) (lf 286725) (lf 286725)) (node (lf 90671650296583557193433100) (lf 1135033558256893980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728707) (lf 1130506872911527992) (lf 1728707) (lf 1728707)) (lf 1024123)) (node (node (lf 122891) (lf 963872583764852794) (lf 122891) (lf 122891)) (node (lf 31339638464533) (lf 8412553066105004310580) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825364418639) (lf 7231871351402665394188) (lf 69825364418639) (lf 69825364418639)) (lf 3260721)) (node (node (lf 5838675991) (lf 1135024762163740677) (lf 5838675991) (lf 5838675991)) (node (lf 12685107381) (lf 9371981919621785370682) (lf 12685107381) (lf 12685107381)) (node (lf 16175145189) (lf 8191291195521168441358) (lf 16175145189) (lf 16175145189)) (lf 3228009)) (node (node (lf 55528894341157) (lf 981880382318559260) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 882783598934523918) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 6125057710773940551712) (lf 17114734831) (lf 17114734831)) (lf 117656804573212))) (node (node (node (lf 1597603) (lf 918833288956182580) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 819749695416352812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106587159) (lf 1022431477910601798) (lf 48934106587159) (lf 48934106587159)) (lf 2089087)) (node (node (lf 7527046280383705464964) (lf 1144016568860000314) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772698647) (lf 8043618185729653817398) (lf 31339772698647) (lf 31339772698647)) (node (lf 14899871904) (lf 7674737324360576057356) (lf 14899871904) (lf 14899871904)) (lf 3359035)) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 1548465) (lf 1135024762163740750) (lf 1548465) (lf 1548465)) (node (lf 109412288176133264657432618) (lf 7674638249566820237332) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3252619)) (node (node (lf 56628540203047) (lf 1144013269854748700) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140365) (lf 1044959918052671508) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789224625) (lf 6936723459416915230756) (lf 132506789224625) (lf 132506789224625)) (lf 139647037456412))) (node (node (node (lf 1237127) (lf 1135006071204577332) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 1026915279751987244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108007568553853078) (lf 6124958620587021942796) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260681)) (node (node (lf 2214731789) (lf 1080976068271767557) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 9298140897932261146678) (lf 1515577) (lf 1515577)) (node (lf 130307766132933) (lf 6789077437138304417806) (lf 130307766132933) (lf 130307766132933)) (lf 3490127)) (node (node (lf 4093911069) (lf 1135033558256893957) (lf 4093911069) (lf 4093911069)) (node (lf 13758963909) (lf 9372026973210245202010) (lf 13758963909) (lf 13758963909)) (node (lf 1941613) (lf 6051252714582900473878) (lf 1941613) (lf 1941613)) (lf 3539327)) (node (node (lf 3825541157) (lf 1135009369000722460) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629901) (lf 1022418281220735008) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023603) (lf 6936804530807277813808) (lf 2023603) (lf 2023603)) (lf 981879282806915077))) (node (node (node (lf 1384583) (lf 1035927976698888197) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 7896044228741662457902) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 675616915825278988) (lf 1810651) (lf 1810651)) (lf 3244321)) (node (node (lf 1204243) (lf 131948912164869) (lf 1204243) (lf 1204243)) (node (lf 1515673) (lf 9298077849736501100602) (lf 1515673) (lf 1515673)) (node (lf 9076870068535266394278) (lf 6789140487533087719438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539291)) (node (node (lf 270351) (lf 837764092583575580) (lf 270351) (lf 270351)) (node (lf 5436416071) (lf 1022424876948422668) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 8191102048734865047574) (lf 15906676941) (lf 15906676941)) (lf 95666571690012)) (node (node (lf 3154485291) (lf 139646433083420) (lf 3154485291) (lf 3154485291)) (node (lf 12396576851988690042896) (lf 1044959919126413348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 8191246184813662093372) (lf 7986798647) (lf 7986798647)) (lf 810743593928343557)))) (node (node (node (node (lf 1204357) (lf 1080959575597105157) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 1144052852273938460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 1130512370738184252) (lf 14430134419) (lf 14430134419)) (lf 2072827)) (node (node (lf 11476787339) (lf 981886982408585274) (lf 11476787339) (lf 11476787339)) (node (lf 93091568007182266614972436) (lf 9371783757939645825076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070935) (lf 7674638245168773726220) (lf 14967070935) (lf 14967070935)) (lf 3391797)) (node (node (lf 963853893275631750) (lf 1144031962022789206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685058221) (lf 963882476215320652) (lf 12685058221) (lf 12685058221)) (node (lf 15638241449) (lf 675621313871790100) (lf 15638241449) (lf 15638241449)) (lf 3391851)) (node (node (lf 125906229436579) (lf 1135002771930857500) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698520779) (lf 124804099932174) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 8117315077937450762272) (lf 17114718383) (lf 17114718383)) (lf 125353386082332))) (node (node (node (lf 172037) (lf 963869285229969460) (lf 172037) (lf 172037)) (node (lf 8707709976289488437388) (lf 8486322023603420708908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641470535) (lf 1044959921408114758) (lf 52232641470535) (lf 52232641470535)) (lf 1148555360443678942)) (node (node (lf 5301985295) (lf 963882476215304197) (lf 5301985295) (lf 5301985295)) (node (lf 11437512781245968597014) (lf 9297996782744185028662) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 811075) (lf 8560226075896518934540) (lf 811075) (lf 811075)) (lf 3522875)) (node (node (lf 10805780631) (lf 1035953265466703877) (lf 10805780631) (lf 10805780631)) (node (lf 1450145) (lf 1144034160575987790) (lf 1450145) (lf 1450145)) (node (lf 1941707) (lf 7674674278363839266836) (lf 1941707) (lf 1941707)) (lf 3375485)) (node (node (lf 127005875298467) (lf 963870381587218460) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 1130506870629826582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1085498367919390896) (lf 8191147092427720228900) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 810742499986800684))) (node (node (node (lf 204805) (lf 918834384642424837) (lf 204805) (lf 204805)) (node (lf 11215841098488869093392) (lf 8486529189186280128556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 6493920523659648335884) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 5436088337) (lf 1135019265209892940) (lf 5436088337) (lf 5436088337)) (node (lf 1405154423310975000) (lf 9298185933928534933558) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1062977070778040484) (lf 8117243010447808053262) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473751)) (node (node (lf 6241361941) (lf 1144040758115811430) (lf 6241361941) (lf 6241361941)) (node (lf 1630279) (lf 9372026979807314968678) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 6936696430122569564182) (lf 7584194605) (lf 7584194605)) (lf 100064618266629)) (node (node (lf 7046897705) (lf 981896874993221660) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 1022431475360464928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 8191201142220318539824) (lf 1859795) (lf 1859795)) (lf 1026915279751708679))) (node (node (node (lf 1384581) (lf 1080963973643681799) (lf 1384581) (lf 1384581)) (node (lf 12282405043) (lf 7896125293534955274286) (lf 12282405043) (lf 12282405043)) (node (lf 16980353243) (lf 6493974566855176880140) (lf 16980353243) (lf 16980353243)) (lf 3260711)) (node (node (lf 10134659219) (lf 138547391594574) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450858) (lf 1080966172667134010) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1908841) (lf 7674584203072756809742) (lf 1908841) (lf 1908841)) (lf 3375461)) (node (node (lf 778263) (lf 981879282806915100) (lf 778263) (lf 778263)) (node (lf 5973286981) (lf 1022438071088152588) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 7305757412386998288406) (lf 15906480301) (lf 15906480301)) (lf 100064484048924)) (node (node (lf 3959775243) (lf 1080981565829988380) (lf 3959775243) (lf 3959775243)) (node (lf 16174948557) (lf 1022425978204897318) (lf 16174948557) (lf 16174948557)) (node (lf 2023639) (lf 8191345264005464424508) (lf 2023639) (lf 2023639)) (lf 837765192095219717)))) (node (node (node (node (lf 1204359) (lf 1135002772669693998) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 6862999537914772619308) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832787605) (lf 1130524465366270012) (lf 14832787605) (lf 14832787605)) (lf 2072701)) (node (node (lf 42334217805837) (lf 1035930177802911802) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447573) (lf 9298122882434240004148) (lf 103916265447573) (lf 103916265447573)) (node (lf 139652943790294) (lf 8560081960708442816524) (lf 139652943790294) (lf 139652943790294)) (lf 3359031)) (node (node (lf 1253401) (lf 1026940570868416602) (lf 1253401) (lf 1253401)) (node (lf 1532087) (lf 8855401037858544992332) (lf 1532087) (lf 1532087)) (node (lf 909421) (lf 720657310145576980) (lf 909421) (lf 909421)) (lf 3285391)) (node (node (lf 125906229502117) (lf 918833285130780700) (lf 125906229502117) (lf 125906229502117)) (node (lf 981896882577490058) (lf 1130493676355878932) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584161841) (lf 7674692299359418548256) (lf 7584161841) (lf 7584161841)) (lf 131948911755269))) (node (node (node (lf 1220741) (lf 1026919680013271092) (lf 1220741) (lf 1220741)) (node (lf 11142328842871013457934) (lf 7527109346167288709164) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 103367511432038939215052822) (lf 1044959922079203408) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3416479)) (node (node (lf 783705509597364358) (lf 981896877879017548) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416639143) (lf 8855355989767643299894) (lf 12416639143) (lf 12416639143)) (node (lf 1859747) (lf 6051198666989325418510) (lf 1859747) (lf 1859747)) (lf 3375437)) (node (node (lf 12416458905) (lf 1080989263820882020) (lf 12416458905) (lf 12416458905)) (node (lf 12416589985) (lf 8855419057754612645974) (lf 12416589985) (lf 12416589985)) (node (lf 1958091) (lf 8191201126827155750932) (lf 1958091) (lf 1958091)) (lf 3473789)) (node (node (lf 8486322024707362447494) (lf 1135007169977434140) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121509793849485) (lf 124804636803094) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 7674692301558441803812) (lf 958547) (lf 958547)) (lf 837764097616855084))) (node (node (node (lf 335889) (lf 100064618463286) (lf 335889) (lf 335889)) (node (lf 132503030849709) (lf 9298239971626505338924) (lf 132503030849709) (lf 132503030849709)) (node (lf 1126020867820241098) (lf 8117234002149041668108) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162383)) (node (node (lf 11879456911) (lf 117653516173317) (lf 11879456911) (lf 11879456911)) (node (lf 12416639145) (lf 9298239977124063477814) (lf 12416639145) (lf 12416639145)) (node (lf 1892455) (lf 6493974567954688507918) (lf 1892455) (lf 1892455)) (lf 3277145)) (node (node (lf 18143888187405) (lf 1144046255673950320) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 1022399588180606988) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 8117288050842128351254) (lf 8389501005) (lf 8389501005)) (lf 126452897726469)) (node (node (lf 15637749927) (lf 1135019264605519900) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 1044959918857977888) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566565) (lf 8191246178216592326704) (lf 8389566565) (lf 8389566565)) (lf 1080958476085460997))) (node (node (node (lf 1646737) (lf 1135007170716205110) (lf 1646737) (lf 1646737)) (node (lf 12550856883) (lf 8043600170231632674868) (lf 12550856883) (lf 12550856883)) (node (lf 16980353229) (lf 8117288045344570212364) (lf 16980353229) (lf 16980353229)) (lf 3440941)) (node (node (lf 14161207443) (lf 139647037456462) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 8412697184591615311930) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282160193960214593576) (lf 6936768483318561112078) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506533)) (node (node (lf 1297054836503805968) (lf 1135001672419213340) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047159881) (lf 1022398488803180558) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 8191201127926667378710) (lf 7584210991) (lf 7584210991)) (lf 102263641554972)) (node (node (lf 12550791339) (lf 1035947767908483100) (lf 12550791339) (lf 12550791339)) (node (lf 16174948497) (lf 1022418282294476848) (lf 16174948497) (lf 16174948497)) (node (lf 16577781975) (lf 8191291226307494019142) (lf 16577781975) (lf 16577781975)) (lf 95662746484741)))) (node (node (node (node (lf 1335435) (lf 837768490630152197) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 103915460010125) (lf 103915460010125)) (node (lf 14094467220) (lf 1022431477776384068) (lf 14094467220) (lf 14094467220)) (lf 139105000063196)) (node (node (lf 112711552835723) (lf 1135009369000722437) (lf 112711552835723) (lf 112711552835723)) (node (lf 846777897163571348) (lf 9298239976024551850036) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832771233) (lf 846753701665669132) (lf 14832771233) (lf 14832771233)) (lf 3522871)) (node (node (lf 5972893719) (lf 1080983766262743130) (lf 5972893719) (lf 5972893719)) (node (lf 2089143) (lf 9371927886321861476428) (lf 2089143) (lf 2089143)) (node (lf 909355) (lf 6936714443421567451156) (lf 909355) (lf 909355)) (lf 3391859)) (node (node (lf 8412526040113757855876) (lf 1026919677798285340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 42336231399437) (lf 1022425976996937748) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 8117459193125526880288) (lf 132507192074449) (lf 132507192074449)) (lf 138547391594524))) (node (node (node (lf 188423) (lf 1080962874132037637) (lf 188423) (lf 188423)) (node (lf 11879702671) (lf 8855274919476792344620) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553951430) (lf 1022439175968505948) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707)) (node (node (lf 1140973581) (lf 1026932871938015239) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 8486466144289054965814) (lf 135802102669463) (lf 135802102669463)) (node (lf 107598678076773038304280612) (lf 5903633721598635327502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490125)) (node (node (lf 6107389981) (lf 1144039658134208517) (lf 6107389981) (lf 6107389981)) (node (lf 13624713411) (lf 9372026971011221946454) (lf 13624713411) (lf 13624713411)) (node (lf 2056395) (lf 8191291198819703324692) (lf 2056395) (lf 2056395)) (lf 3408255)) (node (node (lf 3288670247) (lf 963872580610506780) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 1044959918186889238) (lf 121510062301325) (lf 121510062301325)) (node (lf 111830139851395718072385586) (lf 8191147093527231856678) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918828887084204039))) (node (node (node (lf 79791760605869320014184452) (lf 981884783385329718) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030833297) (lf 8412535048407959912494) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133398229021) (lf 6124994649384040972300) (lf 51133398229021) (lf 51133398229021)) (lf 3277077)) (node (node (lf 14026940557) (lf 119855827861582) (lf 14026940557) (lf 14026940557)) (node (lf 1515701) (lf 8043699252721969889338) (lf 1515701) (lf 1515701)) (node (lf 108203214782563297027211302) (lf 7674566188674247294990) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391835)) (node (node (lf 33537050976269) (lf 1144052852877934716) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575462789254) (lf 792710506875322380) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980517101) (lf 6936714444521079078934) (lf 16980517101) (lf 16980517101)) (lf 94560953008133)) (node (node (lf 12416589993) (lf 125351037091868) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929432590) (lf 1130506871569350692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523800679) (lf 8117459206319666413624) (lf 8523800679) (lf 8523800679)) (lf 1135001673023848492))) (node (node (node (lf 7379454317793767374980) (lf 918836587491065914) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6863008549520194945170) (lf 9371765743541136310324) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376087639) (lf 6936714439023520940044) (lf 6376087639) (lf 6376087639)) (lf 3440943)) (node (node (lf 12147925139) (lf 1026938371710943318) (lf 12147925139) (lf 12147925139)) (node (lf 33538661785629) (lf 9371927876426256826426) (lf 33538661785629) (lf 33538661785629)) (node (lf 132506789404873) (lf 8191183109130111352846) (lf 132506789404873) (lf 132506789404873)) (lf 3424615)) (node (node (lf 11208532131) (lf 837765192095219740) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1022408384407977998) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 8191291199919214952470) (lf 8523735119) (lf 8523735119)) (lf 5234720773)) (node (node (lf 33538393350181) (lf 1080989262411497500) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151171) (lf 1022431476434206768) (lf 5839151171) (lf 5839151171)) (node (lf 16510681272) (lf 999920069864292440) (lf 16510681272) (lf 16510681272)) (lf 981880382318559237))))) (node (node (node (node (node (lf 155659) (lf 1026916381612605486) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 1144040757645852700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 1022424879901212728) (lf 1728659) (lf 1728659)) (lf 1040507)) (node (node (lf 9597722763) (lf 963872583899070522) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 8486340042399976734772) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376054863) (lf 8117315066942334484492) (lf 6376054863) (lf 6376054863)) (lf 3309873)) (node (node (lf 5838921751) (lf 1135024762768031830) (lf 5838921751) (lf 5838921751)) (node (lf 12685107373) (lf 9298239979323086733370) (lf 12685107373) (lf 12685107373)) (node (lf 132506789388489) (lf 8191345238716696985614) (lf 132506789388489) (lf 132506789388489)) (lf 3260777)) (node (node (lf 88253503491431971867082756) (lf 1026916379263352860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 1022424877082640398) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 6493992592248802672672) (lf 16175194287) (lf 16175194287)) (lf 119855693643804))) (node (node (node (lf 7158066364012550996100) (lf 98961281417221) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 7896026213243641315372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 124807858028614) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544902529118)) (node (node (lf 918828891447050372) (lf 112155421147141) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 8412553067204515938358) (lf 30239992635415) (lf 30239992635415)) (node (lf 14765654176) (lf 8117459182130410602508) (lf 14765654176) (lf 14765654176)) (lf 3391803)) (node (node (lf 5972959257) (lf 1144034160575987717) (lf 5972959257) (lf 5972959257)) (node (lf 1548449) (lf 1144031961552699470) (lf 1548449) (lf 1548449)) (node (lf 1958125) (lf 8117360107336654782484) (lf 1958125) (lf 1958125)) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 837769590141796380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 1022405086409916438) (lf 51132458639373) (lf 51132458639373)) (node (lf 1085498367919587536) (lf 7305658340891777351716) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 783720902088310828))) (node (node (node (lf 1368199) (lf 1144013269854748677) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 8412679162496524402732) (lf 1450033) (lf 1450033)) (node (lf 1549287205854838808) (lf 6936615359831718608908) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3293449)) (node (node (lf 3288473613) (lf 1080976069681348684) (lf 3288473613) (lf 3288473613)) (node (lf 31339772813353) (lf 9371927874227233570870) (lf 31339772813353) (lf 31339772813353)) (node (lf 130307766132901) (lf 6936651389728249266190) (lf 130307766132901) (lf 130307766132901)) (lf 3244369)) (node (node (lf 6241394717) (lf 1135033558861054054) (lf 6241394717) (lf 6241394717)) (node (lf 125907840344261) (lf 9372081016405773746266) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584194661) (lf 6125039690877872898070) (lf 7584194661) (lf 7584194661)) (lf 3244417)) (node (node (lf 7046766629) (lf 1144016568389681180) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 1022420480244023328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 8191183127821809025072) (lf 2056419) (lf 2056419)) (lf 981879285827190828))) (node (node (node (lf 1646727) (lf 1035927978779656246) (lf 1646727) (lf 1646727)) (node (lf 3691421747) (lf 8043618181331607306286) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 8117243009348296425484) (lf 14832853197) (lf 14832853197)) (lf 3277089)) (node (node (lf 1543675923) (lf 131950321729614) (lf 1543675923) (lf 1543675923)) (node (lf 11585104750433446281258) (lf 9371864826031473524794) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8781695141208057757862) (lf 6936714440123032567822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342685)) (node (node (lf 778273) (lf 918828887084204060) (lf 778273) (lf 778273)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 6936768487716607623190) (lf 15906676909) (lf 15906676909)) (lf 98959536390149)) (node (node (lf 3959791659) (lf 981902372551442460) (lf 3959791659) (lf 3959791659)) (node (lf 12396716465226540187664) (lf 1022413883576811558) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986667575) (lf 8191291220809935880252) (lf 7986667575) (lf 7986667575)) (lf 810743599364210734)))) (node (node (node (node (lf 1335429) (lf 1080959577006932014) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 6641611587432091074604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698569923) (lf 1130517868296405052) (lf 14698569923) (lf 14698569923)) (lf 2089211)) (node (node (lf 13624270987) (lf 1026922976333217797) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025196665124454420) (lf 7896125296833490157620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 17114587355) (lf 792710506137124876) (lf 17114587355) (lf 17114587355)) (lf 3424565)) (node (node (lf 7896026202252887867526) (lf 1144031962157006934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 8043744298613848326220) (lf 16980091061) (lf 16980091061)) (node (lf 16175145161) (lf 6493974571253223391252) (lf 16175145161) (lf 16175145161)) (lf 3441003)) (node (node (lf 99517413531813) (lf 1144009971319816220) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 1130524462279262222) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788341934) (lf 6936768493214165762080) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 126450682527749))) (node (node (node (lf 303109) (lf 981883680853491717) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 8855256905078282829868) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 124808529117264) (lf 52232641470487) (lf 52232641470487)) (lf 8523849841)) (node (node (lf 81605370723237347941498886) (lf 963882479369502796) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11437512780695877238806) (lf 9371783759039157452854) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876195) (lf 990868890010189836) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 12416393367) (lf 1035953267547095140) (lf 12416393367) (lf 12416393367)) (node (lf 12685090993) (lf 1135039055815114830) (lf 12685090993) (lf 12685090993)) (node (lf 1941675) (lf 7674692292762348781588) (lf 1941675) (lf 1941675)) (lf 3391869)) (node (node (lf 6715398561535624495238) (lf 981884780365135900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939107644646129676) (lf 1022424877619511318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1085498367650955440) (lf 6936804524210208047140) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 819749693805658117))) (node (node (node (lf 335877) (lf 918834388467810358) (lf 335877) (lf 335877)) (node (lf 11216124826914795094032) (lf 8855464070661142249516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961290) (lf 6936642381429482881036) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244301)) (node (node (lf 5436219409) (lf 1144026463994478597) (lf 5436219409) (lf 5436219409)) (node (lf 12416639157) (lf 9371972910223507357750) (lf 12416639157) (lf 12416639157)) (node (lf 8707908163813707907236) (lf 8191029986742780477454) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490135)) (node (node (lf 4093878285) (lf 1135039055815114757) (lf 4093878285) (lf 4093878285)) (node (lf 56630687899719) (lf 9372081028500401651824) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501029) (lf 7305631311597431685142) (lf 8389501029) (lf 8389501029)) (lf 100064484048903)) (node (node (lf 11342766245) (lf 1026932871938015260) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 124805307891744) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 8560136023695180660784) (lf 1859763) (lf 1859763)) (lf 1026915282100977708))) (node (node (node (lf 1646725) (lf 1080963975187660854) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 8855419035764380090414) (lf 12550840499) (lf 12550840499)) (node (lf 1810637) (lf 6789122472035066576908) (lf 1810637) (lf 1810637)) (lf 3309863)) (node (node (lf 12013707411) (lf 138547525812302) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 1135009369000886330) (lf 1548349) (lf 1548349)) (node (lf 62129454243941) (lf 8191093037137563779086) (lf 62129454243941) (lf 62129454243941)) (lf 3391845)) (node (node (lf 778255) (lf 1026915279751708700) (lf 778255) (lf 778255)) (node (lf 7047028805) (lf 1130524462145044492) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 7674692293861860409366) (lf 7584211047) (lf 7584211047)) (lf 100064618266652)) (node (node (lf 11745468587) (lf 1135024762163740700) (lf 11745468587) (lf 11745468587)) (node (lf 14027432081) (lf 1022431475763118118) (lf 14027432081) (lf 14027432081)) (node (lf 2023607) (lf 7674737355146901635140) (lf 2023607) (lf 2023607)) (lf 837765197128482862)))) (node (node (node (node (lf 1335431) (lf 1144009971319816197) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 7896017206044386557996) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832672917) (lf 1022439173821022268) (lf 14832672917) (lf 14832672917)) (lf 8389566557)) (node (node (lf 80999653353768227677749252) (lf 1035930177937129530) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 8855419039062914973748) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967087313) (lf 8117396131735627300876) (lf 14967087313) (lf 14967087313)) (lf 3408183)) (node (node (lf 1677910037) (lf 1035947767908483077) (lf 1677910037) (lf 1677910037)) (node (lf 1532079) (lf 9298122895628379537484) (lf 1532079) (lf 1532079)) (node (lf 893027) (lf 8117288049742616723476) (lf 893027) (lf 893027)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 98961281417244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 1022408384810631188) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 846764696781946912) (lf 62129454063665) (lf 62129454063665)) (lf 131950321729564))) (node (node (node (lf 1351813) (lf 1026919680147488820) (lf 1351813) (lf 1351813)) (node (lf 11142328842871013425166) (lf 8043618180232095678508) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 103367511432038389123694614) (lf 124809334456408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3482023)) (node (node (lf 95667176464518) (lf 981896878013235276) (lf 95667176464518) (lf 95667176464518)) (node (lf 12416639127) (lf 1026920777310126134) (lf 12416639127) (lf 12416639127)) (node (lf 1876069) (lf 6936642382528994508814) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 828750302635278484) (lf 1080989262411497479) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103366442483872) (lf 9298140915524447191126) (lf 103366442483872) (lf 103366442483872)) (node (lf 1958059) (lf 7305793440084505690132) (lf 1958059) (lf 1958059)) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 1144014369366392860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 1022438071759241238) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 846766895805202468) (lf 974931) (lf 974931)) (lf 837764097751072812))) (node (node (node (lf 598033) (lf 963870381587218437) (lf 598033) (lf 598033)) (node (lf 16174686383) (lf 9372080991117006307372) (lf 16174686383) (lf 16174686383)) (node (lf 1126021967331868874) (lf 8191020978444014092300) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211535)) (node (node (lf 14026940559) (lf 117656804573262) (lf 14026940559) (lf 14026940559)) (node (lf 12416639129) (lf 9372026953419035902006) (lf 12416639129) (lf 12416639129)) (node (lf 57731273252903) (lf 6789122473134578204686) (lf 57731273252903) (lf 57731273252903)) (lf 3293529)) (node (node (lf 33537319477269) (lf 1144046255808168048) (lf 33537319477269) (lf 33537319477269)) (node (lf 963880284776317062) (lf 1022405085738827788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389500973) (lf 8191075027137100775446) (lf 8389500973) (lf 8389500973)) (lf 131950455947269)) (node (node (lf 11879653541) (lf 1144026463994478620) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 1022408385884373028) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566517) (lf 8191291214212866113584) (lf 8389566517) (lf 8389566517)) (lf 1080958477495304236))) (node (node (node (lf 1384601) (lf 1144014369366392837) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 8412535051706494795828) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 8191075021639542636556) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 1220629) (lf 981902372551442437) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 8486484160886587736122) (lf 33539064438813) (lf 33539064438813)) (node (lf 132506789404901) (lf 7674638246268285353998) (lf 132506789404901) (lf 132506789404901)) (lf 3539301)) (node (node (lf 1319065) (lf 1144008871808172060) (lf 1319065) (lf 1319065)) (node (lf 13490512069) (lf 1022399588314824718) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 8191237156723686408214) (lf 8523735143) (lf 8523735143)) (lf 112155286536197)) (node (node (lf 12550758563) (lf 1080983764853276700) (lf 12550758563) (lf 12550758563)) (node (lf 1080978823225868432) (lf 1130506872374657072) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577650871) (lf 999907975236354118) (lf 16577650871) (lf 16577650871)) (lf 963865983540641797)))) (node (node (node (node (lf 1597579) (lf 837768495663366196) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 9371756731943835041836) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960373522580) (lf 124807723810884) (lf 120960373522580) (lf 120960373522580)) (lf 139105000063164)) (node (node (lf 112711552868493) (lf 1135009369605242938) (lf 112711552868493) (lf 112711552868493)) (node (lf 828761849185206420) (lf 9372026952319524274228) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14899970256) (lf 8117414146134136815628) (lf 14899970256) (lf 14899970256)) (lf 3227961)) (node (node (lf 2214797333) (lf 1080983766396960858) (lf 2214797333) (lf 2214797333)) (node (lf 2089135) (lf 9372026965513663807564) (lf 2089135) (lf 2089135)) (node (lf 811083) (lf 7674584206371291693076) (lf 811083) (lf 811083)) (lf 3424627)) (node (node (lf 1368103) (lf 1035926877187244060) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 1022431474555158548) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057856721) (lf 8191246169420499304480) (lf 132507057856721) (lf 132507057856721)) (lf 138547525812252))) (node (node (node (lf 319495) (lf 1080962875541815348) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 9297996777246626889772) (lf 11745452199) (lf 11745452199)) (node (lf 999917328870719638) (lf 1044959923018727518) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761)) (node (node (lf 2214731791) (lf 1035940071326973957) (lf 2214731791) (lf 2214731791)) (node (lf 12282290327) (lf 8855401025763917086774) (lf 12282290327) (lf 12282290327)) (node (lf 107598382910851810972958756) (lf 6051207674188580175886) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408207)) (node (node (lf 745531) (lf 1144039658604183652) (lf 745531) (lf 745531)) (node (lf 13624729795) (lf 9372081014206750490710) (lf 13624729795) (lf 13624729795)) (node (lf 2056363) (lf 8560226080294565445652) (lf 2056363) (lf 2056363)) (lf 3441023)) (node (node (lf 3825541159) (lf 1026922976333217820) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 1022407286104293408) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 7231970444888118886438) (lf 2056439) (lf 2056439)) (lf 94563234840581))) (node (node (node (lf 1106053) (lf 1026920777309929477) (lf 1106053) (lf 1106053)) (node (lf 16174686377) (lf 8855256906177794457646) (lf 16174686377) (lf 16174686377)) (node (lf 68725718605853) (lf 6493929530858903093260) (lf 68725718605853) (lf 68725718605853)) (lf 3162391)) (node (node (lf 11879587985) (lf 125351037091845) (lf 11879587985) (lf 11879587985)) (node (lf 12416622761) (lf 8412634134196832010298) (lf 12416622761) (lf 12416622761)) (node (lf 128108608413863) (lf 8117288046444081840142) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)) (node (node (lf 51129237020685) (lf 783720896249823260) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 1022413881831981068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177933) (lf 8191093041535610290198) (lf 16175177933) (lf 16175177933)) (lf 94566925828124)) (node (node (lf 15637815465) (lf 126450682937372) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644899552838074382) (lf 1022424878559035428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800663) (lf 999900278654959672) (lf 8523800663) (lf 8523800663)) (lf 1135001673158066220))) (node (node (node (lf 1138699) (lf 102259816349701) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 7527109350565335220276) (lf 1482805) (lf 1482805)) (node (lf 69825364451407) (lf 7674584201973245181964) (lf 69825364451407) (lf 69825364451407)) (lf 3457327)) (node (node (lf 12147957909) (lf 1035945570965700694) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 8486529196882861523002) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789404841) (lf 7674692289463813898254) (lf 132506789404841) (lf 132506789404841)) (lf 3457383)) (node (node (lf 11476983971) (lf 918829986595848220) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1022413881966198798) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 999881586957287446) (lf 8523735087) (lf 8523735087)) (lf 9060335644)) (node (node (lf 26941055082509) (lf 1135032458745249820) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 124806381633584) (lf 5839151123) (lf 5839151123)) (node (lf 2015416) (lf 1044957166320730200) (lf 2015416) (lf 2015416)) (lf 981880385204600878))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035923578652311557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 1135039055815114780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698602707) (lf 124806918504504) (lf 14698602707) (lf 14698602707)) (lf 1007707)) (node (node (lf 11476770955) (lf 981886979388424197) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 8855274923874838855732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8523604055) (lf 6936768482219049484300) (lf 8523604055) (lf 8523604055)) (lf 3326257)) (node (node (lf 84023517546404981246148614) (lf 1135024762902249558) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 9372026955618059157562) (lf 16980091067) (lf 16980091067)) (node (lf 132506789388457) (lf 5903633724897170210836) (lf 132506789388457) (lf 132506789388457)) (lf 3342697)) (node (node (lf 99517413499043) (lf 1035923578652311580) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107553867) (lf 1022425976594284558) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 6936714450018637217824) (lf 17114718439) (lf 17114718439)) (lf 119855827861532))) (node (node (node (lf 1089541) (lf 98964972617780) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 8043600165833586163756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 1022438074980466758) (lf 52232775720983) (lf 52232775720983)) (lf 17114783967)) (node (node (lf 918828891648401540) (lf 112159112151116) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512781245968695334) (lf 8486340043499488362550) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 827491) (lf 8191246158425383026700) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 5973155865) (lf 1144034161046044762) (lf 5973155865) (lf 5973155865)) (node (lf 1515697) (lf 1080983764853276750) (lf 1515697) (lf 1515697)) (node (lf 1941731) (lf 8191147083631627206676) (lf 1941731) (lf 1941731)) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 918834384642424860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 1022408384944848918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1085498367919587504) (lf 6936768495413189017636) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 810742494416699397))) (node (node (node (lf 1630343) (lf 1144013270325116980) (lf 1630343) (lf 1630343)) (node (lf 26941189365777) (lf 9298122878036193493036) (lf 26941189365777) (lf 26941189365777)) (node (lf 1549287205854838808) (lf 8190993956846249820172) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3326217)) (node (node (lf 5435957261) (lf 1080976068271767559) (lf 5435957261) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 8486529194683838267446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 128108474179749) (lf 7305586271203111387150) (lf 128108474179749) (lf 128108474179749)) (lf 3342673)) (node (node (lf 1946329101) (lf 1135033558995271782) (lf 1946329101) (lf 1946329101)) (node (lf 15369609413) (lf 9372026978707803340900) (lf 15369609413) (lf 15369609413)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805)) (lf 95666571689989)) (node (node (lf 3825606697) (lf 112155421147164) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 1022424878290599968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 7674692308155511570480) (lf 2056403) (lf 2056403)) (lf 1026915279751708677))) (node (node (node (lf 1187973) (lf 1080963973643681797) (lf 1187973) (lf 1187973)) (node (lf 3959857203) (lf 8855274920576303972398) (lf 3959857203) (lf 3959857203)) (node (lf 16980353243) (lf 8191029985643268849676) (lf 16980353243) (lf 16980353243)) (lf 3260709)) (node (node (lf 172051) (lf 131950455947342) (lf 172051) (lf 172051)) (node (lf 12685107371) (lf 981886979388588090) (lf 12685107371) (lf 12685107371)) (node (lf 9076843046387410583718) (lf 7231862345302922264590) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 2214780943) (lf 94563234840604) (lf 2214780943) (lf 2214780943)) (node (lf 7047028807) (lf 1022431474018287628) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 8191147084731138834454) (lf 16980484301) (lf 16980484301)) (lf 98964972404764)) (node (node (lf 3959808043) (lf 1026938369496236060) (lf 3959808043) (lf 3959808043)) (node (lf 12396716465226405969936) (lf 1130506871703568422) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2089207) (lf 8560226102284798001212) (lf 2089207) (lf 2089207)) (lf 819750793317302277)))) (node (node (node (node (lf 1597573) (lf 1135002771930857477) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 6715398563727063498796) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 124807186939964) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 909820592747806859) (lf 1026922978548154426) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740181) (lf 1080962874132250676) (lf 101716973740181) (lf 101716973740181)) (node (lf 17114587351) (lf 8117360102938608271372) (lf 17114587351) (lf 17114587351)) (lf 3473717)) (node (node (lf 963870386017198214) (lf 1026940568519524357) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091053) (lf 8412679180088710447180) (lf 16980091053) (lf 16980091053)) (node (lf 16175145129) (lf 6936696429023057936404) (lf 16175145129) (lf 16175145129)) (lf 3457387)) (node (node (lf 125905692598437) (lf 819754091852234780) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504387) (lf 1044959917650018318) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 8117360113933724549152) (lf 1974385) (lf 1974385)) (lf 126452763508764))) (node (node (node (lf 565253) (lf 981883683739484212) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 9297978762848117375020) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 1022439175163199568) (lf 52232641372183) (lf 52232641372183)) (lf 25770836080)) (node (node (lf 783705509597364358) (lf 963882479503720524) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416639155) (lf 7896125297933001785398) (lf 12416639155) (lf 12416639155)) (node (lf 1892579) (lf 999876089399148556) (lf 1892579) (lf 1892579)) (lf 3547567)) (node (node (lf 10805780629) (lf 1035953267681312868) (lf 10805780629) (lf 10805780629)) (node (lf 12685090977) (lf 1144046255204073550) (lf 12685090977) (lf 12685090977)) (node (lf 1958115) (lf 846758099712180244) (lf 1958115) (lf 1958115)) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 1026920777309929500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 1022425977131155478) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085497268139327664) (lf 7674674287159932289060) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 819749699107340332))) (node (node (node (lf 598021) (lf 100060793061381) (lf 598021) (lf 598021)) (node (lf 11216124826914660876304) (lf 9298185928430976794668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9224371956933029675210) (lf 7231790286609372577804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 9731956877) (lf 1144026464464650316) (lf 9731956877) (lf 9731956877)) (node (lf 12416639157) (lf 8855473083357955145782) (lf 12416639157) (lf 12416639157)) (node (lf 1044961022799544484) (lf 6051252710184853962766) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211609)) (node (node (lf 6241361933) (lf 1135039056419192944) (lf 6241361933) (lf 6241361933)) (node (lf 56630687948871) (lf 1022395190134030348) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 7674566193072293806102) (lf 7315693645) (lf 7315693645)) (lf 9060335621)) (node (node (lf 11879653543) (lf 1035940071326973980) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 1022438072430329888) (lf 52232238784527) (lf 52232238784527)) (node (lf 1728691) (lf 7674737344151785357360) (lf 1728691) (lf 1728691)) (lf 1035922479140667397))) (node (node (node (lf 1253521) (lf 1135007169977434117) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 9298239972726016966702) (lf 12148170915) (lf 12148170915)) (node (lf 2072797) (lf 6936696424625011425292) (lf 2072797) (lf 2072797)) (lf 3375405)) (node (node (lf 14161191059) (lf 139646433083397) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504365) (lf 8486466146488078221370) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273498697) (lf 7231871352502177021966) (lf 57731273498697) (lf 57731273498697)) (lf 3424613)) (node (node (lf 6375530511) (lf 1035922479140667420) (lf 6375530511) (lf 6375530511)) (node (lf 5973352521) (lf 1022439170599796748) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 846759199223808022) (lf 8523751535) (lf 8523751535)) (lf 102258473926661)) (node (node (lf 12550774955) (lf 1144031961552699420) (lf 12550774955) (lf 12550774955)) (node (lf 132505178579089) (lf 124805710544934) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114783975) (lf 8117459212916736180292) (lf 17114783975) (lf 17114783975)) (lf 918829986595848197)))) (node (node (node (node (lf 1597575) (lf 1144009971790233646) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 8043591158634331406380) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765670596) (lf 1044959920737026108) (lf 14765670596) (lf 14765670596)) (lf 8389369917)) (node (node (lf 81000833945388945089052676) (lf 1080966172666970117) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915996881045) (lf 9371927873127721943092) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967087265) (lf 8191183108030599725068) (lf 14967087265) (lf 14967087265)) (lf 3424567)) (node (node (lf 2214797335) (lf 1035947770123173978) (lf 2214797335) (lf 2214797335)) (node (lf 2089147) (lf 9371909871923351961676) (lf 2089147) (lf 2089147)) (node (lf 892971) (lf 8191075026037589147668) (lf 892971) (lf 892971)) (lf 3539313)) (node (node (lf 8412490009117514285188) (lf 963869282075574300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921925) (lf 1022420479438716948) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583965233) (lf 8117414157129253093408) (lf 7583965233) (lf 7583965233)) (lf 131948911755271))) (node (node (node (lf 1613957) (lf 1035926877187244037) (lf 1613957) (lf 1613957)) (node (lf 11142328842320922066958) (lf 8412553061706957799468) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609976631447) (lf 124809468690520) (lf 122609976631447) (lf 122609976631447)) (lf 3514795)) (node (node (lf 95667109314694) (lf 1026932871938015237) (lf 95667109314694) (lf 95667109314694)) (node (lf 16577405111) (lf 1080963973643878454) (lf 16577405111) (lf 16577405111)) (node (lf 57731139018789) (lf 7674512145478718750734) (lf 57731139018789) (lf 57731139018789)) (lf 3440973)) (node (node (lf 483357) (lf 1135032459349426276) (lf 483357) (lf 483357)) (node (lf 4765294659) (lf 9371927891819419615318) (lf 4765294659) (lf 4765294659)) (node (lf 1859787) (lf 8560172037099036901396) (lf 1859787) (lf 1859787)) (lf 3359103)) (node (node (lf 1384489) (lf 918836583665713180) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1022439171270885398) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 7674737337554715590692) (lf 974899) (lf 974899)) (lf 918828887084204037))) (node (node (node (lf 335897) (lf 963870384875814966) (lf 335897) (lf 335897)) (node (lf 132503030833321) (lf 6862999539014284247086) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810525) (lf 5903633720499123699724) (lf 1810525) (lf 1810525)) (lf 3293455)) (node (node (lf 10805715085) (lf 119852807864325) (lf 10805715085) (lf 10805715085)) (node (lf 12416622761) (lf 918836583800078394) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563847118798918) (lf 6936696425724523053070) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342681)) (node (node (lf 33537319477261) (lf 1144052852273938437) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035937878814244998) (lf 1022407284762116108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 6125057705276382412822) (lf 7315497005) (lf 7315497005)) (lf 138547525812229)) (node (node (lf 12416524453) (lf 117653516173340) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 747687706351681572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852564533) (lf 999895880608448560) (lf 7852564533) (lf 7852564533)) (lf 1080958476085460999))) (node (node (node (lf 1646745) (lf 1144014369836744758) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 8855256909476329340980) (lf 12550824099) (lf 12550824099)) (node (lf 52232909938767) (lf 6125057699778824273932) (lf 52232909938767) (lf 52232909938767)) (lf 3522861)) (node (node (lf 83417800140907063963435012) (lf 981902375571374166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860077) (lf 8855419042361449857082) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257893) (lf 8191147080333092323342) (lf 15638257893) (lf 15638257893)) (lf 3359079)) (node (node (lf 1319057) (lf 810743593928343580) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 1022405085873045518) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 7674737329858134196246) (lf 7449927759) (lf 7449927759)) (lf 112159112134684)) (node (node (lf 12550758539) (lf 1135026961187029020) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1022424879364341808) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 8191345269503022563398) (lf 16577798329) (lf 16577798329)) (lf 963865986695086126)))) (node (node (node (node (lf 1335443) (lf 837768495797583924) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 6863008545114027376684) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765555860) (lf 1022439174357893188) (lf 14765555860) (lf 14765555860)) (lf 139104999932092)) (node (node (lf 774698310208405636) (lf 1135009369739460666) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846777897163456660) (lf 9372080995515052818484) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122060556337312) (lf 8191201122429109239820) (lf 122060556337312) (lf 122060556337312)) (lf 3277113)) (node (node (lf 3825410069) (lf 1135026961187028997) (lf 3825410069) (lf 3825410069)) (node (lf 139650460467374) (lf 981902372551442510) (lf 139650460467374) (lf 139650460467374)) (node (lf 811051) (lf 7231871355800711905300) (lf 811051) (lf 811051)) (lf 3473779)) (node (node (lf 56628003282983) (lf 1080962874132037660) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140421) (lf 124804502585364) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057856689) (lf 8117504229121800667168) (lf 132507057856689) (lf 132507057856689)) (lf 139646432673797))) (node (node (node (lf 581639) (lf 1135006070465789957) (lf 581639) (lf 581639)) (node (lf 11745452175) (lf 7896125292435443646508) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951382) (lf 5903597691702104670220) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529)) (node (node (lf 3288473615) (lf 1035940073407561804) (lf 3288473615) (lf 3288473615)) (node (lf 16577388711) (lf 8412697182392592056374) (lf 16577388711) (lf 16577388711)) (node (lf 107598678058756990325784612) (lf 6124994650483552600078) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440975)) (node (node (lf 2214830101) (lf 1144039658738401380) (lf 2214830101) (lf 2214830101)) (node (lf 14161600707) (lf 8855473103149164445786) (lf 14161600707) (lf 14161600707)) (node (lf 1663147) (lf 999880487445659668) (lf 1663147) (lf 1663147)) (lf 3473791)) (node (node (lf 7046766631) (lf 1035930175722176540) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 1022408385615937568) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 7674692302657953431590) (lf 2023651) (lf 2023651)) (lf 963864884028997637))) (node (node (node (lf 1187975) (lf 1026920779524898870) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 7527109347266800336942) (lf 16174686353) (lf 16174686353)) (node (lf 68725718491165) (lf 6789077436038792790028) (lf 68725718491165) (lf 68725718491165)) (lf 3277079)) (node (node (lf 14027071633) (lf 125353251864654) (lf 14027071633) (lf 14027071633)) (node (lf 12416622745) (lf 8486421110491804434490) (lf 12416622745) (lf 12416622745)) (node (lf 131407143297191) (lf 8191075022739054264334) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)) (node (node (lf 51131384569869) (lf 810742494416699420) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 1022418279878557708) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 6494001593950499291158) (lf 16175177901) (lf 16175177901)) (lf 94567060045852)) (node (node (lf 15637881001) (lf 131948912164892) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 124805576327204) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 891816086218522684) (lf 8523800631) (lf 8523800631)) (lf 1144008871808172037))) (node (node (node (lf 1006739467) (lf 102263507501114) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 837768491972378676) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376087631) (lf 738667310608580620) (lf 6376087631) (lf 6376087631)) (lf 3522863)) (node (node (lf 810731505810817156) (lf 1080981565829988357) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 8855473085556978401338) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257865) (lf 8191201123528620867598) (lf 15638257865) (lf 15638257865)) (lf 3506535)) (node (node (lf 1351717) (lf 95662746484764) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1022418280012775438) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 8191345243114743496726) (lf 7449731119) (lf 7449731119)) (lf 117653515763717)) (node (node (lf 33538393350157) (lf 1144039658134208540) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761491) (lf 1022439173015715888) (lf 1761491) (lf 1761491)) (lf 16510681272) (lf 981880385338818606))))) (node (node (node (node (node (lf 1138821) (lf 1035923580733145134) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1144046255204073500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 1022424880169648188) (lf 14430134467) (lf 14430134467)) (lf 1007675)) (node (node (lf 13624254603) (lf 981886982274367546) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 9297996781644673400884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523604047) (lf 7231916387398939181068) (lf 8523604047) (lf 8523604047)) (lf 3375413)) (node (node (lf 819738705199775878) (lf 1144031961552699397) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399665325) (lf 9372080998813587701818) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638241481) (lf 6051207677487115059220) (lf 15638241481) (lf 15638241481)) (lf 3359083)) (node (node (lf 125905692565667) (lf 1080959575597105180) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 1022431474152505358) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 6494001599448057430048) (lf 16040911023) (lf 16040911023)) (lf 125351036682245))) (node (node (node (lf 106501) (lf 963869282075574277) (lf 106501) (lf 106501)) (node (lf 8707709974640019669132) (lf 8412535047308448284716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 1022439174492110918) (lf 48934106488855) (lf 48934106488855)) (lf 17114718431)) (node (node (lf 1171471) (lf 112159246368844) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968695318) (lf 8855274924974350483510) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 843875) (lf 8191291194421656813580) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 10268893333) (lf 1144034161180262490) (lf 10268893333) (lf 10268893333)) (node (lf 1515681) (lf 1135026961187029070) (lf 1515681) (lf 1515681)) (node (lf 2056429) (lf 8560081965106489327636) (lf 2056429) (lf 2056429)) (lf 3219847)) (node (node (lf 88859811120685952419553286) (lf 100060793061404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827885064449117683724) (lf 1022418280549646358) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8892402629997261095088) (lf 792723700276658212) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 810742499852582956))) (node (node (node (lf 139269) (lf 837769595174993974) (lf 139269) (lf 139269)) (node (lf 62125695688749) (lf 8412697176895033917484) (lf 62125695688749) (lf 62125695688749)) (node (lf 189121973256216) (lf 5903624713299868942348) (lf 189121973256216) (lf 189121973256216)) (lf 3178765)) (node (node (lf 3288604689) (lf 1135019264605519877) (lf 3288604689) (lf 3288604689)) (node (lf 1405154423445192728) (lf 8855464076158700388406) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1062977070778040516) (lf 7674521152677973508110) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424599)) (node (node (lf 4093878293) (lf 1144040757645852677) (lf 4093878293) (lf 4093878293)) (node (lf 8412634141899923931268) (lf 9298240003512342544486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194637) (lf 6789122477532624715798) (lf 7584194637) (lf 7584194637)) (lf 98965106622469)) (node (node (lf 7046832169) (lf 963882476215304220) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1022425977802244128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 846773492874969136) (lf 2056371) (lf 2056371)) (lf 1026915281966759980))) (node (node (node (lf 1253509) (lf 1080963975053443126) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 9297996778346138517550) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 6051252709085342334988) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 188435) (lf 138546787237893) (lf 188435) (lf 188435)) (node (lf 12550824107) (lf 1035930175722340410) (lf 12550824107) (lf 12550824107)) (node (lf 9076870067985174806694) (lf 7305649321597894688782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 188431) (lf 963864884028997660) (lf 188431) (lf 188431)) (node (lf 5436416069) (lf 124803965714444) (lf 5436416069) (lf 5436416069)) (node (lf 16980484269) (lf 8191183113528157863958) (lf 16980484269) (lf 16980484269)) (lf 98965106622492)) (node (node (lf 3959775267) (lf 1035945568885194780) (lf 3959775267) (lf 3959775267)) (node (lf 14027432137) (lf 1022424878693253158) (lf 14027432137) (lf 14027432137)) (node (lf 2023655) (lf 999902477678215228) (lf 2023655) (lf 2023655)) (lf 819750798618968110)))) (node (node (node (node (lf 1138823) (lf 1135002772535476270) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 8412499018511429255212) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832787653) (lf 138001326473276) (lf 14832787653) (lf 14832787653)) (lf 2056379)) (node (node (lf 1155085) (lf 1026922978682372154) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 1135006070466002996) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612375) (lf 8191147079233580695564) (lf 140202699612375) (lf 140202699612375)) (lf 3522869)) (node (node (lf 963870385950048390) (lf 1026940570734198874) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135011022429913260) (lf 8486466156383682871372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8855486620552901755048) (lf 7674566191972782178324) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539307)) (node (node (lf 125906229469349) (lf 837768490630152220) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698504331) (lf 1022405086275698708) (lf 14698504331) (lf 14698504331)) (node (lf 7584161873) (lf 8117396142730743578656) (lf 7584161873) (lf 7584161873)) (lf 126452897726492))) (node (node (node (lf 1155205) (lf 1026919677798285317) (lf 1155205) (lf 1155205)) (node (lf 11142328842871013457958) (lf 9371765739143089799212) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 103367511432038939215151174) (lf 1130525566220091472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326211)) (node (node (lf 79174434898054) (lf 981896874993221637) (lf 79174434898054) (lf 79174434898054)) (node (lf 101717107957911) (lf 8412634131997808754742) (lf 101717107957911) (lf 101717107957911)) (node (lf 1859779) (lf 8191345237617185357836) (lf 1859779) (lf 1859779)) (lf 3260743)) (node (node (lf 12416393365) (lf 1080989262411497477) (lf 12416393365) (lf 12416393365)) (node (lf 12685025441) (lf 1144052852273938510) (lf 12685025441) (lf 12685025441)) (node (lf 2056431) (lf 8117414150532183326740) (lf 2056431) (lf 2056431)) (lf 3441021)) (node (node (lf 8486322021408760414342) (lf 1080963973643681820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713566560397) (lf 1022431474689376278) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 7231970443788607258660) (lf 974965) (lf 974965)) (lf 837764092583575557))) (node (node (node (lf 204817) (lf 100064484245558) (lf 204817) (lf 204817)) (node (lf 11879702701) (lf 9371972904725949218860) (lf 11879702701) (lf 11879702701)) (node (lf 1126021967399051474) (lf 7674512144379207122956) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326221)) (node (node (lf 10805715087) (lf 1144026464598868044) (lf 10805715087) (lf 10805715087)) (node (lf 1515703) (lf 9371981917422762115126) (lf 1515703) (lf 1515703)) (node (lf 1062975421309026468) (lf 6125039686479826386958) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227993)) (node (node (lf 6241624093) (lf 1144046255204073477) (lf 6241624093) (lf 6241624093)) (node (lf 98531217821732469624815622) (lf 1022398488668962828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 720658409657204758) (lf 7315693613) (lf 7315693613)) (lf 117656804573189)) (node (node (lf 12416524455) (lf 1080976068271767580) (lf 12416524455) (lf 12416524455)) (node (lf 52232104534087) (lf 1130524463487221792) (lf 52232104534087) (lf 52232104534087)) (node (lf 1126035161941164210) (lf 8117459201921619902512) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1035922481221517356))) (node (node (node (lf 1384593) (lf 1135007170581987382) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 6863008549512073887796) (lf 12148170899) (lf 12148170899)) (node (lf 16980353229) (lf 7674566187574735667212) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 12013723795) (lf 139646903238734) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 8855401027962940342330) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273498665) (lf 8191102044336818536462) (lf 57731273498665) (lf 57731273498665)) (lf 3457381)) (node (node (lf 1318945) (lf 1080958476085461020) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 1044959917515800588) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 8117414151631694954518) (lf 7584211023) (lf 7584211023)) (lf 102263507337244)) (node (node (lf 11611234443) (lf 1026940568519524380) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 1044959919260631078) (lf 16174948553) (lf 16174948553)) (node (lf 17114783959) (lf 8117504250012521594950) (lf 17114783959) (lf 17114783959)) (lf 918829990421299246)))) (node (node (node (node (lf 1204363) (lf 819754097153851444) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 8855247897879028072492) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765670548) (lf 1022425980218163268) (lf 14765670548) (lf 14765670548)) (lf 114852565098911132447113276)) (node (node (lf 95117487743115) (lf 1080966174076698682) (lf 95117487743115) (lf 95117487743115)) (node (lf 846777897163571364) (lf 9298185932829023305780) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14966988961) (lf 7674692288364302270476) (lf 14966988961) (lf 14966988961)) (lf 3473719)) (node (node (lf 3825410071) (lf 1080983764853276677) (lf 3825410071) (lf 3825410071)) (node (lf 1499311) (lf 8855419052257054507084) (lf 1499311) (lf 1499311)) (node (lf 909411) (lf 6125057704176870785044) (lf 909411) (lf 909411)) (lf 3359091)) (node (node (lf 8412526037914533249156) (lf 981883680853491740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132458688581) (lf 1022424877485293588) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225344864161882050265136) (lf 8191201133424225517600) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 131950455947292))) (node (node (node (lf 122887) (lf 1035926879268028468) (lf 122887) (lf 122887)) (node (lf 97318524477583) (lf 8486340038001930223660) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653068439) (lf 127558583386200) (lf 135804653068439) (lf 135804653068439)) (lf 3547567)) (node (node (lf 1187857) (lf 1026932874152804428) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8412679167994082541622) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678076773038304280644) (lf 8117234003248553295886) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357)) (node (node (lf 745501) (lf 1135032459483644004) (lf 745501) (lf 745501)) (node (lf 13356277955) (lf 9298239994716249522262) (lf 13356277955) (lf 13356277955)) (node (lf 1859755) (lf 8117504222524730900500) (lf 1859755) (lf 1859755)) (lf 3383707)) (node (node (lf 2751782949) (lf 102259816349724) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 1130525562327777302) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 999889283538681892) (lf 679987) (lf 679987)) (lf 918828890909671468))) (node (node (node (lf 598057) (lf 981884780365135877) (lf 598057) (lf 598057)) (node (lf 16174686381) (lf 9297969756748374245422) (lf 16174686381) (lf 16174686381)) (node (lf 68725718605901) (lf 6051207673089068548108) (lf 68725718605901) (lf 68725718605901)) (lf 3195157)) (node (node (lf 11879456909) (lf 119855693643854) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 7896125300132025040954) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798886) (lf 7305631307199385174030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 51131384602653) (lf 1144052852743716988) (lf 51131384602653) (lf 51131384602653)) (node (lf 8486466154191170060422) (lf 1022408384273760268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 6493992586751244533782) (lf 16175177957) (lf 16175177957)) (lf 139647037456389)) (node (node (lf 15637749925) (lf 119852807864348) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 1022413883442593828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 7674692312553558081592) (lf 2023543) (lf 2023543)) (lf 1135001672419213317))) (node (node (node (lf 1646761) (lf 918836583665713157) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 9297978767246163886132) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451415) (lf 6493992581253686394892) (lf 69825364451415) (lf 69825364451415)) (lf 3408175)) (node (node (lf 10182728842672787832836) (lf 1026938369496236037) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 9298140900131284402234) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175145191) (lf 7674674275065304383502) (lf 16175145191) (lf 16175145191)) (lf 3408231)) (node (node (lf 2617548835) (lf 819750793317302300) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1022407284896333838) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 8191246163922941165590) (lf 7449927727) (lf 7449927727)) (lf 112159246352412)) (node (node (lf 1417261) (lf 1144034160575987740) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1022425978875985968) (lf 6107619411) (lf 6107619411)) (node (lf 2015464) (lf 999913472794493008) (lf 2015464) (lf 2015464)) (lf 963865986829303854)))) (node (node (node (node (lf 1597587) (lf 918833285130780677) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 7527091331768779194412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761367) (lf 1044959921273897028) (lf 1761367) (lf 1761367)) (lf 1139548160517701820)) (node (node (lf 918813498284261508) (lf 1144016568389681157) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 14899970208) (lf 7305793435686459179020) (lf 14899970208) (lf 14899970208)) (lf 3309881)) (node (node (lf 5972893717) (lf 1135026961791287386) (lf 5972893717) (lf 5972893717)) (node (lf 1548473) (lf 1080981565829988430) (lf 1548473) (lf 1548473)) (node (lf 614443) (lf 6936768486617095995412) (lf 614443) (lf 614443)) (lf 3539315)) (node (node (lf 56628540153895) (lf 1135006070465789980) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 1022439171136667668) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 990879885126467616) (lf 132507057660081) (lf 132507057660081)) (lf 139646903238684))) (node (node (node (lf 1171591) (lf 1135006071070359604) (lf 1171591) (lf 1171591)) (node (lf 11745419407) (lf 8043699245025388494892) (lf 11745419407) (lf 11745419407)) (node (lf 1108003719927611542) (lf 6051171644292049518604) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913)) (node (node (lf 5435957263) (lf 1035940073541779532) (lf 5435957263) (lf 5435957263)) (node (lf 9076626847213796245654) (lf 8855419040162426601526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678076771388835266596) (lf 6493929531958414721038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457359)) (node (node (lf 2214830093) (lf 1080990361923141637) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 8191345242015231868948) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506559)) (node (node (lf 3288670245) (lf 1080966172666970140) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 1022413883174158368) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 999890383050309670) (lf 2023635) (lf 2023635)) (lf 963864887183458348))) (node (node (node (lf 1253511) (lf 1026920779659116598) (lf 1253511) (lf 1253511)) (node (lf 8855234388183685070992) (lf 837765193437495342) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1567320846287601692) (lf 7674521151578461880332) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3211553)) (node (node (lf 14027202705) (lf 126450682937349) (lf 14027202705) (lf 14027202705)) (node (lf 1515689) (lf 8855355991966666555450) (lf 1515689) (lf 1515689)) (node (lf 9076870068535266394310) (lf 6125057700878335901710) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139)) (node (node (lf 270359) (lf 819749693805658140) (lf 270359) (lf 270359)) (node (lf 4899528773) (lf 1022420478901846028) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 7305658333195195957270) (lf 16980484325) (lf 16980484325)) (lf 95666437472284)) (node (node (lf 1400875) (lf 138546787237916) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1022439172210409508) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798679) (lf 8117459208518689669180) (lf 7986798679) (lf 7986798679)) (lf 1144008872278605868))) (node (node (node (lf 106507) (lf 963872580610506757) (lf 106507) (lf 106507)) (node (lf 33538930286613) (lf 8043618184630142189620) (lf 33538930286613) (lf 33538930286613)) (node (lf 8523604059) (lf 6936723446222775697420) (lf 8523604059) (lf 8523604059)) (lf 3211569)) (node (node (lf 1237015) (lf 1080981567373705302) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 9298194943326812946490) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257833) (lf 8191246159524894654478) (lf 15638257833) (lf 15638257833)) (lf 3539303)) (node (node (lf 55528357437477) (lf 963865983540641820) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1130506870092955662) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 8560289131788860375062) (lf 16175194343) (lf 16175194343)) (lf 117656670355484)) (node (node (lf 33538124849165) (lf 1080990361923141660) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794259) (lf 1044959919931719728) (lf 1794259) (lf 1794259)) (lf 1900728) (lf 1026916379263352837))))))
set_option maxRecDepth 524288 in
private def p22512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x210601a84c7126a016c00580690fb221044a185e70afe13842fc82cf035521062a7800700b60194058880f001601a426881ad1082214442fce5510dd2146035800d00b613441aa85d903c215e4301802f006606841e88e6703f207ec63f484180d2016c00584d1035a01ac00683550bb2153c40781e1000e019405885790c0600cc1758e5510de06841e8863303023a4441f830111350f462ec85790c06068466f8da307a219f2263c4ab098d20ce017803304520bac184883f0446180c0ef81ed1136188c13287391c1a0b8a37cc6f90e461af2263c501098d207616c829a90071c4c377425d84ba00c401a85c508311c9e167829a8c7f15cc26a45c78e4218fc02c43e387c63a7c02c452f825601e212ec80310be210439385c70a5e16a441985bb04ba1fda392c81d0bf5196e392865a903b04c449645c78a5e16a419085c68f671cb438c85b88b8f00fc02280430082143425985c70b760c9415f87b3181630045bf8be518122ea415083cb10a11ece00985c70c1e095c0ca82970f651c9e401884110be143425988330b7614ec30785a10bf60fc475a801305b2065c18f82210e4e1ece5f987b305f620725f9c2f105ea1ea2393c5c5008216ec022843f0a5e010c29d803f0482303c5bf8be517e630243938ba89d6b16ec3fbce290bf51c9e11684270fed1b3636686578e4e195a752c381074d38d675281708c93192471a824c9c9b0da42234bd98cc205c2420c84112212c8672686489083217c2978b210b52143440184b3106614ec16c82e110822f647148013032e0c7c1104bd98a5e16a429d80d9063e0892420c4b303323abc307889d0fb621041768181063e2f62759c2a70e763ac639186949d571754754c7230e3616e2344c72d0d111b3e39086ce8ca31c943284ea58d9e1c843304e2d8bb215cc21f843d08e60d243118e7109a92c862dd83250bf52a5e74a86a695031c9c3244937926e11dc590493796661204593492d81b601e242fc52f10be1692447c2f505e21e9a42fc5bb064a17e2401c8330b8616ec2978eab100614042d285a3098e17e426481d901be00d403c801303b20b6412b8192900720cc29789111006076428685a4906716ec28585f69007244419289111d563a9429d852f0c1e16a42d284f7126e200c41980d9044a0b6442f8ea91501217e1788a9690670b644198e29111a0bc44184833911e0bc441948038a7614bc16783f11c5a2f94758803f125a217c12081a110053ac62e28e291c8a00d420c4937926a24dc757c3f100f13ab606e8078952f2a5c17b89989d570b844884ea985f628d2753c5a106653a9618f89118b7617ea487c911121e01e2751ce0d0d25190622380590c821b4274fce9f0c7d3a861f286cf1d3f1c84361493d927624f403c4b2188f62c8274ec25d04b601e20c1c1bf03053a362f18e8c9cc718347314e618c123982363c7230d8d3a6e37386c09c3714a429384651c353a6635686a89d2f1a5c74ac7130df539962908e650d4d3a4e70f87289d23099c747c60705c539a62538e689d1b040c1554e8b869a1352744c5590c353a1e1bd80789ce70cfc20a4dff87120ffc23384509bfb183c6fe82e91bfe09d413b8e729d0b190402c4dfd8c1e14f40f981f51bf93a0e330869b8e421a6a369c6d30d3f1b9434f46398c7219b2740c5830b5139fe38685208e571604314438b8c1e173413a82770716114a318c6310e5507c60f8853e9cfb0d141e14e7b87fa10f236bc7370dad11062008403004510ee22085bf087539e625384d89cef17bc3144e7583a2072c2644e6f8ab239ba383c4ad096206b236fc6390e0e148231ac6350dbd1b6639686d89ce70e3c1c5c38d00450e1e1c583870045386670c86d89ce339b439d46b7895e12c4011461f8e261ada237c46f0c3d39be30783050c3538f625585631c79396e72d87348cfb129c29087090c6219dc37b8739046a13641e986228c67129c35186a70c6218cc33b86f70e1a08d426c83d10a4118de31b867c8cf3135c33c8e6d8e461be2735c1e1048e08ba702ce050a4139a61a684d89ccf188c72b822e9ccb1c4c3864e6388d21862730c46d0c31397e22583a90dae1cdc3584e5d8dae396e39b87289cb31c4c33d4e578cf61c4c39e4e558bd60b3c2fe4e53858e016434e86418e221902728c33706a9393e01981cb02f2065a726c7270cbd03b6202844e81d703b407585ce8be7041c2f9810884e700c4134827301f9392e1ba83f29c9317042e684389c8f125c2d44e45806204bc03c4e43895a137429f4e4182f2065271fc4ab095e0d1a71ec60f03da14fa71dc1b9037e360271cc043039e01e271bc3890a7d38d6393867e9c6701141bb80789c63027404f856904410276017809c9c5b010c7164e2f8396010c0bc81ae9c5b06bc00580789c570f9c03c4e2985be0b8403c4e278c0617743114e2586fa01e2711c461093d388633886b51c16147c1d54e1f8e6e1a8270ec60d1c370ffc2264e198c621ce2206c40d08a5382e2aa8e0a9c0f12942ea854f1c0d0c363048567061a186a70bc4ab098d38562f985ce8c3f159430f4e1385b20a620c5c18b00f138462558345099d383e39c8e0d8e5a1a8a705c0910411382613282e29c0f060425f4e058e5a1c22701c7370e69380631a873e9bff11442e682e89bfb1144206c40b081a008a19dc33b06b5) (q (ReplayFast.packedGroup 6 0x1ca426c4875859e213e2f585fa908300c401a85cd0831207640e88450632205a40ec601006a131c2e986950632211c42e87e71c12152c35087370e521da430b845d033b11540ce4695806a131c49d87df04ae300469a84e9103a25220b6c16d0cf709ac38c435f8c2e16e422a83f5083506761e4884a82db016c034800b00ce0c440d584e1006600bc7618601006a131c0328009000e0c54056810710ea06742ee835f0cf60bec3f188370af607840d086951aaa337c63a816d03fa399a34ac1e10af607e40ff8e6718b205b4620467b8f4e0bf43ad435f806a131c034800b00b60c44019802f1d8606ac270831510ea1804018835f100220c43e3892b03c2174c1318553034213642bd85dd0e621cbc39487130e461cdc33d86950e6a08d476382aa86bf00d426380690016016c0338311006600bc76181ab09c20c5443a85dd0012041c0038065015a1804018854b0ba20d7c42087e3106e15ec0d08ec5109e1c4c39884d8909f0784252802f006a19ec37d822f09ae07ec25a8c8090831774003806500b602b4019826303023b1442088070af6213c2f488fb0206356465d8321045a355a427c5d10a9612943008bd50e6e1c5c39a85b90c460fd42398485087a23ea420c2630bba00c401780330ae6068442785e90fea040c6ac8c571a0e0c8c4208d40909f17442a584a50c022f5439b87170e6a16e431183f508e612144274bd5894a2f52427c43d0fe90d7e2e8854b0bba001c032805b015a13843008031006600d43d187a70f9e15ec0d08ec506be136630b845508390d7e13184a50e621cbc38987230df61a5426c84d7054a0d2427484b50502302a0cec033005e3b0c004806700b6041c0038065015a01a400581ab00620094006803500d621743a588170fce1eb443182fb03023b140ce884f06aa02a46718ce51976339c6588323063e044c1af8bf31ca63382763c16d0c4521d6004806700b6041c0038065015a01a400581ab00662054422893b10ea1f7c4a482fb0302068476244e1895a1382762cda11aaa337c19181651b013b0e12b81ed04453b0625286e90cda12e410184e9048616926d5cdab1ab20a846d04ebf8e2619ca1e4c02f006a0fa41e44ebd9a1605146344ebb9036122c09d882c9c1307947044eb982060d346af44e189ee179c2704e9f878e1fba69ac4f70afe169268ec54b094a174c30088151142079413282e30d421cdc5eac6e90d0e12e414284e9058217e2420c1510ebd1afe38986be906704f40a28c6c903b152c25285d30c0200bc01a88a1103a20540f2826505c60dfc35087370dd21ca425b861708aa0e5c1e388cc903b228440a81e504ca0b8c2bb8e648e3300c4019881c8d4721042748035098e24d4018803310661a8c54b87d91a3a1c6475d883e8e33153c25285d51a691a8e419884109ee250c2748035098e24d4252803100b6002c0198069101e06b42bb86a31d3e21bc2f081a117aa135c37b872d0e323ae475dc2d906460a7275cc4f7128621bc2f08035098e24d42528031107e175413185b907ea106275ac2790b9d3a7e74f8679107d3a7e407806900b6210427b800b035a1a8c4078065005e001c02d803306520c44191889b045202b43ec82ed1b4236941168ce28d47210427b89430aee13a401a84c7126a129401880331d3e21bc2f081a109ae1bdc39686a31d6a20fc16c829d053609ac175826111363ade30381e505c53ad601780330302098c3ec8257044608a40ef81ed05d63a3c44d4d1d864e347274fc035098e24d41678d1d806200bc0198329064608a414e87d9030220fa419c84109d200d42638935094a20cc54b87d90a9e347441f85d5030234d625c86e90e6e1a84699c317062621bc44d81e305da3a4268ec03100660b6414e8301113604d43cc4c67850a2ea637787130d192a5e017803304a207ac1114833908213dc4a18031005e016c005803300d2203c0d68a971a3a210427b8943006200bc0198c67006a131c49a85d5108213dc4a184e9094a0b3c699883306661f6417583190622153c0f08957113612e4301826517521bca699c5d5094a090c12b87d90a9e078425c86ed0e4619c410182ed0622226a68ec83f0cf2319e43781a11a2e31d46338d80999b1bb43918670952f210427b8943101e15dc2748035098e24d425280310066333441f82d90cf20a7414d886f05d60c2418082610bc206843ec889b09ae07843038a96999b210427b89430aee13a401a84c7126a1294017803303021f6412b82230452077c0f682eb1136181c132883310de17840d08c3f89ae2a5e54b82e2906715dc18c89570bb220cc24388e890bf14cc2d447279cb21a9a33cc031006609a439342338aee17840d08679046521064288033108230fc256894300b6002c034880f035a2f4c0d0885e987f210429685a5006a131c61f893498cf05443cc4c3f8b7a17e461f82570fb130fe0c082d9107d303e0db8bee97e72fcc0178033187e03046664bf3805e00cc5f94c0b806200d468e8d3309a634d2604c7370d420b8a600c02f00661694299822297e702ec05c8c6687a307842a7818107a12f960c08da097533a6417144e18afe1382420c84112ae17942c085f9064a1692420c84111d12dfe3018622908321042408903125b17a42fb4841908221462c182530b4921062bc88411caa21bc2ee82571065) (ReplayFast.packedGroup 6 0x39d240bc0451ca111be304846e81db183407647eb839639020d5c043035506b602181ac835f010c0d741b3808606ca1abc04506ad0d6e022835a86ab01141aa4353808a0d4a1acc04506b10cee022833a8c53182c31441b1808606c20cac0330329113e306844e88a71834229444d8c1a1132228c60d08a11876304861c814700bc051409f805e027a07ec03101f902d601f80b489cf12b4273410980820422085c0410215043e020810e821b010408640b3807e02ca056c03f015902be01f80ae814300bc05040a5805e0292083c041020d132625584c8899b12ac26644e5895a1392271c4ad09c5137e25684de832700cc0c94199806606620cbc033032d0d1e01a834685d3183c17444cb8956132a267c4ab099d186e304861a8c33182430c471b807e1c6a354c6010d511d2e3068dfe879f00cc1e744c78aae131a383c0430e0d1d0601a8e3e8e6b1214351471f8bca17ea1b0c0cb06c10f8e0658e5286c30d841f146c1815a0224045853e867b0d5c257833d0b9d023629b8535011a1ada1c8c01f002e0e42311c6030af20f5c3118e010d811c6e06987088e1b16f42fb4709811602ba348c03f00860902215c2630c0617540c082850d1e1a1c35687370e821c7c34886230b7210ac15346fb8af6121c0548e271cae08d2377c5010bed080e2a7818104051aa6302860316851a5634a804508751a8e2bb85d90c450b4e2588537032e088a168c2d305a11a862f485fa8d2b17a421d843d067a0d5233ec3fd083119e609585fa89b3103c2e743d187fe173a168c2d100f10f3e0308013032d02c66a8816719b5016e01980310d46016c18980b105d613641afc2d9053902c6058819d90821c62058c05b10a213dc18984e906361a8c3008035098e02c42a9835f033a223442e892b1276078c2f08e91094e15cc35386a90e261ab437d870d0e8218fc2908623079e23720cec3130ba2154c42884f709d2160c18d86010cf2078c0ce88171d221a8439b872907a119e62e884a50aa6206c44888a1108e06042b984b910fa1ba424386738e6e1cd4713435f862e016a171ce030dd106760f1818104ca302476040b180b6214427b831309d20c6c54b86a30c021e9c3e787b10fbe174c25382650bb215cc05887310e5e1ca438987230e6e1bec38d87350c7e16e4311834908520fd423987bf02db17a421c40b1806a131c1af87c680b71a8c01a84c70062016c005803300d205b405882d90e3219e414e82610b8217340d582eb061217e427084e90c0200c401a86330aa606740f182e30d421a9c39b87130e521bec33e8673100119f633e885d1256135e25384d68cfb180401880350ce7174430b84550835135e2bb85e1103906762a98601005e00d444687eb108e224425285d103c206842bb85e109ae1bd437b87370e5a1ba43948709033a12da319c7cf0f5a1e8c3d884a70aee17840d081e5187d0f4601a84c7106217441afc54b0c021bba0cec6170a4211541bf8397078e21e2058c6a302da13643008035098e016c0058069033a0a7c0d584e101621f8c418881b106e152c0f2826705c606842f085770c662092058c05b00d2002c12e86a302da13640ce829f035613843008035098e19cc2a980b11002223449581e11c1206842f085770c662372058c6a304ba05b426c819d0ce6154c13185d300b601a4005829f035613843008031006a129405887eb100e078c17185e10d421a9439b87230e521c6c1af40b184ba1a8c0b684d9033a19cc0c084a50016001c2a985d300b601a414f81ab09c21804032802f001a00cc01a806b03c219f470486a10e6e1ba433687291d8212fc10486170a62160422a83a301620d541e388bd114a0f44466467d830207dc27086a309b200cc44881a1061e3682339c05b00d2002c14f81ab09c205b43008035098e19cc400888d0f8e24ac7048257094e06842f085770d4e300438984e90df6135a339c2630ba605b4300802f006600d42a586730f461fac12b822303be14f43af82e30d421cdc394861708aa117474f46738a96174c02d806900160a7c0d584e102da180401780330ce61a5447d82570446077c29985a907d21d2c2bd85dd112221e443e81a1070219f240ec1a109ad19ce2a585d300b601a4005829f035613840b686010bca1cac24686730e97382435087370e521bbe62b86168ce7016c035800d06ae0a7c0048067020e2244440887d03423ae226cc02f00660bac122888f10360bec3d8424584ae08a20cec16d033a2fcc2a98601006a131c01285d309b2211c42e874b0fce07941328e09094a060435087370dd219b434384b9097e080c142828b038e0dac122811d1ca513662e985530c0200d426380310ce6200444684d91c1119ce2f585d30aa618040c086730fd609940f18c0b05c519ce0c084a5006a131c2f58319103a174c2a986010af6078462b86170e621ca438987370dde19cc38686a1097212fc10182090a423824274839910f20fa412185ac98af1154620c031006a1072605c6a10e6e2f5231cc6390d41207649d81811a3906760b6881d033a2fce40d81350ec906760b68601006a131c01780330ba623ec12b8c01044613a40ef8875108e21743f38e09094a152c2bd86a10d4e1cdc38986e90e521c3425b86170a420e5c0ce48fb8ba6180401a84c700621e8c3d887c71c12152c26cc6a10e6e))) (q (ReplayFast.packedGroup 6 0x386a440c57d110138ce1218e229c5b078c17a8e909c4702a42be82309be719143944d9b84ce3a32542c263150932ee29e822498170e14054857d07ad30266048a9905de2c0a604c2fd05ee2a12569c1cf0361285e50b82fd05f2294250bca9905fe285a568c3fd082d2ad613582988437086c29f4ab18252041a553c563099d29d613585ce94b7022405a484783ea110240ec08501390b9e1c48c0a82030404173886b10ce179c2b28847157e388c71f85fa89cb179c27245878bda161431444e589ea137c27285230b0e207452d81aa87a30ffc20a42e785ce2a9c08085e705ce2ad4256886b10ce159423083ff07a217dc2fd8415082e098427484f505820b647148e3f067e03cc5638a750946152c2e884b707ba0fac37886f315621ae43478381074a18541434acd8bce2aee27a85f694b705e426446958692139a311c33706a50b9e17384910d2a2afa173c1010be20b9c2b2c4fd0bed0b9e55f8e2d091a2afc23982e688430d1c20a42e7820217c42fb84f509fe17ec55a8ad30af221ac433831d063e38a416c832505ce2b441a8c46d0c390b9e563860f156a296c05484a5020217c41c28605095a21ac433854b07fa173c21082e704ee09d41a48351032e008c1ed86bb1c0a07845158097043d10be0e881aa851b03ac14680fc8843173c21f80ef1b3504062b28cbb156a04042418487181104065668ab51c662aec1a6810100ea04342b28cbb1c822b4c2108ad108ca187424d849f06fa0cb42ff442182022b341a685df0aea159465d84a71cae0f741ba837d0c4635dc6f985ff14b6108416c8a750ba610ba72bc461093539060808ab5197601c43968a5b016602a467f837506ee1284434c3270bfd159655f8ab508fa2b342ba8cbb020238cc55d85df10d22b4c720856515a139062ba847d0bbe21a45698e4115620f9c39a4e5385fa185a728c55f0c3139066408ddf8c6a1cfc5bf43438ac20d0c70b4cbb997638cc2488aa7159a2ad47198abb069a32ec248810108c20ffc20a837906f60dcc1a084a30bfe2ac419682d9135e29d422e82fd1bbd38ce08088671c3717a403b807500e20ff42fb8e3306f610fc70d841899772b342468cbb1575386e07481069a0f02a467f4695862a341a080c69502011cd6235849a8d2b1a5439a4d9b8256041a080cacd0d2a2aec0808e1b156a0d641a6886b10ce0b8471f810d1aee057c6cd46958202386c2f486950256041c47d801f06a938fe0ba8e28997711cc2458abf10d22ad254bc1dd0a1d21a62f28575094e177c1a686cb0e2213a42fb46cb870a0fdc37e8e9b0d960f6c0b384328e472b44236872282032b3470d8a971576219c4358e29016e040455a886909212a9e56884650e471c8c30e4869959a2a5c55d834d10ce21ac71480b702022b4c2b981750bbe11cc23084a307ba0fac558838107aa1afc39e8b7e885f180c1898b7f154e32ec39d41018bbe11cc253886510d21884245831b0c5a2afc55a8a5b0e860fdc1c28575069a02a41ed86bd0d8e39b421784330e2239e41b88101037a171a54bc489152d38c609780fc9c5b0c4c6834e1d81d603f270dcacd156a15d425386a1157617fc2ef848309d21c4473685fb0e7617945bf8ad29c1311ac251465b9cba185a233c3ff08ce0d1420a462f8cb618ba700c46b068a37fe1fe84149aaf158473e4d4188ca386c30c472d8b121794314456587ee2dfc39c86d90e5a15945588383089611644d74d1d9cda1cec5bf4d0782762a9a673c4671c3933962a584b699c315841a28e1698132aec56988370a62302266fc55f1cc132ee1328ea89963034c05944718aca11c430c4c8187ee115c61fc3830895188e351873d0d7e17642bb80a90c460f641bf838507020d3455f8ab1157612242028c0b88c61132604c40508a530060ed850e97e70e142254bd586aa007c0834a97935e04dc55f48fb887610e4204810691bb1224202844c914b152c30b47358e6a2aea450c0d1016522060f086ec908f04dc4d74737866e0d5a39ac48315691cb630d8723860a26bc09a8aa68857176c21547218baa2f5238ec6031c590d8601e83608e2f181472f46c1807e1b02169c4ab05a51036306840c8e2700bc7184233894e08ca388c5df1d151c3e30187348d47180c351470b8b7e17ea1e8c60d07a11c163038e088c7f129c31f42458aba0912381c55d1d85060e01581828e0315c473544b7894a12da07ac02901e9135625384d48127009c0494095804e0252082c039020902ae01b80aa834b00ec0d241a38076068a0d3c03b034d03de01480f6869f00f41a7466f8e5a19ba359c72d0d651bae39686ea8c8b1cdc32246f58e6e1bd2334c7110cd1199638886648dcf1c4438146818e221a02357c7110d5d1ab639087008ccf1c8433346998d5a1a62347c6ad0d1d19d635686748d971b9c36546b98dce1ae2376c7131cfd1a2e391868a8dc71c8c37646ab8d561b8a372c6ab0e091b5635586d48d8b1aac36246838dca1a0a335c6e50cd516e638e85b88c8b1c5c2dc45218e1e1482321c70b0a41016632280588c7b190c02c463b8c7a0162317c63b00b1001631780048c2f180430b444b8c0a112a25cc4a5097112f625284bc8977129425d44bf894a12fa384c03f0e110f262ad83c884bb182412e48418c123a22395c60b0e5520de3058e768be701042f9481d8956) (q (ReplayFast.packedGroup 6 0x1d023b2c7650ece01e21d9c3b31e770de41a34f3984aa07742d24f2d895612b403180610a1d3cae2de8f2586fa17da788c1d5032d3c166138c35084e2ed268ec2510b490d861e5836092ff01d4039850e8d5f1abc368497b839e06ba4adc12d01f910be273842f09bd1d7e26781d71c2d0e2e2b4822683eb17341c541f38a7a07cc0fa840c8b5b256c4bf85ad1e56261c4bd8f1113123c143af876113160fc41f78e2912ea25f42ff817309d213dc2d0849f0666261422a82eb0aea1c44796861692b716b479589870ebe1d844ad898b894205cc0ba89750a1625de2d583310bfd25d671480790a1a17fa4adc75f0ec20fc41f78e290d411fde2f4895b07e20fbc3fb495b8a6214a425085a90b4605cc68e4721820e10ea2d6c5ad12fe2a3418a898b0c0616b44bf84731e56261c78289751e2212244c4898112fa0e142bc897b0bd23cd44c184a51e7225dc2ee8263168a1cf439d8e0310061bb475481df07ea1c844ad855d0606095c3508f2504420b7c00e81968e43060417d87209e7316b472e897e9e6f15fc27b85a29e6b17a43774f3388320ef420b4d1d8a163a7232dcc8108ae196a2d6c41f0b5a3ccc18a84908b5b0c542d6841f092116b62398f2b130e122c4c5897d0bb63cd42ff84e909ee261468e87108b5716b429185aa9e6b176c16082cf05b225dc4ba8103168a098c759497b9e2226242a0854b0aa2154c4c1897b12b614041f482570b593cce245898b0af225f2388c4a70e213cc62c783d49e5f04ac0864f2d8dea1ca2795cf2b062a262a1c5c453071e0e2a795cf110c562622794c40508712f662e38bd89d8717ac7614f278ac60892792c5fb0bee38c427484191e470cfc25b4f2189ee3952761c60f1d8503b624480ec9e3f12241734f1d8ab2398278dc581106d3c6636f866c9e2f122c314419983ae0662788c4710c1211b4730861d0a4a15042b3855f05d6256c4c18f0d12ea06047888f15882a10742df84031e2738c42fd4f1193063c1419f8f0b097e105c37980f30d1e0a2c13082630b9e17ac4bb4f059e0a260c2e885d5131225d4787c46d1e1b0c2c30e4f0b8b7e10042fb8f0986f60d1a782cf0519be2622783c5570a02132414985fe9e0b174c4ba8f05130e0b8e28082e29e0b174c4ba8eb90c56262a781c1e31d1d3c060bc81aa908f173413a884705d13bfe2e082969dfb131420c41918322158c11042e385b217fa0f7c2e3096d06161148225030a07bc0114e758ac639d234cc4d703421bfc34c82aa9df3143402d80788be703c407785ce84e7049c08385f304e6173a1e0c3c1076214fa13ac27503e60ba20d2c4d30349038e06080270072038c31d86571df13bee2cd85990a7d3be60a880f69def039409e80f680af015c02a80511c6a110a775c37b0ab63baa77ac03d007235da779c37706b1339e1c48ce69de316fc20b4eef86ca171a776c5290a7a08821ddc3ad077614fa775c4c1068d0ae607180f6800703d40018092855f0ae415785ce9dd30d142874ee780fa02aa772c083019a02ba771c5cb0b7a0afa770c08501b2027a76fc1d3032d3b760ea81949d0f00d47434b91805200ac5c84edb86da30c276ccc2317da134c61b4ed78566043276ac5c10b9a10f239bc3730e6d3b4e10a81949c2b068437d42718c1e09c470a451188c21442768c0d501493b3e094810c9d9b033c059451188da1442765c57b16fd3b2634582869d8f0e0c1d54ec59d0a1b442224e6b8bd639aa761c2710b9d3a5e0c085d5097109a61658269053116d62da8b7e9d130bc43824e7f827626fa288c3110a21186e185861a9cd70b342fd4e6785ee0bc44ce4e5d859e1a82729c1eb044939062f285f6969306847464af581520e0411a86370a4119ce39c85b18c6216ca28dc51b089516be2e985531cb9144e04180228a2314442d88b3e8a23144c74b81010b5e2d0459889f30206177422a8af51526098c2888eb1054e0b042358b170bf615442f385b3167a1ca42b986728a231cbc39d85b30a22389a57acb1b05b22cf42ff857309d2389c39e8e9509ae29ac1898a9b826a2bd22d7ce970a261aa408085af1536390258dc5e71d152a6e09b89e916362a6c4ce4b1b87ee098c2e98e6b190211ac4e74a9b9d160b642f385ff13fe13a41898573130e399c71345139d2e04042898b41167e2c945a287390c6227cc22a8a9b0aa211ac58b4a9b8b662a4c546c5e91d1516ce2e98e528a27144c2d8c1371409144e0808e9708aa144c1fa85b10b6616dc2f48e8b151a3a6c73f85e9070a04dc5038b450af21a8439d82c11d620a9c07f8167087e0d241ed4a8d88aa1ccc39f8a9b1c4e2d1428889dd1ca62a3254dc455140e2a6c17e846b0c2e154458d45138d52040474486db0c6a1ccc39f85128b5f04dc503451787fa10fa289c5e91d1616bc2898e27168a145c54682630ba63aa2289ca071536098c2e982fd0a263aa25a2c5791c4d16be2d785dd0bc2281c54d8b4905fa185c2a58abb16893a5e74b8ec1862a3a7a75cc5e51d153a7e57a813513e52a161338a848cb7154432d4e97862a3902289c5130c2d3a2e16c85fa9d13112c1c28e7f826e277273ec127020d39de13582e89ceb06442644e6b8bba1b6c31a8ea90e7e145c7134e679ce2135a72fc5e10342135c74b82a49cbb0bec30b4e57894e17847544e41827604dc4df4e1b80d6) (ReplayFast.packedGroup 6 0x3edc2d284fb1c4540160f5824094af0bbc52b5003856a0902800c55b1d013ffe0f58fc50aba160c740885104421a440eb8e229ffb0fa42d544e38afe138a7fdce9509ad3f7e129831c9e4f07b47934d8f824e042a41bc2f903c2091c6c746399fbe20da2a4c1e505e602441238e8f0c7215227fcc1e51d253fde0f082470409387e70f87049feb15742d24e939d1e3a4c30b4ccd8afe3332142c68b05093fce0ec8e449fe300d401783c69d933b243974191849e064279cc1d50d023ce228dc72f0e523aa436b851a9f7317cc08746c99f721b227f7c1e11c2933362ab8fee832307ac0c8430787020c1a101c543048e3a5c66682029753060474b828b97520a2a7d7c3dd1f5d3a061298e809c4b077406e8e249fdf13cc2d24fed8afa0e0436f4feb8a6608927f4c55d04453f9e2ae82249ec707347b14fe5819e02ba7f1c1cd04bd3f8677282409fbf14c42474fdd8bde173a7edc5590c31123e202848f08a534b609e8d2c9c3338645f941f18b0607c278fc5831e3d101e21e843b080e0d5241bc48f106d3f6601a8033099d3f5e2f784389fab0e241e240a3810a028a7e9c13b026a27da7e8c14518e1137e2f384de9f9f0e043764d0382ce340a273c043008a139a334c1a30cbb19a432e4fcd80ee06b20bcc17903593f1e2538fc69f9701b47a14eb5803e008475a4f9587be3e52794c4891e513f2609f8f609f8f177c75446cb869a1b2c3884fc5806600bc10f4fc3826a04ec4fa4fc18916339a71bc55b1c6d363e0488555040d0efe1c083aa860f155437641f583da09ac18382e883e707cc0fa82e8875f0ebc1df853e8d271a4c1534c939b1e04fc6494fbf810a027a7dec0d70149348e69181490286342a691cd8d027a348a2a4c549040d39e62ba834d0d9639e27ddc4cf0ebe064a7dcce951cf13ede12b8fb58aba16a2152c1e504ce0684152822f1f67396434b4fb181120ba27d7c2430b5512e62a585d1097138ae1f58e2a9f5b15740f682209f3f1534252818103c20be436f866d1c153c7e0f5855d0a7d3c662028f1e9dc7091c0f08f19040d3abe04882f918f11a562a184eb1dc61a52711c3ef1d5d1a5627584d68ae31afc72c85710152388c11a859503361a541ec4af58afa2bd2215c4a508553bf60ee8efc8a2b049428a4ef98a163be238ec4a70e391b2e23e86ca867b011419e471787061c5a0e4c3710391038e08a80e284e703a413946998bc21a62169c52505a53c0e1338f02885f161421746af82321aba7cdc3711f353a8e0208ea288170e342054f4982463d227b1c0d11ec53ce62ae8f38834b06f40d2451188e614427adc1d71f3d0426093810888bf0dec22f4c0f8a4a303a780c13f1eb51c462ba87109dcf02e47734ed383a63b4a76bc12b1dad2d162438b448c7f176431f49798b5a25e2293c1cb1e010976293825c902f0dcc40b47eb80661faa217c5ed085d394e1288e52981711f4605472b8bca1caa7d5c50306853ea62808e549f4f02a42be848716fe1cf472c86bf046a147c1ed4fa58b7e11427d1c0d901491abe21380e70209110e35784429f4300e408c85c69f3f13140cb41c983923e7609285c69f370494223424d8b1a0932590cf83164205c2340c5230a660882331c6810cc53d960ed8f649f33037c0ed85a104bd3ab60108194874b15441c1845707493a8e0948eac8557099c1558ea31d1d29d63078a748a33147c28c86bf1d2a0f542c784d49f2f03443604f9587020e926f9c5b304c637ca7c9c5e90e1610e27c8c37506a92c8e7c88b2308fa2cd27c8c48308f22ca2118c57104613e3e13583011c253e3607884508817102c2284f8b8b7e17da7c4c1811b490ae608982b89f0f04ac15981069f0b05146424f8380fa3e0a708c5611c213e0e05c80949f030eec04f4f5581b23d52164c28105910fb61f683468453034c057421f843e14ac114426f84de0a6277ecefd032d05460a8800382e2000c32f4f7f86ea0d4a7bec58f07c93dee1de809e9ef3035404f4f7781aa02727bac07f01293dce0ee80789ee30ffc2284f6f8a02155c2d242b58106033404f410981d20422156c2b5055a173a7b6c3ff089d3bbe01e8eee9ed7002400880789ed3001c007807880072a04001433986720d1a77bc2911c611b4e08d8ef6810b0214043853e8a2b111c36982c888bf13141a344358c2a117a07bc02901ed0eb6014811f06da03da12cc55d04b1082e01780d500f1028606c83ad010e0282100c2010a2a082a078c43501e204227b3c1dd03aa1322311c3730c453d9606f8e249ec708dc0d6801901593d8609e814118953d760a08f5c9ebf109c5dc4ee389723b7e37586f6981f14dc60742cd859a3d12742c04100863b8a5c3c0bb170d303e1138edf04492f862e4833f08312f4e5e98c0f17c11966091811b173903de742865901ed2ffe0668bfe9ebb04fc5af4f5b81823d6603f80929dbf12ac2588ede9eaf032c05e8b869eab0ee404f4bd3838606f45e94f53818203245b240038cae000a7a8c00f00ba027a7a7c2931e893d3601d803716f12ffe04180ac97df3d345ff81b917dd3d360e381bd17c53d2e2c68a969e93045408d8bb1173a3d1e09380e901f93d1625584b11e213d0e00b809e9e8300f401c8bac9e7f027c00b80fc9e7b16f42e484ad095e0d5421f4767895612c40eb819684b309642d4474188e2)))) (q (q (ReplayFast.packedGroup 6 0x8dc383409380fe030c04940e581ca03d45e240e5867a2d840e98a8102363c0407282b30cbe301a19ec5c301eb19fc19e80e581ca074c32b814701ea09ec1418f4517b519fe08f8c1a8cbf0cac5fa45c3978a3b940b08b8286bb058c60e433d865a301a159c4ab096207dc0fd8edd17b5074e82e8be705662eac08981d3005200ec19e863b064a197c5fa433d86ba16f42e585c3095a306c1b18f3d06790ace159832517e90ace159865f818e3d2a159cbe703720acc01d867f0052197c832863a8cbf12ac256835d209e197c60f506582363d2e1938bc4856704ac1598be7007600a4115832517ea06e41168b83020e005c05680b7019e034c5e28c19023618ec1b68c1a8cbf3d2c12542b3856641920e9c4ab096201440db81b917b62fd40e98ed30cbe2d82832cbab064e057c5e25063807606f431d465f980e056432f817106622f1260bc239010602dc056433d867a305a830c2bb1771417e05d80c716f5096e296852504b6417c81c85a4a0bf16f482e85f9062e2ee282ec2cf1e85416682c815f02c22dca82dc4ad096207340d750599746059c5ba4bb9895a12c40e881ae960f2ee417e82ef160d2ee650482f11385134e5d28bb909a62eb282bc15f17494156115831ca09b41344b942a58bc215dc1525051a0a22f1a76dc1d90a6a172429283c5082e035c722436f9db60dc41b78c2a9db73b6c61b505386ca0d8c61b43b3895612bc1d95051977a134c5e8504f86d60dc460d4f43895a12c44bd47259c6211ac7a146b783ba16f425584ad152e1c9435b504da09a2c1c17f89c2a09b0bd41798a08a09719d41044f699ed20272820c13f208141262968525065616a2823cf33068d41165a98bbf03f62eea821c1d1035941060a28b8e97af07040e28bd684b712b4258825b04a606b235bc52d0a4a16a20c5c309066506161db8346812f1adc29284af030a025c0c543ed806a12ac257837907da0b4281fc46b068d40f607480830d6d40ee22a8e72a07307443835037895612b4109c07100de143a0e9c4ab0962084c0e98194a06b172420b43e3838a0f8a819c5bd0bf919de2de85fa84070784101466f8cde19da0d4c02103520d52818c79905f220fa817c2fb05fe1d92764cec90c2d40ae2f28f16a033142c2868078a0271c440f74ff1869a07ba273c5850bda139a7d9c5db1f4f0fdc70c44df89ee137a076c46101d93dce2428487163d2cb659c848316593cc604f80a50aba021273ec0e91cf93a0e29e852b1fe111be182846e9cd33a347d98234845f15dc1174e53860a0d42683c4831a0d38962ed848516fd381627487108557040c1554afd8bbe2bf2672c5d916fd2c0670790068e4f1cc44018e96845f40640d08727045d2bfe0eb819495fb15d47344afb88ba15442d946438aea0d3425386431c0a39b435d8f310e212206252888095e715747294aed86020ba2573c3130b5922062a78880954b066c55245b583ca16d256ec12102e23a0c16244fb8afe15747e284fa954b0d247d34a8388e6389a51bc453092a114234ec55d04ae0c2480945b58c0615e41c086ed0d4e1cf42da8e8e8ccb199434e46c98d9210ca4dec4eb0e211b2e2ef86ca912711e464048918b023c5a38bc3e904ae159e28085aa8aab1794377428784ae3f9a0f7c7170aaa2bfc4de889103de2a0c2e98567160218ac57e8875154a098c09b8af309120ffc2308aed15ce105420b9007067e03cc39e873b10061a2c14382c10bfe13a42808ce515f507be4de855515fe159c580862b15fa0b642ff88750e1613a42808aa515f617442a5813715e611845738415168a0cfc0f74567937a1c5c245856691231c5c2aa8aff05d60bf417f8a83146e22444498eb91601224e3108a8d0921224638b855515fe2244449848b07fe1184580862b15fa095c16c85ff066610541bd850d02e605d403c471795ba2c0444888930e2e39042f2849f093617ec0988e249a830df47b94add95ba1c5e230871695bb155457f8add0c562bf256ec8911126127c24d817302ea0fbc4ba45558aaa350438bc9bd0acf04dc579455588e639842b38a3708e22b7478e8afd0e2e2c04246902315da2bcc57383f707be26f422c85548e2f18847308567146e11b47288afb06a20bac2948f0d15063dc481584908aab15540488716a05b0ffc229502b8baa17a43508e5d0bee0b0455284e904c6319a814c6bf07b5409e08681070bd217ca710c0910aaa3882812c06d01f90a162d782fb03020a14397501f87ee11d45f94ec788b23b1a801c58303d6094480182249e73156c80f425584aa3ce20f8c60f03e138de3068e3683230c240c850078bb6401a74bc54f1d2d186e2ac861a9be7174c6f9500f849e403a633c54f1d2e0604633502388ca186424585230a52408678b85bf089939960f28e652031404e19985a905aa404a80fc3e90b51406e03a901aa03b16047db455f8abe3f62265c4f30995406e03683f2a033099c75b4f1b891a3c6a80bc337068d34762ae85831a3940562bc8306939715442a589ca9e4713a47915009882a105c1a090149f9f15447e74e19a01211ec70c501581f601e2809c2d71c4540362ae900ca02311cc5bf500d84ae087c340900ca01f07ac110500d84423b847db500187d240022f8c43d0be2205a805c81708313db62308f6ca01315e423d8b7ea00f15e42408b7e89f7) (q (ReplayFast.packedGroup 6 0x105c0a68f590c96193c35584351786205c5e3803d017a2eec0df8bc5178203860ee8e44817b0a543b340ab895612c40fb8aff2089023638684ab095e0dec1a383930e822f2401f85bd0a5a14942568bcb0bf60db454b858d0b52034476d8ef9077a04445a98447018a3a82040c4ab095e2e7a03ec0e50e1a2ecc5b084ab095e0d1c235808d093501b6072821900da01f4072808116c212b440b81d30e0e023604685bd095612b41ae870c811b14942968b830b45020607284ab095e020203ec4ad102e12ac2578bc707962f241bc83b3030a0d1c5a983931f06192c367903517960d8c03e8ba3084e0464222407d8cce2d4c05c8027006e072473e8bd1053e2e5c8308bbf177a08b40dc81a3178a05dc5e08f4f177501b610c80e500da01f442a8bc680fb039425584af00fa02061bc834717be1c3203ec0e500fa0dec01a85bd0ef61adc2fd407d90aa30a429684ab0a4a12b4040406d8432039429684ab0a4a12b40bf8ae500da01f4618808193b62eb44ec407d810201f4193832917e101f6040807d095612bc1bc834707263e0c32580b9004e0d2401a808d1d4602aa046c037036a2f141948bfa810301f425584af06f20d1c1c98f830c8e1944773822b014e08b41d983490b9202040c28035095a12c40558041011a03a45c982bb036502ae1bc8f3d092e0eb203ec18516de0ca403e8b5a810303cc20b407d86f2061401a8aed0102071c05e836501ba00dc05380411d4604a404680e101d22d3c07b811d16ba38e40ea8b5716aa08b40bb80ab034a19ac32a406d86f601f405c80bd00da06145cb8b5a80fb12ac257837b068e0e4c03e864b1f062f7c036c4ab095e0dec1a380a716ca0ef4036877b0416076c0e88b9517f208b45f5407d895e12ac1bd8347014e2f6c1e9825b00fa2f7c5ca425b814e0f4c5ed84ab095e0dec1a38393006e02ac32a86530d062a0404a8b95030a2d6c5f3858d0496096c0dc8b5697cf12ac1bd84ad0a1e2a5c0da81d716ba2d540158bc516cd2f7e2de84ab095a0fa41ae4b95895612bc1bd83470a5a14dc5b283bd0ef601b44be8b9504152f6e115903917662fac11683d317f12e5e25584ad172d2ece25584af06f60d1c1f48bb2978b0d8c7ce4bb389560dec2de84ad06b92b9625584ad095e2f241bc83b3030a0d1c5a98393004e01f405c80950c96191c32880ab04562b9481c8bbd045a2efc5cbc5a118012b965e881c917950f3615b8f4283930d9401b85c90392105c5e08f4f1776070c7d08ba301d23e1a0bfc21907ba2b940bf80e5179a0d2425584af172e0f345cfc37b207d2e5e5e583490b7a17245d1843f0873109c4ea43cd895a276c25589d90b7a14b42928bd120a213ac4ee85a70bfa0adc82d417f95ca0864072817f079a10e25c7c31509162e3a21ccb9718720d242de85c9186610e421189d482ff0864572817e875b19fc4ea417f814e03943bd8035011a2ecc81a80e5014e0f743bd8035011a2ecc5e280e1017e00dc0bf849502d630d20bfc49512ca12ac4ec83490b7a1724258843913aa108c5cf83ad036a05fc0ca8bde97670d242de85c901d210fc4ea84131866109c5d94bc58ef6039401a808d0956276418689df0a9617445e28bdb0dc61cbc30b82eb01f2303a5edc4ab13b20c344ef85d10a9612b44ed852d0a4a2f6a5e2c4ab13b20c344ef85d10a9612b44ed852d0a4a2f1417586170e62200c5edc4b709d22eb25e2c5370b961494607822506620a62572c21915c92eb627585a313b92e560e8824095cb11542e4853508a214dc2e58ae505d60ba45c7c9b70276275a572c5bd15ca2d7e18f85fa95cb16f45e18361864e17ea10cc0a701ca14d42e4821906c206145e483cd179a11440a7814917862e3c42a8bc7079604d409b905915ca0c047a34855895a205a1e6c413079a1c321b0cb53208205342098bcc8433039410c836108260c8c42a8147028a2d7a42acb4f02962e521b0cb610b92029c01a841706c2018404680e910a92eae2138ec490ab21540a68aed82ce2d4242ac16717650d862e484170a4a14d425584af068e0f1406e806d095a205c22880351d462bb403c8f3d10aa30946198bb3084e0d8447a813911052156021814f029a2d7c5a88b6316ce2d5c148842716ba3a14150885480db00d42e484ab095e01d4039805f00da2eac1a3421981ca12b440b8219172e03925d5d00915d92e0e2de852d095614942568b82972f14b42de84ab0a4a12b43868b8386f60f4c723835c95db17241a08417025a3dac07e43618a6e172c576421981ca05ac0c280d5184e30b45c18c13172e2e7c014814918720ef41e68c35014a30ec08f8219042e2f7c5fe81bf0b260d825cbc1850826126a5c1c147029e2e7c2098c3896c30dec3864185895612bc1bc81848e0f30b41e58c268cff3c142e1c5c3084610945d645c3984610b45d843d38b7a0cc42fd43cd8b9212ac257837b208d074e1e683d31841039615980e5172e074c5e2812d0932306c60c836d0b8603a47a381071f0e09ec15d8c0317ce06ec28a45c383a62f1424a8c1d02d22eaa1aeca970bf5074e0e9835d0926306460d836d0192170c223465f86da111a2e1c0e5172e00c4367866102e204fc5b0815f02c22eac5c180412079144e2de85c90082011421f433d807e144a159c5c90829074e0918c1a81cb039433b40f5839a) (ReplayFast.packedGroup 6 0x1445e48baf00da12540b48c2c812b12b4257835a811b02345b6816916a102360288b530103000c19f85c900ff125420a407d97c2000a03dc49900db000c19f82b280a30304036805101762d347a98239196101b60368051182e0232036c05100b301543864057895a12bc7c8405586fa2e5a028c1d31dca417a011c083047202b2001c0e5004602048198059000630dc03f81bd17da0b347a1400380b240cc001905d095612c45f78ed317a5000e02c8003037a01ec819806d017a415c02a8051036a12ac25883cd17262d5c5e98f45032a09ec0fb8150800701ec02c805500a206d4819806d095612c45d080951e8a065413d828f03ee30540a9805700062dba02bc07b174201b4011903300b2039404a8f45051e30540a984ab096212bc1de8ed3068e2fbc1b98f4300ae0adc03e4095a0ba2f4a03fcc3703862f7202cc0e50046104c02c8b9d00da1964819824902ca039401183b3185603241b7807e80b340cc072802307660dbc124806d00b20e4c04a809702ca048c160817f0c81025e01180e507660dbc819824900b20e4c209809502ca01b409182b500fe05845b8409581ca0ecc036808d056a3d4a02cc0e500460ecc0368097004603941d9836f2066025412480f702ca01b409182c1034a06cc0bf80590c762a040c2405982ca01b409182c102fe016436281a2836703941d98413077a2e6c5cc83cb056a2dc20d2c02301ca0ecc1b79033049205940368123005219020d1c0e507663df45b24185827e3dd20bfc0290056009c10c8b4e82cb05fc1e68f4081ef01b409180f702ca0f8436186cf088d0596036812301ca0ecc610803d00fe104c5cd40f781ca0ecc0368097816e02347a980831ef5025607284ad102e30a401e806d01ca008c1d98c310192048c1b78413174201fe014863b0cae1b4a03dc0e50826008e011806d027e008c0c2806d02862da2011c1db01ca0de401184ab0b7a12b41ae80e506f212ac25783e9068d008e25584af01ca076c1bc834707d6008c2de807b1e8617f203dc0950b9203940ed8379082e12ac2578347030a01b42de807b16b6025c01f85fd034a391416d8f4680f72fbc036818503a6008c03f8123095612bc07281db06f20d1c1c985c9082e12b4013807a812b008c03f8185095612b482d80f700820114289878f0f121e04269807d084e13bc04a8b6281ef172407281db06f2105c2de8ff30bf90256011905b00da01fc09184ab095e03940ed8379068e0e4c2e48417095a009c060807b9cfa3cf439b81c902fe03da011c0e503b60de425584af068e00d404a802307d60592011c0950b92076c20b80410022017c74280231e9e01ea0b2c5bd05a217f207bc5c70c963dd205ec5bd20ba17f204bc5370a5a090c12084ab095a2dbc5a68b57045a260c4c284eb07d2261a04ac06d00fe172407281db06f2105c0c285bd0a5a14dc5cb81d3012a03dc120809716ae2d345ad822d0ec207642fd40979e9a03941bc8b97095612bc1a38393095a009c05e8be316f63e0c04b864b03b22fc40dd8bc5102e2fda07bc317196102560218094817b01b409184ab095e03941bc8347072602f45908b78817b01b40dc8161053e12ac25780e506f20d1c03685bd0b96025c0ec8b7d057e3d1c13d8adc812f0fa4796407f895612bc07281db06f20d1c1c985c9082e0614036852d0a6e2d9c0608f750c96193434d868300fe2e5c5fd80f7171202f404b80430d221d841168bec817b059405e40f783b603941bc807f0b92105c25584af068e0e4c0c28b6700da03047ba864d0d06192c34d803f012e03da093c1dd1d0d03de0af80bd9cfa2ec204bc1db01ca0de45cb8bfb012a2fb40dc806d030a2d9c06085c9082e00d42de85cb095612c414f81d901ee0afc0d18f4701d2049c57f80bd012d02565dc81d90ced01fe2e480e503b60de420b84ab095e0d1c1c9818516ce01b40608f75150209240138c3700fe072476c8bed20c62d9c29b8525095a3d2407b82911e9e089c6068bdd03fe25b203fc1db030a2d9c12481c9186e308c01e806d0182009c25584af01ca0de41a383930b92105c01a8043049a2e2406980f517f601fc0e380950366192c7a381cf201109360608027095a12c47c1864b039e06bc0b282bb1761073e0da81cf01ee3bba124c85501c9076e0ed806c84332d547a78b5c841717545d441db82de128a0c2c0e500da05bc0c284a283b30dec25584ad07da2a5a0d1cbdd03f6068c1638c04834712ac256824d152d02ae0b88663049101ee03680bb095a03941bc8f3d0e6e07240df8f41030a02ac03d8b6f16ce2d445b18b55084e070c762407b81ca0614055806d017612ac2578379068e0e4c01a84ad09623e0c32585c7036a2f4c02181af00f2037c0b28bd705622e9a011c4ad01ca0de479e873703923d0425584af068e0e4c2e48417030a01b401a84b11e9e02ac0d1803f01a6008c722807b036a07640d981d3818e03045ad41b3837e06ca0e4d05318460dc461441bf824604545d841b38c762a0404a81a582be2d420d1c0ab1e822e345c48b77169a2dcc5c283710246070c0608baa82ff00f401d8be881ef048c0908c04815700ac0138b54811b03245c3407d986e3d7c614406d80da039403e8b75011a1c340c28b53004e12ac2578379068e0e4c1d98bcd01a600fc2e484ad172e2efc06180ab1796))) (q (ReplayFast.packedGroup 6 0x1e64018802f11360bcc0dccf851a3d06b60688799064600c42358d22835303440d4883f0a8e15b430181ad0fb206147e2893505d60c0c252889b03ca1c1435386ed070223a20d6c0d10f3220fc2a3856d0c0600bc0198035048e40c441b80910cea31dc5ac8c871dc61c540c083950b2e24d427484cc8353034401880330cf61c6416c889b04c21e6414e83090a921f6207bc83b048e1e9a068c62b01a1038e017803303da0c0c1c540d1806200d407180f7033a20ec2e981b90832310413180d10f260fd422a891903522bea07bc19d01c601fc0188035038603940e480f70fc61e8c17d867d01a206b20e4c6110aba016a07bc06700ca00c401a806900d607243d3867d01a220a481780f7105907262a88603006200d40e487c7094a19f462084190f7e115443a875b07ea176c6f987ac839315ec301806700ca00c401a806900d6078417d81c70cfa034447c80f7121d071e17d8551094a06040e48e07039a16bc3988ebf038e1bb20e6c3970746412c29041c985f6154437486f30dc61b7c33a872f04120e6c2d741c7873208220e1c5d10ba6071a0d6c7f501ee1fea085c57f09bd038e0718611021606b402d40e3833a070c071810b918611ac62040e380d201fc005829f035618440338031005e00240068033006a01ac27084c700b6156c3f78821116e22f433e857b05f606040d0810b11560d5c63a8d551a2e36842158da306460b0c1a580e31b01071e0728830838718440dc805b0ab621d442541b990ea219a0d9c557036506d6018803305d60d7c44741b3806600d426541ad8ab615743db41a980d201fc005829f03561774301872f0a36395c066847b11c6069601a84c709c224aa0d1c263019906160198035154d02fe01780331162221c1828eae80ff068c01a80310cfa02fc620841902a20344235845507ea17340c28903123e23241c1847708961b8474c81a50fb201fc18181391135069638c8d33107d061601a80310832173438c870b034600c40178313063e0c9c0c288331a1a00c40178fc8830b0bfc0c241a3806a00c433e8317017e180c033806500d201ac3b4877f188210640a880d108d611541fa85cd0b7e1e643c187750e3217dc315838308ee1d943c9844b04c6174c27b86db1cae1e320c2c2eb00fe223c3d8417f8bce13dc2fb417b8fa613843e74165806200d433e415387fe11842284151806a00c4236841c81ef11dc32d40f588d60f22072c033006a155c26740d187fe00c401a8461083502f61ff8031006a02f2066c4a51d5503260c08eae817f0c6c01a80310cfa2424620841908aa1184235846d0b9a1e7c49288cd12ae154444986350e6616cc38c8844817b11a420d40bb82d6059c6a9409799ba05a465c40959fa2344a046cc4b027e3432044c5611fb101fe1278fc480ab15647314053890a121c4694051807600dc77a8d6119960154029809518ca025c03f855b0ac21fac0468d5b1afe02246b281fb0faa1f2402884b51af20ed46b9408981a23f8a03fc0551dea02242ab807f017635e401d8d61012e015404485570fd6356c04a8c65073e1ee445c81fb096a35942ce8d7e817700ec6b0809700aa02242ab87eb1ab602546328ef506ea167c2cd90171aca35fc6b981fb096a1f22044c03719963bd40448d7901a6392a044c0891afe014405d40898112025c04a8c6500a6015401b8ccb007635840e884c1098635cc6ad839f0f7207ec6b280d104bd02ee04b809518ca1f5446280910f29022604b809518ca00ec6b08ef50fd602346ad8d7f00a224cc46284b50112405c6b94097812a319402a803b1ac23bd42b4855d0ac602346bf809706ea02246bc80511189025e02a85630aba15a401b8ccb1dea405c6b980971af2034c1f940979dea00ec6b080550aba158c0468d7f0ad202546328051073e231204ac053006e2ffc665408d83a20ddc26d850e81130dd41b98d79073e35ca03fcd7300b30dcc80b4055806e332c01d8d61047e00dc665805501a635e40668c6501a23594037803b1ac23bd402c81ab0362149c0bd84dd09b6356c1118d7f0b4e07ec02887d480b300dc665805500de01c401d8d611dea2edc02c81a9035a390c03dc08b0169016601b8a5b1995015677a803719962edc01d8d6100a60152028c0510b26359202ac0ad00360064044808b1c863f341aa4053806e332c01d823f1ac1014601b8ccb0076358477a8bb7176a01442c6803b1ac200dc6658237039a034412f8ef50ad2163c7258d7880a308dc7b184dd1f2d013e31589be8047000c19f85c9004602ec03e8023009e0144292853500060cfc05b8053002e027c23583c280a704b42e584ab0962014c07e80551da60cbc14b40518046013c0288053066201567ab8b7b017e2fe2028cf4f0046013c05b8537002e0cb419887128047013c011805320b1008e2e4804f0046005c7aa8e730005008e028804f016e2f2405f80cb16ea008c5df4053805e12c4257833c809f0234062805100060cfc2de85c9009e10fc21e805700fe2f22027c08d018602e40288003067e172404a809700a6015402780bb1745015600184ad17962e245fd84970932015407a867f18663b641d18b0e80a7000c19f85350a4a0f1c24c8059177d013e06180b900a2013c029800300f62dd45df8bc700aa03d419a842720a2110c1a740bb8932105204bc08d018a) (q (ReplayFast.packedGroup 6 0x784402900105a622ea171c6710cda0a5637182948137115446f87510aba095c0c6892905661bc435c82d1059a3edc29882d311760f1404d800702e6128a169c45d0f150b36013802d07ba0fa416642d1804e00b42d58ffd07ba0b3675288ba831b095c0128501031a16ac12f82c785c217fa161c54b0aa6154449487cd0e2e22ea15bc2b70e621ca440182959c060acc14a892885770ffc230848b089d0a5646f8555128e3ea414a42b78c2e06d42e9892905c620d2159c02b005a174425f42b1804e00ac7fb42af8b02251c46f802b005a152c2e884bf0dd2380c3c582f703de0c4414acb4510c10a3e17f878a850b37bc1cf8ca2800f001c80c4273800e1a720f9c00703e509860038e2a84bf001c711425b800e262a126c0071ec909260038974848b001c3fb4237800e211a117c0071c7d089e00382d28433001c168420b800e3a720edc0071bf90766003838683a7001c2064079800e01e20e7c96512da03dc4b441cd8b8217ea0e4ce13038f170474541c3834206b201ac69f006906f60fe81f918f506d62e888a48367182c7ee41ad95fa06967389006833b06c456981d10bfd061625285d504c61eca0c0c5c90b7e17147dc417b87fa09ca0b6c25709f50026132800882cb174c142415b8aba400a0a8c54f041500be1ef802e81ef15d4365408387fa020a028c03900a103d609785fe81e3095c1818fac81cb09447ff40e38c06405205fc5471f2902f617f82fb134102660038345080611041c38099078d02e60b08cc88127160c74082530a561a42044c103069a35da041c045008217a421f407f9aee0f2c6bc406b825603c41578107021a10dc2f9406983fa052c049406781063de2032c0071c51016e0038d40806b009c062863c80670ff40b6403189aa1be41ea402f870215bc1ea40258aae1404264400d800e01042974007833a001a004c5d30011001e0338315000e3104230846b116221e409c877480170bc474480e30d4e16447fd400985e23fe2003c00700ce02240048067030a002c01a85e51f76148c18a8f1710fa04ec46b4009804a019c034806b0a1e3902003c06500d600941c983f300ce01fc017800d006601a4003880b07be00c412f87a3001202241a987f5100e0d346508db503f63732018c0310e3e019a018c02f00660c7c192821e800f0194035802507260fcc003807f015a016c0188033017202a46748cb505060a0467d831f19ed02e6054802502a20f7c4a6855100b6174c300857d000e019403f80ad006a02e444b826505e207947448e930d4e0e745c08fce81730c54033c0bd11de019c39486d7017a00c401a8c4108aa1184492901f0cfa2422033c0bd004a254402d8c5702a202f44ab85450b661e7a02dc0bd108a022402d8e40801301ac006808906aa019c0048319091a1c82044c07f001600340358319017e10ba02dc07f0fc6009441d88250152001c03280ad00d201ac28781850112097c07b882107e60f7c679402582a202f40338065006a01a403580e5098e016c2ad855d004a0a7c18c80f512ae1f7c49e88cd0c0207840e385771e422522012c15100b615742ad8035098e039401280bd00fe019c032800b00d201ac0d584e1061e0c5440a89570fbe24f446680b9129103d605e807f102a0c643f340e5817a0392012c0bd004a0396422872b062a3aea012c15100b6156c01a84c7005e00cc12280bd01ca009407a89570fb20c54176889a81eb02f40da82fb0f620c543ef40e5805e00cc12280bd06321f7c49d88cd03023abc3cf402582a2016c2ad8035098e00bc019824500fe002c03481ab09c2009443787e70f5a21744258863017318040f08577038d0096034807f001606ac2708035098e00bc019824502a2009440787d9126a250c0d08be4804b098c034807f001606ac2708035098e00bc01982450b1a02f430080250fbe1e8c0bd87c7062a06843198da1096a36ea012c06900fe002c0d58035098e02f40338065005e00cc0358025127a069440083150342223463f8da103f6038a012c03300d201fc00581ab0302368401d802f18f200d46d780311a32174c131806700ca00940048007015a041c6718dab1ab202e416083270226319c1428d8506d606f40ad8bd881c7079411740d183422bf205fc587091a0d4a05ec0d1017a02fc0b28902817f02f406888e9017e2324071894d01ca24d42a680f500fe203c0178033090206b43ec82450e060bac2da889a835b02f406888e9017e2324071894d01ea01fc407857b0c06078418381a98e7a401a07ac4a5094e24d40d98942817f034405e80e301ea253205ec0e3017a3c7418687d2817b157c05f80bd1e3a24c205fc4711e3a230a05ec54f094a02f40d481e10af6180c033806500d201ac05f87930f06186c42083830eca0bac18286ed0ede1a9c38240bf817a06a405f81ad0272070c41d8e6f1035070e30d867b112d06b648c861b105902fe23880bd03c215ec30181811f3e0be470583830cda387c05f41a980fe3c7440540e381a201fc0718151101d038e0a880e3006200d420c83250e15038e068856d0c0600bc01981a91192022449a84a50a86070c17581ad0fb20c240718569107e226c111870503ca3a0c35384630dda247c1c288e8835b03440d488c9011224d40e182470359070e0178033043e1f6412381c30cf620fc8188f888387) (ReplayFast.packedGroup 6 0x155c0c688510f761fc40f08b7f0e7a3afc10482ff0ef10136015802905820b64026882a834b0194350404781a2026c0238487034a21d442d85730bb22dfc39e873b1d2a135427481ad0bfe174c16c882e835b15cc2ec802b00521a2c73684d509d217fc16082d905a220ba0d2c875005a000c1a4834d11ee17a454686a107fa24b4170843f020e409c73e801d1dfa2e42026c5d305a1011e04d825b0c56011c3a98fa90a02155c428874903861d12023c09b04b6011c27481a50e21012639d9006808f18ac04d825b01a239540248865008e1f4473a88390ba6098c0158029200e1cec345828900970b042ff40478c56070c404834d0ae61764023804d0096009c01582b7200e1cf475f8e950402135412584f10dca1a12024ce550c56026c12d80d1031a155c428804881c70fdc240834d0bb2180480381ad1c321cec30986c71cae0a8c2194049890217640248ecb168a1f92024c481069a15cc2ec84a7008e0134025873d0e761afc74a86c709aa13c435686e70d861b4402481030f561f940f080a901c60f941ec404980920134223843084b7096c3a7862b11fa3ea40c685010aae214c3de88511fde1fca12dc5e9151a17ec37782c1059e18ac015802910ca20e42e9826305121a1c7018b4481a303442a683930966026c12d85d105661bc437986b90d1e21d4157829505c611841e88059060e2344169845d0ef90c1e2f48f2885c700ac01488f310ae2a34350882b05820b4214ac54d05661bc435c86e90dea026c013802d052a0e0416989bd0e220e9c22a845d09d20f742ff84a3066216ac3c84295909a153415986f101360a5435c82af0dd2380c013802d11aa23b42b982e306fe0eac22e877885c72a0c81642c3890a389a157c027005a0e0c22b83aa852b153415986e90dea1b5c2e8802b0636179414a884d0fe2224c34a88d51122238214ac71109d2390212dc54d02a200ac016887510da096c2ea883d05b22a342ff890109d212ec37486f5051f1c44473425b8a9a00b401584bf0de61a3c12d86e90dea17fc27484d7101a0c6c4aa86a1058618fa12dc02b00520b0416c82d11079034604d815101a2231c12d828f052a0c5c436429584b60c6c4aa9001129613ac2a182af0dd21bd431f85d90de61a3c70188030ae6180c2538b7f052a20f454682c392020d344734295869200ac01485d504c616e4144842905823e4c480428f82a2096c800894b063625542ec8543055e1ba470185732021096e4068295123a096c239828f12aa0b0c4a58543055e1ba470186a285870fa44068295123a096c14789550bb211cc765873d11ce200c48e8605005600b41c2849111022a343eb883d04ae17542d584e909790a3e24688e71202177c73c81a1063221b212dc80d052a247412d8955062a04ec44c425b901a1d54015828f12022a3441e85d51cba21b434a894b07d2096a147c28f10190a567e089551e322404147c70f0e7a3a5447381ad0e2206842748e5510d9034614782950a960acc37486f5013600b4001846b10ea0b8c16183e9094605d40b9824901061d3c3a2874901a21d32161c02d0006152c2e882b30dd211ac17186f30d1e1bd425982c30e8a202416685fb0bca18ac40942e380ea0d0420a841d0b8a16fc7458e1c858721d40158029058617fc16082d9059a1d1c3a482d184c60a22166c2e105be08bc13084a28587026c2748a9709ae17ec43285e50c5621ca14ac28f0fda152c15986e90dea380c04d88751092135c2748e41125a232c38788a8851f026c147831b119615cc2ec854b05661ba47018b7f090e228a147c31b0a960acc371872f0dd2026c800828f09d6253c1618917052a0b340da4295a0020a52161d0011e3223f4701900711c10a3e800831b0a960acc37486f50586253c14782d112463c6448389bd11d90a3e147879c85a3152c15986e30e5e06d422d879c858740042a582b30dc61cbc37486f50c560a540da82c3122e0b3622d879085873c6447e871111c10a563c882f705290ade17a829586262252147c2f705170c4c44f4151851605441478cdf12190a3e0a8846d1ca6394444581390f0d0546186847102a215342a787b482a30a2c1868027005a0a540a887590f823b1c35a86e31e3a3c3c15b4151852a0a2c014835105d60c2c18282c3051e20ac4428f1d04ca054448b428f805600b422c8e210dc60a3c09c8818858712cc78e82d0852b0a2c2388773115e0d44182813910ed0a2e1868471005211948118e511e1a3f6c30c861d0a521504175830511ba0a2c14a8877103e22d416688c0851700ac01487a50f8a1ebc2ea826505160a3a14ac02905a20b8c16182951086253c166893885c700a443f88f7104e0b3447e415189d60542168c0290f221db43b18787059b13ac1328150858715cc30184a700560a540f18e0b0ce219b437186df0702236c15bc28f10720abe015802d09d612ea14ac8191116225414784eb0dd21bd4388887a8137026c4a0829512261e2c232861d026a0c140f74295826e1e2a147c02b005a175425f409b813624fc31589470f1604d418a81ee81370b0c04d8295056e237c16682d112520a3c3e682af1f6d0b4e013802d077d0b461668751004e00ac2ab8501031a3a0416887cd100a090c0f08204852b0b0c35a82950d610ade16182e281370b0c15b82e3004e00ac04d87cd0412))))) (q (q (q (ReplayFast.packedGroup 6 0x165419e427f84fe04f409f8c4e84ff09fc68743858b1e16546e5433d867a3af21c1c14301290dfe7e189c086e705140a4814719350dc616c8296817702ec0b0815f198d0d5667881671ac50d3e6b5816719f502e6691859506e602e21a5c36506aa365219bc3370b220d3a091c1230b220d2a1b7c0ff06e20dba1b9c3730292343a1b9c14301710dc60b0815f0b2a331a1b7c595017503fe07f816102be32fa07fccd102ce351205dcd4d02ce336204ac0bb012902e669b813d1b3902c607f80b901610dae27f807886cb05040a1813f19350d7e3848452867b04f409f8c48865b0cb43ae40e981d2363a05dc13d027e3142046c33d017602321aec2ef05fa2aa21abd04116a604fc09e8b4e86ab052c6384351827a34aa141c5291975086e2918fea841f083c10d427f828a31ba014c27f005234ac1408db084ff00a413f827d1a3500a66d68d290506375a013c029005a009c626403d807200f2055c0c7015500f601e803b1abd0cde648858f1911048e693858f1a41047e1bd833700b213d41aa41138236047c0898d4e822b04540918d08869f1654654434b8b2a34ea1a0c5631c2d0b260e082c8867b02340aa8f60866b33540b38d488177051c0a58c46811b20cc0464097812e02ec0af81631995025e05d8096850b0f7419a82851bd90cd61d0839d193d0cc64ed84d712f90c160d08483069a0c12197c62b13850cb63b882f50f350c3624f849b026304c406e805a861712ac2b1853e860f14f4299848b20410c16054857d1d1a39a434b851f205108e611c88a085c71314756845e82f705ec08442d386fa0fca05dc1610175073e0e78966858f146432141fb803207ea15bc351061611c466f846d058e0adc78585ff082e0cb471884a3003e3cea07fc0ff02be02c2168c26504ce29e2163c46d1e290ade238835106160c1478e860919be3c24785801f056e11b42fd84170bce25fc07e42b7859e17d413c42b3856632bc0a48c52856705140a68d3e84f30cfc78480031d6907ee00b827883a3010c0e88078837b06f40fd42b188fe121c4eb42af88ee11ec4ea42a38bce143a14ac5e91cf50a3e519813712c107ee6d881fb192d0a2e0fd8c98851317945af425b8af22dfc80381870bba2ae2125ca9f04c629ea122ca7f04c62a8211ecaab04c62a22112c23d0e3614fa105c33f07ea1052104c3e91c110816102820b148d08161128a350412293c3e58205149a18ac52583130622283c51385dd048a290c52081c314921384552810a848b1014244824508a508161128a3508ca081211ace6b063908ce0ba81730492001c1f78976844b04d44b542098412082c11241ab816a02cc00c806f035508962458a46841308242c38a490636283c2bb81a10bca18a418a8a410a6228d405481e504ce39a4521813b091e291a105c13712d5082618c8a26840b0c1430e420183ae077414d41df84ca0332042c0851f01072e01c86af06c618ba0d8c5290a620ec40428f78835b179c2b241878ae633920bcc1cb02f1054610585a88133061c04c841481a30b6c722409b86f203641f9404d86f20fca023c5e5112100be1a68d068057026c0a8802b005e255418d85e5101a3ae42fb85fb107a13a416082cf040a21b2017c09b02a200ac01789010ae617640268e550bfe21b416082d9008e20f2026c02f120213a402685fb0bd621b42b982c30e7a3a54147404d8ae6176416082d9059e20f4436804784c6040c75982c2805f17a4546892d0bf620f427482c1059e21b4017873b168a239a017c2630bb23ac415380ff07fa1c72015c0d1008e06b404d804d1c8224e4015892d120d00ae2a28e5510e606c467085ff119600ac34686bf11da0d34241802e8363080413188131086068473a87dd056219bc380404d835a026c274804d1272236c0d888f701ee0aec48641b186361ffc5468319105e216c18a800b1115013602688ed0a1213a42a2809b0ad621d443985e1036208040ef871109aa241c1a486a1060e3804015892311961a3430f82ae83bf1bdc37e86891d3600ac3508907069a03dc2418923005e119c46541b190e623b4274809b0ad6163401688130b1606c405481a109ae08cc37f8243048e18dc3ee82350ac6077c0f2889f1c7a0c0c7768225098a3b94676402b805600a416082d91086174c144420184ce0a2a026c50709d2026c016800304020d64125804d06361fc42f28eb90bf60b041678294809b122c2f2831b09d23ae42fd82cf0582096c104871101ee1bdc42b86890099096e3f980f70ff1092e2748545062a0c642f2831b1d7217ec1608327093e128422a8cb104b6092c14ac84d040a208a12dc0290fca1f843f485d304c60bc4764424b815208241a6848319fd08264298827040b098c72f42018bca182c10441ad8136129c0168003035a182c18d85e51c8213a410085070a02238440480a9040a082618c848d080e19e4813420591c2026c013835911fa0d3424180f7122e122c6528ee519fd080646d892f1e36224447b80f7121906b63008027005600b449c8757129e14042ab818d10a208043ee88ed1026232c2a981e107023fb433686b1040a3ebc1d3404781a2011c46d81ad090a23442f486ef041106b604d80d1008e236c2b985d90e9a06b44518201041318ac47042018a023ff47d582c7041506b63a680270056154431588e10a02) (q (ReplayFast.packedGroup 6 0x4dc5a140b3800604bc146840c80f710442f486a1025e00f407984550a8a1a841608875151a08f41e6839b026a2a2201ec0030c1e29d470e402788c21244250401983961184001867d094210642df85f70b8a17ec0358113080221d40df82211dca009c1138237063602cc05a81ab00e200641a9842f007a084c00180b5011602cc05b88a114b63b94274831f0c4e01ec18584c3039e07fc1b18641088e38d41e942379fa6270a113c62b06fd0886192836e839710642df85fb027b0c9418f813d077906fe18f8236836f04841d6417182c610a204ccc65027e354a03ec51104fe0ad404c807c82430ad404c809681af121c24289d4815715b42bc89dc814b165450b4099821a3f2c087407d86de1442036c00300d5015e1bb86a0807715a404c40398bb612fa018c303050d00b608c81ca8047177c364400d824202aa001c5bd0bf60c9c2de85fb00060b841ee806d0b7a12ac25685f71e5613a40ee8a9707e20fa412f8057001a1e3c28987810ef61ddc2ef85c3069a0e0401840038b7a17ec03e80a505b23d3c001802d095a12c47a38023007621d44bd803901ae2f2c5dd84bb1779035e0368003005a05c45ec86610d9e39345ee81b717d900ee0df803a814b000c1b38369185502060eb829680b70ee406c8f5100b501b6036807d0b7a12ac25685f70bf63cac0ee812f152e0fc47b58e8b01f901b603685bd06c101b603684a080772f2c08c8ba2807300ec01c8ba480db14dc03685cb05d216f45af406d8b7a020403684930bee17ec235807d1e9e089c05280d71d161c92052c52d0a6e14942d48221206e0292113c291209240dc3924081810213941ab85bd0a4a17dc2fd81dd1cc20a441958227061d13967ae84e502962d4a291c345032914862ab855b1dd63cec2d5436386da0d8a15ec13f190508ee15e823b063904f62ca813c832f086c10f82831c7a065a03dc07b0a7d146e28d8cd302ce351a28dc16102be3302210c4710841110e2218d9e89bb05240a68c4a8283156c7ea413d827a050426e413d9b1604f468f44219ca2108228cc019003a409404f450580de01cc79f44ef865213ba27fc1eb0e250e161c28de50b2237121bbc295125a00cc1bb800c89fb19f408f803289f70c7c04644f183da2072277c32101190de61bc867c89ab0ff48058e48899f17a4385843e895f14ac42f4443827e32aa203c43f00b21052042c0d9010904562e6843e8227045408943d39c76361c0db8d82871314d41c4436588860f4c267434b895e326a0eac34b06ca053c20341138226075408c8d04877b13541a842f99a5a364a177c2f905de0ef21b1c36306d237aa1b5c4fd06d50d461a88d9089cb3d745e144df9a56051464b44dd828e342a26dc1d7032513560a081471a1d134e1fe900b1fad133e2218a8e899b379c2138d70896f34c40a28c9c895f0514697448f825a38721dec2f707790b7616e82fd05ee2952232c275032d10b625b848e85f30bbc2328a8685df0be417782fd147502f625780bd05fa286a1a1c5070685108e211842d1ad9132e09e8cb68993132423d8477163d13265928481166113162628143027e3232262cd8d029a31a2260cc930286053463544bf8bbe178c56744bd8bc6068a163c34d058d12ee0db8640896f0bf417f8a12878b0fa42ad83c4896b3e642ff409988d638441a28098895f2a7417c8a5289530bfc17e8a14891f2a4417c8a4488d313a4809446585de0bcc50c445985b617ea229c5e70bed11161218ff4884b37846ee84251ad10d0627a834109c9110e17e82f714f90fe625483f91d51030e2808025018617fa220c34d00610f0e2c182531edd0f062e886eb0c6212dc81d86168683188c1a043af814a027414583c1075e156c04383c2887b178c1338ea8886f160c1288fb4873f0e7c382421581ae08547b44435991e0514692442b8a5214c42d143898c1a14a429883891f7d10a60b48d4883ab04540898d10818707540c940698186071403441fd8a0a140c03c406983fa1924034441b8452006c7bf440d8bea173a1d0c16102be330a143c1ed050d02ae0e280aa848b0e841224407829a31b2145c0d9080e3e8a0ffc1ff1b660a2c6e34407903a0eea202c5f7080716fc20a42ed9382267c176897087db26fc50282f512dd0f962ed85dd13510f8650480bd12e50f4e1778aea879b2c1c54482f715390f26604899d140a0bc44df43c787fe105a0ffc3c7191607fc6d343c783fa07e463e43bf8b7e0afa1dec2ff14210ed617a82fb131d0b764c48a5714cd077e30381de85b70b7416d40d181a238c21d9cbcf027e2daa1d6c3ad1a2a051463943b1994e051469c43ad827a04fc62943a78b023ed2063cd031af903060608d8d018631c2060c0c7018232321d1c5290a6216a216dc2db00f10e86133826514e10e7e7078eca873b0e7466b81671a950e760b0815f19890b46172831c85930474164423d85a208f208dc5df1cf1045608d811485c7075c17141b18a7206c2018c57500610e6e2e98ec887333b0c81342af87320abc4eb848113c50e664f689f708ea27821c1c3830732053c0a08d128733051c1c1c3831a1a050c6974383829204f46ca4095812a0e0c0a68149188d0e5e62a816918e50e5609a813715ed0e2e16c8332870f0c9c38f433d861e0cca112c2250d81007e00f834686630cc44d3427f84fe) (ReplayFast.packedGroup 6 0x1cf44018e95053613a426b84b9161e3334586429b96122d1439e86bf015215e424385ab0b4a0f742bf83d7161e147c70a408b94b6022c05a42878bd20ff40fd415184be0542122c31b046108ee0f285df03420aaa118c24513020aec2d6820f90ea0c720c5c2d9031507761ab82ec83a73f4c4e1813715f103ce26480f2839f2c8c0e7847f164504f62a98551147d044e0548e590d7e302c2ca8230813312d4199408b811607fa035c46d00d6006404c84930e55026603580990031033621284230999026623584930636161c80d8cb10632074c2f788fb1cf60dd45ea405b803201ac75c805b07d60f9c032871e80b7124c39585e50c16406c720871f04e2016c27d406b80d6033404c846113e9026600c8099092611ac0894099803203340358461027a21d459984931582040c23580988397177c220418b84ae062a035c1cb003201ac24983f100ad073e24382868397118400c806b09260fbc1f881cb039e0fa40ee871b0722043c04b41dd87de0fc40e5825d00ca17fc2fd85a10b3616647538003044a0b9418e830f047640120e7c3ef07e2072c12e83e9039e116416d80e90b8216fc2ff829b053210642cc850105c60ce4107406b88d601aa0dbc62b133901ae03580190926044a035c46b00d6033423089f3024318ac4fb406b80320484066845508c221d403582d90c562c5c55f8b25152615443398b4480d7115423085fb0bce18ac58b8b31167a15442b9803d1c4a01ac39c85b1152504860668019092611845918875166a2b0c0818099824206dc084809880af24b435081dd00ad033609b80cd1412006416a83f107de06944ef84551f6627aa16ac46b026e03345048019092611540898a050ada27444f583f708ee176c6ef8c3e819b11ac06681370032124c089836305aa0fbc1f88449055e21d40bf8065063a3f7c2ff870b04b6160c1998f6f09d21ce417589cb0db20f0419589d901ee279216ac62b1cfd033609b801909261154066812b08920f7415782d507de0fc443a806b02fe019412d85ff0e723a9c280863105d6272c18542d593a627844f688930dba1afc6058ae6819b04ac22482af019a18ac43a89e913ba0f947d340cd90ea01ac066411390ea044a001c0031df5021600180848573000c24742ad80060eba145c0030515089600182248147000c051420f8006083a0bdc00302f506c600181b08367000c0d9429580063cc2146c003204d07c600181f08513000c71b427f80063c7a138c0031c3908f600185f2846f000c138420d80060eea075c00301d507fe001853e83f7000c2e741d3821a025a0e7c2db0bfe04cc00341cb8432213a095c00307fa183c350829502560e62089c295125a39f427e407b85aa0b5c12f406b85b217fc7c78301071603ec126401988d60062013c9730b5e268200cc07b0226000c03d871f0c160064250806b0bca136472081cb081e104c01381cf0aaa0ab405f8278839f1c7c2f28eb910ea0c6c0fd80b50442073a0e5c31500f707fc00c8027094211840e9825d046e072c03d8a048397097431581ca83ff07fc25040cd8d5227b450489d313ee26cc4d085e307ee32042e982630db63f1c0668a03159a27f205dc36d088e1b3415c4027804e02ec089c48d094102ee0138019041a000c209860b0c42179438f887505123ae418d84d91e5e07ec08980b5044202ec1e4862d063e1d0c11e82f8841b0c5401341d388c2103c1064027804e1282010c01b00420e340e940278032009c230840f04ba08360d5849083ff00640ff840f0c1e06aa03ec2530a423a02013c019004e01f4230839480fb01f4250413d926e0a3203ec0030a22183c20784131d8606ac03e813d064213bc0e68fbd041a0ba20d5c0030bd21a84496806b023e10fa079cb4108f22ce2013c4a1004e03ca05fc2d9017e17fa079c1ab0c5603ca0d5c46104fd02fe74582d90392170418482e30535009e0138018816f0c0455a402788c212842888137004e18ac58c402788260cfc22a8f8f004e1cc430f80bf0c562ca2013c54508aa16cc3158a948033009c250848b06a200644fa813b062a270200cc351004e0064250848b08aa02dc4e481ab0dc23a6418c901d134a258c7168315136902de1a880270032115405b4245827625e205bc5510942122c23984c7016e0fd472084e902fe3c6c43a8315203a3ae418d835706161cc43948e950dae0cc45f9832b13c626ac12283051301008e2db802286a3009c1448018816f02dc20c42898006128438f860b00da1794310858d062a40741448eb905c20bbc70e862d05f20d44089823d0e850d9e25381a103c22bd21b1c13b13850d5e1da896105e225721a9c7291c06096e12d818713b50cae4f389f111262732185c1b50c2e174c4cc42b59cb63892146cb3b08f22d0a143c485163909fe09b8fd315f108f6367865e804f006412e80270bd217dc2fd83fd044f02cc33e41ff88c21242099c0fb026506ae24689c5203e271a00cc0190355073e4e789e908c227cc23c8a051d1612844ce85110ba60f2432d41ab835612840e5c46113e6144473f41bf90ea26ba0d5c4a101e71184288803d826e2a6a00cc019082200f405bc60b0bca3904059871e807b00642088461094200f4248892d0bd21a84059807b8c1e089c11b403d8032118401384110bd21a84097803d00f618ac1ca407b80f6))) (q (ReplayFast.packedGroup 6 0xc402280610bd2133c21f83f500be254c47280891c32246a02fc03f002a0104009800f0162124c1104011801e00fc00a804108da02c2007c00f00a6020c030400f88aa11c400a806900be0174008800f013e025478780fc80a7004c2458052802b004c24a8031002a018c03f8093091612241ff890b11fe108414240938026094c03f8013091a23d418a8013091a04ec441407f8026125402f8011002a01fc1e383d101fa010c74582d90b8217fc22f832306e101fe20f80130922014e18a805280c300c447f82851215004e01f8041012e0174034807f00c2003c009809f008a00fc0208323019a052c6328167188901fe03080630062017400983f3008a010421d803f115a234c47f807f07be059c6804061808a010421d8f6d00c1004e02280410876339c009806180c211e424188d880c3234c23e88f48027339c009805380d204dc09a8888808700c402f801100c2018c07e8e8b16360b642018ee90bfd004e034805f008200fc0088097002601842378053008611ac15980fd080607d429182b080a701a402f8041007e025c01880110026018474580fd00860acc24c832906460ec421a84b7032e0292021c05d00be01840318f6909e20c0c1748327039900c6021805d021601a402f800f013a027c049803100c2004c09e80bf098e0654158819b002203f424a8053064612da029c11500b2014c47884831215024e085813d022a1264049820e833701a417f82fd0f5104f60cd8069026e003c08a805900ba042c43a8243013a027c47a89271166216409e823b092e0784103419b813a017c008801500c6066a121c09d008601a402f8011002a018c22a845d08b622cc0cdc3c707a203f47838346821704540218069007e0104085809d119e11740588461026e249a085c2430e9601a4021803f0082090c23080b108ba025c2448449054a01140cd88a7069a042c14a4243807e010404b811500b2124211dc115047600c418e420780d204dc3e141e18bba11cc0f0809300d204dc3fe41e180d2024402182ff0aa2117402f805d00c2018c76581e10e7a1ce475f8631040e06d409b82430ace243a14ac9150e9622fa08ac31b0632003c034805d0b02139c395848b052a0b5479c809f0c4a010c30882bf0926407409b8114857f01a45af81d4852b1cac312836083ff16040ff4043852a39bc14a82bf062221c41898811062a256401888eb1ea2095c0788b450e7a3a54021894509ae13a47fe4043808607d41e742bf8fb60a541898811008a042c18a8311128a25644388fef11d50a5678e8069026a2272142c62b120908ee0f582510b061a4209ec045008212146be8df5084e37e208ac921122a1f0c46c88b3027a21643fe860106cd010e022804309e6138a044c0430082175c2ee85db10d623fc16782bf008a01042e0811480fb0bbc6e8406980d20adc3cd406980d21e8403e862b0f2d01f603e88750ed501f6022807d0ef601a43d084870082042c02c878f01121e0203ec045065a08ec3c2807d09121e0203ec29508e601a43d08497092a1dec1a6857300ba01140078015013a027c3bb838106c63a6c1ea83db050a02a403e876086c71bf439f8711168a13a472a876a84770d8c224823a865b042c3c74295865a0a543c7432d854a0cb41b1c0590f010cb61a6877a854b011401f804107390a56022810a8477107c248806986c6184418c876b063608c416a83150ee2139c3c781a10f2e1604305805d0086010478d8f390f020a5411d8103065a31646ae806905490d8e18a87710bca139c3c7805f00ba0184031831906363a2c3b5823100161d921abc48708fa2d0a177ccf50796374a152c267054a0bbc72f43518ade0e041ef83d686631254035432b88760ff42f88dfe86430ff4203430b9ae2057c6cb42f98b0e134a177c4e908890ac6180826b06e1049e20b841d1f16049c385426f825239f4137810685270ac44fb847d13c109661be81d080ff01fc665422784c61a6210ac17502e601e2104c5a1094505061f8825880b324b479a85e9013a09742fd83fd018601640d5803281870ff42f48226813b08541f480c30bd2027425084a308c6124204ec2330282035410a80c30b7e17a41f4800f013a3edc2988a3709221cd2061c20907fa030a104c46b07d2126c10a874b0921030e0a080c304ba17ec0598f3282830fa423583c507460b541f4846b09360504104825381061242104c233041108562c082d51e71006600c84a2818708241198ffd07d210ac23583c50022017c06185f71de217042ff80fd1dee0dc2061c05f00c2018c10a40bf8026005403183470a02009406185ff052602fa04cc2330666094c04c42ed891a127a0eec2ef03b90b9624682d685c7122c16b409980d6026425142d780d6127a16ac3250e3d0b4e0af8167199d03ae0758f12855701ac24e423d892a016a087c23d021d0a6e2f48aba8273181c732411382260adc589411383362c542f28e8b05362b5c0cd8b1515160bc4132813916221514584831b14d2079475b80090d4e11540898b0b2056122c298849f093611340ba82d31f1504e60cd8b1505362b5c0238b0b0272271a14dc19b062a2c520cdc87503362b5c09a89c683370a6c51e819b062629a20cdcaad0c562c4458481e11fde1bec587819b09c10a6e3158b11155a095c2ae80f1062605f45848a69168a) (q (ReplayFast.packedGroup 6 0x9c403841d38b02074c4cb820913220a24231830684130adc4cf85510c020c644c681d3132e22442f6831b062a266c118898f094e06840f28af51325074e18a813b131d07264e88033140902fe0b98175065202fc2d5416f874e1242039c5fb00e601d415180f4828705bc0a180b0836704d457841a99b7a37141168cfa834f0b6409f81a701060cca0d3c301033608ac11a419b81061c7c0c1c2df05c201740f9404d8c160132093c607087901c60388126817b02f41f040e781ce0fb209fc329064a01ac10485fe821b268c4c682f11361041640e82ac81ff13741a5401b83a6006c1ca40f78a0e17fa073c0e705ee0bcc52840e794720bfc58140d388d60d146ab85610ebe017a060c0d10bfd02be083810d081203bc0d94057891a015a01ec001171600b40b08bce805b16ec1b0401b8c5600f2000cee501fe075418f80ff0982128c07f8239098a071406080f7076605ec0c1811701ce034c65880af045608fc00d819b0542110c000813f08363e4420f84d1020a19740d34001805a1abc0008668827f366409f8ca281ff03dc07f8323035205ec1938ecd0636072419581cf195e052c6f441c98d4212420d4cb6b029630420d2c135051d066e15e8d888307318c09f8d5082ef318c0a58d6e81ff033c384815281ef0254191834b06e6052c62840df837605dc13e81830cca0b12059c4c315fd015e2f78e7a809b3ae42f282b88093179c27b85f88073121c24189ec806702cc0e4803300720864007846100d60a4c617887502e605d44d9828d00ae35e408189ec80730e4c2c68039093e126c0ba8224807302cc0198213070207241c9858d08e6012430683c707a212240bd862313da21d402389b30072280c0818441069a35d42c88497009a034c06f80fe80930e4c24883fd1bfe06ac30781d280670adc109838103920124315803308f603b44fa40338ade397407689b113ea389c2f4873d0e721afc36c83d50692145c0198e7d15a1012615b80f70c5627ac109819b0bb6180c1c085470092280416381a8809321d44d889eb13ea0fdc2ed86030bce2c6c2fb899f09ea27ec0d180488337176c30183810a8e21d44d88b450e7a0b1c50080478bce2c6c02340f78426120411040b3856e084c1c081c9072602cc75c85e50bee13a42fd860b057627d410581a513d603dc50082e104e2066a105c2bb13ea17942fb84e90c16003c075858705f228044f585df08ea1102019c455001e407c01989ea833717942fb84f50b0e003c08440b38bca182c1c985fb0bee066c1fe80b30cfa06ac27e419b8bca17dc2fd819b04260724239823b06a21af435d8e6d0db21acc23985e50bee13a42fd860b07020e4c245800f0416278c3888eb905c227c413884f50211082e22b83a50416112a11dc0a90489008e182810309060d3401142339bfe205c28b422587e601341be8404842704e4109862b13c2161c39683150632276c11889b7044a269a109c4730c562784245848d1d72275c4ea89930ba6196c178823283930f7c10989e1171e0f7c10989e1039208ce18a89b683930f7c10989e1063608c418c89a70b0e276c0e4822580163ae44c942138c5607261ef8139856e277a023c60d0bf611841708271078d010e16c85fb163611ac0e485ff1dfe100c07d821303ae010a012c22513d200944f689b9008e04ec4f14025844227a44dc8f1d13d60274089855113aa0e042bc823313ca01fc1e18fa9098e00942808967046226a4311852705ea138c09c84a713cd08ce11089e91e3a12cc04e808300d608cc20583d11e760062119c08300d61884248849e844b0894117c2b713d508964dc862b13da04ec15d89e284430adc31589ea8433126403541ad84a207ac7f441818e4e16ba087c10f1cfa3bc2084c4171e161072061c1090302105a053c20f14be086453180a71e36298472084e909ee03dc0f740a78c16390438f80a707fa12340618fd70b0e205a053ce4109d208645318a61014e297423580f703b207ba053c21914c6298423a8a65056e299c72084e90e3e320422b86dd0d7e3a541a88711014e07bc0d680411dae01ac0584219891618e43958a650bca3c5c2c3853104321c2c0cd8f8a8433298452f81ef069a120c173844d14ba01ac1ef802109320d6c6f8421584220832103d01b094507f6069822483e701ac25141e1815215dc242834d0e220f641ed84e907ba147c71985aa83b711cc2b841d98bce06b403c85fa834b0ff435080b315a1066e044832700d5003e0078330824f003c0934099801e02620cbc00f0555065600782d68033003c00c418d801e08520b6c00f0479054600782e2827b003c172407b801e01ea010c00f004104c6007815080d7003c035405b801e016a08ac00f0349042e007845881c3003c09840d1801e0daa01dc00f007502fe00781fc814b003c0684097801e0b6a049c00f04310226007830c8107003c119407f801e063203cc00f059901a600780e0800f003c0034065801e05b2031c00f04e5018600781f280bf003c130405d801e097a029c00f0499011600782488087003c7434041801e08ba01fc00f03b500c600781d8802b003c7224013801e01e2008c065001f003c20f80530026124400a803100ba018c008845509460fcc02183c68023005401f804108c202c2007c015007e010400780b108c2014c020800f0022) (ReplayFast.packedGroup 6 0x2a7a02bc9b501d6015c57181e102260bac17f82fd146229ec057829f201a38bc0ad81a7014d044e02b8ae315aa15e40c28adf03f61ca402c8e030586044a0fdc0eb03de2b5402b8ae303c201640018113036a070c56d83c3014d061602b8ae30c560782075c05715c607840bf80af8c562b7a011c1a10aee008a02bc05703362b7a02bc1e105762b6402b8eb907ee044c43a8e41015e179430583f503f613d424680eb09a902be2f2860b07ea02bc496827901d61062057c11307ee0aec56c40578c0221d454f862b15c60c6c7208eb90e3e029c2748a7b04960b041708e5f015e07bc02b84f502262b6c2f18103030a1a4a0acc5e902b1098679284a2816305ec058417182e20c2a088c2b70221097e15b904c80370adc00d4253856e0e520e4c2b7039105b615b816c83bb0adc0ee405b856e016a05ec2b70179094615b82dc849b0adc1b24249856e10b2073c2b701cd090e15b8fc284830adc354423f856e27d211ec2b712e108ee15b89b084730adc4e04237856e280211ac2b71409089615b8a9884470adc59b4221856e2caa109c2b714d9082e15b8b4a84070adc58141ff856e2cfa0f8c2b7168d07b615b830e83c30adc5704163856e27ea0afc39702c6057c63241d38bde0d8201cc03901ae27820e5c11f032906ee0a68c54807b336c01e80b102f6132a0d7c14d187906b600080b0823f0adc0b685e915a237fc43a86a10bee39f470d851700f2047a04cc2b7013228b44af845d08b6287c3a58a2481330adc51681ad145e02643158a2a813306b451780990af2288204cc2b7035e06b45178a2d00b2288c1e1802f036e0fbc1f8801101320bac15a81b4836f0adc0e541af835a06bc0418059092206520d9c2eb036906be0458a0d035a28bc51185db090a3b2c39e8e951cb21afc51081e102fe28a20d6c315143a0aec09d8a24832f07ac1208e2f0446141428c81ae82a32784501834d13d904367708084819b03344d1813b13550336066841f1d720adc0868020819b107c75c82b7019a29dc1ae8020819b107c75c80cd14de0bdc01040cd883e0bf4010c15109160c8c767858700420d6c066415982b20c820c1c2190b5101ce0978072823317ec2ff8f23080504461ab8b2708fe2cba062c281008902ee1a185090319029615b8a0880cf3bcc1ac83ef0b550066236821900ce0e1c00c4067843211b400c806700fb0c9c350406788da086400c806710ea3b3a033c46d04320064434800f08c211ac05d817501a201f403380a48177044409682af1a4a374c6ea80bb1ac902960158875064e0abc0288dd31baa35946e18c8f06da04640628641014a07047178da880fb08640078461055e3bcc6ea8d651ba201f421c40dd827627ca061c461007d026e1db809a812f033c1af408b89121834230808b0655004e1be80dd0025024e2a589f8812305a40b58cc8811f33e40b38d66811705ec56880c280ef01dc71782cb0126140c727407789f213cc04b8e4e80ab04dc0d9402f805e2adc03b8059158d00be03b8ac700aa2b2c017808f157900be03b8ac700aa2b2c2c0860b083e122c816858706362acc294833b158a2964045802e80ef01dc565809105762af2048c0771596023e09d8315154501de31582b71591015602c8ab70bb6121404e8aaf0006015455e83f7187e18d439f8ecb14b226b418981351545015602c809d155e015456480771566157404e8aaf135a117402c8ab70c1a154480380910e72023c3188afb14e6069c52c858304fe10dc12881ad0e36401469a8e2e81230e042ae90070e7a187c72c86bf1d2a0ea41ee84371e6e29640f08ac480ef26b422e8551156e08140488ab3200e0e0439e861f07560cfc23083d080df01dc03782010103004c034808082b30ff456882371cf904ce00a85fa824700542ff410999e2165467d40e982460cdc0ac838480bb017419380da80bb01740cb40db83da0734174405d81b601742ff40db843e07b47f38f2703ae0df428785e7032a03842fd40a5838a06ec6dc405d864e065200fc60b03fd005604181828007020c001845504ba027425183f107de007c2ab86ef1ece0054778401f812e04240978271014a007c201400388aa3f6c12e809d00b217ec2ff85eb1de2100c285850d0a0203a419c80db036e01742cd812d0266000c13f81f10679000e2fd85eb08aa3bc42ff850d036e0174096850b013a1404201833904ba000c06d871f05a20cca0dbc4551fb6072a06dc4550bf63bc42ff8fdb0b42006406d812d000d04866b585951ac5038e3a5809d13e611c44fa812108e227d404e89f312d211ac2f285fb0bee13a42f2860b06363ae41708231008a09c417d841d04060d144f74045836e011404e8990808b0adc4cf8993008a265c0e989a10066267443a805902fe26344ca80e3133508264c98045132e074c4d08e53133e082c315899d041201647d389948417394c4cf8045132e074c4d08457132218ac04e899c8413074c4d085dd062226320dbc99d03a6268431581b68397020c00c41b7856e267a07ac08300d50116022899f01ea26440198f1d133903d60228471133d0116022899500b206da022c1b7013a264c0db8991070211840e989a1090218440418047078e00644cd83dd07de0fc40e5804509d203d20dbc1d3036e26820e9c60b03a6267401989910bca11ac2fd82e100f2)))) (q (q (ReplayFast.packedGroup 6 0xa7c087874b1ee2030c189831f064614a4298838f0606067405a802301460084058851b02860a840dd4005800a0aec0574005811600140458043015a030408185e301662ba45a2873d0e763a5475886c7018e0a9c16085fb0bfe179c23440c78bc616dc542843316363fc2059c08b0165030604580bb95de02ce09a800a815f3a7c05782c1015a3b045a0808b01e617ec2ff85e709d22cf40c3873d1d2a135c05940af815a3b045a0808b01e62cc408185e3015e2cf40c3873b1d620aa40d080b3862629aa057c5e7015a3b045a0808b1662040c2f18b25168a1cec75882a704c63a2c549408b811627cc35083270395022e056829f011502b643a8100800b2ce458281350009027602983328123014c1c5403b82ea05cc09b8209038e0c9c7c782b1060207d42ff808104ea141c57f403180620d14235841c806300ec7088ce103ae00c40c9801d00620d1423584031e2500c62358345083a38440c480f901f600c4069406f80de004a030c0ad00c2022c188809c80c3027403083110e45018614f80610122082a030c0af00c2027604e8202815f088c11282630206178c1108b450e7a1cec74a8eb1054e0b042fd85e70bfe38140f84061815a0c0403040ad846a04dc0ff4061807e1444030409d826a08d2048c09d0bda024204ec09d03fe122c78b85870b12056a04ec3150276080a048c31b02b501de1178103047501a61f781f280a704fc192832900d617ec0f985ff0bce100c029897f068a081a02ec32300c10136191800102f63b94034805d043605c47b684991f6e013400d406982e2020c0b883271eda0134067812d0122256c0e685ff052e020407b8aff04ea006a000c001093e0864250800180d23b94194814b000202741938076813b05a46474077813a01dc0b48c94813b05a46564077893201dc0b48ca68003053c0004091802e3f92044cfb1015901a60bd8ee500d2052c19482eb18b631840a781770932317c03b832718b901de1b681c51fca005c4ad827b0a2901a60bd8ee500d231540ab806b18c501a60bd815502ba01ac6a8406782823582031c0ff056602f4242824880873dcc5964039831a0652017c05b093d0096235846719c2124405d849e80430b4c6a18161197900661d0833480232b446ff83fd06f601a404484a307d606aa006c5ab016616a2005c0050049002604880c6800b21d4002800b0012020c503841f00720ca44d98ecf020600340078219003216546bc400d800a002c0048083140e00cc4e989e1014a151419380210076076405789fd14061c442e8802e8013002c00280a5004207dc20f804f00d6010c12b817f000601fc0db809d031605440338d991b9e272c1f783f1008a0024008800d1bb1010e0058005014a01ac0108a070a8a278401989d303e600ec0ec83eb07ce27f450180110ba226f4017cedf0231001602188750bb60084027860700c6011413280770c56399c2e989af0f221e544ee802f0902401c28e81e903ce1cf439d81271d2a3ac436383f907f60fdc00289f30daa011c4ff81030e220d341538f9b086101de2ed841f046a072409c90070e7a1cec74a8077046e0d040b181df07ee011c11f4077937a00ec0b14063808602ac010830905b2018c118824f03220e2c0b981751c4a030439e8e9500ee08d409c8237137a058a03bc0210612010c16c80ab00c608c4712873b0d8e3ac439e8e95049e0e2c0ba8173018212140c8827b10ea176c027862b135e27744ff89f904ce040c6cd8711069a0a9c0cf84ed0a2a10c2031c00b10ea4152021c485009e008412b855d10ea176c021804500c60bac1cf82310b06400421b818304ba04cc0bf81fd0b7e065c20b40638042157443a800b063a214421b807701ca05cc7534043804221d40058309063a160c072817300c5008643a804f0042002c4d9826712e6078c12f8e8f0d4e1a9474a8eb10bc6099c081813b054e27dc16080470bfe27847028a028043013c01080430c5627744b780e703c600bc0df40438042013c11e81390392078c43a823b005e0bac0ee82d908d617ec0218345080500be5808e908043107c0278133010604fc43a8003036e179c1f783f100220ccc17581ed034e08c41e180d704b61ce47068631004208f4781823a804306d40178e2d0409002e00583190199002e027829f01ba002c20f8eb9008a0bc4010400b809e0c6c11881e5012603742f28eb9008a3a24005813b0d4e27c42c2858703b6275a06ec31b009e08c4121848b0b0e044a049c24503360c64027822b083e0374080848b0b0e008a03cc5450125013e02789c30336013c4e1818500d626fc01980570e3e07cc1f38078809f061402781f3002a0b7c17089bf00be00cc4da404f83f608e40e181b3009d070e2f381ef0e623a540e941b3800626dc0fd85eb1346078401285e703de070c1188185047204fc1e18333036626ea0fdc1fb136a00cc09989be83f708e404e804e83d717ec130807883c308e402c89bf030a01ac176832e83a726dc2fd85ff0bd213a43888024830b06141c389c2830b08e4041804e828308b466540778aba095c0f585831a3a403c579814100ee3f82011c9dd13fe27a4011823082b7056c111413d83a604f20adc1010426088401181f0822708dc011813881d71c4450140af93fa02bc2758a02815f13a422940a7834e2b9a02bc05710ea) (q (ReplayFast.packedGroup 6 0x741898311062a01740ba8173000205a40b5802b1562005c7bb8293022204dc25480068043002410c8195065200040b4816b005a05ec010802b998e165465f4021805a05ec0ca8323062a017419481750002015c0268ed5055d00260ca832706520074189832302ea05cc000816902d600b4010817b0012015c2e0826b04e100860ca8327065200741898323062a01740ba800102d205ac05b802100123b9402b8ed500c60aba004ccc3197e002430a814f01f500860ca849b062205d47678379022900060168195000200841888ecf156203bc1434021805a00040bd8195000a006e1918269006d00060ca8323000235c40b38cfd00270654191832702ea020c38581cd00ca015c00d4001832a0c8c193832902ea05cc0288061000200840478083039a17fc2ca80d10056004c6bc821900de0964004800500ce053c5734013824a059c035801304b2075c677807d19d501ae0e2812502ce34041b680cb1d8a040c1f14001832a0c8c19381750002052c0324001805a3b940ca8323064e05d40008065839a015c0364001828e00046294061832a0ca46ea817502e600b404185910b2a37ec6fb80e106fa074410c80131bb607346df8df903ae36dc030817b040234f40a480c480c30ca46ea8d7b0646045c15080611bcd015e1898088805b00b40ca4037864e0c8c137402f9d7200ba01ac30906060012018c309013a01ec0f9402f862a0012014c0030b5d007618180da800f03a408484db01a200dc82180070b2a347c6428dc71b82369408e836d038200d416440079b8a06a401481bd141500160038005005e01b2002c01d000e01b400281ed0422087402b80310c1a02a2018c007003a00140f68211043a01b402b8031010a016e298803880630074772800503da085c036811f006201b40b6800503da007410b800701723d1c1b740578c16189c04281f2803b01b4003801d007b01ac04a401d800e3d1c01e806d003a050c0d68055835e059c0dd401d80da001c01e8f47035a00740a6815e807b001c02d806c803b001c036800f012a0074114871b002e38c438f803982a602a200ec00703e5006606e831c800b01b4002800700b50016003800500da07541c18f471dca0062003c329003a05ac0028323003a00e402a806d02d2330c7a38129196612640a28109188601c406a8006803b015400e800506460ca424c8dc91bc6165407a4039807a007419385ff00f2022c01c403d80da0c9c02a89111dca0074002849906520c8c026803c80373b3404b872d0035015600e83270e16113c0368083064e1c7c00d401d86460072018c0cf02a6039a00ec06d023e125c19380050136182c2458627065205d418c831b1d9e3b3400e8065017e01c401880d3033204d409b8055034a29fc06480568137083c002806d023e05b424b8327065205d418b8ecf01061c2c00e870908a2006a01ec4df0b2a06e200ec3550b2a0d3a002c06d05d6077400e8005064e00f4032c0a300a605cc059849702da047c05d80650a6202ac34080e71f1a114418e81790b9a0efa01ec03d00d900160368005007b3db404d400580da0bac0ee801d01e202a4051800f0706027409780c1000a054c29880de803b01b400e803d013502a608f8490803b0e1c0368329064e0774175870b003a03fc51b801a813704d409b825305fa29fa00ec06d064e1c2c00e844f003500760368175064e05b438585ff003a052c00d814f028e31441c48a36803b05cc0ba832903ba0bac07e841510ea007400b8f5b063a13fc10f407d8542018201ecf6d05d601b401e800f03a900f60ee806d049a00f40548251049e3b947b682eb00da05b41c18f4706de0ffc04d8414807b3b947b6806d02da053c01e406d80da0162027c07d0486013a07fc1b1050501f6076800a80db01b403e800a80db002c2f4813d006603fc315806d01c903fe03689d280b3016400540fb8462091c11e40f78706025410a821d021901a616c8301056203dc04e818f03190046307812b0d4224b40078327002101261608048800b01a4002400d801a0012053c0a70009011e02380048137163404d40738b1a01ca07cc183000903d607a80048007000c0024015802a001200fc01f000903ce0918004806300c400240f183360012073c16f000902fe05f800480930124002401b8b1a006a072c58d0391016602c800480f701ec00240df8262001206ec4370009035e257800481a7041400240cf87460012041c083000901fe03f8004819b03c40024007800e0012032c0650009031e80080048183095400240bb81ca001205acccd000902ce72380048163140400240af89ee0012056c583000902ae2c080048147157400240938ab60012045c50d000901e6285800480eb0fa400240718b560012010cd6502ce33d2002c005062a00140388021012501c605d813d000901b623581ea80c307e406f405f80ea01c2023c0531a69010e31081ce8063160479c4027804e0292002c0050042281a002c87500420404002847f006202ac713403180c20084002847f0e721b640218031139e320409d89e9009e1a842f4812b0536183c036800f0465010e39c86d90e7a200c0308021000a11fc4fc80790ba2008c4e78c81027627a4027812b001e0562011c46b02320c9c17082df00be07ca010c137000b02bc002804708c20f1c306808b015a) (ReplayFast.packedGroup 5 0x2c02985330a7614ac00180f9002a035a001c00302da0002001c8751cfa002c00181ad0652000400580f1035a125c067803880170004007800b03e6004420b805f00821c2a008c001001607cc007812d001205d419385fb000a07342ff840306f60c8c040400b8016125c000400b8432065400980050c1e0c540088383002a14c4054800b08a1005604a80f7051500460098005062a183c0ca801101b213c402d820d0516021404f8563002e01cc07e401190ea086473e81ad002600141898cb10021004e0178875002639f400a4013832a08641c180130129005600a8091032a004e01a8012802b065410c81d505221c2c0548219035a114438d8010802708640508fa301b20f9c0858fa5015100460a1805480170c7c385400986460c54061800701520002003c00b0026029400a8163001208bc2ed806d002208f400380a710ea011411d807704c604e4803873d0e76200c7588e97054e13a40254015800e02c40794013800e03c2008c00b009e001c01a80cd00fe029c04182751e220272005c0010016004431080090921002e009800900160044003800108e6029c43a8015008a17fc01480af06a5004e009800912ce002c00380a710ea005402280990bfe040c18984e9015e08c4113896c8027002400580350185004600380f1000e016405380450006004c501801109d202c404589fd030225cc01a84650199004e003800310ea26cc02c80a7008a098c0298047016a028c4fe897300920592008c00700b22b9c43a89b3034200444fb89e1023624b44f64011802203b4003800313da001c00580a7007e00d40138731002a3a544f085ff09d202bc0754011801e0002003c0090016001c061800900160c540038033002618ac4e984490021004e004800b000e112407280c3002300d407140078012002c003823f0022011401d830101210046004800b062a001c052856d045e0c4411d82c30e763ac411f83f70482098c25e8163159a08dc5a48ae6800f00240058315062218ac4d98007008a098c2e989ed13ee0fdc120801113fa00944e988930db63f1c5668a02802300240058315062218ac4d982630ba627b42f183f70a8a12940d186450db61ba4449802313a5001e315800900160c4418a831300d20ac411889fd02fa2c6c2e880068013004403640079366280c34a89fc80030654041802d032a001c002800102f6006a000c19506460c9c0038005065205cc000816902d6004c2ff81cd00de00aa003c315032a0174194817502e600040b4832706460c4400e80090432008405b800700ae09dc08381211daa010c05e4007832a0c9c01080b70012086419182750652))) (q (ReplayFast.packedGroup 2 0x1d47d14011800600f2006c003002602340008011002a39dc005887500a60c9c14c829d04da005c18e80ad092e003200bc00b01e1004e00880151cee002c0098ed11eee024c043801f001621d4063831c802700040018012802b000c00280010012004e00783828023004400580530a6614ac05980008023) (q (ReplayFast.packedGroup 1 0xc006800b00620004006800303ea002c0788875092e0062001c00d00060004007801100120012008c035070500360088323001900460f980110016) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22512 : (runProg 6 (evenMask 217) (s22512,get4 s22512 0) p22512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h103 h106 h108 h112 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22512 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4230,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1097,(R Z4896 u78 78),Z1097,Z1097⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6496,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z4386,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1302,Z5334,Z1302,Z1302⟩,⟨Z2418,Z6810,Z2418,Z2418⟩,Z3548⟩,⟨⟨(R u15 Z500 15),Z4613,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1527 96),Z5580,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u124 Z2703 124),Z7024,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3795⟩,⟨⟨Z882,(R Z4776 u78 78),Z882,Z882⟩,⟨(R u53 Z1874 53),Z6069,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),Z7398,(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z5091 u103 103),Z1124,Z1124⟩,⟨Z2193,Z6630,Z2193,Z2193⟩,Z3211⟩,⟨⟨Z277,Z4418,Z277,Z277⟩,⟨Z1349,Z5423,Z1349,Z1349⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z6863,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,Z3589⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5723 u103 103),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u53 Z2736 53),Z7112,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3854⟩,⟨⟨Z935,(R Z4798 u78 78),Z935,Z935⟩,⟨Z1939,Z6162,Z1939,Z1939⟩,⟨Z2904,Z7491,Z2904,Z2904⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4308,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,(R Z5142 u103 103),Z1178,Z1178⟩,⟨(R Z2240 u108 108),Z6718,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3355⟩,⟨⟨(R u4 Z345 4),Z4497,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1394,Z5486,Z1394,Z1394⟩,⟨Z2598,Z6906,Z2598,Z2598⟩,Z3686⟩,⟨⟨(R u13 Z655 13),Z4701,(R u13 Z655 13),(R u13 Z655 13)⟩,⟨(R u106 Z1749 106),Z5834,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2753,Z7188,Z2753,Z2753⟩,Z3886⟩,⟨⟨(R u4 Z984 4),(R Z4824 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1970,Z6306,Z1970,Z1970⟩,⟨(R u121 Z2938 121),Z7633,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4157⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4349,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,Z5226,Z1235,Z1235⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z6759 u108 108),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3471⟩,⟨⟨Z387,(R Z4537 u103 103),Z387,Z387⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5530,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2661,Z6948,Z2661,Z2661⟩,Z3741⟩,⟨⟨(R u15 (R u13 Z707 13) 15),(R Z4754 u78 78),(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨(R u4 Z1825 4),Z5998,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),Z7224,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u53 Z1027 53),(R (R Z4858 u78 78) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2052 u48 48),Z6394,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3014 57),Z7751,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4237,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R Z4903 u78 78),Z1101,Z1101⟩,⟨(R u121 Z2125 121),Z6544,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z213 65),Z4392,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1312,Z5339,Z1312,Z1312⟩,⟨(R u112 Z2428 112),Z6823,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3564⟩,⟨⟨(R Z541 u79 79),Z4618,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1537 96),(R Z5654 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u124 Z2707 124),(R Z7048 u108 108),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3803⟩,⟨⟨Z899,(R Z4782 u78 78),Z899,Z899⟩,⟨(R u117 Z1905 117),(R Z6082 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),Z7419,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4278,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1128,Z5097,Z1128,Z1128⟩,⟨Z2200,Z6646,Z2200,Z2200⟩,(R Z3258 u128 128)⟩,⟨⟨(R u15 Z301 15),Z4477,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1366 u31 31),Z5429,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6872,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3596⟩,⟨⟨(R u68 Z577 68),Z4673,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5731 u103 103),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u117 Z2740 117),Z7122,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩,⟨⟨Z958,(R Z4804 u78 78),Z958,Z958⟩,⟨Z1948,Z6196,Z1948,Z1948⟩,⟨(R Z2909 u128 128),Z7509,(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z4128⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4321,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1203 u32 32),Z5178,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2295,Z6736,Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u4 Z352 4),Z4506,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5497,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2608 u122 122),Z6913,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3721⟩,⟨⟨(R u13 Z659 13),Z4706,(R u13 Z659 13),(R u13 Z659 13)⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨(R u53 Z2757 53),Z7192,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3914⟩,⟨⟨(R u4 Z990 4),(R Z4841 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z6326,Z1976,Z1976⟩,⟨(R u121 Z2942 121),Z7649,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4167⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4355,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1265 121),Z5249,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2380 106),Z6781,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3503⟩,⟨⟨(R u65 Z415 65),(R Z4546 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u77 77),(R Z5538 u103 103),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2666,Z6953,Z2666,Z2666⟩,Z3775⟩,⟨⟨(R u15 (R u13 Z718 13) 15),(R Z4760 u78 78),(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨(R u4 Z1833 4),Z6014,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2789 117),Z7250,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z3990 u78 78)⟩,⟨⟨(R u53 Z1043 53),(R Z4872 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u112 Z2070 112),Z6422,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7763,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z5074,Z1110,Z1110⟩,⟨(R u106 Z2169 106),Z6556,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3158⟩,⟨⟨Z248,Z4402,Z248,Z248⟩,⟨Z1326,Z5388,Z1326,Z1326⟩,⟨(R (R Z2453 u79 79) u103 103),Z6827,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3572⟩,⟨⟨Z546,Z4628,Z546,Z546⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5676,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u53 Z2721 53),(R Z7077 u108 108),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3823⟩,⟨⟨Z908,(R Z4787 u78 78),Z908,Z908⟩,⟨(R Z1919 u103 103),Z6116,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u64 Z2877 64),Z7447,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z4033 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4290,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1153 u31 31),Z5103,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2214,Z6666,Z2214,Z2214⟩,Z3331⟩,⟨⟨(R Z330 u103 103),Z4482,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u95 Z1372 95),Z5450,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6887,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3671⟩,⟨⟨(R u68 Z589 68),Z4678,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),Z5792,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2744 117),Z7134,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3877⟩,⟨⟨Z968,(R Z4811 u78 78),Z968,Z968⟩,⟨Z1959,(R Z6214 u108 108),Z1959,Z1959⟩,⟨(R u57 Z2917 57),Z7525,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4134⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4328 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1212,Z5188,Z1212,Z1212⟩,⟨(R Z2346 u77 77),Z6744,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3382⟩,⟨⟨(R u68 Z366 68),(R Z4517 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1429 124),Z5504,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,Z3729⟩,⟨⟨Z663,Z4718,Z663,Z663⟩,⟨Z1805,Z5962,Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z7198,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3954⟩,⟨⟨(R u68 Z1006 68),(R Z4847 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,Z6342,Z1990,Z1990⟩,⟨(R u57 Z2951 57),Z7670,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4173⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4364,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1274 121),Z5319,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2391 106),Z6789,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3530⟩,⟨⟨(R u65 Z428 65),(R Z4552 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1507,Z5560,Z1507,Z1507⟩,⟨(R Z2692 u60 60),Z6972,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3782⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4766 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1838 4),Z6030,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z7254,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u117 Z1064 117),(R Z4878 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u112 Z2076 112),Z6450,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z3039 121),Z7820,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4209 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4257,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,Z5086,Z1119,Z1119⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6606,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z264,Z4413,Z264,Z264⟩,⟨(R Z1337 u122 122),Z5413,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u112 Z2495 112),(R Z6843 u108 108),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3579⟩,⟨⟨(R u4 Z555 4),Z4634,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5686,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u53 Z2729 53),Z7085,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩,⟨⟨Z916,(R Z4793 u78 78),Z916,Z916⟩,⟨Z1931,Z6142,Z1931,Z1931⟩,⟨Z2891,Z7470,Z2891,Z2891⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4297,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u95 Z1163 95),Z5111,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R Z2236 u108 108),Z6690,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3341⟩,⟨⟨(R u4 Z335 4),Z4491,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1377,Z5476,Z1377,Z1377⟩,⟨Z2582,Z6902,Z2582,Z2582⟩,Z3677⟩,⟨⟨(R u13 Z609 13),Z4689,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u65 Z1692 65),Z5813,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2749 117),Z7160,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3882⟩,⟨⟨(R u4 Z976 4),(R Z4817 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1965,Z6226,Z1965,Z1965⟩,⟨(R u57 Z2929 57),Z7575,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4143⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4340,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1224,Z5216,Z1224,Z1224⟩,⟨Z2357,Z6751,Z2357,Z2357⟩,Z3417⟩,⟨⟨(R u68 Z373 68),(R Z4524 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5524,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2639,Z6940,Z2639,Z2639⟩,Z3735⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨(R Z1816 u103 103),Z5981,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2781 117),Z7205,(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z3977 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R Z4853 u78 78) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2002,Z6364,Z2002,Z2002⟩,⟨(R u57 Z3010 57),Z7714,(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4374,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1282,Z5326,Z1282,Z1282⟩,⟨(R u15 Z2414 15),Z6796,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3539⟩,⟨⟨(R u106 Z476 106),Z4598,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1517,Z5565,Z1517,Z1517⟩,⟨Z2698,Z6989,Z2698,Z2698⟩,Z3787⟩,⟨⟨(R u65 Z840 65),(R Z4770 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z6050,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),Z7280,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4005 u78 78) u103 103)⟩,⟨⟨Z1087,(R Z4890 u78 78),Z1087,Z1087⟩,⟨(R u57 Z2097 57),Z6470,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),(R Z7843 u108 108),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4232,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,(R Z4897 u78 78),Z1098,Z1098⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6502,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z202 65),Z4388,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,Z5335,Z1305,Z1305⟩,⟨(R u15 Z2419 15),Z6814,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3550⟩,⟨⟨(R u15 Z512 15),Z4614,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1528 96),Z5582,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2704,Z7031,Z2704,Z2704⟩,Z3797⟩,⟨⟨Z885,(R Z4778 u78 78),Z885,Z885⟩,⟨(R u53 Z1879 53),Z6070,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),Z7399,(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4269 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,Z5093,Z1125,Z1125⟩,⟨Z2194,(R Z6634 u108 108),Z2194,Z2194⟩,(R Z3237 u31 31)⟩,⟨⟨(R Z279 u78 78),(R Z4469 u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6865,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,Z3591⟩,⟨⟨(R u4 Z564 4),Z4645,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5724 u103 103),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u117 Z2737 117),Z7114,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3861⟩,⟨⟨Z938,(R Z4799 u78 78),Z938,Z938⟩,⟨Z1942,Z6174,Z1942,Z1942⟩,⟨(R Z2906 u128 128),Z7494,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z4122⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4309,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,Z5159,Z1182,Z1182⟩,⟨(R (R Z2264 u42 42) u48 48),Z6721,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3357⟩,⟨⟨(R u4 Z346 4),Z4498,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1396,Z5487,Z1396,Z1396⟩,⟨Z2599,Z6907,Z2599,Z2599⟩,Z3691⟩,⟨⟨(R u13 Z656 13),Z4702,(R u13 Z656 13),(R u13 Z656 13)⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨(R u53 Z2754 53),Z7189,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3889⟩,⟨⟨(R u4 Z986 4),(R Z4825 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,Z6310,Z1971,Z1971⟩,⟨(R u121 Z2939 121),Z7640,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4160⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4350,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),Z5227,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2376 112),Z6760,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3472⟩,⟨⟨(R u1 Z389 1),(R Z4538 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u31 31),Z5531,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2662,Z6949,Z2662,Z2662⟩,Z3749⟩,⟨⟨(R u15 (R u13 Z709 13) 15),(R Z4756 u78 78),(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),Z7228,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z3985 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z4868 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2055 u48 48),Z6402,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3015 57),Z7756,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4238,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,Z5057,Z1102,Z1102⟩,⟨(R u121 Z2126 121),Z6548,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z214 65),Z4397,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1313,Z5354,Z1313,Z1313⟩,⟨(R u112 Z2430 112),(R Z6824 u108 108),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3566⟩,⟨⟨Z543,Z4620,Z543,Z543⟩,⟨(R u96 Z1539 96),Z5672,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u124 Z2709 124),Z7070,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3805⟩,⟨⟨Z901,(R Z4783 u78 78),Z901,Z901⟩,⟨(R u117 Z1907 117),Z6088,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2857 u103 103),Z7424,(R Z2857 u103 103),(R Z2857 u103 103)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4281,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,Z5098,Z1129,Z1129⟩,⟨Z2202,(R Z6654 u108 108),Z2202,Z2202⟩,(R u64 Z3266 64)⟩,⟨⟨Z304,Z4478,Z304,Z304⟩,⟨(R Z1367 u31 31),Z5430,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6874 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨(R u68 Z580 68),Z4674,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1643 96),(R Z5748 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u117 Z2741 117),Z7131,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩,⟨⟨Z964,(R Z4805 u78 78),Z964,Z964⟩,⟨Z1949,Z6202,Z1949,Z1949⟩,⟨(R Z2910 u128 128),Z7512,(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4129⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4322,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1207 u32 32),Z5179,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2316,Z6738,Z2316,Z2316⟩,Z3375⟩,⟨⟨(R u4 Z353 4),Z4509,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1421 96),Z5498,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2609,Z6914,Z2609,Z2609⟩,Z3722⟩,⟨⟨(R u13 Z660 13),Z4713,(R u13 Z660 13),(R u13 Z660 13)⟩,⟨Z1773,Z5871,Z1773,Z1773⟩,⟨(R u53 Z2758 53),Z7195,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3915⟩,⟨⟨(R u68 Z999 68),(R Z4843 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,(R Z6330 u108 108),Z1984,Z1984⟩,⟨(R u121 Z2943 121),Z7650,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4356,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),Z5288,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6782,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3505⟩,⟨⟨(R u65 Z421 65),(R Z4548 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1500,(R Z5540 u103 103),Z1500,Z1500⟩,⟨Z2667,Z6956,Z2667,Z2667⟩,Z3776⟩,⟨⟨(R u15 (R u13 Z720 13) 15),(R Z4762 u78 78),(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨(R u4 Z1834 4),Z6016,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),Z7251,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3992 u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z4874 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u112 Z2071 112),Z6426,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7797,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4249,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z5079,Z1113,Z1113⟩,⟨(R u106 Z2180 106),Z6558,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u64 Z3170 64)⟩,⟨⟨Z249,Z4404,Z249,Z249⟩,⟨Z1328,Z5393,Z1328,Z1328⟩,⟨(R u112 Z2482 112),Z6835,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3574⟩,⟨⟨(R u4 Z548 4),Z4629,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5678,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u53 Z2722 53),Z7078,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3830⟩,⟨⟨Z911,(R (R Z4788 u78 78) u103 103),Z911,Z911⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨Z2878,(R Z7448 u108 108),Z2878,Z2878⟩,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4292,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1154 u31 31),Z5107,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2215,(R Z6674 u108 108),Z2215,Z2215⟩,Z3335⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4484,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u95 Z1373 95),(R Z5458 u103 103),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2560,Z6891,Z2560,Z2560⟩,Z3672⟩,⟨⟨(R Z595 u108 108),Z4679,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5794,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u117 Z2745 117),Z7145,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3878⟩,⟨⟨Z969,(R Z4812 u78 78),Z969,Z969⟩,⟨Z1961,Z6218,Z1961,Z1961⟩,⟨(R u57 Z2921 57),(R Z7526 u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4136⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4333,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1217 96),Z5192,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2347 u77 77),Z6745,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3384⟩,⟨⟨(R u68 Z367 68),(R Z4520 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u124 Z1430 124),Z5505,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2623,Z6935,Z2623,Z2623⟩,Z3730⟩,⟨⟨Z664,Z4720,Z664,Z664⟩,⟨(R Z1813 u103 103),Z5970,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2762 53),Z7199,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3958⟩,⟨⟨(R u68 Z1008 68),(R Z4848 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,Z6350,Z1995,Z1995⟩,⟨(R u57 Z2953 57),Z7675,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4365,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),Z5321,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,Z3531⟩,⟨⟨Z440,Z4589,Z440,Z440⟩,⟨Z1508,Z5561,Z1508,Z1508⟩,⟨Z2693,Z6976,Z2693,Z2693⟩,Z3783⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R Z4767 u78 78),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u68 Z1848 68),Z6034,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z7269,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4001 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z4879 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2079 u103 103),Z6456,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z3041 121),(R Z7824 u108 108),(R u121 Z3041 121),(R u121 Z3041 121)⟩,Z4217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4258,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,Z5087,Z1120,Z1120⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6610 u108 108),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z270,Z4414,Z270,Z270⟩,⟨(R Z1338 u122 122),Z5414,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z6844,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,Z3583⟩,⟨⟨(R u4 Z557 4),Z4636,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5704,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u53 Z2731 53),Z7089,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩,⟨⟨Z917,(R Z4794 u78 78),Z917,Z917⟩,⟨Z1933,Z6146,Z1933,Z1933⟩,⟨Z2897,Z7471,Z2897,Z2897⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4298,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u95 Z1166 95),Z5113,(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R Z2237 u108 108),Z6702,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩,⟨⟨(R u4 Z339 4),Z4493,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u95 Z1384 95),Z5477,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2583,Z6903,Z2583,Z2583⟩,Z3682⟩,⟨⟨(R u15 (R u13 Z615 13) 15),Z4690,(R u15 (R u13 Z615 13) 15),(R u15 (R u13 Z615 13) 15)⟩,⟨(R u65 Z1698 65),Z5816,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2750 117),Z7161,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3883⟩,⟨⟨(R u4 Z978 4),(R Z4820 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,Z6294,Z1966,Z1966⟩,⟨(R u121 Z2935 121),Z7589,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4145 u103 103)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4345,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1226 96),Z5218,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2358,Z6752,Z2358,Z2358⟩,Z3422⟩,⟨⟨(R u68 Z377 68),(R Z4529 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u124 Z1435 124),Z5526,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2649,Z6942,Z2649,Z2649⟩,Z3737⟩,⟨⟨Z670,(R Z4751 u78 78),Z670,Z670⟩,⟨(R Z1817 u103 103),Z5982,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2782 117),Z7212,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z4854 u78 78) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2003,Z6370,Z2003,Z2003⟩,⟨(R u57 Z3011 57),(R Z7724 u108 108),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4184⟩⟩,⟨⟨⟨Z175,(R Z4377 u103 103),Z175,Z175⟩,⟨Z1288,Z5328,Z1288,Z1288⟩,⟨Z2415,Z6800,Z2415,Z2415⟩,Z3540⟩,⟨⟨(R u106 Z482 106),Z4602,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1518,Z5572,Z1518,Z1518⟩,⟨Z2699,Z6995,Z2699,Z2699⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R Z4772 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),Z6054,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),(R Z7284 u108 108),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨Z1088,(R Z4892 u78 78),Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R Z6474 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R Z7846 u108 108),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4233,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1099,(R Z4899 u78 78),Z1099,Z1099⟩,⟨(R u121 Z2121 121),(R Z6514 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z207 65),Z4389,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1310,Z5336,Z1310,Z1310⟩,⟨(R u15 Z2420 15),Z6819,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3551⟩,⟨⟨Z517,Z4616,Z517,Z517⟩,⟨(R u96 Z1530 96),Z5583,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2705,Z7038,Z2705,Z2705⟩,Z3800⟩,⟨⟨Z895,(R Z4779 u78 78),Z895,Z895⟩,⟨(R u53 Z1885 53),Z6074,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z7401,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4020 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4270 u103 103),Z35,Z35⟩,⟨Z1126,Z5094,Z1126,Z1126⟩,⟨Z2196,Z6638,Z2196,Z2196⟩,(R u95 Z3256 95)⟩,⟨⟨(R Z280 u78 78),(R Z4470 u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1363 u31 31),Z5426,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6866,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨(R u4 Z566 4),Z4646,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5728 u103 103),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u117 Z2738 117),Z7115,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩,⟨⟨Z940,(R Z4801 u78 78),Z940,Z940⟩,⟨Z1945,Z6182,Z1945,Z1945⟩,⟨(R Z2907 u128 128),Z7502,(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4125⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4310,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1185,Z5163,Z1185,Z1185⟩,⟨(R (R Z2266 u42 42) u60 60),Z6728,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3359⟩,⟨⟨(R u4 Z347 4),Z4499,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),Z5494,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2602,Z6910,Z2602,Z2602⟩,Z3696⟩,⟨⟨(R u13 Z657 13),Z4704,(R u13 Z657 13),(R u13 Z657 13)⟩,⟨(R u106 Z1755 106),Z5859,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3906⟩,⟨⟨(R u4 Z987 4),(R (R Z4838 u78 78) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z6318,Z1974,Z1974⟩,⟨(R u121 Z2940 121),Z7646,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4165⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4353,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),Z5231,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2377 112),Z6761,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3493⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z4540 u103 103),(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨(R u95 Z1475 95),(R Z5534 u103 103),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2663,Z6951,Z2663,Z2663⟩,Z3756⟩,⟨⟨(R u15 Z710 15),(R (R Z4757 u78 78) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1828 4),Z6006,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),Z7235,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z4870 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2056 u48 48),Z6412,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7757,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,Z4193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5058,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6550 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z225 u77 77),Z4398,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1317,(R Z5369 u103 103),Z1317,Z1317⟩,⟨(R u112 Z2433 112),Z6825,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3568⟩,⟨⟨(R Z544 u79 79),Z4625,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1541 96),Z5674,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u124 Z2710 124),Z7072,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3806⟩,⟨⟨Z903,(R Z4784 u78 78),Z903,Z903⟩,⟨(R u117 Z1914 117),Z6094,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,Z7430,Z2859,Z2859⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4282,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,Z5100,Z1135,Z1135⟩,⟨Z2207,Z6662,Z2207,Z2207⟩,(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩,⟨⟨(R Z328 u79 79),Z4480,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u95 Z1368 95),Z5445,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6875 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩,⟨⟨(R u68 Z583 68),Z4676,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1644 96),(R Z5749 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2742 117),(R Z7132 u108 108),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩,⟨⟨Z966,(R Z4807 u78 78),Z966,Z966⟩,⟨Z1954,Z6206,Z1954,Z1954⟩,⟨(R Z2911 u128 128),Z7516,(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z4130⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4325 u103 103),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1208 u32 32),Z5181,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2342,Z6740,Z2342,Z2342⟩,Z3378⟩,⟨⟨(R u68 Z361 68),Z4510,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 Z1424 124),Z5499,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2610 u122 122),Z6932,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3726⟩,⟨⟨(R u13 Z661 13),Z4714,(R u13 Z661 13),(R u13 Z661 13)⟩,⟨Z1782,Z5954,Z1782,Z1782⟩,⟨(R u53 Z2759 53),Z7196,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3930 u103 103)⟩,⟨⟨(R u68 Z1002 68),(R Z4844 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,Z6334,Z1986,Z1986⟩,⟨(R u121 Z2944 121),Z7667,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4169⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4361,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),Z5308,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6783,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3527⟩,⟨⟨(R u65 Z422 65),(R Z4549 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1505,Z5554,Z1505,Z1505⟩,⟨Z2669,Z6963,Z2669,Z2669⟩,Z3778⟩,⟨⟨(R u15 Z723 15),(R Z4763 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1836 4),Z6018,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),(R Z7252 u108 108),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z3993 u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z4875 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2072,(R Z6430 u108 108),Z2072,Z2072⟩,⟨(R u121 Z3036 121),Z7799,(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5080,Z1114,Z1114⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6562,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,(R u64 Z3174 64)⟩,⟨⟨Z250,Z4405,Z250,Z250⟩,⟨Z1331,Z5396,Z1331,Z1331⟩,⟨(R u112 Z2484 112),Z6836,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3575⟩,⟨⟨(R u4 Z551 4),Z4632,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5679,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u53 Z2725 53),Z7079,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3832⟩,⟨⟨Z913,(R Z4790 u78 78),Z913,Z913⟩,⟨Z1925,Z6130,Z1925,Z1925⟩,⟨(R u64 Z2879 64),Z7449,(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R Z4035 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4293,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1155 u31 31),Z5109,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2228,(R Z6678 u108 108),Z2228,Z2228⟩,Z3337⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4489,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u95 Z1374 95),(R Z5460 u103 103),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2576,Z6895,Z2576,Z2576⟩,Z3674⟩,⟨⟨(R u15 (R u13 Z602 13) 15),Z4686,(R u15 (R u13 Z602 13) 15),(R u15 (R u13 Z602 13) 15)⟩,⟨(R u1 Z1663 1),Z5795,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2747 117),Z7150,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3880⟩,⟨⟨Z970,(R Z4814 u78 78),Z970,Z970⟩,⟨Z1962,Z6222,Z1962,Z1962⟩,⟨(R u57 Z2922 57),Z7546,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4141⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4336,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1221,Z5194,Z1221,Z1221⟩,⟨Z2348,Z6749,Z2348,Z2348⟩,Z3388⟩,⟨⟨(R u68 Z371 68),(R Z4521 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1431 96),(R Z5521 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2634,Z6936,Z2634,Z2634⟩,Z3732⟩,⟨⟨Z666,Z4729,Z666,Z666⟩,⟨(R Z1814 u103 103),Z5974,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2763 53),Z7202,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3966⟩,⟨⟨(R u68 Z1010 68),(R (R Z4850 u78 78) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,Z6351,Z1998,Z1998⟩,⟨(R u57 Z2955 57),(R Z7679 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4175⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4366,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),Z5323,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2412,Z6793,Z2412,Z2412⟩,Z3534⟩,⟨⟨Z461,Z4592,Z461,Z461⟩,⟨Z1509,Z5562,Z1509,Z1509⟩,⟨(R u124 Z2694 124),Z6979,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3784⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z4768 u78 78),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u68 Z1851 68),Z6042,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z7272,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4002 u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z4881 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨(R u124 Z3087 124),Z7827,(R u124 Z3087 124),(R u124 Z3087 124)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4260,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,Z5088,Z1122,Z1122⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6618,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z275 u78 78),Z4416,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1340 u122 122),Z5417,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u112 (R Z2502 u108 108) 112),Z6845,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩,Z3585⟩,⟨⟨(R u4 Z560 4),Z4641,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z5717 u103 103),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u53 Z2732 53),Z7099,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3839⟩,⟨⟨Z924,(R Z4795 u78 78),Z924,Z924⟩,⟨Z1935,(R Z6150 u108 108),Z1935,Z1935⟩,⟨Z2898,Z7475,Z2898,Z2898⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4305,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u95 Z1169 95),Z5129,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z2238 u108 108),Z6716,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩,⟨⟨(R u4 Z340 4),Z4494,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u95 Z1385 95),Z5482,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2584,Z6904,Z2584,Z2584⟩,Z3683⟩,⟨⟨(R u13 Z653 13),Z4692,(R u13 Z653 13),(R u13 Z653 13)⟩,⟨(R u65 Z1700 65),Z5828,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2751 117),(R Z7164 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3884⟩,⟨⟨(R u4 Z980 4),(R Z4821 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,Z6298,Z1968,Z1968⟩,⟨(R u121 Z2936 121),Z7591,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4153⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4346,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1228 96),Z5223,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2368,Z6753,Z2368,Z2368⟩,Z3427⟩,⟨⟨(R u68 Z378 68),(R Z4530 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u124 Z1436 124),Z5527,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2658,Z6943,Z2658,Z2658⟩,Z3738⟩,⟨⟨Z672,(R Z4752 u78 78),Z672,Z672⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨(R u117 Z2783 117),Z7215,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z3980 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R (R Z4855 u78 78) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R Z6382 u108 108),Z2030,Z2030⟩,⟨(R u57 Z3012 57),(R Z7749 u108 108),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4185⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4378 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1299,(R Z5329 u103 103),Z1299,Z1299⟩,⟨(R u15 Z2416 15),(R Z6801 u108 108),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3543⟩,⟨⟨(R Z487 u78 78),Z4605,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1519,Z5577,Z1519,Z1519⟩,⟨(R u124 Z2700 124),Z6998,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3791⟩,⟨⟨Z864,(R (R Z4773 u78 78) u103 103),Z864,Z864⟩,⟨(R u68 Z1863 68),Z6058,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),Z7287,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4013 u78 78)⟩,⟨⟨Z1090,(R Z4893 u78 78),Z1090,Z1090⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6482,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u124 (R (R Z3102 u108 108) u122 122) 124),Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4234,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z4900 u78 78),Z1100,Z1100⟩,⟨(R u121 Z2123 121),Z6538,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z208 65),Z4390,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1311,Z5338,Z1311,Z1311⟩,⟨(R u15 Z2421 15),Z6821,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3563⟩,⟨⟨(R Z540 u79 79),Z4617,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1531,Z5586,Z1531,Z1531⟩,⟨(R u124 Z2706 124),Z7039,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3801⟩,⟨⟨Z897,(R Z4780 u78 78),Z897,Z897⟩,⟨(R u117 Z1903 117),Z6078,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),Z7411,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4277,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1127,Z5096,Z1127,Z1127⟩,⟨Z2198,Z6642,Z2198,Z2198⟩,(R u95 Z3257 95)⟩,⟨⟨Z281,(R Z4472 u103 103),Z281,Z281⟩,⟨(R Z1364 u31 31),Z5427,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6871,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨(R u68 Z574 68),Z4648,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5730 u103 103),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u117 Z2739 117),Z7116,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3868⟩,⟨⟨Z942,(R (R Z4802 u78 78) u103 103),Z942,Z942⟩,⟨Z1947,Z6190,Z1947,Z1947⟩,⟨Z2908,(R Z7507 u108 108),Z2908,Z2908⟩,Z4126⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4314,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1186,Z5166,Z1186,Z1186⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),Z6733,(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3372⟩,⟨⟨(R u4 Z351 4),Z4505,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5495,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2607 u122 122),Z6911,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3719⟩,⟨⟨(R u13 Z658 13),Z4705,(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1761,Z5864,Z1761,Z1761⟩,⟨(R u53 Z2756 53),Z7191,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3910⟩,⟨⟨(R u4 Z989 4),(R Z4840 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6322,Z1975,Z1975⟩,⟨(R u121 Z2941 121),(R Z7647 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4354,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),Z5233,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2379 106),Z6779,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3501⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z4545 u103 103),(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨(R u95 Z1484 95),(R Z5537 u103 103),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2665,Z6952,Z2665,Z2665⟩,Z3763⟩,⟨⟨(R u15 (R u13 Z716 13) 15),(R Z4759 u78 78),(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨(R u4 Z1831 4),(R Z6010 u108 108),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2788 117),Z7245,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u53 Z1041 53),(R Z4871 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u112 Z2067 112),Z6418,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7760 u108 108),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4246,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z5067,Z1107,Z1107⟩,⟨(R u106 Z2167 106),(R Z6552 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z228,Z4400,Z228,Z228⟩,⟨Z1325,(R Z5371 u103 103),Z1325,Z1325⟩,⟨Z2439,Z6826,Z2439,Z2439⟩,Z3570⟩,⟨⟨(R Z545 u79 79),Z4626,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1551 u78 78),Z5675,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2715,Z7076,Z2715,Z2715⟩,Z3809⟩,⟨⟨Z905,(R Z4785 u78 78),Z905,Z905⟩,⟨(R u117 Z1917 117),Z6110,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u64 Z2876 64),Z7440,(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4289,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1151 u31 31),Z5101,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2210,Z6664,Z2210,Z2210⟩,Z3327⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4481,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1370,Z5448,Z1370,Z1370⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6878,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩,⟨⟨(R u68 Z586 68),Z4677,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1646 96),(R Z5752 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 Z2743 117),Z7133,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3876⟩,⟨⟨Z967,(R Z4809 u78 78),Z967,Z967⟩,⟨Z1957,Z6210,Z1957,Z1957⟩,⟨(R u57 Z2914 57),Z7523,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4133⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4326 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1210 96),Z5182,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2344 u77 77),Z6742,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3380⟩,⟨⟨(R u68 Z365 68),Z4512,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5502,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R Z2611 u122 122),Z6933,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3727⟩,⟨⟨(R u13 Z662 13),Z4717,(R u13 Z662 13),(R u13 Z662 13)⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨(R u53 Z2760 53),(R Z7197 u108 108),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3938⟩,⟨⟨(R u68 Z1004 68),(R Z4845 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1988,Z6336,Z1988,Z1988⟩,⟨(R (R u121 Z2945 121) u122 122),Z7669,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,Z4170⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4362,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z5313,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2388 112),Z6787,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3528⟩,⟨⟨(R u65 Z427 65),(R Z4550 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1506,Z5555,Z1506,Z1506⟩,⟨Z2670,Z6968,Z2670,Z2670⟩,Z3780⟩,⟨⟨Z758,(R Z4764 u78 78),Z758,Z758⟩,⟨(R u4 Z1837 4),Z6022,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z7253,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u117 Z1059 117),(R Z4877 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u112 Z2073 112),Z6442,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z3037 121),Z7819,(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4254,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,Z5084,Z1116,Z1116⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6602,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,Z3183⟩,⟨⟨Z257,Z4406,Z257,Z257⟩,⟨(R Z1336 u122 122),Z5406,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 Z2489 112),Z6842,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3577⟩,⟨⟨(R u4 Z554 4),Z4633,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5683,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u53 Z2726 53),Z7082,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3833⟩,⟨⟨Z914,(R Z4791 u78 78),Z914,Z914⟩,⟨Z1929,Z6138,Z1929,Z1929⟩,⟨Z2882,Z7450,Z2882,Z2882⟩,(R Z4036 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4294,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1161,Z5110,Z1161,Z1161⟩,⟨Z2234,(R Z6682 u108 108),Z2234,Z2234⟩,Z3339⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨Z1375,Z5475,Z1375,Z1375⟩,⟨Z2581,Z6897,Z2581,Z2581⟩,Z3675⟩,⟨⟨(R u15 (R u13 Z603 13) 15),Z4688,(R u15 (R u13 Z603 13) 15),(R u15 (R u13 Z603 13) 15)⟩,⟨(R u65 Z1689 65),Z5812,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2748 117),Z7159,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3881⟩,⟨⟨(R u4 Z973 4),(R (R Z4815 u78 78) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z6224,Z1963,Z1963⟩,⟨(R u57 Z2928 57),(R Z7558 u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4142⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4337,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1223 96),Z5206,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2356,Z6750,Z2356,Z2356⟩,Z3413⟩,⟨⟨(R u68 Z372 68),(R Z4522 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1432 96),Z5523,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2635,Z6939,Z2635,Z2635⟩,Z3733⟩,⟨⟨Z668,Z4730,Z668,Z668⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R u117 Z2780 117),Z7203,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3970⟩,⟨⟨(R u68 Z1012 68),(R (R Z4851 u78 78) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,Z6354,Z2001,Z2001⟩,⟨Z2999,Z7691,Z2999,Z2999⟩,Z4181⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4373,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),Z5325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2413,Z6794,Z2413,Z2413⟩,Z3538⟩,⟨⟨(R Z462 u42 42),Z4597,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1510,Z5564,Z1510,Z1510⟩,⟨(R u124 Z2697 124),Z6986,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3786⟩,⟨⟨(R u1 Z814 1),(R Z4769 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6046,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),Z7275,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4004 u78 78)⟩,⟨⟨Z1076,(R Z4882 u78 78),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6466,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R Z7834 u108 108),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4265,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,Z5090,Z1123,Z1123⟩,⟨Z2189,Z6622,Z2189,Z2189⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z276 u78 78),Z4417,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6856,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,Z3586⟩,⟨⟨(R u4 Z561 4),Z4642,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5721 u103 103),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u53 Z2735 53),Z7108,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3841⟩,⟨⟨Z926,(R Z4797 u78 78),Z926,Z926⟩,⟨Z1937,Z6158,Z1937,Z1937⟩,⟨Z2901,(R Z7479 u108 108),Z2901,Z2901⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4306,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u95 Z1172 95),Z5130,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2239 u108 108),Z6717,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3353⟩,⟨⟨(R u4 Z341 4),Z4496,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1391,Z5484,Z1391,Z1391⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,Z3684⟩,⟨⟨(R u13 Z654 13),Z4693,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨(R u117 Z2752 117),Z7167,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3885⟩,⟨⟨(R u4 Z982 4),(R Z4822 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1969,Z6302,Z1969,Z1969⟩,⟨(R u121 Z2937 121),(R Z7624 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4154⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4348,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1231,(R Z5224 u103 103),Z1231,Z1231⟩,⟨(R (R Z2374 u42 42) u48 48),Z6758,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3470⟩,⟨⟨(R u68 Z379 68),(R Z4533 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5528,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2660,Z6946,Z2660,Z2660⟩,Z3739⟩,⟨⟨(R u15 (R u13 Z706 13) 15),(R Z4753 u78 78),(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨(R u4 Z1822 4),Z5990,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),Z7220,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3982 u78 78)⟩,⟨⟨Z1023,(R (R Z4857 u78 78) u103 103),Z1023,Z1023⟩,⟨Z2033,Z6390,Z2033,Z2033⟩,⟨(R u57 Z3013 57),Z7750,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z4385,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1300,Z5332,Z1300,Z1300⟩,⟨(R u15 Z2417 15),Z6808,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3546⟩,⟨⟨Z493,Z4608,Z493,Z493⟩,⟨Z1520,Z5579,Z1520,Z1520⟩,⟨(R u124 Z2701 124),Z7019,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3792⟩,⟨⟨Z877,(R Z4775 u78 78),Z877,Z877⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u117 Z2833 117),Z7290,(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4014 u78 78)⟩,⟨⟨Z1093,(R Z4894 u78 78),Z1093,Z1093⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6486,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),Z4229⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22512 ok22512)
