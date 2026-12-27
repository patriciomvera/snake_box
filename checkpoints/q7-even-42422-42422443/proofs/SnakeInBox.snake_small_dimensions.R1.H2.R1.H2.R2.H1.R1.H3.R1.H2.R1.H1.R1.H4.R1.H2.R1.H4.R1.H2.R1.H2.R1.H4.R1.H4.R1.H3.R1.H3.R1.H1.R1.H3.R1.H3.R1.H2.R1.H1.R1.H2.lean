import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s29689 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 1026913085091496068) (lf 1116994970222805020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 936836693490270230) (lf 7449731119) (lf 7449731119))) (node (node (lf 7379454317793767374980) (lf 927828393717252126) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 837756396404949022) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632502259728) (lf 124805308383252) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2072821) (lf 127558248300648) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 8926265408) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 9371783754641110941742) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384921) (lf 1022424879364341808) (lf 14564384921) (lf 14564384921)) (lf 9445881521099734106334)) (node (node (lf 15944730714125) (lf 1144052852743716988) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047669808) (lf 918836583665762362) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9076870068535266394278) (lf 936836692819181580) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 112156629106716) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 117654187360342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709713) (lf 122056529362970) (lf 15906709713) (lf 15906709713))) (node (node (lf 1155085) (lf 918828890909671468) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1026907583170691102) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836819) (lf 1022438071759241238) (lf 14832836819) (lf 14832836819)) (node (lf 2023655) (lf 999917877283455038) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 112159112249420) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 102261024309300) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605853) (lf 1022431477776384068) (lf 68725718605853) (lf 68725718605853)) (lf 3383707)) (node (node (lf 88521357615247) (lf 1144001175226662940) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940561512800755716) (lf 102261024571450) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16712016073) (lf 6124994650483552600078) (lf 16712016073) (lf 16712016073)) (lf 3293511))) (node (node (node (lf 188423) (lf 9060122652) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1117010363385823260) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 1022399588180606988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 855775199403425830) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 8926003252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686289) (lf 8412553061706957799468) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070428668052) (lf 124808529707088) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 141303956054201)) (node (node (lf 7895918115861830975622) (lf 117656670388310) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389140525) (lf 963882476215304244) (lf 8389140525) (lf 8389140525)) (node (lf 53332555800657) (lf 140754334384208) (lf 53332555800657) (lf 53332555800657)) (lf 3260687)) (node (node (lf 122608365592727) (lf 837765192095219740) (lf 122608365592727) (lf 122608365592727)) (node (lf 118211393151171) (lf 1117004865827602496) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941675) (lf 720658413683654676) (lf 1941675) (lf 1941675)) (lf 3227993))) (node (node (node (lf 598057) (lf 126452763508764) (lf 598057) (lf 598057)) (node (lf 3288703013) (lf 1144039658134208540) (lf 3288703013) (lf 3288703013)) (node (lf 122609439694991) (lf 1022398488803180558) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056371) (lf 936853186835775550) (lf 2056371) (lf 2056371))) (node (node (lf 3288473615) (lf 102263641604154) (lf 3288473615) (lf 3288473615)) (node (lf 16577454265) (lf 94564443177004) (lf 16577454265) (lf 16577454265)) (node (lf 122609976631447) (lf 1022435873675477028) (lf 122609976631447) (lf 122609976631447)) (lf 141304224719069)) (node (node (lf 14563942553) (lf 126452763508832) (lf 14563942553) (lf 14563942553)) (node (lf 69823216607263) (lf 1144031961552699444) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749)) (lf 3260709)) (node (node (lf 11208532131) (lf 117653515960348) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 136347495645248) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 6493992585651732906004) (lf 7315497005) (lf 7315497005)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 10846892702916925472774) (lf 113254932676636) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107521035) (lf 9371972922318135263308) (lf 6107521035) (lf 6107521035)) (node (lf 1958063) (lf 1044923084547358742) (lf 1958063) (lf 1958063))) (node (node (lf 1812062219) (lf 86870479028254) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 9150422816960100646942) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 1022424877485293588) (lf 14027448465) (lf 14027448465)) (node (lf 8121147479) (lf 8560081973902582349860) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 126452763508800) (lf 10134659219) (lf 10134659219)) (node (lf 94300641436780481642561560) (lf 1144009971319963694) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16711884953) (lf 1022438073504071728) (lf 16711884953) (lf 16711884953)) (lf 9408965512754617893054)) (node (node (lf 51129237069837) (lf 86864908501020) (lf 51129237069837) (lf 51129237069837)) (node (lf 13624713411) (lf 102261024358458) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1044923083876270092) (lf 57731273498697) (lf 57731273498697)) (lf 3309885))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1135019264605519900) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 9298194958719975735382) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248886961) (lf 999900282681229338) (lf 17248886961) (lf 17248886961))) (node (node (lf 81000834017446539126980612) (lf 94566926254124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 9298185920734395400222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832787605) (lf 124805308432410) (lf 14832787605) (lf 14832787605)) (node (lf 13872496543863466164312) (lf 8560226106682844512324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 1135019265209892940) (lf 1237015) (lf 1237015)) (node (lf 4362559517) (lf 1135009369000722484) (lf 4362559517) (lf 4362559517)) (node (lf 68725718491165) (lf 1044959921273897028) (lf 68725718491165) (lf 68725718491165)) (lf 3260681)) (node (node (lf 105014166282391) (lf 94562295316508) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840344261) (lf 1026922976333529146) (lf 125907840344261) (lf 125907840344261)) (node (lf 893003) (lf 747685508603494414) (lf 893003) (lf 893003)) (lf 3408207))) (node (node (node (lf 1237127) (lf 9060220956) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 125351037190172) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 1022408384273760268) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111830139851395718072385586) (lf 855780696961564720) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044522893318) (lf 113258757996596) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466531) (lf 94564040310828) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 124809335013468) (lf 48934106488855) (lf 48934106488855)) (lf 9445854497302812229816)) (node (node (lf 5972893719) (lf 1035945571099918422) (lf 5972893719) (lf 5972893719)) (node (lf 8389042205) (lf 1144026463994478644) (lf 8389042205) (lf 8389042205)) (node (lf 827491) (lf 140752723837016) (lf 827491) (lf 827491)) (lf 3195157)) (node (node (lf 8191210140627843104918) (lf 963865983540641820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7896134315035445444742) (lf 1035941170838618176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 7969687075554907602964) (lf 1958059) (lf 1958059)) (lf 3391835))) (node (node (node (lf 1384583) (lf 138547525812252) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 1144050653250650140) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 137999447867406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056518695862450) (lf 1044939577892864062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 102263641866298) (lf 5436219409) (lf 5436219409)) (node (lf 12819259543) (lf 9371981911925203976236) (lf 12819259543) (lf 12819259543)) (node (lf 8191327264458147414166) (lf 140752723410980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054703836)) (node (node (lf 50029859676187) (lf 1035953267681312868) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911243935) (lf 139646433181748) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003056068993060733092) (lf 8559955859918876213260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211559)) (node (node (lf 12013887651) (lf 126450682724380) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 136347495694400) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 999906879348441108) (lf 1941677) (lf 1941677)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 125351036977180) (lf 11745435815) (lf 11745435815)) (node (lf 13893198019) (lf 8486466157483194499150) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 792721505682587674) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 1116979577932939294) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 963857187447767070) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1044959918052671508) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 140752387866660) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111059) (lf 138547391594560) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9298122879135705120814) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 1022424879901212728) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17249050873)) (node (node (lf 6241361941) (lf 927828389891653660) (lf 6241361941) (lf 6241361941)) (node (lf 8338874188302428700867) (lf 1135009369000771642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196222757367775272) (lf 999889286625263628) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3178821))) (node (node (node (lf 172037) (lf 86870478536732) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 113256140750876) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 138546787385434) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362330144944) (lf 747687708834709540) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 774698310208405636) (lf 1135001673023848492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622125) (lf 918828887084269612) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443449541) (lf 124805711134758) (lf 16443449541) (lf 16443449541)) (node (lf 141303956299961) (lf 999920078051573848) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256777031044749778950) (lf 113258623877198) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389091381) (lf 117653516058676) (lf 8389091381) (lf 8389091381)) (node (lf 140202699579599) (lf 1022435875957178438) (lf 140202699579599) (lf 140202699579599)) (lf 3195149)) (node (node (lf 122608365609119) (lf 94564040146972) (lf 122608365609119) (lf 122608365609119)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 936836692953399310) (lf 909355) (lf 909355)) (lf 3211601))) (node (node (node (lf 598023) (lf 117656670355484) (lf 598023) (lf 598023)) (node (lf 12550774955) (lf 139646433181724) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300559) (lf 1022424876948422668) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007251) (lf 855785095008075832) (lf 2007251) (lf 2007251))) (node (node (lf 113811198828687) (lf 125353251864628) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639461) (lf 1135001672419377196) (lf 3825639461) (lf 3825639461)) (node (lf 122610110882003) (lf 17181728928) (lf 122610110882003) (lf 122610110882003)) (lf 1040507)) (node (node (lf 10268893333) (lf 8926265434) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244511) (lf 1035941170838618164) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859779) (lf 140752723869788) (lf 1859779) (lf 1859779)) (lf 3162391)) (node (node (lf 88521290481808) (lf 1035923578652311580) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466157489704943750) (lf 117653784674368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056363) (lf 828750302298963988) (lf 2056363) (lf 2056363)) (lf 3539291))) (node (node (node (lf 1384581) (lf 86870344499230) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 783713200876404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1022425976594284558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131061) (lf 122059079548998) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940559) (lf 1116994971095728186) (lf 14026940559) (lf 14026940559)) (node (lf 16577454231) (lf 963865983540690990) (lf 16577454231) (lf 16577454231)) (node (lf 9076798001593970114710) (lf 1022424878693253158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884832141374)) (node (node (lf 102815008776339) (lf 1135032459483644004) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 1117018059967332404) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 6789095450437302304780) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247)) (node (node (lf 55528894341157) (lf 102258876825628) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 1144039658134208576) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 6789095455934860443670) (lf 16980484301) (lf 16980484301)) (lf 3260777)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 139646432968732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140421) (lf 1135020364117262414) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927441) (lf 891800697484918810) (lf 16040927441) (lf 16040927441))) (node (node (lf 13624270987) (lf 783720902088310828) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 1116979577060065310) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 1022408384944848918) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 999903582021468198) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 139646432968711) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 102258876825652) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057755) (lf 1022424880303865918) (lf 68725987057755) (lf 68725987057755)) (lf 3326211)) (node (node (lf 34636696870935) (lf 1026907583170199580) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953832472922519257092) (lf 927843784262795322) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016103) (lf 999913475881435148) (lf 16712016103) (lf 16712016103)) (lf 3342661))) (node (node (node (lf 1220741) (lf 95666437472284) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 1135020364117164060) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 9372063007504822370404) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153051262549885104) (lf 122056797847588) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 918828891648401540) (lf 963865986829303854) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215908654132547092496) (lf 1026915279751774252) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16443482261) (lf 138001461280830) (lf 16443482261) (lf 16443482261)) (lf 136905641238745)) (node (node (lf 10671546515) (lf 1035941172919189582) (lf 10671546515) (lf 10671546515)) (node (lf 4362510381) (lf 126450682822708) (lf 4362510381) (lf 4362510381)) (node (lf 139652943757518) (lf 140754334302278) (lf 139652943757518) (lf 139652943757518)) (lf 3326221)) (node (node (lf 122606218076303) (lf 1116987273641295900) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217785703672605851654) (lf 927853678659469376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 1044923084010487822) (lf 1958125) (lf 1958125)) (lf 3342673))) (node (node (node (lf 335889) (lf 9060483100) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 138546787385372) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945487) (lf 124809469067276) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023635) (lf 122058140024888) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581174406) (lf 138547525812276) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819308723) (lf 963864884700430380) (lf 12819308723) (lf 12819308723)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (lf 2089211)) (node (node (lf 10805780629) (lf 136348368306266) (lf 10805780629) (lf 10805780629)) (node (lf 69823350956063) (lf 117653784674356) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280644) (lf 17181925598) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326231)) (node (node (lf 88521290481808) (lf 102258474123292) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286983) (lf 1144031961552699456) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 972865490375082004) (lf 7315693645) (lf 7315693645)) (lf 3408225))) (node (node (node (lf 1646737) (lf 86870478815262) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907596) (lf 86867458818078) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 124809469083662) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980582645) (lf 122060287508568) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879587985) (lf 112159112134720) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675349635222) (lf 7600896323561772761134) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769369) (lf 1044959919260631078) (lf 66526963769369) (lf 66526963769369)) (lf 141304358887647)) (node (node (lf 102265185853586) (lf 1135033558995271782) (lf 102265185853586) (lf 102265185853586)) (node (lf 4362592313) (lf 1135033558256894004) (lf 4362592313) (lf 4362592313)) (node (lf 135805324288199) (lf 828750301762093068) (lf 135805324288199) (lf 135805324288199)) (lf 3309873)) (node (node (lf 125905692565667) (lf 102260621656092) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 1144050653250650176) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 792721505414152214) (lf 8523735143) (lf 8523735143)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 1135009369000722460) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107537483) (lf 112156629221452) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 972865490509299734) (lf 1958119) (lf 1958119))) (node (node (lf 1138699) (lf 963857190602063902) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 837756398149779486) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 1022407285298987028) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 17181687968) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 125353251864640) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 95663551938606) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 1022425978875985968) (lf 136903762043081) (lf 136903762043081)) (lf 9445881521099734106302)) (node (node (lf 1946378261) (lf 1144052852877934716) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 927843783054721082) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 972865489838211084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1026932871938015260) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 1135024762163773526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919761) (lf 1044923084815794202) (lf 17248919761) (lf 17248919761))) (node (node (lf 42334217805837) (lf 927836090164428844) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 1035914782559649822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352197) (lf 124809469149206) (lf 14564352197) (lf 14564352197)) (node (lf 2023639) (lf 140752388079678) (lf 2023639) (lf 2023639))) (node (node (lf 10182836931263069331460) (lf 112159112298572) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227823600260169882) (lf 1026922976333217844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057741) (lf 1022435875822960708) (lf 68725987057741) (lf 68725987057741)) (lf 3178761)) (node (node (lf 105014166282395) (lf 783720896249823260) (lf 105014166282395) (lf 105014166282395)) (node (lf 13758931139) (lf 1116994970223067194) (lf 13758931139) (lf 13758931139)) (node (lf 16712016041) (lf 7305586271203111387150) (lf 16712016041) (lf 16712016041)) (lf 3342663))) (node (node (node (lf 319495) (lf 102263507337244) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 1135024762163740700) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1022401787203895308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 122056932065318) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 9060220980) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 9297996777246626889772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098999269451923604) (lf 138002669240400) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 136904835801273)) (node (node (lf 1253401) (lf 117656670437462) (lf 1253401) (lf 1253401)) (node (lf 8389140509) (lf 112156226453556) (lf 8389140509) (lf 8389140509)) (node (lf 1585320401323098192) (lf 1022438076188426328) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293455)) (node (node (lf 122608365592719) (lf 95661806960668) (lf 122608365592719) (lf 122608365592719)) (node (lf 127007486173379) (lf 1144026463994478656) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958115) (lf 6789077440436839301140) (lf 1958115) (lf 1958115)) (lf 3277145))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726492) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1117019159478976540) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439662223) (lf 1022399588314824718) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859795) (lf 972881983854805054) (lf 1859795) (lf 1859795))) (node (node (lf 5435957263) (lf 918836587491065914) (lf 5435957263) (lf 5435957263)) (node (lf 12416508055) (lf 1144008871808548908) (lf 12416508055) (lf 12416508055)) (node (lf 135804653068487) (lf 1022438072698765348) (lf 135804653068487) (lf 135804653068487)) (lf 141304224653533)) (node (node (lf 14564139161) (lf 126452897726560) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 125351037190196) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 720657313635139596) (lf 130307497435301) (lf 130307497435301)) (lf 3309861)) (node (node (lf 11476967587) (lf 6040223772) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 138546787336256) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 999895884231999508) (lf 1941733) (lf 1941733)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 117653516058652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 9371981929517390020684) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 140748227002390) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885902347) (lf 86870344859678) (lf 2885902347) (lf 2885902347)) (node (lf 105015240155307) (lf 9371783745845017919518) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 1022425976996937748) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 8560118002699601379364) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 136347495432197) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 8486430111093989425198) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 124809469362224) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 141304359002361)) (node (node (lf 6241361947) (lf 837756396002066460) (lf 6241361947) (lf 6241361947)) (node (lf 13624729795) (lf 1026922976333267002) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 140748226920460) (lf 57731273498665) (lf 57731273498665)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 1144026463994478620) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 9298276023513268551766) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638077617) (lf 999906879751094298) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000834017453136196747268) (lf 1026915281966759980) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715618958) (lf 9298194927933650157598) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836805) (lf 1022424877887946778) (lf 14832836805) (lf 14832836805)) (node (lf 13872496543863466164280) (lf 8560262135479863541828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256524826167014998022) (lf 1144026464464650316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8389140539) (lf 1144016568389681204) (lf 8389140539) (lf 8389140539)) (node (lf 12839366271999406604316) (lf 140752723673156) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3293449)) (node (node (lf 122606352326807) (lf 918828887084204060) (lf 122606352326807) (lf 122606352326807)) (node (lf 15369576645) (lf 1135009369001033786) (lf 15369576645) (lf 15369576645)) (node (lf 909411) (lf 792721504877281294) (lf 909411) (lf 909411)) (lf 3457359))) (node (node (node (lf 1368199) (lf 112159246352412) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 126450683035676) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551566) (lf 1022413881831981068) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 936845490254381104) (lf 2023669) (lf 2023669))) (node (node (lf 96217938911371) (lf 117656804573236) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466515) (lf 94564442964012) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788998) (lf 15235530912) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9187586568371679461560)) (node (node (lf 3825410069) (lf 1117010364258517078) (lf 3825410069) (lf 3825410069)) (node (lf 8388976669) (lf 963883575726948404) (lf 8388976669) (lf 8388976669)) (node (lf 843875) (lf 140754334449752) (lf 843875) (lf 843875)) (lf 3227925)) (node (node (lf 8191210140627843104910) (lf 95663551791132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 1117005965339246656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 8559982885914686996500) (lf 1859787) (lf 1859787)) (lf 3440987))) (node (node (node (lf 1646727) (lf 139646903238684) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 1144052852273938460) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 1022408384407977998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 140750240350270) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 1026922978548154426) (lf 9731956877) (lf 9731956877)) (node (lf 12013854871) (lf 9372062976718496792620) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571222) (lf 140754334023716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 50031738724379) (lf 1117018060839911524) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866543) (lf 136347495694388) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 720658413146783756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943)) (node (node (lf 8338730055520019054755) (lf 136347495333916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 138546787385408) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 7969930269934786052116) (lf 16980484325) (lf 16980484325)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 126450682822684) (lf 11745419427) (lf 11745419427)) (node (lf 13893197963) (lf 9150548944137946316878) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 828750302701617178) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624254603) (lf 1116979578067157022) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 86867458916382) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 124805308399638) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 6789194543922755797030) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 138547525812288) (lf 14161207443) (lf 14161207443)) (node (lf 4228341787) (lf 9150620984139798331438) (lf 4228341787) (lf 4228341787)) (node (lf 12765696388194831515674) (lf 1022431476971077688) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304291885304)) (node (node (lf 6241361933) (lf 963857187447488540) (lf 6241361933) (lf 6241361933)) (node (lf 1613893) (lf 1144016568389730362) (lf 1613893) (lf 1613893)) (node (lf 13282196222757233557544) (lf 999895883695128588) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3195205))) (node (node (node (lf 303109) (lf 94566925828124) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 1026933971449659420) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 1144039658134208608) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469257216176) (lf 828752502127525924) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 918813498284261508) (lf 1144008872278605868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 963864884029063212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 124806382223408) (lf 14564237461) (lf 14564237461)) (node (lf 136905775456473) (lf 1153042465382170712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671562903) (lf 113258623926350) (lf 10671562903) (lf 10671562903)) (node (lf 3959791645) (lf 6040322100) (lf 3959791645) (lf 3959791645)) (node (lf 122609976598687) (lf 124809469542470) (lf 122609976598687) (lf 122609976598687)) (lf 3244301)) (node (node (lf 87421577519247) (lf 94564442800156) (lf 87421577519247) (lf 87421577519247)) (node (lf 56630687899719) (lf 9298194943326812946490) (lf 56630687899719) (lf 56630687899719)) (node (lf 811083) (lf 972865489972428814) (lf 811083) (lf 811083)) (lf 3244369))) (node (node (node (lf 139269) (lf 117656804573212) (lf 139269) (lf 139269)) (node (lf 11611234443) (lf 125351037239324) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945543) (lf 1022425976460066828) (lf 122609573945543) (lf 122609573945543)) (node (lf 2007219) (lf 882806692772347960) (lf 2007219) (lf 2007219))) (node (node (lf 6420178585566483398790) (lf 126450682724357) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825639445) (lf 1144008871808335916) (lf 3825639445) (lf 3825639445)) (node (lf 119311441748167) (lf 17181925536) (lf 119311441748167) (lf 119311441748167)) (lf 1007707)) (node (node (lf 10805780631) (lf 125353251864666) (lf 10805780631) (lf 10805780631)) (node (lf 69823350956091) (lf 1117005965339246644) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859747) (lf 140754334482524) (lf 1859747) (lf 1859747)) (lf 3211543)) (node (node (lf 88521290481808) (lf 1116988373152940060) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 1026938369496236096) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 855771900063236116) (lf 1663147) (lf 1663147)) (lf 3195229))) (node (node (node (lf 1646725) (lf 837756401035460638) (lf 1646725) (lf 1646725)) (node (lf 792728653582860428) (lf 837756396002246686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092016033906830) (lf 1022431474152505358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 990906277968969808) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 1135009369605242938) (lf 10805715085) (lf 10805715085)) (node (lf 855785096216887446) (lf 95663551840302) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777753) (lf 1022425978204897318) (lf 1777753) (lf 1777753)) (lf 1720444884832075838)) (node (node (lf 102815008776331) (lf 1144039658604183652) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325151) (lf 1135032458745249844) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 8559982881516640485388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457327)) (node (node (lf 88253503491431971867082756) (lf 918836583665713180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 1135033558256894016) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 7231817313704694988822) (lf 16980484269) (lf 16980484269)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 927853678659469340) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 9371972923417646891086) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936145) (lf 936836693758705690) (lf 17248936145) (lf 17248936145))) (node (node (lf 11476885643) (lf 94566925893676) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904783) (lf 1134993975837982750) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 1022413882503069718) (lf 1728659) (lf 1728659)) (node (lf 17114783959) (lf 8560118009296671146032) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 139647037456448) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 918836583665713204) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 1022431477373730878) (lf 53332555816989) (lf 53332555816989)) (lf 3416479)) (node (node (lf 34636696870927) (lf 1035914782559158300) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681079912863791333380) (lf 9150512904345811009594) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915945) (lf 8560262104693537964044) (lf 136904835915945) (lf 136904835915945)) (lf 3162439))) (node (node (node (lf 1351813) (lf 95660598853639) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 117653784674332) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 9298276032309361573990) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 1044925284241702948) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 1135001672419278892) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854691524) (lf 124807724400708) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 136905641238713)) (node (node (lf 118208171532435) (lf 1117005966212005966) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362510365) (lf 136347495432244) (lf 4362510365) (lf 4362510365)) (node (lf 122609909481630) (lf 1022435876628267088) (lf 122609909481630) (lf 122609909481630)) (lf 3162383)) (node (node (lf 122608365592731) (lf 1135001672419213340) (lf 122608365592731) (lf 122608365592731)) (node (lf 98531217821732469624815622) (lf 963882476215304256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 140748226936846) (lf 1941731) (lf 1941731)) (lf 3359063))) (node (node (node (lf 598033) (lf 125353251864604) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 139646433230876) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967695) (lf 1044959917515800588) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023603) (lf 1044936279357980728) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574514024582) (lf 139646903238708) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416606359) (lf 8412679162496524402732) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415303) (lf 1022424878559035428) (lf 135804250415303) (lf 135804250415303)) (lf 2056379)) (node (node (lf 12416393365) (lf 138547391594586) (lf 12416393365) (lf 12416393365)) (node (lf 34638576082975) (lf 1026938369496236084) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 140753059471464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789)) (node (node (lf 10805772432) (lf 4295393308) (lf 10805772432) (lf 10805772432)) (node (lf 7047028807) (lf 6443188288) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 990879888884596756) (lf 7315693613) (lf 7315693613)) (lf 3490145))) (node (node (node (lf 1384601) (lf 918821194328277022) (lf 1384601) (lf 1384601)) (node (lf 1062944631225090188) (lf 86867861471262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 1044959917650018318) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114405) (lf 122060555944028) (lf 16712114405) (lf 16712114405))) (node (node (lf 14027071633) (lf 113258623778880) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287171734) (lf 7896044228741662457902) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691900403601495359512) (lf 140752723427366) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304358887615)) (node (node (lf 102265185853578) (lf 1144040758115811430) (lf 102265185853578) (lf 102265185853578)) (node (lf 4362592305) (lf 1135043453861691444) (lf 4362592305) (lf 4362592305)) (node (lf 128108608413863) (lf 855771899526365196) (lf 128108608413863) (lf 128108608413863)) (lf 3178809)) (node (node (lf 125905692598437) (lf 102261024309276) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638143177) (lf 1144052852273938496) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 828750302433181718) (lf 7449927759) (lf 7449927759)) (lf 3457387))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 1026915284316102788) (lf 1144016568389681180) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 6107553867) (lf 1135019264605634636) (lf 6107553867) (lf 6107553867)) (node (lf 2089199) (lf 990879889018814486) (lf 2089199) (lf 2089199))) (node (node (lf 1006739467) (lf 963857190736281630) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 837756398552432670) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858316945) (lf 1022408384810631188) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523817079) (lf 6789194542823244169252) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 125353386082368) (lf 1812111379) (lf 1812111379)) (node (lf 11511056563710483300376) (lf 1116988373153087534) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 136903762043033) (lf 1022431476434206768) (lf 136903762043033) (lf 136903762043033)) (lf 9445881521099733975230)) (node (node (lf 51129237069845) (lf 774706000279355420) (lf 51129237069845) (lf 51129237069845)) (node (lf 4765294659) (lf 963872580610555962) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 990879888347725836) (lf 1908841) (lf 1908841)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 1035940071326973980) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1035945568885276758) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919729) (lf 140748227035162) (lf 17248919729) (lf 17248919729))) (node (node (lf 80999653353768227677749252) (lf 963864887183458348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1116979577060278302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352149) (lf 1044959918186889238) (lf 14564352149) (lf 14564352149)) (node (lf 2039929) (lf 8560181070686570725444) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 1026932874152804428) (lf 10268876947) (lf 10268876947)) (node (lf 4362559541) (lf 1035930175722176564) (lf 4362559541) (lf 4362559541)) (node (lf 53332555702301) (lf 1022438074846249028) (lf 53332555702301) (lf 53332555702301)) (lf 3211529)) (node (node (lf 122606352326811) (lf 94561490010140) (lf 122606352326811) (lf 122606352326811)) (node (lf 15369543875) (lf 1135009369000984634) (lf 15369543875) (lf 15369543875)) (node (lf 9150634525732254580904) (lf 7969669057857863204878) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375437))) (node (node (node (lf 581639) (lf 102263641554972) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1144031961552699420) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 124805308317708) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1044926383753330726) (lf 811091) (lf 811091))) (node (node (lf 81605370723237347941498886) (lf 112159112134708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 918828887084367916) (lf 1466419) (lf 1466419)) (node (lf 1098999269854576788) (lf 124809066578008) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 9445854497302812360920)) (node (node (lf 1677910037) (lf 1026938371710943318) (lf 1677910037) (lf 1677910037)) (node (lf 3557138461) (lf 1117004865827602484) (lf 3557138461) (lf 3557138461)) (node (lf 193520556802136) (lf 124809469689944) (lf 193520556802136) (lf 193520556802136)) (lf 3326223)) (node (node (lf 7010483411371519295630) (lf 918829986595848220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127008023044291) (lf 963883575726948416) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 720660612706942996) (lf 2056431) (lf 2056431)) (lf 3293529))) (node (node (node (lf 1187975) (lf 136348368306204) (lf 1187975) (lf 1187975)) (node (lf 3288702989) (lf 1135033558256893980) (lf 3288702989) (lf 3288702989)) (node (lf 131405532684431) (lf 1022401787338113038) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 990896382364319806) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 927843786745823290) (lf 3288473613) (lf 3288473613)) (node (lf 16577405079) (lf 9298185928430976794668) (lf 16577405079) (lf 16577405079)) (node (lf 122609976533143) (lf 124809469263908) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345131228)) (node (node (lf 1269787) (lf 138547391594592) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 136347495645236) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 6051198665889813790732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326245)) (node (node (lf 12013838499) (lf 6442876956) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 139646433181760) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 999903580813508628) (lf 2072813) (lf 2072813)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 10847144904496058220550) (lf 6040322076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980291) (lf 9372062994310682837068) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 7305793441184017317910) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 1026907585385365534) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 918821190502973470) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 1022431474555158548) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 999903581887250468) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 136348368306240) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 9298086850338686091310) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388745191374922) (lf 1044959919931719728) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 17249067261)) (node (node (lf 1946329101) (lf 86865713807388) (lf 1946329101) (lf 1946329101)) (node (lf 14161600707) (lf 1035930175722225722) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 6789140486433576091660) (lf 66527500754985) (lf 66527500754985)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 963883575726948380) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 9372081014206750490710) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248690353) (lf 7969930273233320935450) (lf 17248690353) (lf 17248690353))) (node (node (lf 81000834017453136398098436) (lf 1035922481221517356) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 837764092583641132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482329) (lf 140752723329050) (lf 16443482329) (lf 16443482329)) (node (lf 13872496543863466033208) (lf 999917877820325958) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84023517438318590189256710) (lf 963883578881130574) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857197) (lf 112155286831156) (lf 3959857197) (lf 3959857197)) (node (lf 16980353229) (lf 140754334285892) (lf 16980353229) (lf 16980353229)) (lf 3326217)) (node (node (lf 105014166282383) (lf 927836086473162780) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369609413) (lf 1144016568389992506) (lf 15369609413) (lf 15369609413)) (node (lf 1007727) (lf 855771899660582926) (lf 1007727) (lf 1007727)) (lf 3490127))) (node (node (node (lf 1630343) (lf 113258623778844) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 136347495645212) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300615) (lf 1022418279878557708) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056437) (lf 990888685782925360) (lf 2056437) (lf 2056437))) (node (node (lf 113810124955787) (lf 8926216244) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824099) (lf 1026915279751872556) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 16846143648) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056315)) (node (node (lf 5972893717) (lf 1135024762768031830) (lf 5972893717) (lf 5972893717)) (node (lf 11658630516849915559964) (lf 113255738097716) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1876195) (lf 124809469722716) (lf 1876195) (lf 1876195)) (lf 3277077)) (node (node (lf 8191210140627843072142) (lf 95663954444316) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466154191170060422) (lf 1135020364117164096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 738678309751390228) (lf 1859755) (lf 1859755)) (lf 3473755))) (node (node (node (lf 1187973) (lf 139647037456412) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 774706000816341022) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 1022413881966198798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389599349) (lf 990899680899203140) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715087) (lf 1026922978682372154) (lf 10805715087) (lf 10805715087)) (node (lf 12819161239) (lf 9372080991117006307372) (lf 12819161239) (lf 12819161239)) (node (lf 9076770979996205891734) (lf 1022413883576811558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720444884832141422)) (node (node (lf 50029859659795) (lf 1135032458745249797) (lf 50029859659795) (lf 50029859659795)) (node (lf 140200551866527) (lf 138546787385396) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 6789077436038792790028) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 1351717) (lf 138546787024924) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 139646433230912) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 999913476418306068) (lf 15906676941) (lf 15906676941)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 136347495432220) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 9298122896727891165262) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040714415) (lf 855771900465889306) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403045515) (lf 1134993976442454046) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 86867861569566) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586579) (lf 137999447932950) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 8560081975002093977638) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 139646432968709) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 9298194936729743179822) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 140752723574840) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 1302559) (lf 86867458637852) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 918836585008037946) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638257893) (lf 999900281741705228) (lf 15638257893) (lf 15638257893)) (lf 3227973))) (node (node (node (lf 565253) (lf 94567060045852) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 1035941170838618140) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 9298194966416557129828) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362329948336) (lf 855774099891798052) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 7527046280383705464964) (lf 95666437521454) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 94564040212524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16443449493) (lf 124806919094328) (lf 16443449493) (lf 16443449493)) (node (lf 141303956283609) (lf 140752388325468) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 118208171548823) (lf 1026933973664432206) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389091373) (lf 6442975284) (lf 8389091373) (lf 8389091373)) (node (lf 140202699579551) (lf 1044959921408114758) (lf 140202699579551) (lf 140202699579551)) (lf 3260685)) (node (node (lf 122606218076311) (lf 1026915279751708700) (lf 122606218076311) (lf 122606218076311)) (node (lf 56630687948871) (lf 9298276008120105762874) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 990879888481943566) (lf 614443) (lf 614443)) (lf 3260753))) (node (node (node (lf 598021) (lf 8926216220) (lf 598021) (lf 598021)) (node (lf 11745452195) (lf 126450683084828) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967751) (lf 1022431474018287628) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056439) (lf 972878685319921720) (lf 2056439) (lf 2056439))) (node (node (lf 7600770206283894702214) (lf 136348368306228) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 918828888426643500) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (lf 1007675)) (node (node (lf 12416393367) (lf 126452763508826) (lf 12416393367) (lf 12416393367)) (node (lf 35738356146207) (lf 1135020364117164084) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876069) (lf 17181687907) (lf 1876069) (lf 1876069)) (lf 3227927)) (node (node (lf 10805821592) (lf 1135002771930857500) (lf 10805821592) (lf 10805821592)) (node (lf 4899528773) (lf 1117010363385823296) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 882793497827508244) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3318163))) (node (node (node (lf 1253521) (lf 837756401169678366) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907620) (lf 86865713987614) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 1022435872199081998) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 122059750637648) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 1135009369739460666) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270054) (lf 1116988373152989230) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769431) (lf 1022431475763118118) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529086)) (node (node (lf 837756402512576650) (lf 1144039658738401380) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551768223) (lf 1144039658134208564) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 747685508469276684) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569)) (node (node (lf 88255274378863047984037892) (lf 927843783054671900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 1144040757645852736) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 7969687076654419230742) (lf 15906480301) (lf 15906480301)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 963882476215304220) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 9298194954321929224270) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248936113) (lf 972865490777735194) (lf 17248936113) (lf 17248936113))) (node (node (lf 13624369291) (lf 837764097616855084) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 1144001175226941470) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 1022424877619511318) (lf 14430134467) (lf 14430134467)) (node (lf 2089207) (lf 999903583229427768) (lf 2089207) (lf 2089207))) (node (node (lf 83417800140907063963435012) (lf 927853682350473292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078634) (lf 963872580610506804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718605901) (lf 124809469476926) (lf 68725718605901) (lf 68725718605901)) (lf 3514795)) (node (node (lf 34636696838159) (lf 1116979577059786780) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953940559313576148996) (lf 963872581281824826) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 720657313769357326) (lf 16712016101) (lf 16712016101)) (lf 3211591))) (node (node (node (lf 1613957) (lf 95666571690012) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 117654187327516) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1022395190134030348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 140748495519780) (lf 958563) (lf 958563))) (node (node (lf 43433863553039) (lf 102263507337268) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 1144008871808237612) (lf 11879702673) (lf 11879702673)) (node (lf 990910679371776148) (lf 138001863934020) (lf 990910679371776148) (lf 990910679371776148)) (lf 141303956185305)) (node (node (lf 14429642899) (lf 1135020364721520718) (lf 14429642899) (lf 14429642899)) (node (lf 8389140533) (lf 138546787123252) (lf 8389140533) (lf 8389140533)) (node (lf 139652943757470) (lf 124809469624400) (lf 139652943757470) (lf 139652943757470)) (lf 3211535)) (node (node (lf 105014031999119) (lf 1144008871808172060) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821735768226848774) (lf 112156226453568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056429) (lf 999890386271125518) (lf 2056429) (lf 2056429)) (lf 3424599))) (node (node (node (lf 335897) (lf 125353386082332) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 1035953265466703900) (lf 12550758539) (lf 12550758539)) (node (lf 122609439695047) (lf 140752723214348) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056419) (lf 882809991307231294) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 139647037456436) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 9298122878036193493036) (lf 12819308711) (lf 12819308711)) (node (lf 119311441649815) (lf 1022425978070679588) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 14563877013) (lf 139646903238746) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 1117010363385823284) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 140754334580840) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 1335331) (lf 112155286732828) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 125351037190208) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 122056529313812) (lf 8389501005) (lf 8389501005)) (lf 3514795))) (node (node (node (lf 1646745) (lf 918821194462494750) (lf 1646745) (lf 1646745)) (node (lf 1062946280693858444) (lf 1116979577059967006) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553310987325458780586000) (lf 140752723230734) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1044956070567280732) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 117656670355520) (lf 14027202705) (lf 14027202705)) (node (lf 1107989973884518550) (lf 837765194645454894) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900407449987383320) (lf 140754334040102) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 141304358756543)) (node (node (lf 102264984453258) (lf 1135043454465704056) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738356228145) (lf 1144050653250650164) (lf 35738356228145) (lf 35738356228145)) (node (lf 131407143297191) (lf 882793497290637324) (lf 131407143297191) (lf 131407143297191)) (lf 3211577)) (node (node (lf 774711505958748292) (lf 1026922976333217820) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443769540) (lf 927853679464792140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735119) (lf 855771900197453846) (lf 8523735119) (lf 8523735119)) (lf 3285391))))) (node (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 112155286831132) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 1135019264605683788) (lf 6107521091) (lf 6107521091)) (node (lf 1958095) (lf 122056529330198) (lf 1958095) (lf 1958095))) (node (node (lf 1812045835) (lf 86870344810526) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 8412553054010376405022) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448521) (lf 1022418280415428628) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 999895885305741348) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 126450682822661) (lf 1812127763) (lf 1812127763)) (node (lf 11511308765289616048152) (lf 1135002771931004974) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885001) (lf 1022435874480783408) (lf 16711885001) (lf 16711885001)) (lf 9445881521099197104318)) (node (node (lf 1946378253) (lf 783713199668314140) (lf 1946378253) (lf 1946378253)) (node (lf 13356277955) (lf 102260621705274) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 122056529248268) (lf 66527500755045) (lf 66527500755045)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 1117004865827602460) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 9371972927815693402198) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248886993) (lf 999895884634652698) (lf 17248886993) (lf 17248886993))) (node (node (lf 81000833945388945089052676) (lf 94566926204972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 1144001175227154462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787653) (lf 140754333909014) (lf 14832787653) (lf 14832787653)) (node (lf 66527500640313) (lf 7969930296323065118788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83572884127876) (lf 1035940073407561804) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362559533) (lf 1116994970222805044) (lf 4362559533) (lf 4362559533)) (node (lf 68725987057693) (lf 124809469526084) (lf 68725987057693) (lf 68725987057693)) (lf 3227913)) (node (node (lf 88521357582479) (lf 837764092583575580) (lf 88521357582479) (lf 88521357582479)) (node (lf 13758963909) (lf 1144016568389943354) (lf 13758963909) (lf 13758963909)) (node (lf 909421) (lf 720660612304289806) (lf 909421) (lf 909421)) (lf 3457357))) (node (node (node (lf 1171591) (lf 8926003228) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 6443188252) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1022407284762116108) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 828759099197292592) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590043142) (lf 113258623778868) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1532083) (lf 963864884029161516) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 138003206111320) (lf 1761367) (lf 1761367)) (lf 9445854497302812360888)) (node (node (lf 3825410071) (lf 1035945570965700694) (lf 3825410071) (lf 3825410071)) (node (lf 8389042221) (lf 1135019264605519924) (lf 8389042221) (lf 8389042221)) (node (lf 193520556802128) (lf 1044959922616074328) (lf 193520556802128) (lf 193520556802128)) (lf 3178773)) (node (node (lf 8191075032088930599054) (lf 927837185984806940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127008023109831) (lf 113255738097728) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 6789095454835348815892) (lf 1958091) (lf 1958091)) (lf 3359067))) (node (node (node (lf 1253511) (lf 136348502523932) (lf 1253511) (lf 1253511)) (node (lf 3020201997) (lf 1144040757645852700) (lf 3020201997) (lf 3020201997)) (node (lf 131406606491791) (lf 124805308334094) (lf 131406606491791) (lf 131406606491791)) (node (lf 1728691) (lf 122058542678078) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 102263507599418) (lf 5435957261) (lf 5435957261)) (node (lf 12819259559) (lf 9371972904725949218860) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061571270) (lf 1044959919126413348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606975724)) (node (node (lf 32437673631771) (lf 139646903238752) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 138546787336244) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 6789068428839538032652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162407)) (node (node (lf 11476983971) (lf 125351036878876) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 125351037239360) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 7305793440084505690132) (lf 1941709) (lf 1941709)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 10847144907794660253702) (lf 6442975260) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980235) (lf 8412679181188222074958) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 747685509408800794) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 1035914784774340638) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 927828389891932190) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 124809469132820) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798679) (lf 999907979933827108) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 136347495432199) (lf 14161191059) (lf 14161191059)) (node (lf 136351858360472) (lf 9150548926545760272430) (lf 136351858360472) (lf 136351858360472)) (node (lf 12765696388745191374874) (lf 140754334122032) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17249067257)) (node (node (lf 51129237020685) (lf 918821190502694940) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161633475) (lf 1116994970222854202) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 7231862344203410636812) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3547567))) (node (node (node (lf 106501) (lf 86870344319004) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 113255738097692) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 125351037239386) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153052362330144976) (lf 999913476820959258) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 112711552835723) (lf 1116987274514333740) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 94562295382060) (lf 1450033) (lf 1450033)) (node (lf 14832836757) (lf 124805576917028) (lf 14832836757) (lf 14832836757)) (node (lf 141303956299993) (lf 8560262142076933308496) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10256777027746147745798) (lf 963883579015348302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3959857181) (lf 113254932676660) (lf 3959857181) (lf 3959857181)) (node (lf 16913244364) (lf 1022431477910601798) (lf 16913244364) (lf 16913244364)) (lf 3178765)) (node (node (lf 122606352326799) (lf 963864884028997660) (lf 122606352326799) (lf 122606352326799)) (node (lf 8412634141899923931268) (lf 9298185936127558189114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 891800696679612430) (lf 909387) (lf 909387)) (lf 3178833))) (node (node (node (lf 139271) (lf 113258757996572) (lf 139271) (lf 139271)) (node (lf 11611234467) (lf 138546787336220) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945547) (lf 1022421578413490188) (lf 122609573945547) (lf 122609573945547)) (node (lf 2007267) (lf 122057603153968) (lf 2007267) (lf 2007267))) (node (node (lf 113811198697611) (lf 8926265396) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824083) (lf 1116987273641459756) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 127558583844968) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1024123)) (node (node (lf 5973155865) (lf 1144031962022789206) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 1026933971449659444) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1044959922884509788) (lf 1892579) (lf 1892579)) (lf 3293461)) (node (node (lf 8191210140077751713934) (lf 1026916379263352860) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466157489772093574) (lf 1144027563506122816) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056395) (lf 792721505279934484) (lf 2056395) (lf 2056395)) (lf 3490139))) (node (node (node (lf 1253509) (lf 774706006252159006) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 6862972508620426952734) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 1022424877082640398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131109) (lf 122058945331268) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 1035930177937129530) (lf 11879456911) (lf 11879456911)) (node (lf 16577454247) (lf 95661807009838) (lf 16577454247) (lf 16577454247)) (node (lf 9076798002144061472918) (lf 1022418281623388198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544902529086)) (node (node (lf 50031738740763) (lf 1135032459349426276) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 139646433230900) (lf 12819226783) (lf 12819226783)) (node (lf 57731273252903) (lf 720660612170072076) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)) (node (node (lf 55528357437477) (lf 139646432870428) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 1135032458745249856) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 720660612841160726) (lf 15906676909) (lf 15906676909)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 138546787123228) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 113256140849230) (lf 1679437) (lf 1679437)) (node (lf 17248936169) (lf 882793498230161434) (lf 17248936169) (lf 17248936169))) (node (node (lf 11476787339) (lf 1134993976576671774) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 1035914782559436830) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 1022407285433204758) (lf 1761491) (lf 1761491)) (node (lf 2040055) (lf 8560118003799113007142) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 139646903238720) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 9298276001523035996206) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555817037) (lf 140754334187576) (lf 53332555817037) (lf 53332555817037)) (lf 3195139)) (node (node (lf 17044242358287) (lf 86867861291036) (lf 17044242358287) (lf 17044242358287)) (node (lf 55530505183301) (lf 7896134307331279798330) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835916005) (lf 999903580276637708) (lf 136904835916005) (lf 136904835916005)) (lf 3293509))) (node (node (node (lf 1155205) (lf 95660598853637) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 1117005965339246620) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 9371981942711529554020) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362061512880) (lf 990882088713158692) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 918828891447050372) (lf 837765197128482862) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681310224) (lf 94564442865708) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832672917) (lf 124807321747518) (lf 14832672917) (lf 14832672917)) (lf 141303956283577)) (node (node (lf 14429659287) (lf 1026933973798649934) (lf 14429659287) (lf 14429659287)) (node (lf 8389091357) (lf 125351036977204) (lf 8389091357) (lf 8389091357)) (node (lf 140202699514015) (lf 140752723689542) (lf 140202699514015) (lf 140202699514015)) (lf 3293453)) (node (node (lf 105014032031887) (lf 1035922479140667420) (lf 105014032031887) (lf 105014032031887)) (node (lf 98530627489893313900199942) (lf 9372080998813587701818) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133264657432618) (lf 122056529264654) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293521))) (node (node (node (lf 204817) (lf 9060433948) (lf 204817) (lf 204817)) (node (lf 12550791339) (lf 136347495694364) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 1022435872064864268) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023651) (lf 990893083829436472) (lf 2023651) (lf 2023651))) (node (node (lf 7600842263877932630150) (lf 138547391594548) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557072917) (lf 963864884297777196) (lf 3557072917) (lf 3557072917)) (node (lf 135804653084887) (lf 1022413883442593828) (lf 135804653084887) (lf 135804653084887)) (lf 2072827)) (node (node (lf 14563877015) (lf 126452897726554) (lf 14563877015) (lf 14563877015)) (node (lf 69823350956079) (lf 1144027563506122804) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731139018789) (lf 17181728990) (lf 57731139018789) (lf 57731139018789)) (lf 3277079)) (node (node (lf 10805821584) (lf 1144009971319816220) (lf 10805821584) (lf 10805821584)) (node (lf 5436416071) (lf 1135024762163740736) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 936836693356052500) (lf 8389501029) (lf 8389501029)) (lf 3375457))) (node (node (node (lf 1384593) (lf 86870344597534) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 963857187447668766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 1022438071222370318) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 990910676015480920) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 1144016568860000314) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287270038) (lf 837765192497971246) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769417) (lf 1022435873809694758) (lf 66526963769417) (lf 66526963769417)) (lf 141304358953151)) (node (node (lf 86871821664394) (lf 1135033558861054054) (lf 86871821664394) (lf 86871821664394)) (node (lf 1144019321196232862) (lf 1117019159478976564) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777063) (lf 792721504743063564) (lf 131407277777063) (lf 131407277777063)) (lf 3244337)) (node (node (lf 88255274414891845003001860) (lf 963872580610506780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 1135043453861691456) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 747685509140365334) (lf 1957999) (lf 1957999)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 112156226453532) (lf 3288670247) (lf 3288670247)) (node (lf 51132458639373) (lf 9298276019115222040654) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248919785) (lf 990879889287249946) (lf 17248919785) (lf 17248919785))) (node (node (lf 7453250302387237781643) (lf 94566925991980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 86867861782558) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 1022431474689376278) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 999913479236878398) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 963882479369502796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998078618) (lf 102260621656116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398229021) (lf 1022425980218163268) (lf 51133398229021) (lf 51133398229021)) (lf 3547567)) (node (node (lf 88521357615255) (lf 1134993975837704220) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953940561512599404548) (lf 9150548933142830039098) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835899593) (lf 720658413281001486) (lf 136904835899593) (lf 136904835899593)) (lf 3260743))) (node (node (node (lf 122887) (lf 8925904924) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1035945568885194780) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 1022398488668962828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 828753601639153702) (lf 958547) (lf 958547))) (node (node (lf 43433863667727) (lf 102263641554996) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686313) (lf 837764092986343468) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854691476) (lf 124807858618438) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 141303956185273)) (node (node (lf 14429708439) (lf 1144027563976278094) (lf 14429708439) (lf 14429708439)) (node (lf 4362444829) (lf 139646432968756) (lf 4362444829) (lf 4362444829)) (node (lf 139652943691934) (lf 1044959922079203408) (lf 139652943691934) (lf 139652943691934)) (lf 3244303)) (node (node (lf 122606218043535) (lf 95661001654300) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 112156629106752) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941707) (lf 7674638246268285353998) (lf 1941707) (lf 1941707)) (lf 3211609))) (node (node (node (lf 598041) (lf 126450682527749) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1135032458745249820) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 140754333827084) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056403) (lf 891817190561988670) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 102263507386426) (lf 1140973581) (lf 1140973581)) (node (lf 12819308695) (lf 9371909854331165917228) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631495) (lf 1022431475628900388) (lf 122609976631495) (lf 122609976631495)) (lf 14020088513050675347548)) (node (node (lf 12416458905) (lf 125353251864672) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705567) (lf 1135024762163740724) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705812644005) (lf 720654015100207116) (lf 134705812644005) (lf 134705812644005)) (lf 3227941)) (node (node (lf 2617548835) (lf 113254932578332) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 126450683035712) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 140748226986004) (lf 8389500973) (lf 8389500973)) (lf 3391845))) (node (node (node (lf 1646761) (lf 927828393583034398) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 1134993975837884446) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 140754333843470) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 140752253616220) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638256168252850316) (lf 8926216256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 9150422825756193669166) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 1022418282294476848) (lf 16711885015) (lf 16711885015)) (lf 140204310257855)) (node (node (lf 837756402512576650) (lf 1144050653720461432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543153) (lf 1144052852273938484) (lf 4362543153) (lf 4362543153)) (node (lf 9076870068535266394310) (lf 891800696545394700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)) (node (node (lf 8412490009117514285188) (lf 1035930175722176540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 9150512914241415659596) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 891800697216483350) (lf 8523735087) (lf 8523735087)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x357467585571a59238607e864d0caa1b1c11f8ef101023c1447085c50cba19542c0804d0db623ac19588ee91d7357467e856f1a71238611f80810db6238245fc9050cba19542e286db0c9a24dc475859d0c6218bc2b286c7047e03f401e8081122622fc470c8e10662230a45fc6db067a0cac45f49138db623d647a8913064a2362475c9050b8a2494475823f0b4618c2482c6550b8a19342d0862f11db0fdc36248eb926e23ac4b88bef0db623b4160890492e323ac49b85d10b8a1b6c31a8bef11da03dc13c890597160cd456648ed9206241404048eb926e17442e286db158218d44758baf12de25c404080f704f22b92475c6db065623b44758cd3164703ec0404ac1926e1b6c591834106562b0447688eb1f792c8e49b86db175e25bc4b8808105822b961938ae4924b24dc32a864d0d8e168c2d08d1716460dfc6698d0f0c562492591cb230db62e2a591cbef066e284249bc6db1de2167449b8baf16e60c945f749378b3a24dc19e832b16453bc632a864d0d8a058c36349379de20cc45c549258b9e171431a8d41124a03e40408efb008e34e42368c7f088e24da7e5c5090d913f263ae87249f8f057c7e2c0fb03b53efe7df87269f8703e47e0c15f03b53efe40187b29f7b0b0404049259a82173c01e8037087e34b462f841b12493eee02382ac8ebf200c3af4fb992e625d40404fb781e202027dac163010105ee27f84ea82f305ec01081789f670aec7d8c60905513ebe17e82f5022205540a044c5844a07ca25ec4bd0ca213127d6c2cf059a1032773c6d90d32182c38147c78a8e3b9c3e347dd81f207623dec80b0f791eb63ee87ac8f1f058c11f80fd01011e1e3c787868fd31ffc3f44fab878e15fa7d4c4930a193e9e36a816f0a213e960d281d49f4707546684f4984ae1b6c1638f489f431a2c2fc86ec9f3f03bc06a4f9d876a15c27a2c7db1e890e8e32982cd09760e8c0164f9b8a4a17840518ee29f3308fc1874f55890611b23fbc3f501011f263e487f71ea91ca639480628f031f543c04f978bce18ba7cac7fb0b6d1c0630287009f27182415248178d361c0238dc71b102d3e461638f309e731b4c20185dd1e713e3e12b85d49f1b10342ea4f8b81a211ba7c4c3ad08791c8636987db0e423d127c3c3a709753d9e26586ed1ece1ef27c2c2510f493e0e24b84ea8e431f1c37687210c76205436f4f8190461f1a7a2c6d30a22143c2d78f448de71b443794f7f80f201f40e94f7d878e075a7bdc5fd0de53de60ea8e828e0f18143834f77817e36da3edc6cf10422094390871b102a1f247bb471d8e3a1f6a7bbc5110a1e16a431f86de9eeb04440bb4f7386ca3d027b8c5e50ba91e9636d82c70f493dbe36d82c706ca0c7a763c6db1d8d126624c849b00593db636d83671d6d3dae351813f05f913be09f84e989de19642744f698c0e17527b3c80b104d3d96209841100593d8e36886df1e4a1bbe368868b0bf21bba7b0c2410b4915d62a585749ebf153c30683c70d3e160a7aec40b1e753d6e38687029eb30dc43814f578a9e154c10c4ec59d8a1bb27aac50d0c8a16da7a9c5e91e1a09d415d82188f9f1c743e74f518bba14747a7c6d11e9a1b7c40a87210f8e20843c64f4d880a17f4368863b0c7e1bb4772850c9e9720643e4440d881e10340164f4986c60c72772cee50f913d1e0148176871f02741c7811700593cb679688269e8b19043764f438aa2154c0164f418db60b1c1914f3f8d1a1bb23d3c7ff0f4d3cf624b84ec9e7717d47844f39904a1c6c3e488210e42205428e86df0c7e143279bc6d10ddd3cd62a6867f0bd6159a799c0d104ae0da41544f318d4604fc17b4f259e4a2082797c66709e13cb640587e69e5705bc71047a586ca0c72376c6d10dd9108628684210f8e208c3d24f2982c60c3a793c7c71e4b208c40a47738ffe1dca791c7730ffe20a2394c7fd0e513c86165866902260bda78fc38707953c7601d823103c20802087c0f903b50436087810d0cd13c6e351814089af00e4165812683af1a840eb44d189a2135c3344f198072056c0404f178a9e15f42ea4f1583c207f2789c1e103fd3c462a68551075d3c3e72f83db1cd13c36119823104e93ae675c8f0b079e0f34229838708793c2e1f483eb08793ae622e8eb89e131b6c12885d49c8b058c1fd8f049c7738c4722821d1c7538c611182291c613c1e01b8271086a02d2782c04b046a0202781c22b06fe0c12780c10b02b6049a77fc8130ee93bf627184df0cd13bee02683ef01013be608b81769def042c0934ef5816202cc2fa82749de703cc0e840b1806e02c23aec8130eb93bc62ce8b369ddf057c0ec479b90221e6a776c25104f609d4190808f01ea02ca775c3f901013ba627985449dcf208c3eb4ee58e3620920e7c13f039d3b8e23b840108413b861e0802c9dbf11dc2a34ecd8a9219dc2ed8ecc9dbb15342b24edb8d4619a23c6c6d10bfa101437686410a191c7e38f878c9db30fcc3624ed782de0c5276ac2c70cd13b4e75e87d69da315341d6856a9d9f1b6c163831c8f0720643c14ecd83e21572765c4770a853b2636887c70f921c8438d8815104a1b7c2d386ec9d8f0b1c18f4ec58b6e209440c87f69d8713d43448ec18ce23afe18086ac9d7b208c4104ebb8d021ba20ebc54f0c1e085c2c141d583aa01d40eb4eb987160f4275bc69d0e11) (ReplayFast.packedGroup 6 0x3cce30a8f32a03317f479f4f1384623c4a780c0391e013bde01c8ef69e0f03dc7834219809608621e6c04d07990f4602683d0879701341e543c9809a0f221e7c04d079d1c1636c87048e071b6438147098db21c2275bc6d91d6d07fe01d81fe86471b6c19140b7806e02da059c037016507ae2a981ea872315441c841278072049a06bc04701ad036e02380da8b07153c2c141418092050206cc04701b1034e02380d281ab011c06a40b5806e02d205cc0370171159e2a685668ad315342b445818a9e16022bfc54f0afd07f601d81fc840b00ec102420180760802101c03b04050ebe01e83ae863b1b6c18e431f8db60c7a190c6db064115ae2a6856a8dd31b5c37446e78dae1b9a372c6d70dc9007e01d801e8c9b178c3264d418bd235027abc04b1ead3c4601e8f108e2b1c54008501781a6025c80ac0990ba9404e1e68551071a19a2808cd6b1b8206046f7500f8cd20464804500d8b9a097412d86692017127424f802ca01317342e5809f1e85401e0148021082915ce2fc8572a00b1134801c38b0795400604c80d49fff095c1b182a89dff153c10b8efe9ffb19ec2ce86c49ff70b1c1b28f6a9f571a54303854f0b323eaa7f7cfef1ff301342744ff78aa6173410082769f9719f47e54fd785823f5a76cc68b0d1a30a2185c30d0615159633d8ed90ac93fd634a867d1fe713fc3644ff18bfe17e458a4e379cda155c71b4fef8d2a13a4275838d07953fb624b84c09fd705840ed4fe982ae05543644fe78a0a13b27f2c67d094e19a27f1c607081611ba185c30b01013f8634b85a306161b1a00fc069003e08027efcd7b1ba6063c7324fdd9b4e357c0c08d9c9fb7006c00e81769fb3181c24186349faf181c244863482671a5c186813305ed3f5630385a1090e18ba7e9c54f1dfd3f4612882769f9f1a443fc4fcd868e227a7e4cc81188a33ae0c08ca8920b33ac48288c11f7f0d0c41f4eff8b321a4c3f34905920a3bc6037806d03b52416675803d0c9a241419e89029a5b377c6c581811c49241667589051cb607c46964e5b867a227a729c5990c0618c271ec4930a1d1eae3ff87aa9afb2054410c82310421bb2482cceb1afa241470bc33111bd241601b803b120935f619e8cea9abb00e401b803d1baa35f40c08e169ab300dc01d827a99d733ac48888d7067222c401b803b04fa01bc0874d41806e00ec15d824d04ed33ae6758d2d807638f2675c03d0c9a25bc46b81f111622ebe46b8baf1221317e33384c0975f00dc01d827b04a2238a482c25104f5238e19288f291c3087467c48bf975e018a45cc063175e02b23fdc06d00e20b0a3fcc6050e051f9e30185808fcb14d438047c99cb6155c72947a9864a235a37ac9110672235a326c54d0c991b3616382f48c9b19ec2ce85648b6f14fc741444b9042208c3eb854684931b6c2e285cf0ba21b3436c8905117e23842c28599117200f401d80370896193423a862b04ee16dc24184430a2a0922326c037007a173c21f8d2d1251112e32688b9006e00f44708599117e173c2eb8673089610fc01b803d0db21bd4696892a8deb00dc01e86db1a5a249c471892112460d4c28c8f62889722fc2eb88b9006e00ec01e88e1120a17442e7862b04ee16dc24184430a2a1bd462f844a8deb00dc01d86d918be22ca326c8b9006e00ec01e88e10b32161445f89050db21b342e885cf0b8a1b6c6a084750c5609dc2db848308861454124864d19d622ca326c5d719d6112e4518f4f114d09262a4895b130223cc4bb88b1127a092434585f90bb610143e488190f521f94412844b0ae61bd405d8287040e0a9c45d45b78c5616642c285490db21b3432f86550db635642ec864d12b6260447989771162100c124868b0bf216dc3fc87fb10161ffc3f387cd0ae20ec4201806d12ca123c28b8fa91f4e253444a85331a1f13fc273464d807200f436c86cd0cbe193433984c30982145427f8ceb1166229c45688a508061a2c7648fa899d700dc01d8c5e8fc71ffc3f14c5f9a1e33ac1318c5e9ab3238c49483351141350645c8037007a173c21f8037007a23e4696cd411a5a106c62f473b807e204439d80c29a971b6436d829306ed34e62fc85708e4f200c393806299a73efc0314a7194e20d745404ca780c63f240f94b8b9e3a0be23f0c7e11016206a45cc64d0caa241447085a30b8a22e431a8b8b18fe334a147c28f043131fe48988ef0d911d46408875091df057c4774b8b8b8a173c023804d08da2e2c3618ca71a96350469c844718fd352e32f8049009a1954276892f1a96132469c4ca78092329a68bc5191e9d2fbe22384c9125d22e6470890517de22e267ecae5157e0cc45574ae5866a0d1c58c48b98caa193457286c90c56168c45c830d010122e66a58d0f0cbe19542e885c50092011c025804d194e31fc67e82a71a7213b414184c911711efe3df874990261d225f7c0fb19a51cc63988eff05712ebe492872495cb2ebc24484ff0db22b925d7c6c30b4614240408b8b8096012432a866105f12dce081812c95cb14e46ac4ac18092012c17e497186760cfc55d48018cee192640588010c911f0640187c0926f204439d492590261cc2489c16111df03e404048eb8092012c17c48e1917e241432e86550b8a1934318862f0d8e3bc411f80fd11c223bc0408f05009a1604475897891c32384477c03b007a)) (q (ReplayFast.packedGroup 6 0x207440a87e30fd23e042ac855d0b1210242878495080d10265f28ae3067e2942203c0330a22143c2d78409080e19042ba804303be1c543d7847f19812b7e2b684830c0e179c319823f009a102c87e834f07522b7c160830b1e16145461385d717a60cf45ad4c27984e19cc7b18a4506922d82613cc2716b619d47b14adf8ada102c1a78cfd08de23bc28a8ade87533b741d48f1499fb0a4c07782c295bf33f456f834117b244145e94adf99fa2b7c56d91058ce63d8a67ec5d70bbe2b6a40cccfd10320cac19e8aaca2070d044ed510186920cf44d450ff990232bc62282d704ce2aea87ec03d006e10fa87dc5510cc60f34299846f037a13aa87cc44b0de5133e1d884cea1ef094487887d0a1eb1b6c1638edaa1e709447a050f18ca60c8286ac2c721a93e567ca82a8a1df03cc05c50ed8c1a08542c150eb8e921d4a874c08f02ed439e04a8176a1cb03ac05c50e38bfe3cda870c1971b59437e16382f6a1bb1c742a250db858e0d9c18f50d98e6a1d3286bc45d09d943561b190d384ae0c8a868c4030845433639490cca19f1a1437850cd8f8613ea865c68d0de1432610b82fca18f04440a050c58c8216bc286428986aa091c14450c39056207c860c6f30de2169c85fc63b0dbd42f630890b38d3a0d9c38147d18be61b9a3c3c7d10f9e1e1c41590b2a177183485cc69f078e15fa85bc1f10cee156a85ac16f21670d7c37986f10b62190c18a50b186c242be2ff86f2a15b11dc70d48138d3a184c40950ab85920862854c24d04f1429e12682a8a14b09342ea50a3892e19a2850c6830cd1427e309836b0e1102fe05f8dbaa13b100c7d3509b9dca144284ccf650ba93c9636f8f250de1418630690608b6716cc2865097811a00b284ac5df0dbd424e3ed86f09ea718047a945b582de0c542da8fa6851302fc3008288a1231c9c39f50278cda409a847c5d304f14236079843ea11701dc03d81d2a11301e41d750878a3639ea842c07903b1420e24b84bea1033c9c288480f8e3a203a83fc5ef0ad541f62d486dea0f718542ea50798de241de7698544a0eb094418e4cd399a611fa839c3590de141c63e7882b0de141be342866d1af941b62eb86730dbd41ae04b80daa0d3096c833c25d0931419604880b0a0c7147c2885061878e11a26becec90a1a16a42d78d7d0dbd417e14c85d4a0bb13d42a2505b8fb21f5c38d8ebd0dbe169c37650599d7a14342d786eca0af0ec42bf50558f9e143a829c1e503f941461c383c89fef148c81384771fee207a2cfc59f0afd413e40f86dea09b3d2c286504b87321e2c031459f8f32161435445658b3e15921d4c5ed07523b72824c257055940be2f5902ea08f025406950458e36201a747c3b51d1d410e33785870d5541063cc87caa07f132c3de87caa07b00a481dc15b024d40e612b831ca06f025406d5035821a049a15bc7250ef20ada819c12f20631d4438c502f8cfe3b727c4c5ed1f1140b604a80d4a057145c20187fca053145c7d750278a4640962ee86dea04717b434183ad1db940863368fe78bba14747f3901f9e4e1b7a80ec0f101b1406e2f8852d0dc9405e07d81d29fef1c742a14fe7892614747d7c4030a193ea6202850c9f3b1c943bc82b89f2b03b40404f5b89ea1aa27acc7bd09953d4e12387d488d7171c2354f15870e0f321d1c2cf07453be60dd8176917300bc45c44218da61082776c6db1dd93bd602390169daf15347fb4eb995823eba71ec04b1ea534e601d8f1496e700dc77a45658a9a1592572c68f1f3923be0268eb890471b5476b45738a9615ca40cc34115c9204e36c8f58902301045b9480b8a9634e23f2c6d90fc90a3e025828e901308fc47748038da238f23ffc6951fcd1ff63698fa8898b00cc26247f58db23d6a3f9c08f1df115662a48558823b00c408e45718a9615c20fac03303e907de01981f683e700cc0f9439f806a0e7a1cdc03507350e6601a8398873b00d41ce40a9805e02a2055c02f0155029601780a4814f00bc05340ad805e02b2097c041025d04b6020812c82630104098412b808204aa090c0310241030601f80c0818b00fc06240c3807e030a064c03f0191031e01f80c68417010c105420d80860832104c0430411048e0188122874300d41d0420f8086083a08fc031023d0ee602283b8877701141dd43b7808a0eda1dec04507791bc636886f08fbf20643ef47bb90461eea3b6c7fd0ed91d863fe87608e6b1ff439a47f18ffa1fc23a0c7fd0e811ed63fe87b48f3f1ff43cf47ef90061fba3cac8030f291dae401876a8eab200c3aa474b90061d2a3eac7ff1f291e6640588088f171e2c3cc47d38f161fd23dcc78b0f711e8e3c587a28f271f543f947898faa1e223bcc7d50ef11dbe3ea876e8ec71f543b1471790261c5a3b3c8130fa51cb640987928e2b204438a472b90221d9a031c72d00c51c9639580628e471c9403147198e46018a008c71900211c5e38b80109ef71b447bd43158daa0c5236fc6cf0dbd144636985108a271b4c289450d8da61432287c6d30a1d156e2a4855a8abb15242ae5003809a400a802c04d2009400602390009faf17a47eb4fcf8db23f3a3fcc6d90ff13e7e0238f9e8fcf153c3f34fe389063f8a7ecc5e71fb1092636b82489f6709347d947078db21c1a380c6d90e01205e36c88169e37012478d4ebb8dae3aea78fc04d1e3d) (ReplayFast.packedGroup 6 0xe365f98bb3064a2de2145c0530bce120c30387b70c660a2c0e1838c8517120c30385e70f6e18cc37e8053081643f4236804d08121adc3588c2705161b6c1d48e3106ee0efc15e830a87530b74205846d009a14cc64883a918d210fa145c04d047e102c2ea828b09be0b6477e90128813120c30385e70f6e18cc0298409184f0b8416e87e6881308fc37e840b0e261b5c2ea828b0812137e03c83e9058609a421f440988161bf438986d70baa0a2c26f84091ec5137e36b804d0dfa102c87e88ef0882138c29984df01221a041bb83a30cd11ede35f86fd0bce1c4c34087b70dd12b8e0708e4a8fdf022406147c581c636aa3dbc6bf1e291c8603a80b08def087c10745918d42160a029c40b0906181c2a7854d0cc6195c02986bf048616941f7846d08d2070c64a40538702120c2f386070c66014c2c881c30ded164630384830bce0e0431980530a9e0b7411f86570a9a154c205846d08de43ec37e83e91e1610fc5ad85910d4a3c522c8c4830816181c236854f0cae43ec1f483d3184e11ba029c54f05ba102c87e8417088a2b8c0268cbd08de1bf463a8721087e330c64883e90e26131c27288090d4a324c020814900a60f9c1f18d3e80a713ec3e287c30f261ed4029805908fe33d41118d3e80a716440298d3e8e43111420582dd15c632f423786fd18ea08fc2a68553082e03d45ad87210d4a1edc7778ccf00860f9c11185910fde1ecc660805388fe015c0298cc68f6f335467a8cf918d608a41f180e30b2211fc3c987b68e43154c2a6823f16b603d42058cbd08de1bf402682dd21fa105c2228f83101202040a1872119aa33d467c8c6b006608a41f1803f198d1c86327823f081632f423786fd0e263e0c07a804d0dd210dc87e80810286154c2a68b5b082e1114021872118f634a469f8ce701c600d41ef821d19a51c86021840b21fa08fc02680f508de1bf47c1808107ce088c3904f83877e14f2390c40b08de1bf438982dd0c9e105c222814302b6057c37484370e4200c46608cc799a6038c6334c75847e15342a984171a7633dc6a3822307ca31d4071847f0f661dac3f785910d4a1c4c6618b5b19c2077c1064cc38a5a110265ec6570a9e102c23180ef052632140698c91011a10fa571c5cd0cca102c236846901de0a4c37e8377208e0c821c0c4830816181c1c0846d08d2070c57186630cae325637e82df09da14f2571c4830816181c1c0846d08d2070c37e85e7071a18cc35f8ae30dae1c4a571c2430d7e070c2ea80970536034c2e8c075061d0e3607782931a963bd21c0c56d0906179c2058607009a0e042638c91087e0e342e886a50e1e1afc35b864d0c660b7457185d51c6231a423181ad199931a60ca840b08de07040d88cc70cbe03d411f84c11e320f4c634826d040931a60ad81270202330c71d8c95197a31a40208149025600d407190309c63352c29e846e95c7102c2b684c7192210fc16e823f0aa2154c1e68b5b07a62b8c231853d184f07040d88cc5198232c465d8ccf1c6232bc6498c67008600d42ab814901c61c943c9859295c715b4263840b192210fc07a846f011a0a4c06986f7835a332a2e8c5e70906102c2b68381098e324421f86070ba20e345718c270dee18ca613c24307de16942a685d517a71b6438946f78dee1c4a571c5e70ada131c648852d0879174620585e70906181c03c807701d603d423786331f0616921c6c5e70906102c2b68381098e324421f860715c60e342e886bf051618ca571c07700ea03d418786bf0c6517462f38483081615b41c084c7192210fc303838d0d7e18cc11f8bd2871b120c2058607071a11bc37e8ae288131b8435b8712871b179c241840b0ada0e042638c91087e17342e88607080e18cc35f824307de16941e6838d05c20b648504407847e10221c0c56d0816179c24186070702309c319824307de16942a68f8308de101c36c85d5012e0a6c851c30f06e601d406944078906181c2f38c270c66102c2b6838107de090c2d2854d05c20b6438986d70cfe428c2035107a01613aa796c68b0dde3cb440551058cce13aa87fc11900593e0e2a6840b0dfa1c4c33f8f638dae0b8416c8efd080d309e1c084830bce102c3038c2701de03d423784410dfa3c562968712984f15b42f384830c0e309c37bc40b0dfa1bdc2378293190a324421f808d06e6034a648c3e91e29321611f804d081643f41df808102aa3e0a616c799104d309e1c08ae297a709a41614b6383be07ca5adc26d03fd2b8e3898adf8bce2afe340882d8a5a1ba2390cc8518c23224646804301c600d4669471f99220b5c6734575864e0ccc4ed4495892a0c94196832f1351125624a89a706762afa24ac345067227c2204c26919f9101e36b804d20263c54370843c870301342b684830bce102c87e8607069e0bfc388870f0d7e1adc3588633055e08fc203840906160efc5eb8c2d0dde20b438f83808813102c2f384830c0e01e407780f505820af407c846f087e110478a853309be0ddc87a855303fa12dc87f440785be0c3416c84830c0e179c319823f009a0ec420590fd082e11141a78adf077e202404080dd01de03d416082bd08de10fc220853309be0e4c28a83770db643d42a684b7201e059420385d70bbe440455c44078a9a101c20485f91ec61c8433a8b6288132fc45ba833915cd101e3398f630dbe))) (q (q (ReplayFast.packedGroup 6 0x1a0c25884ad0b4a3974732801f040a080478e856d07ba107c040825f03ba390473080f101510e5e0288e35047a334c73181e907a632dc65c83971cbe0f5472e84a30ac20f3c35985a50d3e142a1cbccd31cc607a41e983970d66136c285439780a238d411e8cd31cc632dc65c83971cba128c2b083cf8cd20e7e0f28200872f014471a823d03d200ec77d83951ba60f7473080f11b5a0e5c10081fd04be06340428cd31cc607a402f805b07a60294399872f0e9624dc08f81031bfa13740a081950186142c2228597079d0e5e042839500a238d40508cd31cc6016c03083d3196e32e401581dd03c207947208669050612842698e651fbe0f3420f856d014e43ec105439580a238d401d8cd31cc607a402d83d3196e32e41ca8e15010e12cc2578e5d1cca0f841ea83dd0312107c7348e5f1cc2029c11e804d0e6602043ca83970af2049c11e8027021a157c1004397a23215541cf838309120f2a1cac1e91ded01461cb8dd3222e436472e910f04c61cdc1cb8dd3192a08dc72081df19a6398c02d8061095e399420f80ad0e661cbc3af81f5072a07a402a8051024e3bdc0808715010e385286cc3971ba6334c2598e62992b00e46698e6303d23bec72f83d5096639721cbc0a119a6398c08d83971fbe32542558e5c992b443c1ee8c751cc10e5e887873704c607a464a90d9072e397c1ea8e5d00c601240238dfd1b5a040c042910ca1b3017c02d8009001643621cbc737221e07a40268263192a018c72e83d30102005400c8cd31cc6017c02d806122261d3408f8123000e040c08282d5014a37f470a8e510e6613743af8141079a0b8c0fa81b30ada39041cb80a9815236b2889c05b00c21cd43b080ad072e07d264ac05f00c208dc1218e411ca2077c16a8123192a07ca887c73704c602846698e6300be016c03083d31cd23c3c1f08e5d070e12cc2558dd31fbe443c39980a5015a001c0048417023e0ebc3a685550ec207d2887c0a119a6398c1f08e5d095612cc7ef8dd3007a07a402f806107a61d2c3b5811f0246001c00582d5221e39442c48f05041a390239bc2630e6e39a478783e507c2398472e80f11b5a02141c38cd31cc60f4c259910d221e374c08185551bfa0ebc26e848520a11cde13181ed0142334c731805b07a6444c72e83d507ba397c73080f11b5a021439b911d22421d7c88d8733050602947208fdf0af612b488f9118a24339741ee8e6107aa397c0f68cd31cc601841e981f503be39042bd91190d06447e310856aa23b444c72e83dd1cc203c46d683d51cbe098c6698e6307a615541cb91190ada15ec72081df0151446e02d80610eba1dd41594737a22639741ee8e6101e236b4042826300b61cdc3af8733222e029239bc077222639741ee8e6101e236b439b800b07aa397c1318cd31cc601841e981f50aaa0e5c88c856d0af602a4720511980ee169424484ff079d1cde04283d51cbe098c02d8061222e029439987370e5e1d7c3bc911b223207d288dc3d51cbe016c02a805100c20e5438a911983ba077c720857b043209fc159511799a6398c0f484af1cca062477b8e14a227098c8898007010a36b40788e61222b02846698e6300be016c25984ab1ba63f7c732811f083a1d3439a80aca227098c0508cd31cc6017c02d8cb7197212cc25184ab096244346e98fdf020602946fe87330e96048c16a8e5105b70b9416d8668a2230bac334510f8142334c731805b00c212cc255910d1fbe002c05281f50ec61cda886c0a119a6398c02f805b096612ac6e98fdf21b3029486c811ea217125c35184eaa21304140c0811e8153016c0308283010a082c05490fb924a1da2851c2d51f0507a60f48e6319a70f8c73083e719a542867ef84312127023c0595031813605da7c1c05f00c207dc64a81229dc31cac3ad4c958ec61d3a0f4c1571bfa14047708e6107ba39741eb8e5f19220f94734857b1c823254306856d07a60f0c258857902ba374c081806700de01ec02f8061196e32e42ca83af094612ac20585e70cd2399422085d503d2024401681151c2a08040c28e35023e077c3a3872b04193d8e04280c3014e249439e4ee1992a31d47878e3188a6399a67cc5ef0baa09ac2b34cc39ba6017c02d8417086235ec7ef8085023e43640534c958a0232547308cc31cba0f84669cc751cd1331e08e90eb0259330e2808c951cc20f4c8288c751e1d32f603a848e992b0f4c1eb83dd1cbe414472e4c85859600b263ac6271cd531a628586bd1cd52f4e1e9844507ae0f8c72f8e63070e0f245d9c4d51ccd2de604680eb01a91fde332865705f11ede04880f701651ac6805910709ce04ec770440984720802203c23b03fd0ea628c9092871b14742908a20870303e47774063807a1fda006c72900c61d5c3d1812f001a0eda145cb3d15a20cb45c840538c0e120c2f383810c661afc1c686070906102c145846f0bce014c2ea83810c66090c35f840708120ea421e44df8d1213d426543a9812e0a6c1d44409812e0a6c07580d30bce10dc1b98ebb0e25101e14d809708820ea629690a30e250e06303848308160a2c23780530bce18a41c085d5080e10fc3038483081611bc07784690bce0b846138c8519210e061c0838d8dae2f4a1c0c6070906102c145846f00a608fc67e8f3b0c520e043888c27071a0ea44ff832b14250ea619b83431719) (ReplayFast.packedGroup 6 0x4ce71a89cd026636b685c89d4826704cc24989ca8267428c2f28e350d1a273409986ed104e1e6441289c3137e394c4e986790dca3d2c6d689caa1f71a5c17b50d98bca42f634086e6a173272c787c68d09263c3a851c68d02661bb441387990d1a38d485189cb092635f44ea8ebf8e223afa851c9cd0d1a428c4e54ebf938627343468e351d7d428e71a851913aa1c444e18ebf93a626fc729c4f51d7d04ce83e89871c6a169c2d781331ca6275c34689cb139a124c78789d50bca1c444e990a30a2a3aea851c4930a1a3f7e7c08fd58fae4172729ce350a6e1c344e689cb138e275431cc4931fbd04ce83e89870266275c1b685371dce271c2fd89d0826717dc31c907d130e38d44e589cd09263c3c4ea85e50266145434086e4826738d42fb8639139a124c78789d50bca17f44e385f913a216b42d585af107214343e587cf1f02192441587d7058a1bc41a786a120ba274c33c85991fa63f5472981330d8e18bc07e8f049e1f14646be46398d1a3c3a31bc6390b7218da572c54b15c941f60ca84c7139614ec29e89cd0c22124c71a90a113aa146485e870f13a641743ec8f4b0e3641f428650a18e1a42ca822c60521653f7e28c8f278dbe3c9c7d44ed58d12146427a86df1da3411435448bf8d3a11e241ec5710d520ec427984e690773e8480c89d110762722224c69708f1100620084489077153c87a48378cfa13be24b90f488f31b6c76a444b8d063b42211c70d0dcd0eae29984ee81173aec38689d70d0a270c85086f10dc2022c71a88270f323e0c355408b93ae270c8508685139a38d47ef808b0b4e176479b89cf104e15343cc89bf06021ab427a89c9092e0c9487a89c081171614850868504be2734225847508f611dc23c89c70c0e18cc15f82c10de220a44128f4b0116272481589ca81171e9c2c285150da220ec41c8837107a272c2018dad0a22191485c89d10b0e16342fc89cf0faa3b7404583930756108c04080a5028622fa225c68508961bc2850c3531382419e1288f2e8897145422589cca0a31f7c3544fdf8a5a27127c1c301137d3cbe1a78ece902f181440b4f0fa166275a72fc23d040938d671a89cc9cbb165c3654e359c6a397c4ea4e358bca19ac72e89d71c6a274c38586e69cd307540bc816f1c4939767348e5d139e19dc4df4e5d9cbe275472e863f0cd617ac78786e5139640a43e7882b0c9a12ac7fe86931f422742787ce5f0e22275272fc675137d39764e28e5d13aa397c734ce3513a5397e335871120353976336867313a6273c720c3ad0c9936b628a8dac9c6b19c44df4e318d4219a26d6c50d0a5a100c4e24d7b8cce1cec833832099f3125c28547df8fbe201a669c161202d330e76986ec99730cf44e14c958b4624140404c75850e0822634c2d503e52f4e04680eb016202cc5bc80d30816185421a4bb38c1e0a923afc6b30e311d662dc85c7087d10ee21d842d0ba91cee166825b06411cde3b187968e2b0a8421a46b98ade082a359c7510e5604ac10481950c4309fc06946198c4218642ea45898d7e0c3a2bcc6c307f616942b586c30bc61692238c7a30eb111ae23584708ac7182c384455f8e4a1de415944db894219a2269c0750a1512c6095800b0411121603c81da88ab16e42e38440886b17d4852439782c2142a1cac07d03b50bee044873a85e703cc7f541e98d4604fc7978f6a81ff1a8430782170b0102a621484350ba9020e11380330082051c394406185f6196c179405f829a040c264812e80a3142c33e86930cd1007e02d805f03d2334c731801f1c92014407e80ef01ea39846d68d7b07ae0f740428e5f1cba2f4c25984ab1ba63f7c7328397083a029c399872f0e9624dc08f80c30202040c0ca81411bf9014600f8e4900a239741f083dd1cd218ac7304051803e39240f4803d00a239841eb83e51cbe39a41208efa80a3007c724862b1e1e0e5420b801f1c920f4c01e81e9009a020411c8e35046639040ef823f1ca201446bd8e6901fe334c731805f00b601842598dd301520b547c181230b121d1c3a6872b0e6a082c053827f010602146d6844d88ae035a1cac01f1c920f4c01e81e9009a020411c8e35046639040ef823f1ca20e1c07f8cd31cc60ebc25985551ba602a485140ff99a612ac73140a99ba6399485081851c29007e00f8e5f07ae02a4730401f99a6398c00f8d7b00a207a41e98e6709aa31a2054c01f1af631d4028c3d3196e32e47348f0f07ca0f847308e5d01ee10c41c383af0d06123c22a844d19f202e200fc39500a238d401d82af03d20f4c00f8027003a0404054823d010203fc6d680f11cc20f7472e8561222a097c0ff40ff803a0f4c01d81e9047a020408080290142334c73180bb01fe121472f83d51cba12ac2b08cc3075d12166698e6303d20f4c1cb8484894704543344485847a009c01483cd0a16165c10040a987a639a478783e507c2398472e83971c62414200fc39500a238d46698e63003e39a41f08e5d095602a41188e6907c2397478783d3072e3244828860d0d4216021e7c103023d02a67878e6907c239741c383e51cc2013401d81e907a632dc65c808101520ebc2b1839719224144306844d0baa078c016825303f90e5e6698bb31cc502a60788dad1ba6334c73183d3090a330c828810309ba37f200fc0511c6a00ec6698e6303d20f4c11e83970d72)) (q (ReplayFast.packedGroup 6 0xbf266ad1651a520f7469f48e199aa23846734f6185ae2d8a5b8c7290e9a047a55fc0eb105b023406943098e521a9c3bf830888f715342a7882d157e3d8423d85f30c9e2dc43748abf0b9a3c4413d80f51fd6333c296915e9e2315342a98408957f15342f9864f0dd22dc4257847b0b9a154c13c8275226e080403b807b157e424c0ed8cb5199e32a4640818305a644fa416c5510a9a17cc32786e916e23c4423d85cd0aa601fc416915d22c3080413a515d87ee0fec03f80790a9a154c8ad8ccf22be2d6c257915ca2bf32d42e6827b195e424c25782d1195232040c1913ea2b701f4242515981d203846394f1187e645025b8c47b0be6193c374854d0a9e154c2a88b7122b2450403f8f11051e15442a6914107d20fd403f807d00f2153c2a984b703b632d46628ccf196232fc1008ba90d4e15bc5bb4f118aa215342f9864f0dd22dc48a0807f00fa01e423d85cd0aa6080413d8f1122b520b62f9864f1059456e0ed8cb4a28314b41d74f118cca173418e85f30c9e1ba423d8b7122b209b407a8437096e424c788807d03b632dc1bc9140a2b317342a6855304f209d421b8f1100fe08025c7c6650cae0bd25b8c47b0be6193c37386630b9a19942a6854f04be2afc2609159196a331465d814f006a0f7c5b8827904ea32cc8ab837f045644441908ca9171e333c11e85a50c4e0fbc6608cbf01d201147ce4b8f8d4e458c5f0816b171d2dc631482bf16e145663c58159021e09e28a3c0f91e1b05640ed4c83835e0ab25f3c1530fed2ea616982d119052dc62a9854d196a331465d8ccf0d4e080465a854d195e0b445b8478b82b21d6e07981da88f715342a791470be6173432786e90b8615342a7855322be11ec71e8f0d16b6456431980f1011a13e621980b288f717cc2e6864f0dce456c658847b0c5a451413a447b8be6173432786e922b6333c111804322be00dc2e1825f0c66330411f826d05820f94657916703be32ec2ab81f50eb61d943ae87610e561f4c3c5874d041a164c2b78cbf22c2013465d80330b9a19942a68321195245a404083ed198a11ec5298be706522ea223dc4f90e4611ec1d051698286056c640818305ae048a89fc54d0a9e44fc4f55167886e454c7884cd58452088c66a516587ca0f846904ca783be329a8b1c54d0a9e28545088587142545862969092a2bf17cc2e6914504f545762a6854f199e31146408cc11976063420d8a27144728942c38a22a2b7057c0ed80f901e609e28acc5c30a9e154c10c82dd214d455e00d80650165455604680d6a25f0fb489745d180ee17428a9c07d00fe0c3a8a8c153229f06a40e8510d80da44328a6c1a3033e0bda8a5cef700ce44425b8c55716e13e0e0a88f82a29315342a791478486169403e830ea28b15342a9911ca287198c32784baa283446c65489db163205ac599513f93d2161c4f3513d8aae32ea89dc021024d44e60aa8d498cae198c2a7855109da13ac22983ca9a2b356c6a486a71a2944de2a68553047a080289ac4930a1d44ce1608634a2633afc7884ed780da01dc07b80fd1dad44b68968cb0a25f153c2a884d5079944b62b78cbea25703dc31a455f8506157a41fc83f10820202894c42f07e20eba893c10b098523ae32b866511d5444601c9110a24b195c332854f0aa60bdc17c836f0431448e6648c450312063c65489d7190144860b18081047e08ec13b511f81ee123a476c6570c9e0fe4476511d8476080288dccb5195e0b546404ca39a6635142648ca2a2330aec318511782d22e8288acebf1441444e331864f097d4446085808f1e85443e0ed8159097d443603b80f901e63b5a85cc07703b5428e2028510a11b0234059507d8e1a1c0280dc67f0dd13b7630885371d6d34e678e8d390bdf17bc76e4f838212049a78dcf1b22213afe340901a9cbf03d405844df8926137a729c2c70d420bda71ac2cd04b60c726d6c56b047a3b72661c5f504f5275e0ae8ef693ab03d407e843e939703ec84649c98bce268e246898781e61102099ccc30a89022e4e1808b139204cc72989d70d1a268c4c383590de2209c3cc89cb13aa075475f8e829397272c71a8e5313ae022c4e48f0f1399268e72989d7011627240998e35139a397c4e98dad1aae1a5c4e58f0f13aa179433c89d10dca11244d184a10d8936b604589c91c6a1c446d64e5f86ca3e0c72f4e9181f23faa72fce351ca6275c04589c90d1a273427a82c70d5a022c4e48e5313ae1a344028ebd0dda16bc4038f4b063e272c0b28cb98926144a4e2c6051ed91626121815f0b11022e4df808b138920864108804811704cc04589d30d2a1c4433c89d11346273e27f86c4934726fc4d1859d1cbe273c0f88e9081171a044df85e50dce022c4e18339134504ce09989be93a319e43e841338266271665c89d48267179409990bc9077130421b84be826726fc4e181330e220cf44ea4133938626fc09989c9092e394c4eb89d30d0a0c0438986811076261c1ac86f10d4611e4413854f0a9a1e644e89043139d20ee09989c90a66272c4e389cd0d02179472989d70266272424b883b10561c7483e8abf138941f628b8ede9ca7411438689c313aa0cf44df4133a0fa261c09989d70c0a0db429b89cd1396271c72990a113a9394e24985191f521f2c7c087bd0fae394c387905d13a5394e2498fcf1dce274c4e883b509bd) (ReplayFast.packedGroup 6 0xec01b8272a4b7184c1b88eb6a4b30ca419389baa4af102c2205255894605fa929c37b1cc9494634f87e6a49f01ec03a82c2a49b03d405a524b847e0b0a924c33b14fd491e0c18e1288730d9c19185c91ed910ae21584390ba9434e1b590d2a48b0244059524384a2330a8b5d16b011e09ea920c0f501713d1e0128f46a47f38440c38d76a47b01341e2802ca477184c7b6523981ee4782756c3b51d593fbe03c8feea46f055c0a04bb3842e2eca864c6a1219148d604e808f088148ce13c91a5214d48c6024804703993e7e1528f9f055948be1669211064548b606a82a2a45715ac6d681fca4530aec7994f8b8c2a3e2a913c25706d20c8a826cf3f092641344125225811e02da911c2170d4203fc17a858505fe1aaa0f5c255042607aa910c5d70ce6156a840c4030a3a4204836521f8a4205a47a2521da4221cea90dc5e50fea192c37352198c12093415d85e9054a3c7413a521784a23b3a90ac24d0bd21752909c1d701fe0fbc1e44cc3858e0c82204c5f51986102413c52118046009c0bb4c958b423252000c04100011ac629986b08747199c1d14763844e1d8a028d12f00a11efe0a687bea0970f548255177844645da806c6db2019404e02690128843100c210520587ce48128dec2232379471607191c49c633d5c718518d811246328b0c5bb22c115e6121857889fb0f9c27e51fb829647ea591c049164545ee0a5917aa38f038c8e3518f81c6463a8c3c3e1230d04b60a4812ca41f06940e94f61843a3d8235bc15b0d6d3d8e06f8f628d73088c35c4c69844e31a22bac32d0ae90e3628c838ca2030d1c88050438d0e410a2b1c6990ac5407622c901c8af70fbc2bd4561847a15828c8c161233d45c61fa919096c708745b1510d8b76443276bc5bb1dad321e2dd8c8695cb06e48b845fb8bf62b92876c6a121d92d6e11c8b5a95c7038c57147c581d21f122b9c68b0ae520460a2881090171a2c40547e58d361f92147c233051d1fd630287f49383022c4e05183811a460a8aac0eb22a93b761b98edca00b0fac80242498b7a092278fc3e91e3d3c4e01d8f12a41b185406882aca3a30d9c76750a9857642a2380c6910e0142861b38fce9f6b181485049d18e22274279bcee51e6d158e29a85628e6f08fc7da4569847207f21d0c0f701710036341856880070f842ab80b30162105c12f83a10e6e45ba000c00d000600048e8501d837e4072905c04102921c9a8b7c2230aae07d60ef81f4a02b03bc06b916f202915ee2bd83caa41318542365207820a05340c2811ea40b08bc901c14f0e4d48062f4863289fb053c35384fca3ff03d48f051fd81de411a8fdc2d5024547e607b8433212547de2dc85c904e947d607d8fea9dd7090477551f3813a026c2ea51f1813a10528e0c0f7238147be0f18200a3db181c20585e70ba92c8e0a98b22a3d71a6c3fc47018e1e1c028f4c5e708163f8c8f3c28d23cb03bc77a44d387d60f2a155c07909a50a8e15585c90545406e2f5901a83f307e40f551e39e8619f41c38669059a00b22aec81d0fc615728f0c08f0161477e129809ea3bb180c2bf51db8c0618ca3cfc1030f3d0f3e0a283cea3b313940a04b5d8d4e0b545ae4581879216041e644a3822e128a8ebc08523ad112e2f6844aa37b0a1c8de50b980f642e28ebc0df014d475613585d4a3a7003c0fa51d18eae04ba8e7c1df0411473605480b2a397007400a815d07ee02028e4c3ed0101471e044918ea38b066c8c751c38356074a3dfc11f0f7e13ea8e0c431016546fe35384fa89f303dc27c51bd8ade083a028c3ed02c2135402851bb89060eba13ec48d075d09ce13985c104f9014602883cca373131c09751b7825e11c41dd45618ac20802718c02704320b2c71851a182c646828dac3ef079946ce0fe85ef040146c621b80b2a35f03cc05851ad8d3614c48be51ab848602028afc0ed03b11e7e0a2879f22bd431e0cf90c6a353021406f80c2a34f16742f1863085e30ba417886689f9f1c3c7e751a5811a03ac05951a385c20b6433451a184860c3a8cfc3f70a1546760478b72a337005400e8080a333004c00d8080a30b06d48c2519787120eba8cac1270cfa0432825c045070a412a8c9c2430b49160630685808123024404985d4a30b13648c251918ac20eba8c7c447018546360cb828301811fbe0cb87ee96e300c45b8518b806205341f18b70a31327f44f3833114bd461e1c2856f077106de0db9046a26717a4899518582ae431a8c1c0eb0161460624b84f0a2ff00dc07980808f3b114422d85d4876f0f541c283b707321cb43ce517d8c221c22232c45f08ca1752146c28d052e1752096c4c9025945ee08282d5023945e61f7857b20051e060ab84d902811d8e0ef876f0f021d8c0f9820905620c128bbc04307b615bc39284e18ede0832089c4e1022605028bac02501ad45ce23183c88acf090c11d8566a2e3118c81650eb892e13fc33e84c08f3f43ac08f40038f3e1ca400183b6a2df025c14680d68d6f1adc1874eeb81fa3baa8b6c67f040145ae13a827b01ea02ca8b0c5cd0a9a154c64380b300ee03d48b05169899232928b3c0951e85321e2e6916697532ea466c82d7190d11ee2f9864f0dce1c4423d516784f63c4413c51658cc6193c1c984c0a2c705148afc1030255457632b866505fa2b0409c9008a27f195c33281ad034e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d9e33c8448a6cb012402684f0a6c71a8c1648668a6c302cc05c85e90121472602691c8a6bf17cc374535d8ba23f02831c40320c543c62f9825121e21ba29adc51d20494d661f583cca6af1a0496453558a62496a9a9c54f0a9a16929a8c3a50d064d3e2f1922aa69b08f40ff425b859a096c1914d7d8d0213ba5f4c21724192dae249868d1af9295e52b8b6b06762fa29a5c5f321794d26047802ca0e341c4288534788c60a8a97fd2ff140a0d0c5db4db39b6606747014ff788163fda9a2c53506da4b3a2fdc5870bf54d0e73293419cfe1bf473d4f5b8d123d6a99fc3ef0795176e2a485daa15317a4854533d8b7211a241ec68710794cee2e9843ca56703bc14892b2a673161494bc3b1252d4b062c3880aa0b319ac32992c09ea73e0482c45db8bb63d4a57cc5fd0bfe2be282bc60320ad2c4607f8b10a66f1a34520533586ba1bca999c1792126094413c50ed81ea424a830c3c725de4184876813d1ec94cae2eb8f26a4df49bc378526b8ca6192c93552558bce3e3a79bc5fd0dd9200e79b8802a34f101499550c38cf6159630286910ac941e61ac9078a03f0fb41e64641856e08ac11686aa8bbb177428b86410c76407c814504f8a2e3ce486186f10f9e1904814478f8fb21f5c7a58ebd2052190437845658bc616748d38ffd0aca18bc3c786c6971b13fc29d4b25a3e649524ffcb2513fe0cec5c64f458fb63d141d486f30f9e18ec2d3904ea6630d647bd532f82d238828d5c3f92355108628f8420a65b0c0433886aaa65717f482644218bc2028c21053298e221b9a94cc54307624a62993c4f51d814c9638687f8a6471a5c36553218a36151296ec37325993dae3eb85448eb3148491043bf8e3641b21d5c6850dd9084630292a483d3146483641338d0a146c09941cf827e1a8c299861501a20dbc0e781cd0eb207a410982111ed6441c1d584eb01360efc33382a910120bda7b5c16101020fb41fb846a83d30dbc29981e91ed648341e0825919091d66068861501f603e496e445588aa12ac3ac417b892e05ea98fc023004e05f298ec0d10a66073a31bc6330c6e1794389531b86b22812653c21d194d12c63aa876b09614c6604280c0a3cb03bc8f2860701b14c5e33c86e4a62b0fcc01e804701de1cda989c1591ded4c462f3930f8e2618c2986c40b090610f2985c02100ea049a7cbc4830c0e3e5a83dc25720f51e5e3bc8796a443124c7d447e1a4421f8483653098a36428a868c51f21a14bb6304824d05764bb413c530782062dc296ac33106562cfa955c5db25a93e3e36d8f8ea5030f84940522f84b648ba92cc32b24b1471604491c4a31b03848c652a98bc64aaa946c5e72551486e2e6928ca16f176c85b511d8e1a486a0f2c1e522391d7e021875ea3c701348f153058be63aea981c59520451f7e2ed8587216e1f7c8215301865e0ccc55e529b87ee123a94bc69925353fde241846898373d2c3fe45eb8bd64a5a604cc1b1fee3022663c103198d4bfe194832b14d54bbe34f92eea5fb1f8436f52fb86520c944f652f9870e0eba97bc6830bdd4bd63a583ce990706c464151198bd2182488c52f38c0e11b2200c47708014aae30192aaa133181c84c4f258a323c92125c5490bb2092a36ac7910731092e36a85ff04961f52852c6d7214948ce12692328ab719bc2ec855aa5e3285c0b58be2a14f185485352ef878e13c2586c5ff16194bb68d282a6a5d7061c6c54b0d8bfa2c32974c337141d429630a90a4953f05ac54f52e78c0e47a2873c1b921cd4b9611f8f18a5c70f041c852e18092011c0e24ee590063b9479f45b38da61bb441385b310494a163509284a5bf402c27646498c921f2c28652dd9f16174c15452db8d3a1c0c38286110a753d667ac8826a5b3172413c52d78bd209e296ac587216d4b4e7a48e35043132161648c84a5a31a6c33452cf8c0a1c22966c6051d6d4b2e1ab90e285130ac414452c98bca1ba20e7c36f039d4b1e0b787870a1d48661b79218a5630d0c1948baa96434ac459052afa55e2db419d8a588b6719247a585b2a58b181c2418632a58741c440152c186de488a944c4832512495a95fc54d0cfe11e295eca5920da294a95dd2b1068627ea95cc1cd0392025406b4f8f8c123e3a90ac60924294ade27584e9093a0f2a95ad155038d4ace11982c2a3d347a47ec52b1864a0ca44f247f98d3a0dcc3fc52af86864ab619e89e4a557165431952578bce120c92b52a989064a9e205843ea54b0dcc29a8eb6956f0cfc19d8ab6a5470dd48bec53722f9499e8f99266a54306346b7529f8356075294ec16103b14a6e305857ea14b17cc23d90a4a53311d423552958d36184c29a9294a52f00f401d856aa52b0dd4384529380ca00b2948c13d093e0462605c58718154a3e32f866323d94a3632b82c706ca3dcc0b98ac102e23d0a945c6a320194a268c1846ca50f024405b52858c1a15fa941c16f02ce2942940c557073549fe0c08d84a4fb1a4c2bf527b8ca6196c3654583809601342c152798ba609da3b6c2090eda1d5a93bc07f043149d60b290d4a4e732442345263820a047221cc2c70871474612891d08a97152c93141eb859207aa938c36f219147de8fb8632a4df0d3c911526d811e05f2935c21705e949a60d181d0a4cf128c0be526582d62a9a931c68f0c9149861948a4ea4bf16fc2e9827aa4bb) (ReplayFast.packedGroup 6 0x75485c9124981b195c33282f505f206a40ea4c0b80f201dc9a94507844e08ac66b40a18a0e3c4489b80a091db0fec26045078cae193c28391370d95168e475938705da3e52283c8ed11d6170c2dd85a30c664e740ab850716dd168e01d88eb0cae170c2a685bb0aa6193c2d085a3269a1af4899863501023fa49ce48ed92ea303447649758cae193c36586270d9123b60298ccf0913189c66840538cae193c2c2805311da1b2c36389750c5a1224605938d181b00ec1fb88eb0cae199407d8161010208c49c04c0b87ee195c332854d0a9e154c5fa8c0d03fe3c4c03b8c0a981b0fdc32b86650a9a154c1008f1d1dae302e03d82f505f22cac8a7912c976317342dd82751815122632b858500a6193c47686cb12ea12245d891f52735302e9c693a697632ec432b858500a6193c47686cb23ea25d2604ccd70aae34025d8c6570b0a014c32788ed0d8e25d43168bb1271a2cfa5d8c05317512dd621883ae96af198c32784c292eb4e6424488ed0cae193c2c280530d9623ac2e185cb0cca15342dd85510c664e740ab897516562dbc5ab803d09660ebc255844101ea020415f823305ea2bac6578b7522362af25bac1f106822cfa5b7c54d0aa600ec11c8fbd03fd2d5e2e185bb0b0a18cc47585cb0a9e154c5ab823304320aec15e938f0102482446d90fd12ce22cc49f81f1125611dc66f4b57a73a195c33282f515d644f2595c54f0aa213741e64aeb81f2453a4bac6570b0a014c32788ed0a0e1b2a244c8ed0cae193c2c280530d96141c9cc80530a9a23b432b864f0b0a2fc436585c30b761224319939d02ae25d415f82c11f7112269cc854d17e225cc244921b06562ec2244c54d11da014c9cc84890cea2dd2244c6570b0a193c36586c70a9a2fc4619862d0a1213cc24481d9271912262468489181123b62c280a100a615344768c390b0a2bac3898d1495d71534476858500a62fc49ce939902ae2bac5958fb9058225d2595c5c30b760fdc389862e95d7153415f897491db23b49cc4ae982a60742533c97b0b0e25fa46ecc0b18190c2e1318c50814316ec2e1930e80a716142e185bb00a618c4050871284fb2bac2c38ae8814316ec02993990b9a45140508b3f03eb0d1c13a8ad2814316142dd85c300a618c436093990c66198c32781f504fa028401c84c084fb00f413e40a1a73207d405085850b76170c029914511ba18cc18580fb227902862c285bb0b86014c31886c111ba18cc9cc83f114ce02848364a678cc6193c243c515097502862e185bb0b0a014c31983f100f2451446e80a11dde44f2050c81d0f4e170c2dd858500a618cc2458487228a4e6446e921b14ce2cac050833d16912cae19e8b568143175c2e685bb1dc6028413b881894cf0cf45b748dda7424e6213ec54d0aa20fc413e830a80a7014c9cc88dd11db153c3f6854d0a9e0d0c53048dd8b0a16ec2e188dd0c5e08fc9cc854d0a9e154c61b8bf111da34dc2b78cfb043244644bac34115cd23b62a6897512e603f411f86570cca19742a7864f07d63ee439b91392025237602987128fdb2fd42c38bf880a74e6433185bb0c9e1fb4029803d0072241436084c08fdb246c0fac33d11b9014e8a285850d4a08fc9cc854d273e01e41e993a304be0aec7ab88e100a62fc45ba8593064a1fb45d8875d24363bbc65781f51961014e11f93990b0a23b49cf807927460aec7ab854f27522cac029834314cd2cae195833d16554ea603c93a925ab4b545c953a98a9e2fd4029c6c1061a451432b85cd0cca486c7778ccb00a632c417e83230ade04440a084e5197d4e8e9d193a7967e4e961a38ad2a7470cf41a08abca74315349d0539f8b0a23b411f93990a9a0c2c40482bd05823d5c9cf93a197e20cf45ba539fa732153c9cf8bf506822ba29cfc6c1228a4e642e6881900a63b3a476c5c30b7618bc47680fd06154e669cc8b7ea73b195c332854f0aa60bdc14787f6a73712cc89ed13d195d4e665fd833b14d54e5e1928bb680a715342a78551195e32c42ab856f197632fc1f48f1f00a60eba97ecce704c6316a2acd2fd0ab14e5659f81f119cd4e4e11b8f56a723195c33186650cba193c0d481a3201d4cfe2a78551267d4e3e32b866505260a4417a538d996a0dfc659538b847207fa9c4cf5703aa170c2e6836f224a069c15453878cae199417a82f902a606a42e185cd06ee457c153538585da0aa2886d10d1ddd4e0e0f88ce8a703074417a81a905f1349667185571a494dfe331864f26fb0fcc25f4cdd99ba34d42ab8d1ea2cf04448b34f958b8617347ca8f569ff715347fd537787f24d4a530ca6914c2161c5334fff8c123ffa96fce250312362a969d37f1bbd3fee24b868321e93ede07c924a9f230fdc7db425ba6ee3fec1b28f91046a1a8c1638ac1027e4df40b1825b02e605c496f92d284b70d947c8815b02c64ddc7fd82350d460b1c560813f0646096c948825d25bd4dfe0c78d8aa5bf1a8c10a923d25bd4df67fd83651f2208d41879377243620da12dd22704b608629bdc10f19a14de63608712a6ef0d947fd8f91046a01bc1878039007a43aa76dcc851db54dd6249906ea6e716842d18080a6e31c4475f536f80ce01ac380850b0d36125c9b2535b9e961c6c814863f26b53d56303804d008e102c7aa536d8bfa0eaa9b5c60b0d32160a9b4ce810ade39c293ec59924f9)) (q (ReplayFast.packedGroup 6 0x3ef415481991a4e32ec65580ed241d083612186c326ed04be2a6854f1a420f8c66a8d230d86464a028ccf1025e0144693405d8366411a028c2df1a321da433186650cba15342a78551041a01740a68cbb1a4601440d587811a3e00841078d290d860fec8c9420fa37a15bc637820f01da1882106c2df1a321da4018838107661bdc694820d03be451466d491589ca0f42106cc75041a0824637856f04fe06fc06c84631a3d1bde1c082df1a32055402187690486451466d81df18ea0824637827f050206fc0698d01002602348cc8c5107a63c4c39143b3843e088c6808d2b1a510e060aa804900f20e0410e821f19b62dbc680438181ba01e416f8d1900861da42a6854f0e4624546949193228a1b0c66d8d2303be0f8c63a8d2101e231ba097ccf100861da43a980310cae199432e854f0c9e32740a2810322c604bc26383811a02087c7de8fbb00f2037477190130e4631bc68f828307661bda7dec145020604bc26386570cca19742a7864f00fa058c8098d2300be347a771c6570cca19742a7864f00f2037407890131dc61c8a7ddc19503b232ea1c0c195070232ea7dcc23f05ba3d5c17182911a323274637819d22c53ede02182230e453dce021804119e20b8c64e4be7840e2f9c07c82ff0cae19949c04be785fe2f9a789c0e701be348463780471dd53b8e69083d71a3d3b5e2c38d28922b0f4c48a83db1a6f2cac68f4d2b8c5234aa64ac3d30c823352619c08d1cbd30362e185cd270a4e4a476c8ed0096170c2e683691f7623b633288ec9813324c0cb8c6696ff00e42a98551012a042c0164aeda50649944d04ae7923634ba48cc919197d29862a685512251246e69f856f19e92466658856f199d15762eb86730aba41b248ac3e107ce348a476c7df244d23766ad8d2b0aae33a23f6d13d199d1f7e0b881731e85168e97f88ec857b06b477741f58d7e090c32b864f18fe2bb2029c1f50c9e014c2dd932884fb0fec32041f584fa0af41858ccf03ea0af418585a322924e32320c24126a5168e15e827d061630ca13ec54f0a9a29840fa805308f60cfc2a6854f04fa2b9a243c54d0aa64e2a185cfc103b6054c0ea807b22490c0e1328c46857b014c23d85c30a9a16ec2a7855300f201dc0ff85a5057a0c0c31980f7091a03ec1858c3715cd0c2e2a6855100f20ebc2a9847b00ee07fc2a7827d11ba30241858c4701462982185c55706150c0e03c854f0a9a01dc2a9805308f607fc2e585bb01ea03f4181827d061a275446e84870aae099c628448799be311c20d8cda861b172c2a685bb0aa2450422083ae8607153403b80f501f2154c029847b03fe3b8c57342bd80f2153c2a680770b4a0af403c854f0a9a01dc2d285c30b7618cc07d8cce83eb014c23d854d0aa62fe42a78bf10fda07d4186934d17ea1a1c3378ad3122a2464243891b22922cfc0f890b70fbe337c66b8ce10fc60c0c07483e3101a1904657827f2726168a4c1c2611965246e029847b0a9a2fe42a78bf10fda2fd4343866f15a613cc354880d0fc642dc59f448780a611ec2a685530a9e2fc43f681f5061a4d34569862727062cfa186c5c30b7618cc686805308f62b4c186854d0aa6121c67381ff00f6076c667448788f60984569430d8a9a154c03b80f703fe4bf20fac54f0a9a2fc43f680a103ea0af607c8cce83eb02842a7854d17e21fb466781db1f82054c9ce40a18a9a153c12085a50c5201f49bd4053857a245c5fd891b00a60284243830d26e62cfc0fa82c1274907d615e80a1167e45145fd85cd0b7607d2243c2bd17f615345f886730bae153c5fa80a100a6090c17f86630c9e2fe42d288b307f6410c403871b090e1b7a029c2bd17f6260c15e80a100a615345f88ad3228a4e524c1c2bd122e2dfc90d80a100a6260a5bfc2bd25a9260e8868cce91db4b545fd42bd857a1c4c47680531ab523b615e914901410af64768983057a02842e185bb16fe1afc60680f522552dfe47680a116fe4514029871f11da2dfc4c182bd222217343328321272d22ce2a6854f048622ca5dbc83b075d2bb62e185bb0c661afc31a48ed867a0d0c4f748b387ea169215ec2bd11660af405085bb0b9a451413d881915d922ce12f8341176d0bb66a088b2857b028402986570cca0bb41b190d515823c0415e8fc10142014c331854d0b76153c3278ccf0486303447685a4981b0c3435f8c94857b170c2a685bb0a9e01e415e8fff01da03c466786350d7e464a176c0a100a615342a7855305da097c606807900ee07fc69b91930d7e3b5c771cc4504ce32ba76bc5c30b763edc07d86349a6f170c2dd8ccf1f6e03ec3194c0d84be492c6064c37988a32cc1318cae981b17343d28eef188a09946594bb18aa61544036929285db2ec405085cd0b7630344de82ed04f130360298ccf0b9a16ec4de8c0d04f12ec61a1833b16fd0bb60af86570b9a199411f87dd1eae0d947b9819f833e0bf2050c0a105da30dc5d848ed87ea23b268ac23704312ec69c68bb117f533ae6758c8099f70fec9a94c3984663d5a61bc2ed00a630ce6678c0d8c523342575c19f03a10bb66068aeb0a9e154c119821905764e7417685cd1d9e20645dbcbfb15da0c9c5db4aeb981a4e740a986570cca2bac17a45a38cae19942d182f8981b303432b866518660bdc2d1c15303aa3bc40ed921b00f201dc2d14c3385da) (ReplayFast.packedGroup 6 0x172c2e6809f007a195c33186650cba193c6078119201e2ec4608c06703b5303e05d803d0092402409c81d4890b2ff42428c0e96eb111c5ba4c0f8b9615342dd8551075e110407d8feb0cc6193c25f85bb0b9615342a883af03ee11025fec54d0aa201f403d807502c22ff41d74c018a360eca5ffc005072b03cc2a6855117de10dc1ca83ae97df03cc7f580f317de076c03d8bfd8cc6193c1d384bf02b2466c0934bef8cc603cc2a685510c9e0ebc05984bf00fa44ea5bacb75180214845fe4b758a3e14a460c492f9fd6444a183c0f3086e0c1a041c54d0aa20fc45ba4001810600045ff892f000a2fbc6a68191191d24be00285cb0cc615342dd85510c9e24bc9bf83af097e47d42204c07991e35340c78c58925f02ec00285c30b96153c530846f1e3e24bc5cbcd3d088e34ca497c0050956153c78f86630cae139c6028ca3125e355a2acc6730ab124be2a78c110a9a303c0028515007a15444978c130cde161c2ac8c1522b645022acc5d70ab124be497871103aa2f1460a87df06562e5a602c153218d2ffe0008cca97df15342a8808f086e42248d84b7f8092044414844318a9a15441f88a61075e33242188b7e8003020c00286630a9a1544327800107e229841d784bf08622dbc6408cc916ff063c6224b6f834a334a000cfa50001255e32b864f048219043148c7f00ce1f72000c083000a320400084ab03223322000c083190202ec00285c30b96198c2a685510c9e000423683e9075e20ec4ab4001998233141f18083190205345b780e3000a195c331854d0a9e3c7c65f844716fe0a4408884ed192613246078c1117ce333c2c5800097cf198c2a685510c9e0fd45db4b7f81062b966408957831a3112041c0bb000a00f432b85c30b9615342dd85510c9e12cc08584b70106255c5728cc5199233045b78f43222248d462283af083a0fd41f48ccf08da32fc7808447196a1b2c3538bfe96df330466280bb0b86172c024804d0efe324c2368bef197d2b9625b85cb0a9a16ec2a88159034a2b941d78ef308812b960ac81a52109255e9898cca810712cc2a6854f0aa20fc41d7843112ae3c7c04181f71995020e2a68553144633146228cbf01be0f647808cb5029e3bdc03d81510402324c65789750992020c9a987c3237e333a511c159034a405a4abc54d0aa20fc48dd477f8cae198c024804d09d91d4e4ab89630a3225e23a0c047212d18860ae919e8abf04247a1438d871a18842af46f78a9a153c51146218a36147c603455f871a296428b8a28800b32ec6938005191200e40ac8fa503aa076c0d781b100f201dc03280f301f23e548ae455d835e0752203c43307410f4e5278523143d0f36292852718090ece6108a3b0a4e308a183c0b9041f11ec29741f782b23f120d9c04716fd067e0f6855c8237153c2a8935880a3069c8af40059976001462880f30615001608d8005030232ac65d805103460752028c051023600140cf8181195632ec5c786570cca4e248a6908a833f32ec097c0f90615046e0288d110456089c6808f1119b5001608d8d2100a234440a58005193a040c0cf811d025e03a49ce8d00833f01441698d10825f040c0208d2100a234440a580310a9e15443a3874d0ea21ca41e983d71a3e46e41e64005823634840288d11029600c42a78049025e067c3bf874d041e0014637803f0e461d740d98cdb05aa45ec08e8cab0202002c0f981f7052231441318d0113d20c1c6958ed68523154c2a88037269106ce08d8d21041e04bc0028c6f00a23c44680803f1a22052c018854d0aa63c741018cf104be157a002c19f0e9a01240288d110296001466d803b22ce32ac08282d3023900160cf874d0366340408d8d21041e04bc02480511a22052c01882d522f6047465580050016459c39180370eba314413181f2836701446888f1119b645ec65581b3271e47f2107c0511a22037407480e301ce34046378c5119762f9c04681a719e20a44069419f823634843b0819f01d2038c1078d0118de33c41c0c23305223d5a0cfc11b1a4204bc0288d11029600c42e185bb0e520114021803f1a3e33c4637819f00fe0fbc7ab82910c65067e018811b1a4204bc0288d1102961ca401f8c6f008a347c2a785510796118c693412f87a60f8c1eb8d371a45029604380e50149046e65d80fb0615014665d8fc700a1017e14981b680a332ec7e083811a02017c678811b00a21d7410789250cae199407980ed18a231bc1d98085014a0604655819f03a9046e08d812f00da019407980ed27220752097c15f00be33c41c08d01043e01443ae820f008604bc018926903a232ac0d481ad193a31bc0a2909123190ece2a6855304be098c2038cda87033f0c65d420f9a4215342a980e901c6039c6808c6f18a22d6c6198cdb04be3d8202fc12f1a4208d47ab805f01d2038c680829118dd04be1e9812e80bf017c1718c9d028a08d47ab82dd1a323dcc01885c30b9a1ca43ab8fb9041d017e11a8f5704fe0b7468c82e3193a15342a9805f0eae1d041c08d01052231bc0ce9319018e3144222844716b6347c66d933f045234a21c0c54d044a3c7466d405f85ba34641718c9d046a3d5c2e185cd1f72458c68082a9033208941168d27197632ac66d8d2901da2b9401d8d1f1c8a017c69140518b8617343a98051046a0b8c16e8fb91eae327468c820fa2c6))) (q (q (ReplayFast.packedGroup 6 0x16ec2a7864f076205b42428085018611b469f80c7096628d4519884f0b0e28dc365863322b62022063c0850186172c1d885c3017611b42e6854f191a031c68d80c9023e2b9c67a82ad050e2c2a08fc2e3193e06743cf40c99a3632340188d3f07b6172c1d885c3017611b401f8d13045e052c0648d0522b20a141be82b68193344c6468d3f007a195c2a6854f0c9e3c4466f82d516a22d3c464891b0b0e08cc5a986cb07e6244a063c5cb0b8602ec236854f0aa603141478ae7146903162e185bb0c65030e331854d0aa2193c1f88a6101f60ebc20b80c31ec60654062929d097d03160ac80c30a9a15441f883af082e3d8c0ca90168187020c07d803f0176316c1ed80c31896038411680c5018e054c57540c7810631040638c3f028a4c1a063c08318820fc41d885c30b9612cc62b8d49099228b45118472818b03841f88083007a310c0628c41032e1fbc39f874b0eaa1cf2062cc43011208b407083db01f600fc05d80491646054c8048101021230fc5b8814b189a3c1411d8c49188e0a0c0ef80c50d721dbc3a140c38106316c1f880bb007a047c6218089018e032402b80c30e7e1d2c3aa873d188201248048809021231340a58c3e8193020c07d803d019209fc61c8c490ade0a1c62791511886031c05d86570cc6199432e854f0c9e31640d8888f0fba0564807411f810624940d28c588193020c05d803d1886031c04480c90e7e1d2c3aa873d1882012480481010212047c61f40c781f6066c0cb8c4f22a23102042c3b1010a037c0708481010618ac62540858a9a15441fa83af082e0ec404287330e7e475c2408a6101f6020c3158c4b0f62031c3d9c1950a551ec613f828327263122240c54d0aa20fd41d780bb0b86172c24040858a9a15441fa83af082e0ec405d85c30b9602140ca8f630f6212062368c55086e2ff4427917f048208dc2408d05050633d23d8c0830c4e317239ec3cf020e30fc09687b4810b0ec405d87b10f661cf40428481124b298407d852a8e7b02ec1d887b30f6215342a883f5075e105c32b854f018a1cf449280a7090203ec3138eef03b201ec7e585a48f6b12cc62b44818a9a15441fa83af0b86172c2e6846d18aa10dc4278bfd138e12048bf47b387ea00f44ab47b187ea00f413f93930f6233d414189571a091ec613f9393010618ac3d8802f18920a0c62547b18f6203ec13f9393007e33b43d98cef04561cbc94e8cf68f6703ec77747b181f600fc141862b0f623bbc67f47b184421cbc94e8d068e5f0f6490144858a9a154466083f101060ebc6228417005e021406f80a70e661cbc49b80c504fe12149c98cb105061d9e3158cb2890b1d2c01f8ccf07b6067c66284b319020f3c6498485196a052c1178726890b0b8c658828705be32da0cfc3db0ed600fc9028cb5228a32bc114920b19260b7c1718cb7237a32c20b6c3b1000202ec2e185cb08ea11b40b6819f000a332425583b10a9a15445198767090a16141fa91410f5f156451c4767998a0ec432b8663192613b42648a2c890b153c51a854d1466195c3278ccf1232161c51b82e30d95067e0028395033d11f621b81efa2b60eba0cfc005000205b42e583b10b8602ec23a846d033e07bc2558fa50cae198c2738c05194628b20f7c54d0b9616ec2a8844117fa0ebc03c920f1a99067e2e583b10b8602ec23a846d000a213c01e85bb201211f40cf84410e71067e00283b10b96170c05d847508da213c01e900908fa195c331864f0cca1974807819f135a0404071803f095607bc62b8d4502a615342a981ab2386422c07c81ff1a0e098c67041efa53e26b42a68a330aa6323c8c5821b03de07fc672447d8762195c33184b3021213b451684b71a861324650419f8b96170c236847b1472153451985cd0b76067c13d416d87620f5c000800502da121423e47398cc615342a8864f26fa0eba242c5150b960ec42e180bb08ea11b4002854d0b7615442428441075e286c1f9841d18ae15045184485800a14545f7447d8b96170c05d847508da038c2a68551195211f45bf8c93109e4444640848507e60ebc20b83cf0e9a1ed423f44858a2a444a23ec51501c611d42e5854d0b7615442208c45075e021420e80a707e61ce466287b90a8211f20b6c5cb0762170c05d847508da05b42428519145d121628a85cb0762170c05d847508da16ec32786e91471120611b82a682db172c04483b10b8602ec23a846d07ae038c0b6841d090a463c3a287b90901121620b8485032a15342a883af00fa01e451c847b0172074462244858a3a28ba0b6c3b107ae038c23e87af126e471c8e280e308fa1ec43b387b30e96172c2e180bb08ea11b40b685150b9616ec2428441143512160ca8515090a03cc295cbfd03a1121605d8c09198a481c7c18c8082db065428a85cb0a9a16ec2a884b307e60ebc220852b02da2dd46048cb71902047c16f848496eb03cc94e4485829632d2000c0bb000a170c2e58001090a32a45d880831982038c6078cc9030a32042598cc50a820f8c5ba841705f611b465f844708fa1ebc49b91c702d2305a17dc0e30176170c2e5854f1e3e3244222846f08fa13943d78c0905f52dd60418cc10176170c2e5854d0aa20ebc03c83e9017211b465f847b16e9303e25b8bff830632025d8cca9188a33ac0c484b719911216000800517fe121425b80050176) (ReplayFast.packedGroup 6 0xfa48bb8cbe827712cc662814f196a08fc78c83e912320e9c654854f096e332420e8189144904766678cc107ca320408e8c4501ce031409d814b029a32d498a8cc48277082465783811962077c0218ccf045200cc01e87230e9204ec8848ca882770e0465880ef008e154c2a8809522ce00b464981010ebd047664085c30b7604740a5814d196a331498a8632823b011c2a88553007a0234016810101d632046608ccf041232bc11486630c9e08340748cb3070232c40ef813b04fe0a4c0df916719520b8c17d811d0e8e1d3439587610d7207cc65f825f07d22cac41d90e485f7320416b8cae85c706148d88cc8837f0e0432b866505f904ee1c080470aa2154c01e808d005a03ac32b86630cca4554069813b023206dc17e413b8b86172c2a781bf027649ca106d1a5199e08246578229006633041f2820d0e461d2402385510aa600f4046802d0202320421b91130242446c98a80c4841b198c2a685510c9e01140208cbf19260fa45958bb68413333c1048f11018908268a2854d0aa6082412f8202841332d4117854f03ea32fc1ed80450a9a15441f883af082e020c62280ab096632047888431029632cc07288b8815715342a883f1075e105c0418c4514c23324331854f0c9e331425f83e7029e1a9c0d98ca90312021c05587330f8213ec2638ccb1922116465f853b099206fc64940bb800202ec66840ad896632042a68551075e105c622803d04121d3439a8761015a02ac0728009196631a498a8cb48413320402385cd0b76153c1e791fb192632d4595815722423c1448c89b68343090c78c412381060fc431580c3188a32cc072854d0aa20ebc20b84b3041a320465a8431029602b4399874b024644dc88d40c38a9a154c12f934d186d02ee002803d0cae193c05d81a1041202141fa80c2856f0a9c1d74209800a198c05d81a10c9e298425f808318fa06cc6a88c5d031232b20d0c4b309561ce415381a10106082429581af180d0a9e2e585bb134507be2a98551008e02340f7420998c231dc0c78c3c8177001405d81611f8a06820fac4571e3d068625584b30e7200f42e585bb034211020f7c0c90059068607981610aa6154463e8047011a00b40e980c98cc619940d381a1023102ee00280c90412198c32781ef0a9a15441fa83af007a195c32780bb0d9207d47aa884e84130824042428781da195c331854f192213ac0d38ae88413082400241ef94c207dc25f40c9819207bc104c0fb0cc62984327910e83df032407d8a610a56032401e854f088a3c7c1f88a61226212cc07d820902c206540f793730092011c631879f18c107be064854f088a3c7c32b8663232207bc63e420982c203ec32b85c30b76193c31882870e6e1b1c8c8820918f90a1e2a78047009631c463d8c7718d615bc3a942098cae198c0ec81ef835e069c27840c9888a00f42e586630cca16ec2a98551019212cc2558739088231f40238b79011a069c0d090fe819300f432b864f22b60214061c0bb0d92057c0fa806503b502ee2e185bb0c8218d2042c5c30b7618ba000c0050002021406180050b9615342dd8551019202ec0ac84b722b60ebc3ad8440817702ec0ea416d8cae198c332865d0c9e0194079900e817719942a784451e3e2e5c0d281b10cc6195c0d580bb007a1974327816d1582403a0b6c6630c9e05b418384be833f34fc2238d3482db12ac2e585bb0a9a15441f983af05e61102064c00503ee298407d892e818f051466340c38a9e111478f86570cc615342a88cbf088e330466583f114c2020c1d78c45082e00bc06f91d70e661d2c3e080c3096633141ec80c7192613b4264920b029228fc10d84fb0b1a1a949a98cce818f1dac62280df005e00fc05d819f199e18ac6068cb319620a0c10f82090e5e077c65a9145195d030e32b85c30cc6193c64084bf079e324c0ab84d9230a142c65491090a7214ec0a581c1196a1b0438140858002001404280c3197e031c2a6855107d20ebc20b854f19223c7c02680bb0b86172c331864f198211bc89784e5198a324c1f180c9086e20ec66491110a820bec65440c9882e172c2dd8c450882475c25b873325ea3202063c54d0aa2031c65f40c3800a15342a880c307e2298407d8083075e105c0648c530f663d8a064c54d0aa2031e1f883af0a9e120c78f40c38176001401e86570b86172c33186650cba153c32780c702da013478f8c91018611bc89784e517ce03220b6c0bb0b86172c2a6846d1466172c2e180bb08da153400280c707ea00f432b86630a9e213c0b685a503ea07bc0a981611f961ffc3878a2d0a72328a0f7c00507ea15344278551075e16142e5806322fe272418685150f5d05b605d85c30b9a090411b8d0319e60a9c14189c6818f170c2dd80c702b2047e0878632818f0e5405d811f191634d42a6855103de314c01880c707ca172c2e180bb08da038c01f854d0b76153c20b844123ae12ac51a8a330e6634c42c5814d0e4d047e01e86570b86172c33186650cba15342a785510c9e013478f83e9192211bc1d7912f09ca20ec064cfa5201d031e05d85c30b96198c2a6854f0aa2193c6978f1f07d2324423783af225e139420b8c9f0186323441d83cf18aa1d3439a91d68187170c2e5854f1e3e11bc64885330a9a15441f483af0b7612dc4c3852a810b000405d8005007a195c2e185cb0a9a)) (q (ReplayFast.packedGroup 6 0x2f4105405f801600041c9854d0a9e154c02f8cc102be0a44064804b009a319c0708cb316b618ac3f6891912d1057e000800b00be33048fc810b0275053600091f902770e4c5ab405f81ba017a095c0dd025604ec660805f81c603a46338cb300be06fa09dc00b01ba04ac8f0847b00020e4c331864f23f2449c2a782910192012c026897918ce246407087668257002c00083930a9a16ec2a9864f027605340648c6701c232cc5ad862b0fda04ac23d83a1086618b4372412b8c5632a4604854d155204ac0e380bb88a602ea0a6c663001604ec0108665023213e406e80010726195c2a6864f0976472c0a691451715053600580dd0162173415f8b728277002c06e80010cae198c332854d0aa6020e66080e301d2319c659808d070203245ad8cb1023232bc0018083199d04ae6548c090a9a153c2a98aa9186a07141478918819300dc2a985510e81002e064812b0016039406f8c6d19660374091815903a606bc685400ba73a032406f80dd00160e047e08c6680174e740a6862b0256047c08d80c901be015c02d805901ba000409d815f198a32c448c8cbf070a13241dd91b70f42002c270415f9dde18b489f8c7c82774e7406480df01ba195c3328c930276318a08fc6570cc6047c276414d8192039406f80e701ba33046398d05273a0e0432b866502770af417e412b819204ac0738cc101ca3a44682412b81ba3fac06480e5196604963168cd0824300041c99142819304846298c45024a032489781af187a038c62a811b023f0fac6a440c9824a04846298c450cae198c2a78551027613ac08f83ed0796032461e80e11d22312a064c04d188a154c2a880c9019a03440168071025504ee32b85c30b96199432e854f0aa2193c08d83d1202611bc7c5807f02573d5c89f41258242314c2a7855118b204ac08d812507a104ae0908c5318b244bc622854f0aa23dfc1e58d49024b118c62a80e31879048e8b280008243316462281210aba30f2090c11f1882311406e80e301c23154625812103b618ac62d8c3f0cae193c03e815f02c235247888c4d0d96315c5ae8c46824303846258c4509923a4462b411f988a034e0ac80dd03b5020e17e8241011a00dc32b86630a9e154414980d30106070c8da8efb02ba13aa08ec75d0efa0c12080c7372739030e22b80bb8a9e154426940ad8eda04aa055c97526a5029e024855e810f086c7ab88e08107170c2e5915501a6070c23440638cae19942a7855304320a7417b40059a8e45a469a4001800a020c000806317fa03b40ed40638106000403180bb000a195c255864f01da3f0436585c30a9a15448ad91410e2607540d681af0e11000600280010106018c05580870a9a15440ea847d0002001404180a718c230f40c08c65034a31e2055c08714c2029c63081d5032a02ac0a9879f18c502ae2e185bb023d021e0538087125d029e25b8f0d010f15342a88079056d018e04180050a9a15441fa83af00c612dc1538f0c80c7001400080bb0106018c0438629015600f432b85c30b9a19945f380a705524e4c17a40a783aa06a40d1939102da3042043c3f5015615442a683af0a9e12ac35e82a70b4a08dc2958b8f036231e2031c0bb000a0fd42a68551075e020c01e85cb0b7603b40538063010e12ac0b0844103de0762043c0050176020c053806307ea18a42a685850cae198c2a98be7061a02b49a680c32116069c04340c38a9a154c00280bb0106029c056934d07ea198c0318be7061a03b402386290b0a00f432b808102a60754043c1af09d60a1c6518c59010e342c1318ce4815b018c5f386290b9a16ec89b827680c703b402383f50c5215342a883af0b9617342dd8159096e018c2209183047a09d2053c6270175021e56c8ad715b62b7428c8558810702ec00080050cc6193c6338083010e18a405580a714c2048c25f40ab8d7e22ca053c005017600046338087190232d404183f50b0a198c32780a726a61af43888be7097e030c28a80ab226e32ba055c5cd0a9a16ec0f682d504ee2aec2ac8ab8814f32d46598cc11902052c2a8854d07ea0ebc023803d0b9616ec2a98237047a32c4657911b014e33142558441011a00b408081210ec61d3a053c043196603a4640803109e60f8c5f380c3194d021e2a6855101060fd41d78047007a172c2dd8553096612dc6628087198211041f180eb011a00b40808109024a324c03191370292086c11b8241195e32c4659803303be03a43af40878c4e020e08e862d07e203c40418a61041232bc331864f186e021c64084bf086202b2043c083188a32cc0728209186e333c2a781f5197e0f6c022854d0aa20fc41d7841714c233240788caf045200f425981b3198a02ac6548cb50312021c0ad88b9014e3c140a4873319622464649876b03be082c13f901d19950476062811d1982011c01e85530aa204ec0738c45011a00b4084939d023a011c2a88553007a330409d80e7188a02340168109192612cc66284b7199215041c080ef0cae198c2a7823f1e320fa465f891909da1324612413b841232bc1c08cb103be03bc08e84b3198a06cc6678cc107ca08a40198047007a154c2a8813b188a023401681010212324c0a4875e827732c402184b3198a333c66083e5195e08a4019813b0e521f0c0a68cb5096e13f42a08cc8829b333c6578cb1006604ec0ef823f1e32) (ReplayFast.packedGroup 6 0xf43418304835300344ae803d007243ac4a78967035224ac81587cd0fc61f2c46d869709261b4c33e805305da193477f834712e625ec4c08677216e152c36b87110bca161416286e509b61b120d4c00d11b600f401c90eb129e00dc00c803b00e6112c4b982ed251a3bfc0f8893f079214e4747897a82ff1524400412b84ca3a1a006c00d025606a410592a3112200340d4812b04164a8c445806f00da0054009829d054e125c443888309ea0a1c0ec817f105e082470e42a7807200f414e84bd0a2a00340d4812b04164a8c44584c10cd61a0c3408871111a22542eb86df10361e649aa888309ea1a247608876853b06a4095806f00e64d54285420b80de00e401e80730c960a9a0d4c12b00de00e401d803d00e6082c0d4829d092e142c25e8515056e252c49d895924421f3c40f906d12d6112c29742b7841606a43368039007a01bc0958073053a125c28584bd0a2a00ec15b894312a20bd4810844b12450ade10581a905f60a7424b8039007a01bc09580730a1612f428a866d001a00ec15b83058bc615aa14ec2fb041606a4095800d00de00e401e80730982142c94a829c85f7082c0d4812b001a01bc01c803d00e619ac341829d252a142c25e851505ea0adc4a5893b12d625642eb863885eb250c4a8893312be124c99542b7853a4a5415b8953126a251431c82bd9a82069215bd06d103e1c7415b905d12590ade2eb8d41056e0d04453863911490ade47e863911fd0a764388d41068e21ba105c681025600340378039007a01cc14e820b110d0a76340800d00de01b401c8015002600f4039829d10fe222c0ec828702fe0adc24b84c30a5a20bc43d848f041242b215bc53b24b50a76340812b00de00e401e807304174a541ba850b098219643fa41a9825600340378039007a01cc44a8965127a25f494a83750a16253425e851512b648843e587bd09be0ed44bb81a91dcd04ae09583751f9d07be28d87c7244104ae0068887007a00e4875888310ee19f4445812b03de2252095c00d007600f428c812b068241b4437907f111904ae28c8493001a00e401e8815103e3e0438e850f02ca20bc104932121a613cc62f400d802a004c0ca817706e20adc105812b0c2600e401d803d057a19f43488703108e0a7429384c109e61af42a2800d0fb20efc48142bd856e082c15e82e3807200f403780730a1612f4036819503a61b7401b803b0a5e105c22582e305ea25644a084f51bb2360c0c08e1c85eb00540378195028200dc01c90111aba006403981691c2a3874710819d0a763f7422291731c3213241db42e3806e00f4432885510b6214433685d70c724a3442642bd825600e401e8497057a130432990d31182350424a42bd80da065400991ad01aa184c34d870900de074c0958039006e00543c0884711fe3f740b49011033a385215bc12b12010a76095820b032a0054009866702ee434c46f83350539082e09589010256082a153c6590d36142c260420b80de01b40ca81d3006e00540098911108e082c29688ff02ee23e40b48d6f01460a766a0889e8417211c037806d03a6005400988ff02ee146c105412b832a01bc03681d10255083e0cb8e06825706541078287002a004c1b882a702fe0a741a88e1502de04aa14ec07100de0c3c14e42a780e201bc1878d4124b20a7647888bd060200e401d8dd105230b5c719428f86564bea143c36b058e095c00a801302ee0c8a107c70f1025083670a90e11bf9082e01c803703e908260b5816910e507d66ed927f1c3d07be385881283db38dc73e41bf82d621aa0d4c37124b603fc0eb8217035218a49a341a986e201b4009801901fe085c9098629252a48b20d2c5d70bbe22aa0b6c66d1da9057e3889316827719fc2f5412b864e229c12685f31ab1046e02580490cce196417e41018096011c2e985c70559034e2ab91d3250103261f492f8812f035c0128023012e026478b92770795030e0b882cf244d02f607883eb08ae45d41e540ab80ee01ec89d80b08113020c58483511601020e1af835915ed013e25284b50cd100461349064801727644f88681067a280a001c0030022324c005803701ba195c3278fc103b607547f5807d00f605649a980ab03de1b24314804e8007004400580dd000215342a98ca50106327c07180e918c6326c046838116b632640018c9681070044649800b010610cc10790ee8107004464980dd1fd60482031c13b00010046031801101ba00041c986630c9e3fac260406381a6004202fc31d02f9013e8ac8c6d01c63412008c00b01ba000432b86630cca15342a9805f0106002c095805f1952041c00886630cca046406e80210dba013c65980e118ce02f4657801d0112018c65881df0002030c65f83850166105c02b805b00b21acc36a408980020e4c3f6808880c70fe411b8f1900c502f632b8665228a332c22c8b7903860bda044c00b004213e4664854d0112149c2908c2e811333242a68a490a32294a027c02109f23324654800107261734332854d0aa62d6c31587ed0642062c8c440119952002c01b80dd0a9a154c0648c6701c202246598b5b0c5632bc0278011009a046c1f58101023d013e2a9854d16b600041c9862b0fda32a40648c090a9e30e414790d5038a2a1c4cc816b154100460008cbf070a333c0278059006a32c448c81df00221c5c3d18769230e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf445e42a78c0649f214ec34706822302143c33b1085082e2f2815e837f095c1b18bb2801b00340df88d71e9223cc1928910837f3d246a08818801b00340d4c6790bca4ca20d2c6930b321b12009c4030a3a4132006c00d007200f40388073034a06a42aa820b0d0a004c14e85850b4a35044508287125206fc9b6891d054e12f428a87e103e22312153c06f00e60c32143c1a5002601c403981a90aaa0a746a088a10b4a1614491820b0cde0034342806f007200f436e8681050e248428a82a705f613049b6850b1efa2472153c6850922125c7a9891f100a3d6a14ec1a50026248c0d4820b0cde00343428039007a03fc49385871f42209c0df879912521aa47ad868109e63fb448f4013841606a4009829d0b0a161c07f8954853b0a9c009800d04161a140d48d41056e0a741538013001a082c34281a91a820adc7d086f1069e00344aa82e311ce0d4c47f42b78cde209c0df87991eb6229c4a0849705f50a9e0098950837f19bc01c803d104e20943cc871b0d5241b427985150979004e0d485d9041619bc00686850a92069436880130032100c0df82a709e60adc20a89330bfa4db47a88829104e259430485e50faa1e6436b82450d5217542c3854f12c10ade03780730352082c0df82a70a1613cc337800d0d0a0adc35488051d7a0bd47be896085eb3e8400642b78b0a161c85d8960854f19bc0068039007a12f428a82a712660adc8129375102a250c75e8f7d1f42258215bc00d007200f425e851508061a144b28681098212443338497128641347a9850d0bf220143e78961105649ba153c039007a12f428a84030bfa3d448268965057a250a0dfc20b001a145c0df82a7056e13cc27a82f506674db4183c82b0e3a3b7a17ac039007a24f449682bd8d023fb215bc013034a00641538415001a082c0df85170d0a0bb449e82b7109a0af419988e4857b179415e8f8f0cca40e2176cecb1da64db215ec517001a0d3c1b4878f1d9621fc83c88fa854f0a9c1a7836305d90a9e15381bf0a2e06a4105866f001a1a142aa8039007a01c403982bd060e16142d282f50d521aac27982ff06d649ac260436b801a1a14333922285eb00341058685035201bc01c803d00e6203440287e31ea642dc24882f509820c367be850a860f0bb4153800d037e0c3481487cf10563e8407f8306861b003410586850352124407f830d05f63e8418342fb9052209c3f1879905f50c1e183800c861b082c0d4800d0b0e0c1e4ff835312110bb6153800d0352082c0df86850de220a441388250fc61e647a5902909220bec2c2858701fe0bb217dc66f007200f485b86a909e6130417ac68111ad0bb64ff832712110af615e8517080620947a592750a210af6153800d0352082c337868500de00e401e80731f420af448490390ca6199c26084f30a1642ec2c286a9101a1f8c85b88c085c7095c86a82c71efa085c350920d1d710af628b800d080606a4105866f0d0a435416381650a221f2c3cc9223067e2182153c00d04161a1400a80131a820a9c3e7882b1f421bc4456834f057a227412b90d517d205da15ecd41001a0d4c44f42a79a8220cc28b840320521444248816502d205ac437889d06d20a9a0dfc00d0352082c3378f511fce3ce47d081bf056e35044568f7d11490ade6a088a2837f06a4006908102ca4d6c403820b0d0a19bc28b8f391f423b247a88403056e24e415e887f01fe41642c281be857b3e9c86a88e4856f06a4006908102ca4d6c40385d904161a143378f25069e3ce428b906f1fce0adc15e82e3066a0bb2171c34f05c50bb60068fa11efa27fa171c6dd034a095c19186530a5e0a1a15ec2e311050ade0d4908102ca12440068f391f42082c3378fe70d0a01bc01c803d00e64c74285894720b21302153c0d100de00e401e8073244e3ccc32984c1021e142c29981ca841721946a088af067e24320d4c209035106fe3428039007a19b4813881b102a1e647c086a91eb613cc2608491092e40a44a041a99a8222ac481833f10b5069600681a90076112c0d28585037e082c4b7858701fe25da105c2a71a82082a153c00d034a06fc01d844b054e0adc6a088ff0682229a15bc00d0b0a0adc2eb85871a2e03fc49c42b7801a24d415e8d16854f00dc01e928c837f00dc01e928d035225f401d844b12d6175c52b81bf1275069600681a90076112c01b803d1a824a340d28a5712d625f449d85d7037f345c4ac41a5806e00f494681a90076112c0df81a5041722a41a388ce834b00ec22581a9006e00f494681bf034a19b43428039054e1aa427984bd041614544a98f4f12690a9e3368037007a4a3440388050e363af436f8519053b4db4498420b8076112c0d2866d007200f425e85150dbe1f8440a8ebd26da228c0f888c6837f25bc458893d26da20a43f190b711ad06a60378039007a01cc340829c801b00340d48681041506a600681a9037e24ac153820b84162602143c06f007200f40398286854f01bc01c803d00e60a762968287897a33e426141bf801a08244b9895d050e26044b3851708060bb46a081a912fe01bc01b807100e606fc3e587bd053a125c4a7850b09ea137c1d881d710d6169453380a31b350a76029806f007200f403984c10a1635f4435930111ed06fe006851102ca43540df88f6850f0034105c8db001a0d1c17642098076) (ReplayFast.packedGroup 6 0x20ac7bd81cf0b4e0c5441586ef183a3bfc35c41cf8b62073c2d38315105618ec2cc90cb162118ee0e7831510563b6437841cf8b4e0c5441586ef0f0a3eac4bc85b1162a073c85a8aaa8b6320ac85745a7862a20ac86785a70dde30ec36286f30bfe17f434845a79056433c40f85190b4d0c569ab8315035218ea18ac6c50c7620ac2d88643215e0c52321c643219e153c37985ff0d6635f45874643a19e1bbc8578b128b631b1441590cf0dde09fc18a86771056433c31d86c504fe0c547bd8f490d310c5641590cf0dde1e147bd86f10de6190c2d8831502d61b4c53145a78de21a342d3463b9056432c41590cf0d62145440f85a78dde3dec37886f30c76169c2ff86df0d991ac628a882b103e1ac436286f10de618ec2d386df0da91b1641590ca89971a4c153859907621b1427984ca8d6320ac865882b0de61454415881f0b4e1ac485f86f08d6320ac3778c290de220ac3778ff112f217f460e81cf155616c486787850c86208c358883721aa0d8c68e8fa5196d1b562ff859916223eac77f8b0c8da728dc5208f7d13a51b363488c3a8d732c3437946b38bfe2be457d8fab15fd1ac637789ff1dfe2ed234cc1a9173e3df45cd469198562c5c7be8c1e8cef27fc7a48b128cdf125c09e455f8dae180c7b843c78d02130209ed0bb1ebe08dc10a83c70d4218342c1855f09ce4bbc09e8157090217ac2394661824e009c0fe439188fa0e4232cc403209919062fc8f3e8c2b217c483833b11a5184e309833d06562c6a309cb8106622cb2053c38d079a30c2006c00d014d17ae0068f908b1b0034476458b801a1f7a2bfc00d272115ae00691c88acb003476d455f801a41822aec00d2185152e00685648a93003484c452b801a321228ec00d2515143e006921a89fb003491e44e5801a478a270c00d20d1136e0068d7a89a7003435844c3801a441a25fc00d20151296006900c893b00348074499801a40221c7c00d071d12160068fac874700341d14481801a3d92206c00d081911f6006849888c70034782444d801a3bb2016c00d005902060068080888f1b6c0bc43f18bfe0fc2218c27904a609440ba441d8db24b4220dc00d0cc20b3c16682512131073e00681ce882b45b437344139b76067470543f38d364d12069c22901a50fc6346880287d717a497643af8c0e0eba1f4c6db20f5020e1b08082879b146c1e643db82a6470a1e7c55326c500e6209803885c70d8c171421d843a473a1e4c49d25c50efe165929086d7125c1b543b7a3e63be21d7c40b25110e9e01a904a86970a741a5834306922aba1cac52710c50e060b787871f4d01c624b84ff00e10df62dc85bf08d90dd60ce8e0086e3106c736436b809a012427f869509d90d1e2a08e74861b3e5c7ec84830bce102c30385510a9e00048da839308da4a344ea882d05f70aec8c14241801a3e5c7ec82410906181c2058fe308d247a407783ef1df6193c331865726a614147f484ea85eb3e5c7ec82410906179c303840b24ae10f407a839300023d747c782c2857b119c23085d48227055408982da856f00347908f8c814b09940c380a4854b00348d540d581de411c06a840b05190a768808287a2062692104c02f01ce1c920f8d2db0a79043e24b86951a1d03f635184e709da04fc29f40cf876a137a04fc06121560bda039c0d10c2a0da482440718cfa12fa037c3dd07ca3a92036c6950cfa273a01ec025005205f201dc0f1089900e612c80cf013d00de1b1860904ae0a9200cc5f304e647bc13c4017801a020439b82410d8d005600680fd1dd61cdc363400d801a23040368fbf11ad00360368039001a0a1c4c0400d80e201bc14e830f007a01cc006833111be4114314861f1f9a00dc01d8fd0801b385c34e860500de005400689090afe00641b38f6d058e476417b400d801a005c038856d04321a741b386cc80e70cf401ec06d007a08244b7403d853a01b44be8911060201c4037830f001a22ec0f888b1021e00f447140198d32181400c80730afe4a9476e83c8807b01b400688bb122207c445885e9006e00ec01e825104ee41143148ef10f91043e2f4806d00de00dc01d832511e6094413b810f1c6507c6006803b04be0ac40f887fb1d090a760368039053a26044888fcf064a0d9c479429d80da0a743878905208a17a440c429d80720a1e19e891680db179485e870d00d9092e16382fc82770db47e7406d8072236c01c8917067621aa01cc29d00da244409d806d049601bc01c8037007601c4130826503523594460830f05a6363209dc06d04960a1c09d81a9056e097c006806f007200ec03887fb12060c3c0f88e8505a6378215bc06d11810a1e14e86f5049501b6143824b00de01b40388073067e20fa143c33904970a7417d85e504960adc6ac8251117a0a1c46f42b7853a0adc17a82fb007200f444d88af0d0a227c96588270f323b0427988a909ea0af4452424b8496226c19788328497092c460832f108d092e14e82b705ea0bec2f2925d006e00ec92f813b007a0c9446888d50d0a4b2c414830d0c5a10fc462824b08062332186c29d21b20bee45885e9175d0bd614e81a9116217a46ac891105ea094447942f583520a743d442b7853a003445d88b50bca20e40068345113200341978d5904a222da14ec2b7053a396c44d42b7856e0cc419588c0856f17a46ac825111be)) (q (ReplayFast.packedGroup 6 0x92a311c6230ba90ef607b83bc90ef03249548f1e88e70fec1fb863286b70d6c872860708e521ce7d08b38905f007400d8047009205dc7e4882f106121c68f3846c90df0d6473342c1857e0b04040486b86a60d5c53748658bce4b123fdd2b300c11f0614a837681df011c0774705881e035a34cc69b0e0916f62de85cf087d15fe6d78dff032e386222cc52b05ed115e106845908ae460220dc665083506b60d6857e8abf146434c454b8e1e152a113c7fb044d139634e87c088231b0c8d043c98a9e157a1adc6071fed0d5620883c8856f1b3415b401587ee0052044c6db09c9020e044808306b60d545c9486186a24c6a372c64f0dc9089e2e585c308dd086e10d82268f6b194c798446988d21ed499e47618ec2414a42fc37f1cb1216e5bc8abf234a460c20590a488d31ed413b85c908d1215672780e91ce9214673d8e210312361a3d0c049038e20c20c5c7a11bb6062c6e247a183221e820c2ce7b1c4206146ee4371958a2b1c565902b159107d61b88d84831f07d44288d6f031e3712428c189030a358a426c4d705ed079e01181e716e5206696f8e7e8517206414548478322377a421d2d31cfd001e6af8d6b000e35d241fc0c9232e11b23d7c6ff0f5d20e65d489da859b0b3401648338c9e1994331849c905f3024654482d9b9606346b9480990121cf2411c495067e2ab240ecdb91c46065c704401781ea005a25ac4b50f89206e03580670a15046632d8118879b38446d581971bf103be0778016814f029c1e64813824e465401080b10a510676702819d1b6920362058f888327062c0c98d6e90130ca41a1833f1585200e2dd85cb087914a62dd85cb08850f4e1a589bb067227b21e6c38d07a6291a053c3cd014e14a42908c028f43060c70f474f8cca1d3a3afce4d06fe395a114c0410ebd089e11387a11d0a08a474d419f833e31ea400c34906760cbc5c8473b8e764a846e247ff9b0a061c70f47fba25e0a923fac32f06922e423f0c5bb0b9a09ea3efcd81030e386a137c26904de17523eec5bb0b9a09e23e4c5bf211d1f1e2dc92d886db0db46b181931bb50db60c8818d1b0907361b681cc8f8b057481a42a98132036a151c2a30552012c2e9825504b20e423e0c36721bd09c613891d48f6b16fc93c4789a4b60dcc3c44391872200b224cc0f509311ece1488dcd05a237423cfd1b3073e1e7a3afc0450ebd1ec61eb83dd1c19052e0a58dc1028e3742113c7a1044d1dae3b580e901ca36023d7c3170cd109ce00082731896343435c8cd68f53102c236406f87ae01ba3d1c5c126751e2634e809e8e7301043c4420d841a1ce46d3819d1bdd1d86034852a87eb0fd407487608f4308b4112822b04363a2a113c21b044d1e7e2a986688437086c69c8222844f089c1178e888f1f09843584789808600fc6d0478180821e02119c04b04660202148c2d30521031e26480c68827104c735434d869a13b23c2c255049a07f23b6c76d1b891e0601f8d9e861308bc184414b829605146fd476f87ba0e7236ac0470da91db66e081971b391dae6bb80e71c951d9e3b5876686eb0dd46d8476b81ce038c6af47679b02037c6d847639c4a36ec0cb8e0a86eb0dd47304597808e03ac04043f595c61f146df438787ea0e1c064859707951b7e0a386de8b07183c2c1476181c236c23afc03f1b450c261f383088eb7179c986415782ae142a3a9ce910c651d3e6548cb51902173419082d30306276c4ec873d08f60a3a3a6c6fd0e251d2e2dd85cb087d1d26136924c84471d24111822d043e3a5a111c7491d26088c74d4749844208bc1158e9488e339641108e42877b02a405a434d836a139a096c4c9025a11c41de43138306498c189874f0f120d3228ec2c70a391d1e34f84ec8e83426c1d5473d892a27644d2832713b51cee0c181871ac51ce6106819b0332367a003c283000d1cde4f8898d02de283239ace21041f083c6db46cf9be2370c0c08d6c8c7f145c84e463d941640ac5064601940e145c50645df8bbe091c36784050c0218f43ea87cd103a3ea431f90948c7b191431e8f268e6739fc0c98d8a8e5f124c81f92208703145c20183808e4b16341f4455d8e1e157238bc40d1e751c2608590e88bd7011c2f5470784d6078e0f181fc854b172c2e1846c81e303c4023816305491bd634290728dcb16ec37246df8296370236ac0ef01011b4e3698997153e2a12369c6d3222e27ea369c16702de291a366c04900960182210c49308411b160c68ddc825704ac13082671b2504ae0958d908207010408190328d73099c2ab86b082f71a540bd46b3806a00cc0178d8e815b05ac056430da332466c0be424184820c3497346b1959a26d419d8ab88d330d7c0b78f448d23075470a467786ce1c1a324c66909760e4c000463b859e05c418f45b1821605da2d5c60f04ae0d8c10b90d505c63e7c04a82ac8ae7081c2b94139842e04e20fcc24f03f1169e04891cc89630c8439d8665059e15220a0c5af0b561922060d1ad22fa0502056d055039d00260e786f10de61f3c8624007843e12c439f80c1000e002405641398c1a16441e180d106de0ab412c82550a5600b409c92708a1b0d7487143158806147c28641cf839e20ac40f85192181073e0e785a7062a20ac31d41cf8b62073c18a882b0dde2c547a489fe8c87135429c463b8de21bcc34686d4839f) (ReplayFast.packedGroup 6 0x2b223bcc4f50b070d1456740a395a62fe459f8bd917862f94051868909ea19c481585e10f9a1f2c3f187a70f7a1e6486884df0d520e4c1d88585205e4a145f892ab17e90fc62c18adf0ef20bd47c2867506fa0fc4068c0d106de3eca1f8c78116662c641f88aee8f031e041978af68f0317fc1978b810a3e2e1a2c1c7b90b0519d63c08b308b071f1c17a87131fae1de42f48607101214bc33d8d511aa619d492284f51d663fac2c147ef865e2e4a33acbf70cea2f823dcc7ef0f712026293851b17c51fbe2f38f550c0e1b6c1288f5d0b1612c233dc67b17ad1f1e0d4828b1f0a1ee63fa87a596320cdc59e4781865e2e123bccf8517260cbc59f47258e4a2fea05bc0b7261602e232cc0230cb11d1630391831fc6220a33ac52106862dac9ba867516751c961a48343167d1a4e33e86ca862b0b1c18a467b86920d0c59845cf8cfa1d122c1c84313ae20621a3c329068d0dee194837a899f181c9b091a50b9d0fc61ae816b07e104e6350858302710c560eb84cf21910bd617a9325062919662f68658862b0c544f2867b062a283c7c28339136519ee18a820593ca27ec1928a0e83d717947c7867926ce1a5c7f0838f1ffa08140f54315862a3e1455b83151f0a2cd41a28aca8cb30eb432c44cf8252133a32cc6832455192620587248c030d94163850f0c921a5c56043158ef22b7c3008bad17122e7434683150f9e20ac9658afd11d23e8480c89ff02722e62300c329065e2cd2231c5e50c120dbc15a443d8cae118a215c6930cf63972049c0b90162180421d842b0bce024c21e46239e52027a109c4330a5d01ce2a4821300e5109e21386228a3f147c32c4315973a2e5418a8ba08ef34ac45f5833717111d7e07a8adf21251d2e7aa9156896b12bc36241cb83960b7c0e34185830a332c25a4749864a2792362c6c51b0d06067138d930302378a3a2c47d0891173e2e7846e8e870ed4397439189020e420ccc1991ccd1cc658e816f16b1116636684588c9319f42248323858e0c8a2e3c64f0cc6298426044e180020e4c3a5432389c20c8a231c64f0cca198c324407f80fe01ec231458196ca13d45ac42658c9e195c36540a581ca08ac13287310149118e2318580807f010401f8da48b7f16fc2e3863288cf119c8f3473f808600fc6de46158f8e48022e0c5c10b9218ca23fc02f08fe18522b4c74904da008c2b447279b92458c6fa431589260c520cec19d1cc91aae03b82008c270524309460181ee18041d04613829e37ea300d0650151066671081991c0d11fe6ba847f1b11178e4238e7e8aeb085c030448d9cc639942a08e6088ff15bc6bf4309829e0c22236c1471c0510267a4808a87871a1441086aa80270484009439ba2c2023c64340d78906035a06fc0df1cf50df630085250a362ef21bdc4950aea2aba1a3c32f165d004e9ab801285eb4abc5f58a0f06922cd215ac2bb24650a2e1a58a1715a20d1459e428590120a2a12ec85f1c9d08b6246848b010107d603e8cbc83db093c01641e585b64c8a0dcc1b906f60de472341b99ca20dfc72440df868e39e2009c4091cf6079473f801304ba14f429c82f50c0e11140ca84091cee3dbc91281b9037605c40b98d851b6a38d47328481005a46a43a187450ef21ee40f680df0c5a39341328285056907b62228e7307c61d9c23683c3192207d423f41e580261b6c204825d1cf614f429c8e7f0e2639dc0f2862d089e39343118f6f0632494a0f2c2f50c0e11140ca86db1ce60f8c0f28625248218a46c28f6f037206ec8f981711b6a38d47328481005a46a41bc846d07060f0c39f8e5719221e5411f81fd03da39b40fa839a83cb39cc1f18607088a39343af925301d21afc0e081c3037639f43198e050f0236d470f822d0b82178c1be81490fde0c84064873f03ca07b4393834b12d90bd636d82510bd2106c25881bb20e90976204801304ba0bd429c8eb484bb1c4c12e8e7a875f3d34787425d8bce1b6c29c860723da495c7ae825d075e397c477859910c9102620492af1121102620485270a322834204833d0a4e14644f144098c261024527833b16cd102620480131d0614e417a80a688131c4c009851b014e19f472089ed067226ec12887a508920b1c190921d0fe61022056d02b0f9e073a009c013015a168e5018b9106762ca2056c89b0026221c056926117c502b6056887317ad02b62d18493258e0a3c50b92f1153602b4772835d0bf217f45838bf302722f32443c013113622745d2851b110d227644d8013051e184a439c3291485184e5f1851b142d004e44d80130c260cf41a189d88c272e4c5c38b851e1e19d458c401386560cdc50c8337141a227473f871306622cc45b58673166e390430980131e7217fc4398eff15dd227628c852713f20cac2938519141922464488a0e9137226c95d92e91711226e5d58b6d064a2faa44cc999133a161c4cd42d59bca3a7416a8e8c8c47186c31148958bd23da2438c607090621c47ec4883a30602dc1d0809308dd214683b936c8f13220c25788508c1714d4952813f0c161e22448cbdb0a422faa446c9dd0a2e278a445ca270a2e2932443ca030a3227e2441cddd1b0e060471047a39b3237b40c08e2e8887179c2e9825d0f46110c24680b08883110430d85d490ff000420f841918a9092e163824b05ed21ee0b18f988497058c2e8915308c6))) (q (q (ReplayFast.packedGroup 6 0x13b4365903d079513360518f14899701cc9288865099613342be85e70c6621942328f1f0b0115f68ad82f30d464ada266c4cb0bce18cc039925110ca028c0d884cd08ca3c7c22a871126ba018222ac71308aa1a5479e44cd899606c40798fc100c1132e03992510afa133443280a30b1a01cc928857d099a179c31984370b521b8412d85c30b8a132a2d4c07301461572266c5e70c66219403981c722aa13342c0c45509d115f6039925110ca028c2be85810b1b119478f858b892e14b425587130d2a0d322c0c57d037601cc2f386330b82028c21b855d0dc2017c12d808f00e6170c2e2926d007a00742b2457d8ac6119425b873a8ac701cc05185e70c6610dc296855d8b861714389869521d619f427f919502b61b2a2a5cf1f01f9087e115821e89a70c1c2698f9c89871a8c12d926687af0ae47ce877707ae0f743d887551022379a232c5e70b7e10fa221c44316422cd208cc4e9009a130a066c3c1019a119412781188a4f192c32884ea8a4b096c094405f8cce127c02f419383261ffa287c5f30be24892282c1871b0d140e25f8564899749b435184a2892b132c24a8eaf07c23a9a10fc21f1c7d134e01880351ba90c1e1838e1089970f8c26544cd9e3e133421f80792005046625f84d3023200b2013c02b004e0f2c03e812688431a8c21044cda54e1c1421f44cb87ba0f94755449587be0f9c75444638a0a140c040437b827e0dec0e4444386760cbc5c441ef892a07ba210c13f220a3cc21f8c28b069625c21bdc13f06de4ad2044c17101110dc60da81bb0a661a8c12d8061273a03f4933803d0afa0f2a1b4c4e10b7a04321a3c13f03890c1e0c18dce83cf07840f342ff9c36060c6eb408982e60222094c80102521e9202fc08f00bd0ade7c184af09d507be1bd88231631033e8758f1f021d028e0398edd06e604fc94a8535019e028c95c40cf86e6158c76e813f0d3614d403c8077256e182c3608f2881470dcc2b18edd027e14d485c860b26ba1b047f78fc080e707bc17f80730e1a01cc29b82f5056e028c183834316be2d9c5a380cf16a90c1e03986fd0df20adc051833f068604a446c8abb0c7638d418390f2802303d4008843a860f162c38b42ffa5ba01ca15ac1592069095e2dd85cb00020c2c1c989ca83df1fe403941eb83ea3f12039c0a30686028c03982b702520cfc7c28aba82530ca41a18b2880e70bd403982b716c22da428d812916fa41743ec8f4b20562b7c5a4412980e60adc05189d1067e2af2080c0651821033e23b81ee81871a2409440738bca028c36b82b704ae2b7c06780730186232c5ac8b4115e2100c2ff835721f2073c23b87cf1696144419f81651566094425840c380e60adc56f8257019e028c34681a91f0a030c9658825067e3d2c55a902b1561030e3468af30ef22bd2039c2b715be095c051836902020bfc12b85e515be0adc06786d7018601cc34682b50ef207aa061c25706d217942c680c285ff0cfc55942b58b022d944288b4c84af2b7c15b80a30352033c12b83291639095e346825720ba1f643eb8f4b1d7a433c37685af06a61ff458f425786522c9a0f5cb4505fe2d4a080c6090bca0ad2061cf8f02022744388820b0cf2435422484a103d501ce1b4858d1f1e040412b80c300e50bfe1839018856f0cec051421580d2019c18786cc82db17c43244129a64e203c82e40cf8a4a146c5a140a385ea033c9928129019e028c0d48bd48147033c56f816d02522f640518bc526da20a43d38bbb1f363e14563416d8cea04a60949325019d04a610a82f502da04a459f8b3b26da20947a587b9166504a609487ef02520bd40b680cf15be0dc42318780842b06a40674129819e1a040b682f50dae028c1a3853902521a347c283710be214b480c8829104e20943f187e90f323d2c3dc8be1159219c427a86ad0d520bfc2c2850f06ca408c5ee85fb1d9a2f7c1c986a10c061f9c2218215056d0dc61b8936d17822b3c5f08477084104a65fc8be50d1213d47c283650a36124c3dc872f15a61f343e583b50f4e1ef45fa8f9b099a1a845e181290a5a092c758434782da0bd4067834726e2274480c8371905220943d38f4b0f720dc47cd8bbc868f2f941a3937117850d1e3dc87cd0f4e3e6c7c28ad282db028c1a380cf1f6a05b21a3c347170505b605182f5179e1a345e3851b092605b41f88bca82db028c5e38493179e1a3417a80cf0cf21c4475f8bb920561f2c3e787bd1056132c39240cf819e2cc40678b3d05ea05b429380cf0cf6230c2ae8b390d1e0ed459987590e5e1f3c27a881f167641b433e854b166d157617a816d0a4e033c33d8b330eb21f3c40f906d166e157459d902126062cb22aec8c30ab905b605180cf165d04ee7ad816d100e16a460d40cf819e0d245eb40cf86920bd4404867b0fea2f8c3dc87cb0f7a1e6409d8bf70ce2033c26f8f5b26722fca404c0a306922f3233dc67b166219ec59e867b01460bd42938b3f165e0ebc59947c78b0a47723dcc51b24411c967d09019179119ee17a880901461c9433d8349179a469c5f140a39dba028a123c6d10bfe091c762477989260fc67a98fd481470fc41458adf07e2028c5988345158d028e17a87c707e20a2c051877916662cb428f85ff0bf22bbc09c8b388ef30bd43e383f10516028c346837d0ef21ee424988219ea63daa3dcc3f1068a) (ReplayFast.packedGroup 6 0x784366846283c349ec87d41c3838a3e0c0c541c185f645520a5c073000e1874051814b0a5a060636b80f5248211ec9b0414b8c5204360a58712819f001c0d881bb019e043405287110e76056c7cc410d800e033c11f81bb036201cc07a810d031640ec0ad86b7003a008424f919b1f32118c7c380b2821b0dbc00380cf01ea492c312861d014a1b5c23d80ec819f06ec0d8810d0326001c31681b1038604343b381c1273a0dbc03986a3037618a406786d70dc21cec3e2903500f6050c9278497096e19a42f7879f092a1acc173873900e6131c0ca8e3b0e521d5c0988d6b030e37ba086c00703824e7403986250c5218740868ebb00e6001c31480ce829713fc33e9322821b03d40a580cf821a1d3434a80ce82971b5c076410d89fe1d32076c0112489033e349874c804f4d5c01340558bca1b5c02a4007814a17940038eba814b14940394027804e0db204dc25125ad025e293908280df1a544eb8f01092e19f41a684bb0d96166478f40558c3603dc2d340299f0601c2013cf830031001e0138007005214bc37085e50dae01cc12d86a3027e00f424b918109d60fb401583cb0c0e130c23d81ee8057153c30184c28053001c01380a300e614cc0da81bb0a5e125c34086d70bca1c44351825b042a00f48f8802b00aa025c2e89153091e00a4208806e812f01cc0138007092e14bc34086d70e2206ec10a825b007a00ac0da85e50d46116404d827903dd015601e84af1dee042c78080fd00fa05f403083cb01363c5a015c08f244a0e6c2b2401982f61c4a003c02b004e01cc02a8627027e1a8c12d852f0dae1b8424b800709d60adc9b284ab0a02104439d81db21720374076912503de097c3e4801923be15542b2838303021e8c04b80cf06fe08ac1ee839d0f2e0ae204bcde9030638aa003c073004e14bc36b86e10e22096c351813f00aa189c30b802b014614cc00390b90b1206bc0d891251e420ad401484ab0c860a8c0528622800f01cc29980270a5e1b5c3708497079e1c44351813f00aa187c31386170056028c3b5873b0fbe12bc25b80fd267e3bf40869035207601ec03a8143000e070c030809722f2417a003c07304b604fc0e282e7000e02962ca814a800f0fbc03984c7032a0f2c2d283830aaa4d4412f923f014a0dfc115800705721ddc3aa879502621dbc6f940a5846a35e2003d23f06fe029400340558056009c0398055027e1a8c12d852f092e13ac15b84ab0e7640bc85c814b803207ba067cd95030e38a202ac02700e614cc2978711027e1a8c02a90b926ba06bc0d881eb0b7e17041e48fb1013d0156039825b0d4604fc013852f0dae1a04299802b0e7612bc02a806f8c2a07ba02ac1f5023e40d2015c06f0c3e189c30b8027234a028c039852f0dae1c44370849703ce0fd409f86a304b6071c0e28533019e00a417f84ab0c861044114874f250e19a412f82e7029601cc2638195060e00ac10f837f07ae01540f041e7a172456c079935326c1033e36b80b7096e11ec922807900ee01d481a81270d3e401c11685d480df01cc013852f0dae125c09f86a300de03cc179878b06164d841e384ed0c0e186c43b406f80e61a8c09f80270a5e1b842f286d7234a071c29980cf00de186c07b929b0b8e4912037c073027e071c29981c504b61a8c01384970dc2179436b80a30c660fd417f80290b8612ac32191a3045201bc10d81e1829607bc183802b04be0dfc26940cf892e179436b80b7096e11ec97b903500f607d43cf91f68057491c6e84029892e0f1c43b84ec804f01cc09f802b0c4e009c27080cf0c2e179c051807300521b5c37084c28053189c2f387130d2a166435e85a102f614cc24b80290699069e21b85e700f201dc0329353087608b434f831b24cd033e1828073014600ac127852d0e2616640f08f830356069c7f180ce83c3125c38986bd0b321a5431385e703ce05ec276842f0a663c7c0f0424f80560c148ad90b9020201cc30b85e701460bcc3c5843722fe078409a86d70e221b849a98091087646bc127822d097e1d1c1df84fc860b00ac31385e7014601cc013873b1f0612bc182852d085f1c4c34a849702f612dc276853322f210fa182c02b004e028c039852d03cd08d60c38e1283cf189c2f387130d2a3f4c35e85a1092e05ec276853300533c7c801843e804f00ac051807303ce04fc21b852d0d461c4c0f0864d0b321af424b817b09da14cc2bd8027004a00a468a812724321c820f3c52d03cd08b638383050b49079e21b802b0c2e028c039871303c21a547e986bd0b42125c1b58f83056e13b4299933f004e0f2c0128029024e01d40588717025100ae116915b2172122c051807303ce00ac21781f70a5a078687587128057179c31984650c12180c2b182190056078409f84551e6a45020f3d0b90bce03cc21986330c12180c0f38218845b01cc051848b045a08d426684a5085e15f2252c4650ac6162a18dc31b094908d62f38433086e170431986090c06157421b902f1e3a467403b821904b64c7a116c4cb045a3e0c39d422d8996122c02580a300e614b43898695092e13fc33e84ed0d9608d42b1846521d6056c116456390ca179c21791db1e3d132e2198562891701cc09f85e70996182424586328afb1a5427f90eb0cfa3c0436544cb8996122e245842f00e6494443284cd0d2a125c27f90eb0cfa)) (q (ReplayFast.packedGroup 6 0x1dc2d28632807f00642e6866500e60c7423d874d03250066039803f21b6006203ed0f30dfa43da00cc07d007e00ac0398007013e006401e81d503161b84163832100de14f4032851c807b2b7c05b4019800e006401e409f80e600fc921407d807e01cc92183f080c31354979403f800e01cc015806100fa43a408b82cf0e1248448fc850f0db6046401f86350c661c34370853f0a7a128c268809f034e48942268561078d01f69ab8061800e00ac03e90e902224844297842d00e61b6c08c925508763cec832831900ee1744030407d800e00ac047807300fa1d343898605034647842e88f7509c9068e2f48f0920ea04540c7407d800e075401587090bc500ae039802b00fa19942e683208327001c7d14157895211e208fc5d5057a0aa203ec02b00e601f408f86fd1d8d047e03e904500e501f6015800703aa064c039807d0e261b8427780070a790336239815680fb001c29f800703aa00ac696881900e6070c066402b800e075401585c30b76193c0d186e70e1a14f45728f831dee3c044eb807d00f6047c9a9939d0c6d068e0158c8707e100ae0e481c5034600ac37186e1000e48447a38fdb00e61b6c08c911d23e6140c29e41c9838a068c01586e30dc2001c9088f471fb601cc36d83190dfa14fc29e81190a9247cc08b8564838b068c00380730db614bc015874d0e261be42f391f302ee0b3c83a83f08057001c0ea8073038a00ac08590311d9d07160d1800703aa01cc36d8317005612e425486690dfe43d429e41c39afa14f20d1d357000e07541b68f011f0601cc27287130e65063e04e81768147448c21e406180c2394c10c407383de070c0398007031e04a4386853f0e96028c29e84970dae17cc08c8091260a1a0425b83550ac9063e9a5812880e7063c00381d50326028c25484b7025201cc37085f30dae1c34854853d0a7e0d540d180238046006c01082530a91068e0038377034507060b58a928147070c09481c10e1a04a40c7800703aa062c0e086e10a7a14fc08c873b0be61b5c0c5809109f21d2c003885b15be125c9228079038a028c26041c5831612ac26883550a5501ce0c7800703aa01ca0e1c47b025101563db80548383063c003803d83aa00f20dac16b1511068e10a8564831f001c0bc403d807a377a0c6c433223d052e1ea83df1a61050e1a4833714e504d6309846d1ca903b60768a8882634a342058c9110e10336066852e82331814303853e804f11f4013410d9e160f2a076c16b1549033e091843a819b4a3425b925681930a6c15e40a3907e0e942b2409f8c0e195432b84e317a61ea49b0409780fa1692044c6950cf23fca039d2eb1c49001e052800721b101be1289064807b060c712402b9b1606346ef4027875a1a0c26040199d7e02da003c007004e3f0c039802b000e009c09f805f0c4a187401e8007004e01cc01580a30031017e360887a807b1a8c29384eb0cbe198c2614019847e04fc31286290396072467e80191f32454c0ad86a3184e3ca402384e909d64adc32f8663019900663888018804f00ac0038073007a009c74881a30841009e01580a300e6017c013807304b61a8c09f803d0056001c07a91ff011e0afc0be931f093e046427885010ad5017e039813f005601cc0bd803d000e189430e80a300e61c4c36b86e1013d00f601e8073027e017c015800701f23c34748809680bf00f40c9802b00e604fc0e386a3000e0dec8c191a5031609a43ad928f096613aa01ec02b000e01cc01e915b01f23a4485c8101010204d4885403d800e1894314861d014601cc01e873b027e4e7401f86d7021900fe07a80ec807b00ac03986a3092e0ada015c05f005600f47d2836d000e01cc01e8533005618940518f0100de3bdc4eb8713092e1a0403e86d706e100f6015805f007a001c039818f1f86033c0f3805f005600f40c780071f86078201ec02b00be001c8a38192805701cc29980070c4a187401f823f0262022436b87110dc2454c79486a304b600ac261803d0796198c1a640898262001c039803f00be032405193790e26125c34a90eb069a02240944131800e01cc01f8fc300be1cec064c62d2076056c25c84b71f321a8c38883690a5d00fe03980070c4a18a430e80a3021a1b5c370803f036a027e9ce84c2807f01cc05180070c52043402f80cf0a66052c39d80f91d2206ac85c803f0586125c1e385750a9500fe0a580730146001c314810d00be1cec7488497078e2b7c85480f903b6050c85c81ab035e033c299862d098e0654351809f01fa15b40648555026200fc11781c1030e06346e341c19ace060c6b84131905a060c0c38d68807f00fc0988deb030638b2098c3e70382163a01fc3e50b1e1fac3c981c10ea200fc39381310412060c6b041c18fd61fc43a887c3026213ec35386ce8297001c8a38f8300e6028c0038629021a1b5c02f80cf0a66189430e81c50ff642a4643901480bf033c0398533000e028c07a81c1029604fc7e081c523fe3c04134805f0ebe18748ff80f52126070c03887128387070c36b847b0021070e9bc87130cfa20ea0a5c0730296070c06781e78f6a4b220e1c1c3000e07860d58e91019e18a405181e10e25070e0a5800700e6033c0e181e723fe1ed49af41e7800e01cc29981c1019e0d1a0e1c14b000e01cc29981c101ea033c31480a30e26070c0da91ff057e) (ReplayFast.packedGroup 6 0x1ee4d98a0f064e27ea03cc07b001a03a400b808500f601e40068015228a056c11f874d0e26030408480bb25ca1b5424c40c18b9a199419086570a9e154c17e8e3d0509025e04b81e6817700041c986570a9e15442578109018224541fe40a599ce099c62d407b80f60286092800c80f7003400b807b08f6121c0f3847b012f2b7c920407b801a005c2a6855300f62d6c066407b80020e4c01e854d00f62ea40e2407b810a011602f8122807b005400c4017801a0054050400d802e195c006815901f601ea006c00d002e00f423d854d0aa601ec25780bb080e052c0f080a5271a0614101804480f7031401ec0150a9a153c0778017002a153c2a6803d00f6025c77b403d802e003401e847b0b9a199419081890e79003600b8657001a05640af80fb81f6405c1ed8fc102c1057e0af80c482c306c4426415f801a051e00a815e81df42e48ad85a4808b17342dd8279000200d41c9854d04e606cc10c86b11f3a011466e40a5a28a00aa03cd111019900ae2e685bb04ea00041c9854d0411003600a8cd10b9a19943a6831d00560a1466880150e9a005c32b8665001a1f72015c6650b9a0c742dd914504ea0a12006c00d05ed005e091801705e6051a00bc0170b7611ec2e1802b0c6606bc0d6402b88f600542a6855301d64d340774017824600ac0b08515002a195c2e186630b7611cc1cb80a50c6601e480b8b6f031a005a052c0150b8617342a685bb0a9e4d4c8c9823d046e422c5d480a504ea320c29989ed134a26fc4ef85df13c506be2a68553040500ae01585c30a9a16ec2a98633035e080c10987dc835f16ec2e186330b9a09d40d6c40703cd06ae10986328057005409183fb26a608dc2a7854d0056464c3fb41479f4a051a0afd15b21724d4a077cba9271a00644ed40eb802a4522029c3531401005602981010029014e00a80eb23ea03ac00a8e9101d6014c0008393100616ec0af801501de1af42e685bb0aa60bcc85c827903fa029c113405381d6005474880eb002a17342a685bb0aa60bcc0ea90b904f207fc257805281d704840d4801504ae14ba029c01501d6173433281ad063a072a00bc6570cba005a020c5c30b761d4a00bc1af035620ca00ac0171f06014c00a939c802f00041c98053002a3c445d48041002e1af4075854d038b1fb44f34017802a23ac020850900a63c4432b864f002a1b1c02083fb0b761b9c07582c1002e07245d4814d869627b204fc7e1000215346ad8c5d0d7233a200ac05300821b0436181630cae193c00083931e2203ac2a68085002a237442e4053838a00041c98053082e01042a785510c9e07d435e821b029a3e0c27f8003013e0e9c80f8cbe84534e3441c41f5838a4e340298001072607d4401852901ee01042dd80eb0cae173432e864f0d8e44dc13a883902ba204a0e2c0410b8616ec36086c30c6105360fa806280a7010427980eb0b763344360938d03ea057c27f814d08ea1c3c0298a07142e283c29181c4844f17342dd827500020e4c2a68d091a9e338c692878e83eb06a40208cd100020e4c25790eb029a11d428a81f4843f170c319421984c20c0a0fac4f301d607143878052838b15340e2854f1f42297452a8a3f14ca150c346867320b50716412882b0e361c742a192bc829b16ec2e1863300821af4668407b80f63bda074cf83273901060fa89750c9e195c0fa86c904ca18a40a680e9024607d4132913703661a942a785511f0633146498041038a131c26491b5197d082665787ed13061ac20fac1231e0207d20f3c7e1000215340f341f5a28a03ac00083930b9a19942a68cd10d7e1fb419089fd14220cac1938a5f08f61ac20f0ccb301ca31120e5c5cd0b7609d439e40e9998203a4659414b829600020e4c7e10b9a199477b8321050906ce0e48507044a33620c2c1cb1989053600083dd07be34ea07ac35706c22632075c1eb01d503be2e185bb0c6903ae0f080f513ae03d40f084af0cae19740c28cd10e22078466880f501d613fc257870f0a72120c07740f581d62b940a681a681df029c66440eb800e332c0f084ff01d61c3c29e40eb810a078435e8d5703c21af432b85c301d603bc10481f5095e03d40d981bb044e1c0c29c420983c21af43618ff483eb0784075815d0d7a0fec00083930cae170c2dd864f095e200c0fa40ef83c203ac07784af224503be0f08001072612bc5c68803234a089a075c00715ca078435e86c31fea44dc0f086bd07f6195c2e6864f0a1214ec11380ef01d602345b941f5a2ae005c31a41e183c207ae00381d483cf32bc62286b9199d078609186570c9e07848a581e70d920484388852f12ea13820f3c1231e0207820e2c001006a071486641e18312048c0f0803d88f600f20f0c5cd0cca0c8409441478cae198c332865d0c9e07540d581468397053c65a41c98a0e33fa069c75d0e5a034a0e2c1491925070e02180411931069e5ff8ca8831331140c38ca881eb311466481891951004607a801126c1068e01291b483271794211418b8952468a0a3c1d5020206bc24e400d801a02bc297402b8b8616ec01540cd80020e4c2e585bb087e14ba05bc06b00d24d4a04fccb5028e324a03cc0fb07b614cc229929d09d901ce0b48167170d00fe54c8a9109ea2a52015c4d901990066039802b0032153c2dd854d0cca17342e18321007e47fc8f0923900f2)))) (q (q (q (ReplayFast.packedGroup 6 0x26ca152ca0f05161c445238adf1442296c3408a570dea4b2441285151e963ebc249819b14790a8e34085152591066609781ab03310a3e39a8f831bb90a363868443003219da145ca7b152a0cec4cb4285833614f213ec71100da14f2016c683005a0e949a7427386ce4b6a138c2f5132d09be50f89f302de263a075c0eb0a75054e222853880a3054c028410da34a04348c14267866227c2132c5e90045098609b86a30a0213aa0a6c28b067e0ce40a642578bce102c3038fd90122079c72f423f847e094e1478a16849f0cdc1958848847f0cac19889da847b2bb45d3423580923fe2119c6670ca61b643858699025e0222118c1791c4108be0b58e2481b72eec5a0833b14390266835809901b508b634a867d092e0332115c9c313820c944df422989e603f2113c3510d21087e30e80ce84371a3479f84931eb108665768a0483db094c0f64213828205da104c5e901d1026604c80ce83ff48742f9825121ee45ac20a81b580ee08e499940c982d206d2000c0010191062e000818a80ab000402a40238002008a008c0010021055e000815682630004098411f8002047a0fec001084d07de00084ce83eb00042e740938002024a0f7c00108cd079e000826e83cb000444a41e180024d9a0e5c001077907260008440838b000492241c380024a1a0e0c00104e106ce00087c48227000408940d5800203520d8c001057906be00083e8835b000492a41ab80020b6a0d3c0010839013e000804e833f00042b2419b800235f20c6c00123c906260008b24830b00042a4416180023d720afc00123e50576000921482b300048f64091800202420a5c0010f39051e000828c82830004251412f8002468a096c0011e3504960008478824700045e9412180021c52086c00108690426000861881f7000421d40a9800202a207cc0011de903ce0008fe481df000477e40eb80021342074c0011e11034e00083b6819f00042ea40cd800219a2062c25b05e9030600088368177000445f40b980021b643d7407380e60704540408b85c6022a05bc361160900562f482510029029608590e68147147c54640a18002056c81a409f87a60a2a04bc989133e0cf44c6408780020792042c685266d02067338e21033636da03fc00105e101e6000844880c7018c9248a9a80c70d241a18a74808b0d5c1ae89f08083000435d8112807b090c03f40358a320eba015c1ef0e79005e2f4841a801b00342d940158db612c2006c5ad0281001602387a080070f640964001800a000c8fa80008007000c00280410001000e0028001002e3faa000c003002a00041c9854d0a9e154c00680690096013405b8cc91232333c4b18969227a07fc23d839512f10036001800107260034401852901ee00141fb8417002a172c2dd854f0aa200f466783e1006a05743108081098e1d6c0868cbf070a0e643c8879b077624641188233005500f60018001072600342448802806b000c031400d800600f401a80010cba01e40228c45083e028c0064079806a00f400a807910fe003400c8cca80f316142e185bb014e11ec9208632806b00d46674045808a0e8201ac003006a00f431386e5014d00d66678005006a08f400a8001007a330420c827d0006173432e85bb00f230dc13b80a3135501e600b80b9008b11ec053403d8006332201ac01519f5003637b8015144d00160908003800a000c0328fc111d50016001806700ca006c0358015008a00d423d8005095e142c29680b1105e00f4299929b001900160018045007a001201ac003006a011600a80b7009a012c02486570cc6153c9b2881b194624644a44035807a000c28a80150a9a153c434886710ba218c002866d20da1a1c2c384f31da100163bf8015016e0134024854d0a9e214c433885d10c6161c002400d808e01341528015016e15342a7886710ba218c4278587033d000e01a8003228e003201ac003001a07dc2dd821f028e00360068cca8007000c09780030a9a011423d8035010a06bc139821908f6021a01ac5bb08f6170c2038034808b000c2e6854d0b7601e413c8045035e09cc10c8087835e07ac050404580f2011431380cc808b16ec00a80030b86011431a40798b8616ec1098633000603cc89b812300f2001c94e4085828e000a022d0b926ed00d60a3863280070214001809715ca00d423d8487008a2ea400a854d0a9e279c4f489eb134a161c05240458b76193c02286e6806b021400180350c5a033201ac0971e22027a001c085000647fc0d385cd0cca0c8439e4003810a15342a98b5b012e00041c985c30b7611ec109862f008a2ea40e280850a9a154c5ad847b0426025c2e185bb0c5e0aec02280870a9e173471e801500020e4c64a825f006a069c65a90ed16fe1b7c20b80030386333c65780d30e45025e00a827d024502162e685bb010a025c13c81af005502862a686b1002a153c4d289b9136e161c38f4097810a170c2dd8097035e11ec0d54097810a170c2e685bb04ea101c31940858a9a17342dd8553010a09e4572934d01d608a2042c0150a9a153c042823d0b4a0fec0914085802e173433285bb04ea467419081a70e7901e62e68665002e467419085bb04ea02e400083930b8619742a7864f019e15e45d489a513da0cd44ec4017802a302a006c00d002e03e41ed8fc32739005e0508079001a11ec2438017012d) (ReplayFast.packedGroup 6 0x1e6435181e1257e267444c932c827706a44ce41319e92262c4c4812d864a2632038c69500e1049e15a8096822b1464336813a80e319f47fa80a100e103be81590411d85001600280ee80830014020402d800a00b200ac0050029009e0028026822700140fa4105800a0c8a009c0050025005e0028016820300140d040f7800a067a062c0050a5501be00284da80d7001425f4069800a0e3a033c0050909019600283a2809b0014240404b800a1032024c00508f9011e0af8176803b095c098401ba26a144420180da800b040400281851fb50016002800700360b1c002806700ca0074093832100de1cea00dc04b000a011c024801b0e6a050a00dc00500ce0074093873b0e9614fc002806700ca011c024801b009a06540e980190e1e1d8c089804d8036012c00280190e1e1fe41a188788037019c03281db26de08d4380936b009a011c024801b038e1cd407b828b111e224c27a8ead1102041406288888037019c032801d0036011c024806900d605dc0e6830c821f0bd4145404b808e01240a981010096061408a889680970014003800500323f6c0ba8153112e013415389790202012c0238049021e04b42b7881d058e1a5c17c86bf0ec504b60258047009204b20bac8f502a700740a9801b030a05d4032806703a2011c024819703261c443b1419783261c44002801d02a6006c0c2817500ca019c0e88875045e22220c9c005003a054c00d818502ea019403381d1008e012400c873510f20ca443a4185800e00120bec605019d054e002800700ce007409382c71fb60194002806703a21cec032806f064103de023804901ed04de000853c825b37dc6d481971c1d04a634692c282373b8410e41198a8236ca082cf5510f903de0e3873511090016033806503b60012008c24d04ea09ec14a8010800b0014082884506ca0d8c41881191fb603da08cc005020a21141b282c704a23f6c190410590920c9442040f7906a21240328047009201a411582c305620f32002c005003a006c080817d008e012410692e110610016002886901ee219c33c811b00f103de3528214800b03dc02380490202001408a8830800b0404002886d10b203dc0238049020a071c918886302ca0d3c34583a910ad04567ed873481ef03dc41888590232213c08a812882330014436810510c63e8408c8824825300140a9411584b6093c42240f7809a012c08a80f710c50456002886d10b23e84412811502333d54425935b10ad045600281950a7d044e0ca8fda821f013402380490afd0416026804b01ef180c2c840058dba019c03281db01ee0414002837325c1041636e92dd01ed001636e885901ee4dac431800510a61a3c29b81bb10ae213c7e78519076a219c27a872e81ef019c03281db10623f6c023804901ed0016033806503b6007400d804700920014418817701ef08343b187350e1e1d32002c01d003606541f9853502fa0012077c115059a05d205ac0f70169031627a902b0a2e1f2c7c087bd0fae4a6426f40af892e12ac2754087881617d4067405f8252017c12985a300bf04a402f833d0656276202fc12904ce04a44ed405196ca017c593808713d6001c53e816900a220947a5921f20c62dec56f8b44810f2df402f8b2713d600644e2405f96760ca44f5405194fa42c47d08af50b562dda017c05f092e1b5c000817b0d0206ac116819b05d20bac130810f09fe021c1f7858507620dac35284c7015e00bc5418a7906a63cb4551842b0b360e7c26b82d4805f21bc1ac908b00a245fc0ec90171d423a6474e873f1b2e037474f814f044200bc1f190cc815f017c36b800102f608b40cd823305d22e9c553823d044d017e24b86810dae017c35180cd058e02bc541405f83aa00040778a4d018a017c4f140ef83aa000419480c51cb2066c5d18301163d031600084970d021b5c0cc40af864a29e202fc3011cb10106207802103da02bc0e440399f0606cc275401f82d208f2006c4970d021b5c15240018d0200040c9853e8003066c08c80010d021b5c07783c10bca1174067804d059607b40154001892e1a0436b82a526ae14c432d8041003201ec0cd800d0a5a145424b8681098e1b5c0ea802310c2000427681131f0601fc7288dd3003e3854731821904de04143df86f5060220944f189d91e964272000c19b26ae14b4298801900f6008c0ea865b0232179424b86810dae136425784ab06aa436400082d900be104406286328047286450689f10702281a000c2cb079e14c4011837700020b9c01c83eb0eda067c3b082911081008e10a820d037212040f7400d8a62196c02082c50bca14b428a84970d021b5c1e782cb003220c44d0898b132a26744c78989030a1a142018671001a1914096820500460cb44c2412d848a1b44418849709da3e0c09b812d1fda3d7c4cd85f91f4220a43ea85e10bb226144cc83a503d9010624b86d709fe1c4413e84ed00820222102c4ff0956006441883908073024401c40c599a6115a03dc0c5269601ec10282f5018a091c1398a5a848f031488a8a0f040a291c06282f50dd614f420b840303fe26cc2f08a3d04e20d64751868d1aaa091c1b189cc856b1a040c94205941e066c3a489fa818b031410242a98f9a20a43c642a58d460332062c0c50e1a0a2c3408a4714b62b7c5108403054a1b4c4fd87870a2214549af89e5065a)) (q (ReplayFast.packedGroup 6 0x278205cc09913de276c1ab800913be278c1548f7b0ee620947a590a302ca3dbc921809705122692004c0bf13b2278c05c89e1013227bc0048515019608ac06789ed0a5a2774201904d0bf20b8c4f440cf817e276404c89ef13c602e44f08493001214543468f53102a1b74836852f0342279a065c0bf13b202644f789e300f602e44f080090a2a17fc8268ee5080605944ee852d13da4dd478780510cd601be0378078817f032c05f89ec8197032c4ee852d0011032e004851513c602644f780b913c2124c9638097080641342ff85f9031502e603d89e3013227bc0658533012e02e44ec81790abe00044f640b9819614cc04b807b013227bc00486db033627b4297840b0c0e06b40b0822b017242c2065c0cb012e02644f789e30012145424b813d13d23e844128f4b0f06033c33e807902762762067c09913de01ec24b813d13d23e84415871d001214540288ee9013227bc4f1807b092e04f44f48fa1104a3d2c41487e90196025c00486a309ce0ec440592c10b0a279c81189dd0a5e18fc95f89d8819701ec04c89ef0012145409f866f13d23e84415871d0a8a13cc8854029805205ea004c0090dae27b436d89d9017f0cac4ed4009817e27b49828008817f01ec04c89ef13c600242f480bf13ba413c79c85dd069e3e8437689e90bfe08ac0ae824d1f660aec7c9814b08c2117c8d2846925523c7205fc07b13c6146400486070906102c92b875b03ce0e4c90085850ab220344f3400980f6278c04c89ef017e3e844f480cf13da146400480cb00a20eac9ba89e101b602644f78fa11efa27a2065c099019627ba067c09913de02fc7d089e90416014434283ab0bfe08ac4ed9073036902fe05c935713d902e6412871b13c607a479c89e7039a277204cc0b901321c3c0284099817202644f086890e1a27b403d84f5017e277c4f18519022a1d0c3978585252e27a205fc0b90e1a27b41a580bf0132278405c870d13da06cc4f1902113b902fe05c870d017708fc4ec40b98ff202e44f1401d8bce007205cc0970c0a42cc73489d881331a6c04c80bb13da205c3f291eb0d02125c0c480b9000102ee4ed807b0dba026434d86d90c0a205c3f291eb017e07544f1851906564d044ec852f020a179c06980ba813301ec08f89df13b61a6c36c86050e1a27b40cf85e70422075424b832b13b203e4067809900ce02fc0d34099812e1b6484f822b01323dda0cfc9e30e1a27b428c811f13be277423b935b0fb2151a08fc5310d3641f44f691ad069e01ec4f18519023e14bc76e81d52685047e34d853120fa27b44f186d902b23b740d181d501f208c205fc0bf0cfa014205fc07b0ca619ac340868313da279c2eb89e30a3207a440a881f1f021c740cf80bf13ba40844f085311dbe277a05fc16513da01ec30286d90bce068c4ef863913c214d404b816f13b203e486981d5063e047c11586fd017d068e36c81591dba025c0b780f913b1067e2889135080a278429889de8317067c4f440cb8ada1664065822b06ae276a07cc251050d036606c860701f1053625c818a80e701cc39b40c586de0312041c6eb010501de12f814c80c7001c031403d80ee00f2082c6db0209035604a80d48127419404940ed8ca6317a064c0ed0192059c5d141898c0a1b64340907d0bca062400041478296455208ec22103be0b4408e84c481f7290c28c83b2816346948c185f5085209a40a5814722a901d611c85690e0e182407d406188161a0c1d6902300ea073432f84c1251a120c2ce87452306018497980b109aa068a0e6c5ed0d060eb46d6844b03c60562030c5ed254e460c20582ab00c21d1203ac5ed0d060eb46d6844b251a198403a8659016101ee50792ad00f5072635082cb0199032e07f89e8818b183c10b81d702620ab41e280cb018906ee7d08174834317b40d041b9a6623c8c144407b80f629620dac139012d036e2ff822a810b021452189f70656282a042c08503522902042c08513ee282c19289e0810b021406d86810a5a4d7c0da419f827208aa06dc08b1485021606d81b9010a28b2068c53d1ef1022e505833d13c1021651d808514863ce47d083ab147e17fc0454085947628f428b84031416021404b8f6f02ca1d042ff80d0810b28ec51e841706b2073c3e780db037228b451d8a3d033e059404280150369021635289f70c7e025c04281b481a308ac2fc8139147d021651680d1010a08aa0dcca3b147a145c1994085945a02144f08a0b0c0e4b2c4128f4b064a27dc98281610a2a005451d8165003506d64d789e10672282a0d9c61102c106be1928a0481770d9c05d410589360b3c06640bb820a02ea0d5c25122d648740da82008343102c0d7419f8a2e006a0ccc16920c5065e29a81790001064e24b867d00fe05ea0c2c00706760ca4539417593fe0d4c5094153864a2802041c08310d6020c5388a9c82871454105413ba58e191c1af85b4826304fc938412d8c0a0822093cf5b185a3e82072ce4f01ca361a07ac22b0bfe4cd204bc097024e26844c4828b026208ac0968991131a03d41928f7b1316209c3cc8153133a3b0c0cd8992825b262409d812d131504ee0a1813a82a726344c489d1067226120a1c127134204c411585ff0516263407a86f3104e1e644c48685265a3b0c2c28993092e42ec09389a113361a2c098822b1312263407a86ef104e) (ReplayFast.packedGroup 6 0x3e0278e4f01c236dc0018e4300b633348d28429090604848aa4003800636dc070804f1c9d000e001800f26d2016c046803b0c12016c046800f00064da401d856d200a3334086400380b6015c66680930006396402e915508a200cc72780a904be07040218e3881534554228808d00760d6a02ec09300b6023406e8ccd00ba024c02d8ccd0ba60432001c0030067016c66680b08007016c0468207001e037472780a91cce02ac8aa8abf007606dc2228195037a39c47108e07020e000c73c81630bd608ec0198e388157024c02d808d01ba333414d805c8153393c02d8207001e33341a780331c7208ec05487851f2502a60468f0722aa00ec0a3845104d60d6a049c05b199a16e42e48609028d016e0728d8701ce39d4027c62d1d0500f604682a10532072a007c00f00b6393c07280e1230636da007c04f001e36dc070862b1c9d003e12f804f07f2015c06e8ccd00b60394046809322aa116c22881c11c7202a4007803d0202377427c81911cf502a672782370486390c72c804384ba047201ecccd00b60394027809322aa116c22881c11c72023401d8e71157e065412f83f901ba165c021803d1c0e003c07881011cf2031c6ee400f80b60394027809322aa116c66684510382097c1fc8597088a38e4046803b1ce2010c0078e4f00ae3c0c72c4093999a013c02d80e5049a024c21481088127016c07280dd2119017605480b280b718ac0274059a306361a007c05b00b21dec3be879b0eba07cc5b181dd001e390c1dc856d1a29013e42a86291d05010e16b82d11bba056c72c403d80ae03740de805d02aa05447338e211cb21ecc6ee8379062500ce0708db7055e039404688550066470473740339c8603846db82af01ca00cc01e825f230500f6740811b22dd00ce740855707c2390c11282af04fe0a0c6db804322de1d943ae87d30b26163c2b69369017a1dd435288551c860a047338e8100660f84021916f0eba3edc027803d1cf1013e0a482df1c0d010e13180931b0d00f61c98163061e390c7408e6f07c208940198ccd007a0acc8b782810eba399c7db82d905be0b847038145009e377201ec2251cde390c74085570066097c1318d870126087401e80ab1bb900f674083e10ee21f4c2c7936900861cac38c87690e5a05141ce8e0707061374172803c8127097c157827f050636dc8aa886521c9021e0438e7501ce361a043c09301be4554303808681bf39d40718db6810f024c42a80dd199a39d40718db722aa02349258269010e02ca049c85501ba39d407180e7199a36dc6c382970576024a041c1c7012d00ae741802b0106399c37d860906ed03160c2801c81071b5c741802b01be0314091834f01020074194870d15161824041402b8b9203dc733802b198503de2e48f2e81bf00ac2e48ecf02f100ae06f8e830dc21b5c37d802b0c0e18743048617206e0ddc07b808f02ee1c2408b8ddd025e396412e82d3014100ae06f8e830dc21b5c34b814121d21b5c74180df0dc61b8437d86c51f06042c0a68697264603e417c831700561f0421840f9853e15dc9088d1481ef3a0c06f86c50dc23d2430186070c3a185c81b81570ed61b5c06f86c51f06053409a86a305de088c39c84b71e8e12541e8825d0142393c1a2847f1f3902be35184ab015e3cf4076c5331e3d03162828e20806300c408140a3832a075400c932e8143396473c8e811c9e1a9c487890b061203846db406d8d2a01b433e822d09fe0e1c05080ec80c717cc878901b03550156003833b003900fe062813103ae095412c82cb09f9007604b80f901ee0154549803f0cfa045454891a7151e018c0d28249152e00742fc80a280c700fc3888062807f03dc54c868501f22a4c08a8a9109260a2c01f8820822b018c04b819b15020cbc53a40f9812e2a4c28d828a81ef2a7406d82b51535036e36e806280ab0a2c0318adf00a9034e36280918216011a02ac6812592436438881d5012e00640698a9d151a13cc549851715320bb454786070bca1a0436b84a1095e1b1402a885b03ee0244237846b05560e2c07b40d3856a018a067c2c702f1018e03180968197352c67e82930bd2063205bc0b717f102fe2f3843e81771b640be40b99c42060c1474099800e002201bc34b0a5a01dc4dd4009806e0024033c1a900a1002603d809913de278c00489df0bfa4db4414882510561eac7a5871d00ce2774446902b080240a476589e107621244114406795be00de05d802d817200dc028802d26e227b2016c03700a202e4016822b0db600244ef89e3013227bc0d6806700f600d411689e0806f02e4016822b0012277c04c89ef0d4a1a1479b88290fd202fc4f6860913b60d044d282bb262216140df80370ae627a205fc0bf0336278205fc9e3013227bc342800913be3cdc4128f4b005a08ac2029275197102e604c89ef13c600244ef89dd017201443428f37017e20944f08f4b205601ea05fc09913de00244ee89e313be3d440cd89ec817302e406089e0817300244ee89e313be101404c89ef0bfa3d44826814313d900b64f1800913be02644f7802d13da02e420285fd209a3d3c4f085d71ff6279a05cc02d13da278c28c807a805b1b6c04c89ef13c600244ef84050da2276c1ab8f7b017220a441285151e961a0498289a50372176c04b89e71ede05940b881730a2632e40168491079e))) (q (q (ReplayFast.packedGroup 6 0x2c0198a00802300340678001001a194c32d86670072017492181d50e76216c00880810189004642d85f3001a194c37481d50cce1b5c1bb807f00221cd416c807504ba007202ec00d0ca61c343e8405b94e605ac53c40398dae000401c404d86ee429416482cb0099015e3858e8280ab0944190404580362cd201fc01b167d00f60d48a008037002c00d81a914ae2fe450a8019000e00740ea803d17962f8402b816926121f3c0e78f49016d00f601e800b0352295c50a8019000e00740ea860717c2146c0518e7b00e6024a01ec00b0352285400c800703aa1b5c120805703fe160a017c375091a04640ce401b83523ed4005805d1429002e00593250035002e00d800700f600f434286d700aa096c351813f005e011441488270f561e649968ec10b0a13cc02d803f217608ac19285ff0672002c4fa89a7092e3cf42f983cf03920ec41e284fd080227cc29680411d7d016e00d8007007a1a140178055008a209c3cc8ec109e64cb42c2813f0d46096c02d8587064a27f424b8f3d205e03b4275405b864a27fa022c25b0d0a4b2c115803f0376433a017c01b00aa096c003803d0d0a19c44f88497005e16140228a13007e08ac2ff850d07860b444148adf0fc6281c2ca855b1421011635186850bf23e8441488270fd21e6402d402f80aa00f400d8007092e1a8c3428671008a284c2fc8fa11052209c3f48799005e016e2b8883d0d520ec42998228805f006c0038045142601543408587142240bc01792c8808b00f400d805504b6001c03d8a0d0d4600fc85d822b141217fc02281cf0f5a2b7c50390570801015600d800700f600f4342867100aa283450584f500b6284c3508083141217f49b6821b104e0ec43cc87c70d51020e35084f50d0a04e4306822b0bfe0eac10d88270762167a02dc4f50c82049c2c3882b0b0a284486e902306f9015600d8007007a01540428365242e0ce44d740558036001c03d803d0d0a3b0c19288051d7a1eec965936d219e3e84115834f00aa28bc4fa8a3509260c5202ac01b000e01ec01e86851d86201475e92cb045604e4525817501de05b4512403d8036001c56f8a2b143201ec52880ef148a096c0d7402f827e02ba011c5f3260a0944296916a8037436400d802300aa2f6a011c6a50036008c017807b00321a04964851515be0a2c0b4803d02f201545df8bed08061a14833907080ab006c19d807a807b01ec145816903aa3882017c07b00321a049648adf05161b8c0178055007a2b8419f8bda80ab075456f8617205e12dc362885b244a02e2017c68125921b8c03d801903aa2b7c145802f007a18749979211244a080c362812b1e020974565403d83aa01ec14586d70386034c99740238d4a021c00dc2b50035007e352808280370a8c011833b003e006c5f2401f807a006c01181d50d4a006400f8e7b0a5a0cec5e1819b03323f7c5ec403d8036008c19d8a9c8047007c00d8a19009226f498285150186066c522401f8036007c02d8055003f006c01181d50d4a281400c801f0079016e1928a1880ab008c0b386a500320754118402380362a741928a8a8037006c046830100861a9402d80228037023418086a50036075402a801905a6377434092c9095e02aa046c043011a0cec1ac83250dea209c3cc8ec300aa1b5c0ea800b010a125c0bc81371cb204bc733408d8d4a075404680191cb21794054801b005e19fc2b38f29015739e427a819b17a102a6352805b8032016a046c04300aa008e56f802280ab006c02a830114190156342867100aa1bb441387990d5a13d400d819b147501562ff84088037010c35281d5011a006c2fb85f90bfe024c14281d504560d8c437805481271b5c00c851b1d064cbc73d8e590dc63c0429685d1038a1b1200dc08d0d4a010c0ea86850ce21b5c1d5882710561e6438e86ad09e6006c00c851b1d064cbc2a38e7b1cb21b8c78084750a5a1744362802b0389006e342808d0ce20eac41387990d5a13d404983ab104e4d5c296808d0ce21a143cc86ad054613d44128f4b0092066c4d7801b02ca490a049c19b14150236352804303aa0c0404683ab104a3d2c049819b0c7a2b7c503409380861a9400c851b1d064cbc0998e7b0d4e01cc30b8e80811b07542fb85f90bfe015400c8e83265e421c039c6d70dc6057c2d882d31bb90156115804f8b56284a021c055012d00be0398043005e013a041c019000e07543868e82809f0cec4fc402f809e3e140218083009e02342f9833b00f6025c37a88270f322b7c76181ab005e28ea046c33b1499013e0278042810f0a3403d408380863ed419d8a50808701cc5c380431592283400382510be60b1c1908adf0355010e5ee8be100e62e1c5ed808317ca1a140cd8bd109ea02342c285870086021c5ef8b030c8e1a848ee85ff07623d9a046c67120a242da043c6850da2161c0218bdf16061a842ff86ed104e05fc24886810249020e0398fb5170d010e2c28587008501ce1888325141a017600c800700b7075402bc17900e63882027c049156a0cec4d84049867e0ce4004404381fe2f7a01ec195046100ee09782dd05b207e40244033864a0142007c7350105000e00180df00b62154007826d2305003e02d800301be333471c8123001e39641688098801f021c001c0031c86016c06e8ccd009e393c0708db7011a003c05a803d01ad) (ReplayFast.packedGroup 6 0x5601086eb002a0024011853d00260a7400580d080470054045834b00120944010807b0db600b401e81e502b248a41ff803b045617fc8268022805b008401a80238046283200ac041002a0024002802c802b2834022825b00420114375807b00a2008c0218037104a3ce43ed871b140e05940f48013142214fc981801500c1010e0108023008a1a140608a148043011402190a10041010e0118a18805b0d0401640418182002201bc00d21621bc47d0822b06b2013a016c02d1351006600c803382f2004a017c0c1008900b6011802a804300140004013808a075421c802d0cfa01ba005c0131eea004c00286db00161abc35a8212802717a412886db013a023c019400b800a0754387802f0a7a004c00281d5001a094436d921d001607f401083170d2e19f40a080cd01e6012c3f980be805f001438782510db600bc0ac853f02f500be00281d50e1e487401d800b1cf6001434a82510db614fc13281e500d6435a002cf85000a00bc0ea80370b6d00f600e8023141100be00280371f0a075412886db02b200ec02340059f0a00341288605025a436c34e83671d6e17a402081d50092063c0858111000a139412585d1008600bc01e84bc808702ec36d80d9200206c491d400d81b6010c006404180324b3a012c5f5004900f6212804c800300f40004025804a0102028c5190a4201ea026c44f071247c2010d2cd004200b601b8e828043002c74185e70cfa06549088179088e00840bb90310096023c0fe843f094e01e2010c195242205e401081128047008c19e83430059008e1a1800980460022024c01900f5011e0058e7e8047011c011833d13e10006000809e808f000411f40458002017a01fc00100ed00f600083f080770004053403980020e3201bc0010e2500c60008a4e805700044dd40278002290a011c0011405007e0008a16803b000451c401b800228a2007c00114d500360008a7e800b000422381790a5e00dc9178f4704a217d40ea800f012a00340d88005095a03aa007c00102f214bc01b8251088e003c20581e4801f000404b852f006e05e42fa82511e8e111c29f84130df2057c002831c801b000429785f502f209442238123012a02940d880d5004e40b435582768017000429740038002300407d40018006000400f800e8003000c00380310046000c000800b003a003471080b9030e0162006c00b0056006c006402b808a002e01c800f00160a2c37a88251e96000c0008adf067e2b840cc8ad48017000c005801b067e00ea00dc0030062008c74185e500021b5c28d8e7b0a5a489436284af021600ac023400b801e1a9400580030002006c01d80a314d900ee007800b00022ad201cc03f0036003c0058001157900c60f580028047003c35280190005006e19f80028023001c7bc400f801e006c033400f80060cfc0d480030002014419d8ace801b006c59940038352000c18880388007000c004800b0079000e016800b006200040d48049137100060d480030022003c0ea800300f60004026800d0012002c00d8a4114d2008c81581650f9e3dbc02981ce801b000c006400f8006003c006c00d1499003e001807b0076013428b840315be003c8d280010012002c5208a69205641348d387cf0bee17fc51b81cf030208ac1a790a6809b000c56f800d144d00ee00180118012006c8e88010801f17cc007870d2179003e00180310006003c0b2800d004500ce10f82788047000c03d8adf00022904526888b14d204a41a78353242e2802007c0030002003c011853d1ede00e2011c003004600c600d89da8047003c03e801180060042007c00100062b7c0078f6f00f617cc85e802313e2281c31e87cf0e1a42a441580f51431008e001800f1ede00460198008801f000c2f9801104a2026c02a8f4104f608e417480cb001d0046001800d012e29347958a0080070044000800305ea0a3429e81d51c42490c36940118022000400182f5051a14f40ea8adf0be61b5c0bc81ff01361b1430e809080230044000800305ea0a3429e868114ae002c0ea8adf234a00c40bc8f4700461c243f9808f0ebe0f1c0bb800522e2041483a82e104ba0282018c00105ea075405c810e8023000400182f5051a14f40ea810f15be0aac00891a5212602cc39a8021246d0046000800305ea0a3429e81d5096a4c12001c0030022001c0bc81d500322b7c0008e791c420aac3c480c9234a02cc0058021246e083c02d40118006001c0ea801915be00040318e79055612bc6ee86c50306424c710400395be001c00881ff00c61b8427981d5003217cc36b92430356485c7a4802b02be00ec001402b8c3600aa001c1d51cb2053c00185f315be06ac128916b03f607fc03186e1243a1b5c074815f008e01cc03485b1022238c40288ddd1c0e11c427a84f70061004600381d5003200040bc8e21000e032400584f50e6229da006c00b0011000600080070132002c00d819b02a613fc105852d00220034333805d01fa1c4400886d700da0222008c0010a6600440bd813f00010046000819b0132006c005800702a5000600682c70022015c004801b0016025c0068001149a01d4500400180ae003436b8001009a14fc0c940018022025c02b8009003621840bc81d50002399a03ac17903aa05bc1138e21009a14fa02bc1d50022066c01c819700ad00e6004801b0067)) (q (ReplayFast.packedGroup 3 0x140038018801301140178007001600240f883670a79002e0088009800e00bc0048013001600ca004c0450016436c29e4003802a000c01f802a8007002400a8005003e000c850800e8007000c00a8031000a1b6c375801b003a005c03d800d045a009a00ec0030dd614fc12d85388037094400286db0a2a00e40ac853900e208b427f802500c9000e00a803104a2001436d8701001e006c28a807b007200a400181590d1a00742028f37104a3d2c65c81650c02004a00dc015003e0014380800f00f60034013825b002607540058e82801b094436d8015234e00740f2815907fe006c82680ad0bfe0d6411592290019) (ReplayFast.packedGroup 0 0x180010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29689 : (runProg 6 (evenMask 217) (s29689,get4 s29689 0) p29689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29689 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u90 90),(R Z4823 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u53 Z1874 53),Z5661,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R Z7196 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4080,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R Z4966 u96 96),Z1134,Z1134⟩,⟨(R Z2055 u56 56),(R Z6110 u16 16),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7486 u16 16) u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z387,(R (R Z4442 u96 96) u112 112),Z387,Z387⟩,⟨Z1407,Z5234,Z1407,Z1407⟩,⟨(R u106 Z2272 106),Z6462,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3258⟩,⟨⟨Z657,Z4730,Z657,Z657⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5509 u96 96),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2661,(R Z6787 u16 16),Z2661,Z2661⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z4842 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,(R (R Z5789 u109 109) u112 112),Z1948,Z1948⟩,⟨(R u120 Z2897 120),(R (R Z7304 u16 16) u47 47),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z228,Z4142,Z228,Z228⟩,⟨Z1174,(R Z5030 u109 109),Z1174,Z1174⟩,⟨(R u106 Z2163 106),Z6218,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7788 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4482 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1498 u94 94),(R (R Z5333 u90 90) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2358,Z6606,Z2358,Z2358⟩,Z3341⟩,⟨⟨Z733,(R Z4750 u78 78),Z733,Z733⟩,⟨(R Z1738 u42 42),(R (R Z5559 u109 109) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2709 120),Z6904,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3988 u78 78) u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4873 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨(R u57 Z2921 57),(R Z7414 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z302,(R (R Z4262 u90 90) u96 96),Z302,Z302⟩,⟨(R u120 Z1224 120),Z5109,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2186 106),(R Z6326 u16 16),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3097⟩,⟨⟨Z541,(R Z4590 u109 109),Z541,Z541⟩,⟨(R u30 Z1515 30),(R Z5354 u90 90),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2465,(R Z6672 u64 64),Z2465,Z2465⟩,Z3386⟩,⟨⟨Z750,(R Z4770 u78 78),Z750,Z750⟩,⟨Z1802,(R Z5595 u96 96),Z1802,Z1802⟩,⟨(R u117 Z2741 117),(R Z7038 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4030 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u30 Z1087 30),(R Z4893 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2018,Z6030,Z2018,Z2018⟩,⟨(R u121 Z2941 121),(R Z7455 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4372 u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1374 91),(R (R Z5165 u109 109) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2228,Z6382,Z2228,Z2228⟩,Z3196⟩,⟨⟨(R u68 Z590 68),(R Z4654 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1573,(R Z5389 u90 90),Z1573,Z1573⟩,⟨Z2602,Z6731,Z2602,Z2602⟩,Z3493⟩,⟨⟨(R u65 Z840 65),(R (R Z4790 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R (R Z5629 u96 96) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),Z7083,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u27 27),(R (R Z4827 u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1891 53),Z5697,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7200 u16 16),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4092 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,Z4976,Z1153,Z1153⟩,⟨(R u120 Z2066 120),Z6138,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3002 57),Z7510,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4450 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1420,(R Z5246 u96 96),Z1420,Z1420⟩,⟨(R u106 Z2284 106),Z6478,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3263⟩,⟨⟨Z661,(R (R Z4735 u78 78) u90 90),Z661,Z661⟩,⟨(R u65 Z1692 65),(R (R Z5514 u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z6791 u16 16),Z2669,Z2669⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z4847 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨(R u120 Z2903 120),(R Z7350 u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z251,(R Z4162 u112 112),Z251,Z251⟩,⟨Z1179,Z5045,Z1179,Z1179⟩,⟨(R u106 Z2169 106),(R Z6234 u16 16),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3073 u64 64),Z7806,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z493,Z4506,Z493,Z493⟩,⟨(R u30 Z1503 30),(R Z5338 u90 90),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2368,Z6622,Z2368,Z2368⟩,Z3355⟩,⟨⟨Z737,(R (R Z4755 u78 78) u96 96),Z737,Z737⟩,⟨Z1750,(R Z5566 u112 112),Z1750,Z1750⟩,⟨(R u53 Z2724 53),(R Z6933 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4000 u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4877 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),Z5978,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2929 57),(R Z7425 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z307,(R Z4272 u90 90),Z307,Z307⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5119 u96 96) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,(R Z6334 u16 16),Z2198,Z2198⟩,Z3101⟩,⟨⟨(R u4 Z555 4),Z4604,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1519 30),(R Z5362 u90 90),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3413⟩,⟨⟨Z754,(R Z4775 u78 78),Z754,Z754⟩,⟨Z1813,(R Z5603 u96 96),Z1813,Z1813⟩,⟨(R u117 Z2745 117),Z7063,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4044 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z4902 u78 78),Z1105,Z1105⟩,⟨Z2024,(R Z6044 u16 16),Z2024,Z2024⟩,⟨(R u121 Z2945 121),(R Z7459 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4396 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1379 91),Z5186,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2237,(R Z6398 u64 64),Z2237,Z2237⟩,(R Z3209 u94 94)⟩,⟨⟨Z603,Z4676,Z603,Z603⟩,⟨Z1593,(R (R Z5396 u90 90) u109 109),Z1593,Z1593⟩,⟨Z2610,Z6746,Z2610,Z2610⟩,Z3500⟩,⟨⟨(R u65 Z854 65),(R (R Z4794 u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),(R (R Z5635 u96 96) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7149 u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z948 91),(R (R Z4832 u78 78) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1909 117),Z5720,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2846 117),(R Z7295 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4110,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z4982 u96 96),Z1161,Z1161⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u121 Z3026 121),(R (R Z7565 u47 47) u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4462 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5283,Z1447,Z1447⟩,⟨(R Z2319 u47 47),Z6502,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u30 Z671 30),(R Z4740 u78 78),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨Z1706,(R Z5519 u96 96),Z1706,Z1706⟩,⟨(R Z2691 u56 56),(R Z6803 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3976 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4852 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R (R Z5821 u109 109) u112 112),Z1963,Z1963⟩,⟨(R u120 Z2907 120),(R Z7398 u16 16),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4182,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1184,(R Z5076 u90 90),Z1184,Z1184⟩,⟨(R u106 Z2176 106),(R Z6298 u16 16),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3085,(R Z7843 u47 47),Z3085,Z3085⟩⟩,⟨⟨(R Z518 u27 27),(R Z4522 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u30 Z1507 30),(R (R Z5343 u90 90) u96 96),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2444,Z6634,Z2444,Z2444⟩,Z3373⟩,⟨⟨Z741,(R (R Z4760 u78 78) u109 109),Z741,Z741⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z6940 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4014 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2007,Z5998,Z2007,Z2007⟩,⟨(R u121 Z2933 121),(R Z7435 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z327,(R Z4290 u90 90),Z327,Z327⟩,⟨(R u30 Z1299 30),(R Z5125 u96 96),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2216,(R (R Z6346 u16 16) u64 64),Z2216,Z2216⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4622 u109 109) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1556,(R Z5368 u90 90),Z1556,Z1556⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6698 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4779 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1817,(R (R Z5617 u96 96) u109 109),Z1817,Z1817⟩,⟨(R u117 Z2750 117),(R Z7071 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4058 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,(R Z4924 u96 96),Z1121,Z1121⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨(R u57 Z2950 57),(R (R Z7471 u16 16) u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4410,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1386 91),(R Z5199 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z637,Z4688,Z637,Z637⟩,⟨(R u91 Z1597 91),(R Z5405 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2634,Z6768,Z2634,Z2634⟩,Z3506⟩,⟨⟨Z882,(R (R Z4813 u78 78) u96 96),Z882,Z882⟩,⟨(R u68 Z1857 68),(R Z5642 u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),Z7177,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R (R Z4837 u78 78) u96 96),Z966,Z966⟩,⟨Z1935,(R Z5730 u109 109),Z1935,Z1935⟩,⟨(R u120 Z2891 120),(R Z7300 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4122,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1167,(R Z4988 u96 96),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6182,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3036 121),(R Z7602 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R Z4467 u96 96),Z436,Z436⟩,⟨Z1487,(R (R Z5327 u90 90) u96 96),Z1487,Z1487⟩,⟨Z2351,Z6570,Z2351,Z2351⟩,Z3327⟩,⟨⟨Z717,(R Z4745 u78 78),Z717,Z717⟩,⟨(R Z1734 u42 42),(R Z5535 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2697 120),(R Z6871 u47 47),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4857 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,Z5861,Z1969,Z1969⟩,⟨(R u120 Z2911 120),(R (R Z7408 u16 16) u47 47),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4220,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1208 u56 56),(R Z5082 u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u106 Z2181 106),(R Z6316 u16 16),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3092⟩,⟨⟨(R u91 Z531 91),Z4534,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u30 Z1511 30),(R (R Z5347 u90 90) u96 96),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6652 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3380⟩,⟨⟨Z746,(R Z4765 u78 78),Z746,Z746⟩,⟨Z1788,(R Z5587 u96 96),Z1788,Z1788⟩,⟨(R u117 Z2737 117),(R Z6944 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4024 u78 78) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2012,(R Z6018 u47 47),Z2012,Z2012⟩,⟨(R u121 Z2937 121),(R (R Z7441 u16 16) u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z332,(R Z4308 u90 90),Z332,Z332⟩,⟨(R u91 Z1368 91),(R Z5158 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z583 68),(R Z4638 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1563,(R (R Z5382 u90 90) u109 109),Z1563,Z1563⟩,⟨Z2581,(R (R Z6708 u47 47) u64 64),Z2581,Z2581⟩,Z3430⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4785 u78 78) u90 90),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1827 4),(R Z5624 u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z7077 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4072 u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),(R (R Z4944 u90 90) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,(R Z6090 u47 47),Z2041,Z2041⟩,⟨(R u121 Z2973 121),(R (R Z7480 u16 16) u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4422 u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1391 91),Z5224,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2261,Z6442,Z2261,Z2261⟩,Z3245⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4704,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u30 Z1607 30),(R Z5410 u90 90),(R u30 Z1607 30),(R u30 Z1607 30)⟩,⟨Z2647,(R Z6782 u16 16),Z2647,Z2647⟩,Z3550⟩,⟨⟨Z897,(R (R Z4818 u78 78) u109 109),Z897,Z897⟩,⟨(R u68 Z1863 68),(R Z5651 u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),(R Z7190 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z4824 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u53 Z1879 53),(R (R Z5680 u109 109) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7197 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z175,Z4086,Z175,Z175⟩,⟨Z1135,(R Z4971 u109 109),Z1135,Z1135⟩,⟨(R u120 Z2059 120),Z6114,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4446 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1410,(R (R Z5239 u96 96) u109 109),Z1410,Z1410⟩,⟨Z2276,Z6466,Z2276,Z2276⟩,Z3259⟩,⟨⟨(R u30 Z658 30),Z4732,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1659,(R Z5510 u96 96),Z1659,Z1659⟩,⟨Z2665,(R Z6788 u16 16),Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z4843 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,(R Z5794 u109 109),Z1949,Z1949⟩,⟨(R u120 Z2899 120),(R Z7305 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z248,Z4146,Z248,Z248⟩,⟨Z1176,(R Z5031 u109 109),Z1176,Z1176⟩,⟨(R u106 Z2164 106),(R Z6222 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7795 u47 47) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4486 u112 112),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1499,(R Z5334 u90 90),Z1499,Z1499⟩,⟨Z2362,Z6610,Z2362,Z2362⟩,Z3351⟩,⟨⟨Z734,(R Z4751 u78 78),Z734,Z734⟩,⟨(R u106 Z1743 106),(R Z5563 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2710 120),Z6910,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4874 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z5966,Z1975,Z1975⟩,⟨(R u57 Z2922 57),(R (R Z7420 u16 16) u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,(R (R Z4264 u90 90) u96 96),Z303,Z303⟩,⟨(R Z1229 u96 96),Z5113,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2187 106),(R Z6328 u16 16),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3098⟩,⟨⟨Z546,(R Z4594 u112 112),Z546,Z546⟩,⟨(R u30 Z1516 30),(R (R Z5355 u90 90) u109 109),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6674,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3388⟩,⟨⟨Z751,(R (R Z4771 u78 78) u96 96),Z751,Z751⟩,⟨Z1803,(R Z5597 u96 96),Z1803,Z1803⟩,⟨(R u117 Z2742 117),Z7042,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4032 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R Z4895 u78 78),Z1088,Z1088⟩,⟨Z2021,Z6034,Z2021,Z2021⟩,⟨(R u121 Z2942 121),(R Z7456 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4374,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1375 91),(R Z5171 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2232,Z6386,Z2232,Z2232⟩,Z3198⟩,⟨⟨(R u68 Z592 68),(R Z4656 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1590 91),(R (R Z5391 u90 90) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2605,(R Z6733 u16 16),Z2605,Z2605⟩,Z3495⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R (R Z5630 u96 96) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7115 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R Z4829 u78 78) u96 96),Z940,Z940⟩,⟨(R u117 Z1900 117),Z5701,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),(R (R Z7201 u16 16) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4094 u112 112),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1157,Z4978,Z1157,Z1157⟩,⟨(R u120 Z2068 120),Z6142,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3010 57),Z7520,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4457 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1429 91),Z5263,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2293 u112 112),(R Z6482 u47 47),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3291⟩,⟨⟨(R u30 Z662 30),(R Z4737 u78 78),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u65 Z1698 65),(R Z5515 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R (R Z6792 u16 16) u64 64),Z2670,Z2670⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z4848 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z5814,Z1957,Z1957⟩,⟨(R u120 Z2904 120),(R Z7374 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z253,Z4166,Z253,Z253⟩,⟨Z1180,Z5049,Z1180,Z1180⟩,⟨(R u106 Z2173 106),Z6262,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3074 u64 64),Z7810,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4510,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u30 Z1504 30),(R Z5339 u90 90),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2370 u42 42),(R Z6626 u64 64),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3357⟩,⟨⟨Z738,(R Z4756 u78 78),Z738,Z738⟩,⟨(R u106 Z1752 106),(R Z5570 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2726 53),(R Z6934 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u47 47),Z5982,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7428 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z321,(R Z4280 u90 90),Z321,Z321⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5120 u96 96) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2210 u47 47),(R (R Z6338 u16 16) u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3102⟩,⟨⟨(R u4 Z560 4),Z4610,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1520 30),(R Z5364 u90 90),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6688 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3415⟩,⟨⟨Z755,(R (R Z4776 u78 78) u109 109),Z755,Z755⟩,⟨Z1814,(R Z5605 u96 96),Z1814,Z1814⟩,⟨(R u117 Z2747 117),Z7066,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4046 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R Z4903 u78 78),Z1108,Z1108⟩,⟨Z2025,Z6050,Z2025,Z2025⟩,⟨Z2946,(R (R Z7460 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),Z4398,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1381 91),Z5191,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2238,(R Z6400 u64 64),Z2238,Z2238⟩,Z3211⟩,⟨⟨Z609,Z4682,Z609,Z609⟩,⟨Z1594,(R (R Z5400 u90 90) u112 112),Z1594,Z1594⟩,⟨Z2611,(R Z6749 u16 16),Z2611,Z2611⟩,Z3501⟩,⟨⟨Z859,(R (R Z4796 u78 78) u90 90),Z859,Z859⟩,⟨(R u68 Z1851 68),(R (R Z5636 u96 96) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),Z7158,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R Z4833 u78 78) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1913 117),Z5722,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),(R Z7296 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4112,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,(R (R Z4983 u96 96) u109 109),Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R Z6174 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3027 121),Z7567,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4464 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1450 30),Z5304,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2321 u47 47),Z6510,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u30 Z672 30),(R Z4742 u78 78),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1712,(R Z5520 u96 96),Z1712,Z1712⟩,⟨(R Z2692 u56 56),(R Z6826 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4853 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,(R Z5842 u112 112),Z1965,Z1965⟩,⟨(R u120 Z2908 120),(R Z7400 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4186,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1205 u56 56),(R Z5079 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2177 106),(R Z6302 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3086,(R Z7845 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u91 Z525 91),(R Z4526 u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u30 Z1508 30),(R (R (R Z5344 u90 90) u96 96) u109 109),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2445,(R Z6642 u47 47),Z2445,Z2445⟩,Z3375⟩,⟨⟨Z742,(R (R Z4761 u78 78) u112 112),Z742,Z742⟩,⟨Z1773,Z5579,Z1773,Z1773⟩,⟨(R u53 Z2731 53),(R Z6941 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4016 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1059 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2008,Z6002,Z2008,Z2008⟩,⟨(R u121 Z2934 121),(R Z7436 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z328,(R Z4293 u90 90),Z328,Z328⟩,⟨(R u30 Z1300 30),(R Z5126 u96 96),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2217,(R (R Z6348 u16 16) u64 64),Z2217,Z2217⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z577 68),(R Z4626 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1557,(R Z5370 u90 90),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6700 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4781 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1818,(R Z5619 u96 96),Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z7073 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4066,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),(R Z4938 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2029,Z6078,Z2029,Z2029⟩,⟨(R u57 Z2951 57),(R Z7475 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4414,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1388 91),(R (R Z5200 u90 90) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z639,Z4690,Z639,Z639⟩,⟨(R u91 Z1598 91),(R Z5406 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2635,Z6777,Z2635,Z2635⟩,Z3540⟩,⟨⟨Z885,(R Z4814 u78 78),Z885,Z885⟩,⟨(R u68 Z1859 68),(R Z5645 u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),Z7180,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z4838 u78 78),Z970,Z970⟩,⟨Z1937,Z5742,Z1937,Z1937⟩,⟨(R u120 Z2893 120),(R Z7301 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4126 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1169,(R Z4989 u96 96),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6186,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3037 121),Z7641,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R Z4468 u96 96),Z440,Z440⟩,⟨Z1490,(R Z5328 u90 90),Z1490,Z1490⟩,⟨Z2352,Z6578,Z2352,Z2352⟩,Z3331⟩,⟨⟨Z719,(R Z4746 u78 78),Z719,Z719⟩,⟨Z1735,Z5539,Z1735,Z1735⟩,⟨Z2701,Z6876,Z2701,Z2701⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3983 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,Z5866,Z1970,Z1970⟩,⟨(R u57 Z2914 57),(R Z7409 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,Z4246,Z281,Z281⟩,⟨(R u120 Z1212 120),(R Z5086 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2183 106),(R Z6318 u16 16),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3093⟩,⟨⟨Z532,Z4542,Z532,Z532⟩,⟨(R u30 Z1512 30),(R (R Z5349 u90 90) u96 96),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6654,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3382⟩,⟨⟨Z747,(R Z4766 u78 78),Z747,Z747⟩,⟨Z1789,(R Z5589 u96 96),Z1789,Z1789⟩,⟨(R u117 Z2738 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4026 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2013,Z6022,Z2013,Z2013⟩,⟨(R u121 Z2938 121),(R Z7442 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z333,(R Z4310 u90 90),Z333,Z333⟩,⟨(R u91 Z1370 91),Z5159,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z586 68),(R Z4642 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1567,(R Z5384 u90 90),Z1567,Z1567⟩,⟨Z2582,(R Z6710 u64 64),Z2582,Z2582⟩,Z3488⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4786 u78 78) u90 90) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1828 4),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),(R Z7078 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4074,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),(R (R Z4945 u90 90) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2045,Z6094,Z2045,Z2045⟩,⟨(R u121 Z2974 121),(R (R Z7483 u16 16) u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4426 u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1392 91),Z5226,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2266 u42 42),(R Z6446 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3246⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4706,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u30 Z1608 30),(R Z5415 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2649,(R Z6784 u16 16),Z2649,Z2649⟩,Z3581⟩,⟨⟨Z903,(R (R Z4819 u78 78) u112 112),Z903,Z903⟩,⟨(R u68 Z1864 68),(R Z5652 u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z7191 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z916 u90 90),(R Z4825 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u53 Z1885 53),(R Z5685 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7198 u16 16),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),Z4088,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R Z4972 u112 112),Z1137,Z1137⟩,⟨Z2060,Z6118,Z2060,Z2060⟩,⟨(R u57 Z3000 57),Z7501,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4448 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1415 u27 27),(R Z5244 u96 96),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2278,Z6470,Z2278,Z2278⟩,Z3260⟩,⟨⟨Z659,(R Z4733 u78 78),Z659,Z659⟩,⟨(R u1 Z1663 1),(R Z5512 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z6789 u16 16),Z2666,Z2666⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4844 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,(R Z5797 u112 112),Z1951,Z1951⟩,⟨(R u120 Z2900 120),(R (R Z7306 u16 16) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z249,Z4154,Z249,Z249⟩,⟨Z1177,(R Z5033 u109 109),Z1177,Z1177⟩,⟨(R u106 Z2166 106),Z6226,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3052,Z7801,Z3052,Z3052⟩⟩,⟨⟨(R u106 Z470 106),Z4490,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u30 Z1501 30),(R Z5335 u90 90),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2363,Z6614,Z2363,Z2363⟩,Z3352⟩,⟨⟨Z735,(R (R Z4752 u78 78) u90 90),Z735,Z735⟩,⟨(R u106 Z1746 106),(R Z5564 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2716,Z6912,Z2716,Z2716⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4875 u78 78),Z1023,Z1023⟩,⟨Z1977,(R Z5970 u16 16),Z1977,Z1977⟩,⟨(R u57 Z2926 57),(R Z7421 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z304,(R Z4266 u90 90),Z304,Z304⟩,⟨Z1235,(R Z5115 u96 96),Z1235,Z1235⟩,⟨(R u106 Z2188 106),(R Z6330 u16 16),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3099⟩,⟨⟨(R u4 Z548 4),Z4598,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1517 30),(R Z5360 u90 90),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z6678 u47 47),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,Z3390⟩,⟨⟨Z752,(R Z4772 u78 78),Z752,Z752⟩,⟨Z1805,(R Z5599 u96 96),Z1805,Z1805⟩,⟨(R u117 Z2743 117),(R Z7053 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4038 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u30 Z1090 30),(R Z4896 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2022,Z6038,Z2022,Z2022⟩,⟨(R u121 Z2943 121),(R Z7457 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4378,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1377 91),Z5181,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2233,(R Z6390 u47 47),Z2233,Z2233⟩,Z3205⟩,⟨⟨Z599,(R Z4666 u112 112),Z599,Z599⟩,⟨(R u91 Z1591 91),(R (R Z5394 u90 90) u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2607,Z6734,Z2607,Z2607⟩,Z3496⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R (R Z5631 u96 96) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7142 u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u27 27),(R (R (R Z4830 u78 78) u96 96) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1903 117),Z5706,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),Z7265,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4098,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R Z4979 u96 96),Z1158,Z1158⟩,⟨(R u120 Z2072 120),Z6146,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3011 57),(R Z7536 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4458 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1430 91),Z5266,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2316 u47 47),Z6486,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u30 Z669 30),(R (R Z4738 u78 78) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1700 65),(R Z5516 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6795,Z2675,Z2675⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4850 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,Z5816,Z1959,Z1959⟩,⟨(R u120 Z2905 120),Z7383,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z254,Z4170,Z254,Z254⟩,⟨Z1181,(R Z5074 u90 90),Z1181,Z1181⟩,⟨(R u106 Z2174 106),(R Z6290 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3075 u64 64),(R Z7824 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z515,Z4518,Z515,Z515⟩,⟨(R u30 Z1505 30),(R (R Z5340 u90 90) u96 96),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u106 Z2391 106),(R Z6628 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3359⟩,⟨⟨Z739,(R Z4757 u78 78),Z739,Z739⟩,⟨(R u106 Z1755 106),(R Z5571 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2727 53),(R Z6937 u16 16),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4006 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4880 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2004,Z5986,Z2004,Z2004⟩,⟨(R u121 Z2931 121),(R Z7430 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z322,(R (R Z4282 u90 90) u109 109),Z322,Z322⟩,⟨(R u121 Z1279 121),(R Z5121 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u47 47),(R (R Z6340 u16 16) u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3105⟩,⟨⟨(R u4 Z561 4),Z4614,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1521 30),(R (R Z5365 u90 90) u109 109),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6690 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3417⟩,⟨⟨Z756,(R (R Z4777 u78 78) u112 112),Z756,Z756⟩,⟨Z1815,(R Z5606 u96 96),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z7068 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4048 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R Z4905 u90 90),Z1114,Z1114⟩,⟨Z2026,Z6054,Z2026,Z2026⟩,⟨(R u57 Z2947 57),(R Z7464 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4400,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1384 91),Z5192,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2239,Z6402,Z2239,Z2239⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z612,Z4685,Z612,Z612⟩,⟨Z1595,(R (R Z5401 u90 90) u112 112),Z1595,Z1595⟩,⟨Z2613,Z6753,Z2613,Z2613⟩,Z3503⟩,⟨⟨Z864,(R (R Z4797 u78 78) u90 90),Z864,Z864⟩,⟨(R u68 Z1853 68),(R (R Z5637 u96 96) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),(R Z7160 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R Z4835 u78 78) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1919 u109 109),Z5723,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2848 117),(R Z7298 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4114,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,(R (R Z4984 u96 96) u112 112),Z1164,Z1164⟩,⟨(R u57 Z2102 57),(R Z6176 u16 16),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3028 121),Z7576,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4465 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z5305,Z1473,Z1473⟩,⟨Z2348,(R Z6530 u64 64),Z2348,Z2348⟩,Z3317⟩,⟨⟨Z705,(R (R Z4743 u78 78) u109 109),Z705,Z705⟩,⟨Z1715,(R Z5525 u112 112),Z1715,Z1715⟩,⟨(R u120 Z2693 120),(R Z6836 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3980 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4854 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,Z5855,Z1966,Z1966⟩,⟨(R u120 Z2909 120),(R Z7402 u16 16),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z277,(R Z4190 u90 90),Z277,Z277⟩,⟨(R Z1206 u56 56),(R (R Z5080 u90 90) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u106 Z2178 106),(R Z6306 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3090,(R (R Z7850 u47 47) u64 64),Z3090,Z3090⟩⟩,⟨⟨Z526,Z4530,Z526,Z526⟩,⟨(R u30 Z1509 30),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2446,Z6646,Z2446,Z2446⟩,Z3376⟩,⟨⟨Z744,(R Z4762 u78 78),Z744,Z744⟩,⟨Z1782,Z5584,Z1782,Z1782⟩,⟨(R u53 Z2735 53),(R Z6942 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4018 u78 78) u109 109),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1062 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2009,Z6006,Z2009,Z2009⟩,⟨(R u121 Z2935 121),(R Z7439 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z329,(R Z4302 u90 90),Z329,Z329⟩,⟨Z1302,(R Z5131 u112 112),Z1302,Z1302⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z580 68),(R Z4630 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1561,(R Z5371 u90 90),Z1561,Z1561⟩,⟨Z2560,(R (R Z6705 u47 47) u64 64),Z2560,Z2560⟩,Z3425⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4782 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1822 4),(R Z5622 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),(R Z7074 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4068,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),(R (R Z4939 u90 90) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u57 Z2953 57),(R (R Z7476 u16 16) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4416,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1389 91),(R Z5205 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2248,Z6426,Z2248,Z2248⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z646 u78 78),Z4692,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1599,(R Z5407 u90 90),Z1599,Z1599⟩,⟨Z2639,(R Z6780 u16 16),Z2639,Z2639⟩,Z3546⟩,⟨⟨Z887,(R Z4815 u78 78),Z887,Z887⟩,⟨(R u68 Z1860 68),(R Z5646 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z7183,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R Z4840 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,Z5745,Z1939,Z1939⟩,⟨(R u120 Z2894 120),(R Z7302 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4134,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1172,(R Z4990 u96 96),Z1172,Z1172⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7702 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z461,Z4470,Z461,Z461⟩,⟨(R Z1495 u94 94),(R Z5331 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2356,(R Z6590 u47 47),Z2356,Z2356⟩,Z3337⟩,⟨⟨Z722,(R Z4748 u78 78),Z722,Z722⟩,⟨(R Z1736 u42 42),(R Z5552 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2703 120),(R Z6886 u16 16),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u57 Z2916 57),(R (R Z7410 u16 16) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z291,(R Z4258 u90 90),Z291,Z291⟩,⟨(R u120 Z1218 120),(R Z5087 u90 90),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2184 106),(R Z6320 u16 16),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3095⟩,⟨⟨(R u91 Z535 91),Z4546,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u30 Z1513 30),(R (R Z5350 u90 90) u96 96),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6662 u47 47),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3384⟩,⟨⟨Z748,(R Z4767 u78 78),Z748,Z748⟩,⟨Z1790,(R (R Z5590 u96 96) u109 109),Z1790,Z1790⟩,⟨(R u117 Z2739 117),(R Z6968 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4028 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4889 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2014,(R Z6026 u64 64),Z2014,Z2014⟩,⟨(R u121 Z2939 121),(R Z7453 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,(R Z4312 u90 90),Z334,Z334⟩,⟨(R u91 Z1372 91),Z5163,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,Z3158⟩,⟨⟨(R u68 Z587 68),(R Z4646 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1568,(R Z5387 u90 90),Z1568,Z1568⟩,⟨Z2585,(R Z6712 u64 64),Z2585,Z2585⟩,Z3489⟩,⟨⟨Z811,(R (R Z4787 u78 78) u90 90),Z811,Z811⟩,⟨(R u4 Z1831 4),(R (R Z5626 u96 96) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),(R (R Z7079 u16 16) u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4076,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),(R Z4949 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2052,(R Z6098 u64 64),Z2052,Z2052⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7484 u16 16),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4434 u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1393 91),(R Z5228 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2268 u42 42),(R Z6448 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3247⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4722,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1611,(R Z5416 u90 90),Z1611,Z1611⟩,⟨Z2658,(R Z6785 u16 16),Z2658,Z2658⟩,Z3582⟩,⟨⟨(R Z911 u90 90),(R Z4820 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1865,(R Z5655 u109 109),Z1865,Z1865⟩,⟨(R u53 Z2820 53),(R Z7193 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4826 u78 78) u96 96),Z917,Z917⟩,⟨(R u53 Z1888 53),(R Z5691 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7199 u16 16) u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4090 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,Z4973,Z1146,Z1146⟩,⟨(R u120 Z2062 120),Z6126,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3001 57),(R Z7509 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4449 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1418 u27 27),(R Z5245 u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2282 106),Z6474,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3261⟩,⟨⟨(R u30 Z660 30),(R Z4734 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1689 65),(R (R Z5513 u96 96) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R (R Z6790 u16 16) u47 47),Z2668,Z2668⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z4846 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,Z5806,Z1952,Z1952⟩,⟨(R u120 Z2902 120),(R Z7340 u47 47),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z250,(R Z4158 u109 109),Z250,Z250⟩,⟨Z1178,(R Z5035 u109 109),Z1178,Z1178⟩,⟨(R u106 Z2167 106),(R Z6232 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3072,Z7803,Z3072,Z3072⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4494,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u30 Z1502 30),(R Z5337 u90 90),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2364,(R Z6618 u47 47),Z2364,Z2364⟩,Z3353⟩,⟨⟨Z736,(R Z4754 u78 78),Z736,Z736⟩,⟨(R u106 Z1749 106),(R Z5565 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2721 53),(R Z6917 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3998 u78 78) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨(R u57 Z2928 57),(R Z7423 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z306,(R Z4270 u90 90),Z306,Z306⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5118 u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,(R Z6332 u16 16),Z2189,Z2189⟩,Z3100⟩,⟨⟨(R u4 Z554 4),Z4602,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u30 Z1518 30),(R Z5361 u90 90),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z6682,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,Z3412⟩,⟨⟨Z753,(R Z4773 u78 78),Z753,Z753⟩,⟨Z1808,(R (R Z5600 u96 96) u109 109),Z1808,Z1808⟩,⟨(R u117 Z2744 117),Z7057,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4040 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1093 30),(R Z4897 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2023,(R Z6042 u16 16),Z2023,Z2023⟩,⟨(R u121 Z2944 121),(R (R Z7458 u16 16) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4390 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1378 91),Z5182,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2236,Z6394,Z2236,Z2236⟩,(R Z3206 u94 94)⟩,⟨⟨Z602,(R Z4670 u112 112),Z602,Z602⟩,⟨(R u91 Z1592 91),(R (R Z5395 u90 90) u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2608,Z6737,Z2608,Z2608⟩,Z3498⟩,⟨⟨(R u65 Z849 65),(R (R Z4793 u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R (R Z5632 u96 96) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7145,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u27 27),(R (R (R Z4831 u78 78) u96 96) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1907 117),Z5719,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2845 117),(R Z7294 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4104,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R Z4980 u96 96),Z1160,Z1160⟩,⟨(R Z2078 u112 112),(R Z6158 u47 47),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3013 57),(R Z7549 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4459 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5282,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2318 u47 47),(R Z6492 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u120 Z3295 120)⟩,⟨⟨Z670,(R Z4739 u78 78),Z670,Z670⟩,⟨(R u65 Z1703 65),(R Z5518 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2689 u56 56),Z6798,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3974 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4851 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,(R (R Z5817 u109 109) u112 112),Z1961,Z1961⟩,⟨(R u120 Z2906 120),(R Z7385 u47 47),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z264,Z4178,Z264,Z264⟩,⟨Z1182,(R (R Z5075 u90 90) u96 96),Z1182,Z1182⟩,⟨(R u106 Z2175 106),(R Z6294 u16 16),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3084,Z7835,Z3084,Z3084⟩⟩,⟨⟨(R Z517 u27 27),Z4520,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u30 Z1506 30),(R (R Z5341 u90 90) u96 96),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6630,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3372⟩,⟨⟨Z740,(R Z4759 u78 78),Z740,Z740⟩,⟨Z1761,Z5575,Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R Z6939 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4008 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2005,Z5994,Z2005,Z2005⟩,⟨(R u121 Z2932 121),(R (R Z7431 u16 16) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z323,(R (R Z4286 u90 90) u112 112),Z323,Z323⟩,⟨(R u121 Z1280 121),(R Z5124 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),(R Z6342 u16 16),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z566 4),Z4618,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R Z5367 u90 90),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6694,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3418⟩,⟨⟨Z757,(R Z4778 u78 78),Z757,Z757⟩,⟨Z1816,(R Z5607 u96 96),Z1816,Z1816⟩,⟨(R u117 Z2749 117),(R Z7070 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4050,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,Z4923,Z1118,Z1118⟩,⟨Z2027,Z6070,Z2027,Z2027⟩,⟨(R u57 Z2948 57),(R (R Z7465 u16 16) u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4404,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1385 91),(R (R Z5195 u90 90) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2240,Z6406,Z2240,Z2240⟩,(R Z3233 u64 64)⟩,⟨⟨Z615,Z4686,Z615,Z615⟩,⟨(R u91 Z1596 91),(R (R Z5402 u90 90) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R Z6764 u16 16),Z2623,Z2623⟩,Z3505⟩,⟨⟨Z877,(R (R Z4798 u78 78) u90 90),Z877,Z877⟩,⟨(R u68 Z1854 68),(R Z5641 u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),(R Z7173 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R Z4836 u78 78) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1924,(R (R Z5725 u109 109) u112 112),Z1924,Z1924⟩,⟨(R u120 Z2890 120),(R Z7299 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4116,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R Z4986 u96 96),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6178,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7586,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4466 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5310,Z1485,Z1485⟩,⟨Z2350,(R Z6532 u64 64),Z2350,Z2350⟩,Z3319⟩,⟨⟨Z716,(R (R Z4744 u78 78) u112 112),Z716,Z716⟩,⟨Z1724,Z5533,Z1724,Z1724⟩,⟨Z2694,(R Z6853 u47 47),Z2694,Z2694⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3981 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4856 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z5856,Z1968,Z1968⟩,⟨(R u120 Z2910 120),(R Z7407 u16 16),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4198,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1207 u56 56),(R (R Z5081 u90 90) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u106 Z2180 106),(R Z6314 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3091⟩,⟨⟨(R u91 Z529 91),Z4532,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u30 Z1510 30),(R (R Z5346 u90 90) u96 96),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2447,(R Z6650 u64 64),Z2447,Z2447⟩,Z3378⟩,⟨⟨Z745,(R Z4763 u78 78),Z745,Z745⟩,⟨Z1787,Z5586,Z1787,Z1787⟩,⟨(R u53 Z2736 53),(R (R Z6943 u16 16) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4020 u78 78) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R (R Z4886 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,Z6010,Z2010,Z2010⟩,⟨(R u121 Z2936 121),(R Z7440 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z330,(R Z4306 u90 90),Z330,Z330⟩,⟨(R u30 Z1305 30),(R Z5157 u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z581 68),(R Z4632 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1562,(R Z5372 u90 90),Z1562,Z1562⟩,⟨Z2576,(R (R Z6706 u47 47) u64 64),Z2576,Z2576⟩,Z3427⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4783 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1825 4),(R Z5623 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R Z7076 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4070 u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R Z4943 u90 90),Z1125,Z1125⟩,⟨Z2032,Z6086,Z2032,Z2032⟩,⟨(R u57 Z2955 57),(R Z7479 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4418,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1390 91),(R Z5222 u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2259,Z6430,Z2259,Z2259⟩,Z3244⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4702,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1603 u96 96),(R Z5409 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2646,(R Z6781 u16 16),Z2646,Z2646⟩,Z3547⟩,⟨⟨Z888,(R Z4817 u78 78),Z888,Z888⟩,⟨(R u68 Z1862 68),(R Z5650 u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,(R Z7189 u16 16),Z2806,Z2806⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z4841 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1942,Z5750,Z1942,Z1942⟩,⟨(R u120 Z2896 120),(R Z7303 u16 16),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z225,(R Z4138 u96 96),Z225,Z225⟩,⟨Z1173,(R (R Z5029 u109 109) u112 112),Z1173,Z1173⟩,⟨(R u121 Z2125 121),Z6210,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7784 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4478,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1496 u94 94),(R (R Z5332 u90 90) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2357,Z6602,Z2357,Z2357⟩,Z3339⟩,⟨⟨Z732,(R Z4749 u78 78),Z732,Z732⟩,⟨(R Z1737 u42 42),Z5556,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2706,(R Z6902 u16 16),Z2706,Z2706⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3986 u78 78) u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4871 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z7412 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z301,(R Z4260 u90 90),Z301,Z301⟩,⟨(R u120 Z1221 120),(R Z5102 u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2185 106),(R Z6322 u16 16),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3096⟩,⟨⟨(R u91 Z538 91),Z4550,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u30 Z1514 30),(R (R Z5351 u90 90) u96 96),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6666,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3385⟩,⟨⟨Z749,(R (R Z4768 u78 78) u90 90),Z749,Z749⟩,⟨Z1796,(R (R Z5591 u96 96) u112 112),Z1796,Z1796⟩,⟨(R u117 Z2740 117),Z6976,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4029 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R Z4892 u78 78),Z1076,Z1076⟩,⟨Z2016,(R Z6028 u64 64),Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R Z7454 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4370 u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1373 91),Z5164,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2226,Z6378,Z2226,Z2226⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z4650 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1569,(R Z5388 u90 90),Z1569,Z1569⟩,⟨Z2601,(R Z6716 u16 16),Z2601,Z2601⟩,Z3491⟩,⟨⟨(R u1 Z814 1),(R (R Z4788 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R (R Z5627 u96 96) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),(R (R Z7081 u16 16) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4078,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R Z4950 u90 90),Z1129,Z1129⟩,⟨(R Z2053 u56 56),(R Z6100 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2977 121),(R (R Z7485 u16 16) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z384,(R (R Z4438 u96 96) u109 109),Z384,Z384⟩,⟨Z1394,Z5232,Z1394,Z1394⟩,⟨(R u106 Z2271 106),Z6450,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3256⟩,⟨⟨(R Z651 u109 109),Z4726,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u30 Z1617 30),(R Z5417 u90 90),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2660,(R Z6786 u16 16),Z2660,Z2660⟩,Z3585⟩,⟨⟨Z913,(R Z4821 u78 78),Z913,Z913⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7195 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29689 ok29689)
