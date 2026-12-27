import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s26774 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 9372080992216517935150) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729795) (lf 1022408385884373028) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899561) (lf 846761397710192666) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 14630469639) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 116561923440716) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713499443340) (lf 7010402336126691033100) (lf 112713499443340) (lf 112713499443340)) (lf 15973810352)) (node (node (lf 14161240211) (lf 1035926877187244060) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 9298276018015710412876) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 7305577264003856629774) (lf 14430036119) (lf 14430036119)) (lf 8523817057)) (node (node (lf 15944730714125) (lf 1144016568389681182) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 137998239399950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114603735) (lf 6936714443421567451156) (lf 17114603735) (lf 17114603735)) (lf 3277113))) (node (node (node (lf 1597587) (lf 1105948) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 8486430114392524308532) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 124805710479398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056431) (lf 7010591498306157215776) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 954875280248963148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 117661971955796) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 5682272791614206427148) (lf 53331750412365) (lf 53331750412365)) (lf 8389599349)) (node (node (lf 1237015) (lf 15301640220) (lf 1237015) (lf 1237015)) (node (lf 846776247694688404) (lf 9298140915524447191126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622509769) (lf 7010456380421731205134) (lf 123709622509769) (lf 123709622509769)) (lf 3211535)) (node (node (lf 18144022454295) (lf 1008922871206674462) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548349) (lf 124804502519828) (lf 1548349) (lf 1548349)) (node (lf 794705) (lf 5903651740395191353366) (lf 794705) (lf 794705)) (lf 3440975))) (node (node (node (lf 1237127) (lf 139646903238686) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 136351656640566) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1022421581634715708) (lf 5436416069) (lf 5436416069)) (node (lf 2072813) (lf 846766895268331556) (lf 2072813) (lf 2072813))) (node (node (lf 927837190414786694) (lf 1135023663390621780) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781442908838841073806) (lf 136354072559706) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 6936696424625011425292) (lf 14430134419) (lf 14430134419)) (lf 8121032793)) (node (node (lf 3825410069) (lf 1035944469373550620) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 1130491476795719692) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843141784) (lf 7010555459613533536270) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3490079)) (node (node (lf 53328528777241) (lf 123156845821996) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916332548268) (lf 1044959918186889238) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731139018789) (lf 7969714098252183502870) (lf 57731139018789) (lf 57731139018789)) (lf 3277145))) (node (node (node (lf 1384581) (lf 1008906381149601846) (lf 1384581) (lf 1384581)) (node (lf 6862972516324592599178) (lf 123157785346106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 1044959921273897028) (lf 13758980291) (lf 13758980291)) (node (lf 1958119) (lf 972880879511273532) (lf 1958119) (lf 1958119))) (node (node (lf 10805715085) (lf 1135033558995271782) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8043708269816829296716) (lf 1466419) (lf 1466419)) (node (lf 118761551708308) (lf 7010609501709550452748) (lf 118761551708308) (lf 118761551708308)) (lf 2089211)) (node (node (lf 1269787) (lf 819750793317302302) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 1022399588314824718) (lf 101717107974313) (lf 101717107974313)) (node (lf 6107537437) (lf 6936651393026784149524) (lf 6107537437) (lf 6107537437)) (lf 3457325)) (node (node (lf 12013838499) (lf 9371783754641110941742) (lf 12013838499) (lf 12013838499)) (node (lf 69823216607263) (lf 1022407286104293408) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 972859988790345750) (lf 128108608413863) (lf 128108608413863)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 102266661453876) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1130507971080994852) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 6493992592248802672672) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 15301910628) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 125358016593996) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131000460) (lf 5534689831825006821388) (lf 129756131000460) (lf 129756131000460)) (lf 974947)) (node (node (lf 83417800140907063963435012) (lf 1135007169977434140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447603) (lf 9298122896727891165262) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882133) (lf 6124994650483552600078) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 1946378253) (lf 14362001438) (lf 1946378253) (lf 1946378253)) (node (lf 105016045559963) (lf 1022399588717477908) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114554575) (lf 6936804515414115024916) (lf 17114554575) (lf 17114554575)) (lf 3440955))) (node (node (node (lf 172037) (lf 117656804573212) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 9371981916323250487348) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 1022424879364341808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 7010609512704666730528) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 1117004866834595916) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 126458065109076) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632502259728) (lf 7010438364923710062604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7852564533)) (node (node (lf 84023517546404981246148614) (lf 17046683676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 9298276025712291807322) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 6125039686479826386958) (lf 136903762043033) (lf 136903762043033)) (lf 3178773)) (node (node (lf 34636831121431) (lf 1117012562409111582) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064438813) (lf 1022401787874983958) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287299617) (lf 7231817313704694988822) (lf 53332287299617) (lf 53332287299617)) (lf 3244369))) (node (node (node (lf 335889) (lf 11678048302) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 9298077847537477845046) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 124807186874428) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 855775194034716710) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 1135024762902249558) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7969714092754625363980) (lf 1744981) (lf 1744981)) (lf 136904835801273)) (node (node (lf 5973155865) (lf 1008926169741606940) (lf 5973155865) (lf 5973155865)) (node (lf 855785096552530070) (lf 1022418279878557708) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14698569931) (lf 7010591488410552565774) (lf 14698569931) (lf 14698569931)) (lf 3277089)) (node (node (lf 10625756950164884652048) (lf 9298167914032467279916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1135011022429913260) (lf 1022408385213284378) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 130307766132933) (lf 6789194535126662774806) (lf 130307766132933) (lf 130307766132933)) (lf 3440987))) (node (node (node (lf 1646737) (lf 1144014369970962486) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 138550948364346) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 1130522267014070342) (lf 14698537163) (lf 14698537163)) (lf 17114718439)) (node (node (lf 1204243) (lf 245788) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 8043735291414593568844) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 7969849200743446724620) (lf 1761367) (lf 1761367)) (lf 8389500989)) (node (node (lf 50031738740763) (lf 954858784151683102) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297241) (lf 1130491476929937422) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510256157) (lf 6789095454835348815892) (lf 6510256157) (lf 6510256157)) (lf 3178801)) (node (node (lf 55528894341157) (lf 123156980039726) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 1022420480244023328) (lf 140200551866543) (lf 140200551866543)) (node (lf 1071983720075411622) (lf 7010483408616565243930) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 117659824472116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840311491) (lf 1044959919126413348) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 7305649331493499338784) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 16644104312) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 139651667968076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758551622) (lf 6124985642184786214924) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 111830139851395718072385586)) (node (node (lf 117108257235091) (lf 1135009369000722460) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 9298140914424935563348) (lf 99517816152213) (lf 99517816152213)) (node (lf 103971162662587912732344344) (lf 7010438366023221690382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211529)) (node (node (lf 2214830101) (lf 15435874334) (lf 2214830101) (lf 2214830101)) (node (lf 105015911276715) (lf 1022407285298987028) (lf 105015911276715) (lf 105015911276715)) (node (lf 139653010899158) (lf 7969822183543728963604) (lf 139653010899158) (lf 139653010899158)) (lf 3309885))) (node (node (node (lf 1220741) (lf 136347495137287) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 9297996782744185028662) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 1044959919931719728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 7231979448788838760480) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370651179753903570950) (lf 963883579015348302) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 123159664394326) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 5903651734897633214476) (lf 6107603027) (lf 6107603027)) (lf 8523800679)) (node (node (lf 963870386017198214) (lf 1026932871938015260) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730989123407855654) (lf 124807858315334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762026697) (lf 7010483402019495477262) (lf 136903762026697) (lf 136903762026697)) (lf 3293461)) (node (node (lf 34636696870927) (lf 1135043453861691422) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810925) (lf 1130506870629826582) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101264032) (lf 6125039690877872898070) (lf 15101264032) (lf 15101264032)) (lf 3408215))) (node (node (node (lf 598057) (lf 927840488345157684) (lf 598057) (lf 598057)) (node (lf 11611234467) (lf 9150611981338590085174) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1022424880303865918) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 7969840217733447778360) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 1135026961925505114) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842846736) (lf 126459138850916) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5973385237) (lf 6936768482219049484300) (lf 5973385237) (lf 5973385237)) (lf 136904768684216)) (node (node (lf 14563877015) (lf 1144034160575987740) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 1022425976460066828) (lf 1515577) (lf 1515577)) (node (lf 6510305365) (lf 7305757407988951777294) (lf 6510305365) (lf 6510305365)) (lf 3195173)) (node (node (lf 123156108083344) (lf 100067235512366) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576148511) (lf 1130506870898262042) (lf 34638576148511) (lf 34638576148511)) (node (lf 1062977070778040484) (lf 828744800177422358) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3318163))) (node (node (node (lf 7379454317793767374980) (lf 1144016568994218042) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 8265123232001670463546) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 127558583386192) (lf 1679437) (lf 1679437)) (lf 17114718383)) (node (node (lf 10134659219) (lf 11543085084) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 9150539935839179931724) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419557713788950) (lf 972854491232206860) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16980590780)) (node (node (lf 119857170497674) (lf 837769590141796382) (lf 119857170497674) (lf 119857170497674)) (node (lf 1116994424628740264) (lf 1022418280012775438) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389304397) (lf 7969687075554907602964) (lf 8389304397) (lf 8389304397)) (lf 3375413)) (node (node (lf 125905692565667) (lf 139649654702126) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044470) (lf 1022424878290599968) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731273498665) (lf 7969714100451206758426) (lf 57731273498665) (lf 57731273498665)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 139647037456389) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 136351522422836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 1130507971215212582) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056429) (lf 6936768493214165762080) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 17046741118) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1433647) (lf 123159127523406) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7231790286609372577804) (lf 16040714439) (lf 16040714439)) (lf 1859795)) (node (node (lf 954846693886673028) (lf 14227767324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 9298276022413756923988) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297449857048) (lf 7969669057857863204878) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326217)) (node (node (lf 33537050976269) (lf 954875276826345502) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 855765299705135124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 7969840197942238478356) (lf 1843297) (lf 1843297)) (lf 3260741))) (node (node (node (lf 188423) (lf 119855827861534) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 117659958689846) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1130512370469748792) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 8560145022098342395936) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198713999) (lf 1144027564110495822) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 138552827412566) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (lf 7986798647)) (node (node (lf 2214797335) (lf 1144026463994478620) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 1022399588180606988) (lf 105015777091763) (lf 105015777091763)) (node (lf 9150593986187843240136) (lf 7969714093854136991758) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3227927)) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1130512368188047382) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 7010483406417541988374) (lf 1892579) (lf 1892579)) (lf 3539287))) (node (node (node (lf 1384583) (lf 918834388602028086) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 112162668904506) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 1022425980218163268) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 7305766440476973973564) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 1144037459715145824) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 139653412798566) (lf 11879702673) (lf 11879702673)) (node (lf 119311307530389) (lf 7010591487311040937996) (lf 119311307530389) (lf 119311307530389)) (lf 1040507)) (node (node (lf 12416458905) (lf 1135043453861691420) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 1022435872064864268) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107603021) (lf 7969849201842958352398) (lf 6107603021) (lf 6107603021)) (lf 3211559)) (node (node (lf 123156108083344) (lf 102266258800686) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705567) (lf 124804905173018) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798918) (lf 7305766419586253045782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381))) (node (node (node (lf 1812062219) (lf 14228168788) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 9298167921729048674362) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 5903597691702104670220) (lf 5167947789) (lf 5167947789)) (lf 15973843176)) (node (node (lf 10403111059) (lf 927837185984806940) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 9298140910026889052236) (lf 12550824083) (lf 12550824083)) (node (lf 14564384967) (lf 6789068429939049660430) (lf 14564384967) (lf 14564384967)) (lf 17114718399)) (node (node (lf 18143888236565) (lf 12482723870) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1022424877082640398) (lf 1531963) (lf 1531963)) (node (lf 15101288663) (lf 7010483405318030360596) (lf 15101288663) (lf 15101288663)) (lf 3424567)) (node (node (lf 6641602578041397330052) (lf 9298086850338686091310) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 137999447359520) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 7305739400187512029210) (lf 16712016103) (lf 16712016103)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 1022418281489170468) (lf 14161600707) (lf 14161600707)) (node (lf 16712016073) (lf 7969840201240773361690) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403045515) (lf 14630838362) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 117661435084876) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062962225558880396) (lf 7305550241306580729868) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15839592624)) (node (node (lf 7748434236364146507923) (lf 1116991671687872540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 8412679181188222074958) (lf 33538661720085) (lf 33538661720085)) (node (lf 972895731106496662) (lf 7969660050658608447502) (lf 972895731106496662) (lf 972895731106496662)) (lf 8389599329)) (node (node (lf 33537051025429) (lf 13690830878) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 1022435872199081998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603727) (lf 7231862348601457147924) (lf 17114603727) (lf 17114603727)) (lf 3309881))) (node (node (node (lf 1597603) (lf 112159246352412) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 8265096207105371308084) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172896167501956) (lf 137999850012710) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958091) (lf 7305739403486046912544) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 1008918475777507404) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 119860995244116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 5903633720499123699724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121131093)) (node (node (lf 47832447049751) (lf 15435874332) (lf 47832447049751) (lf 47832447049751)) (node (lf 846777897163456660) (lf 9298276023513268551766) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 136904298930391) (lf 7231817309306648477710) (lf 136904298930391) (lf 136904298930391)) (lf 3244303)) (node (node (lf 18144022454287) (lf 1135023662652096542) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 137998642053140) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 6789095455934860443670) (lf 6510223393) (lf 6510223393)) (lf 3490127))) (node (node (node (lf 1368199) (lf 139647037456414) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 138550679928886) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1130507972691607612) (lf 5973286981) (lf 5973286981)) (node (lf 1941709) (lf 7969840206738331500580) (lf 1941709) (lf 1941709))) (node (node (lf 927837190347636870) (lf 1144030862645379156) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959783715651726) (lf 138553095848026) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (lf 8121032761)) (node (node (lf 5972893717) (lf 1117009263874179100) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841255) (lf 1022407284762116108) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187708924056) (lf 7305703364793423233038) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3178785)) (node (node (lf 10625473221738958618640) (lf 125355869110316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1135011022429913260) (lf 1022405086678351898) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 6936723451720333836310) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293529))) (node (node (node (lf 1646725) (lf 1035927978913873974) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 124807857963078) (lf 14698520779) (lf 14698520779)) (node (lf 2089199) (lf 7969876249829001691198) (lf 2089199) (lf 2089199))) (node (node (lf 11879456909) (lf 1144040758250029158) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 9150512914241415659596) (lf 3691421747) (lf 3691421747)) (node (lf 972894631594852500) (lf 846753701128798220) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056411)) (node (node (lf 32437673631771) (lf 837765192095219742) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107974297) (lf 1130485979371716622) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389353501) (lf 7010438369321756573716) (lf 8389353501) (lf 8389353501)) (lf 3359023)) (node (node (lf 12013854883) (lf 112161863598126) (lf 12013854883) (lf 12013854883)) (node (lf 11732696719070564040734) (lf 1022408385615937568) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1071984270166999238) (lf 6125039693076896153626) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3506535)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 112162266251316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 1022424878559035428) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 6789140497428692369440) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 15301640199) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884109) (lf 126457528238156) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 83418980732527781374738436) (lf 12482723868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 9298140911126400680014) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 6493929531958414721038) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 4093878299) (lf 14630469662) (lf 4093878299) (lf 4093878299)) (node (lf 103916399648939) (lf 1022401787740766228) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114521807) (lf 7010591491709087449108) (lf 17114521807) (lf 17114521807)) (lf 3473723))) (node (node (node (lf 303109) (lf 123154362794012) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 9372062981116543303732) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 1022425978875985968) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056395) (lf 846764696245076000) (lf 2056395) (lf 2056395))) (node (node (lf 25840603766799) (lf 1135019265344110668) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 136353669906516) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632368042000) (lf 7231799293808627335180) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7852433461)) (node (node (lf 819738705199775878) (lf 954875276826345500) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772698647) (lf 9372063002007264231514) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 6493974567954688507918) (lf 123709622493385) (lf 123709622493385)) (lf 3195157)) (node (node (lf 34636831121423) (lf 1135026961187029022) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 1022405086409916438) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288929) (lf 7305604289999667413014) (lf 6510288929) (lf 6510288929)) (lf 3260753))) (node (node (node (lf 598033) (lf 1008901983103090734) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 9150548930943806783542) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 138001326407740) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 7010609525898806263864) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 1144031962157006934) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 136354475212896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385299) (lf 8560009903114404757516) (lf 5973385299) (lf 5973385299)) (lf 16712007896)) (node (node (lf 10268893333) (lf 1035947767908483100) (lf 10268893333) (lf 10268893333)) (node (lf 828762948696850582) (lf 1022420478901846028) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569883) (lf 828740402130911246) (lf 14698569883) (lf 14698569883)) (lf 3293473)) (node (node (lf 10625756950164884619280) (lf 9372062976718496792620) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 138551150149804) (lf 1022413882771505178) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132901) (lf 7010555464011580047382) (lf 130307766132901) (lf 130307766132901)) (lf 3473755))) (node (node (node (lf 1384601) (lf 12483354682) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 139650460008506) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 1044959921408114758) (lf 13893197963) (lf 13893197963)) (lf 16040911055)) (node (node (lf 1543675923) (lf 123151745007644) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 8265096220299510841420) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587159) (lf 7969876222341210996748) (lf 48934106587159) (lf 48934106587159)) (lf 1024061)) (node (node (lf 120409073868947) (lf 1116988373152940062) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 1022407284896333838) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402701) (lf 6936669407425293664276) (lf 8389402701) (lf 8389402701)) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 125356003328046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551833775) (lf 1130506871300915232) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908841) (lf 7231844337501482516506) (lf 1908841) (lf 1908841)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3244417) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 119858847760436) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182403) (lf 1022413883576811558) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133264657432618) (lf 738678305187987488) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 16912523388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 116562057658446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 6789068428839538032652) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2056419)) (node (node (lf 117110136283283) (lf 1144016568389681180) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 8412724220483030745172) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297584173080) (lf 7231799294908138962958) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3227913)) (node (node (lf 33537319477261) (lf 16643981342) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276699) (lf 1022408384810631188) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010899150) (lf 7010609506107596963860) (lf 139653010899150) (lf 139653010899150)) (lf 3162431))) (node (node (node (lf 1351813) (lf 136348502523932) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 112162400469046) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 1022420481854636088) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 7305766425083811184672) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 1008919575289135182) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 125358687682646) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 6125012663782550487052) (lf 6107619411) (lf 6107619411)) (lf 8523800663)) (node (node (lf 963870385950048390) (lf 1035940071326973980) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 1022395190134030348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762026649) (lf 7231844330904412749838) (lf 136903762026649) (lf 136903762026649)) (lf 3326229)) (node (node (lf 34636696838159) (lf 1144050653250650142) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810909) (lf 855766399216762902) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 6493974572352735019030) (lf 827491) (lf 827491)) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 1035926879402246196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 9150620988537844842550) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 124807321092158) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 855785089639366712) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1144034161180262490) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227708629008) (lf 138553766936676) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 48933972254741) (lf 792710505600253964) (lf 48933972254741) (lf 48933972254741)) (lf 136904768684216)) (node (node (lf 10805780629) (lf 1026943867054456860) (lf 10805780629) (lf 10805780629)) (node (lf 31339772813353) (lf 1130512367516958732) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510305357) (lf 846754800640425998) (lf 6510305357) (lf 6510305357)) (lf 3260709)) (node (node (lf 15033704600) (lf 8264961095818015064110) (lf 15033704600) (lf 15033704600)) (node (lf 69823216705591) (lf 1130507970409906202) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062975421309026468) (lf 7969822184643240591382) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3514795))) (node (node (node (lf 1138699) (lf 13691297868) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 9150566947541339553850) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 1044959922616074328) (lf 5436448837) (lf 5436448837)) (lf 16040714415)) (node (node (lf 10403094675) (lf 918828887084204060) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 9298113888429124780108) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 5534689832924518449166) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105000063164)) (node (node (lf 119859250946194) (lf 12214255646) (lf 119859250946194) (lf 119859250946194)) (node (lf 1116994424628740248) (lf 1130504671069667342) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 5704884253) (lf 6051252713483388846100) (lf 5704884253) (lf 5704884253)) (lf 3424565)) (node (node (lf 125906229436579) (lf 7600977388355065577518) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 1022425977802244128) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282196222757367775272) (lf 7969732114849716273178) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 98959536390151) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447494) (lf 138550545711156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7822338331541218279556) (lf 1022424878693253158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941707) (lf 7010555469509138186272) (lf 1941707) (lf 1941707))) (node (node (lf 112709673787531) (lf 17046683655) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994343) (lf 136353267253326) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893165199) (lf 7305577262904345001996) (lf 13893165199) (lf 13893165199)) (lf 1859763)) (node (node (lf 7822230218758660702340) (lf 14362001436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846777897163571364) (lf 9372062998708729348180) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709622509781) (lf 5903651735997144842254) (lf 123709622509781) (lf 123709622509781)) (lf 3195149)) (node (node (lf 1946329101) (lf 981896874993221662) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150619963546) (lf 1130507970007253012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288977) (lf 7231979442191768993812) (lf 6510288977) (lf 6510288977)) (lf 3342661))) (node (node (node (lf 319495) (lf 123154362794014) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 119858981978166) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 124806918438968) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 972865486348484640) (lf 8389500973) (lf 8389500973))) (node (node (lf 783705509597364358) (lf 963886877550231636) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384938639) (lf 139652339056726) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 7969687071156861091852) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 3825410071) (lf 981901273039798300) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957911) (lf 1022401787203895308) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265118743802991411352) (lf 7010501416418004992014) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3277079)) (node (node (lf 18144022470681) (lf 8264979109117012951084) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021045) (lf 124804636737558) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859779) (lf 7231844335302459260950) (lf 1859779) (lf 1859779)) (lf 3178841))) (node (node (node (lf 1646727) (lf 927841587856785462) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 113262180548666) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 124807723745348) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 855787288662622268) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 1035953267681312868) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 138555109113976) (lf 11879686313) (lf 11879686313)) (node (lf 117112149942421) (lf 7231952416195958210572) (lf 117112149942421) (lf 117112149942421)) (lf 1007707)) (node (node (lf 14563942553) (lf 1144050653250650140) (lf 14563942553) (lf 14563942553)) (node (lf 94300641405253634983526424) (lf 1130522263121756172) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389353557) (lf 5682272796012252938260) (lf 8389353557) (lf 8389353557)) (lf 3309863)) (node (node (lf 2617548835) (lf 7600896323561772761134) (lf 2617548835) (lf 2617548835)) (node (lf 34638307647519) (lf 137999044706330) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563847118798886) (lf 855766397941694486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))) (node (node (node (lf 9597722763) (lf 14228185172) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 9372062984415078187066) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 6493893502061884063756) (lf 112713566560397) (lf 112713566560397)) (lf 130857723297968)) (node (node (lf 12013723795) (lf 12080021532) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8412724216084984234060) (lf 1482805) (lf 1482805)) (node (lf 14564384919) (lf 6936642382528994508814) (lf 14564384919) (lf 14564384919)) (lf 140204511707326)) (node (node (lf 18143888236557) (lf 1008908577555300382) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 1022425976594284558) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101288655) (lf 7305631310497920057364) (lf 15101288655) (lf 15101288655)) (lf 3522871)) (node (node (lf 8412490009117514285188) (lf 9371954891426951331886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1022435873407041568) (lf 13356277955) (lf 13356277955)) (node (lf 15638257833) (lf 7969822186842263846938) (lf 15638257833) (lf 15638257833)) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 7822239241346715402292) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161633475) (lf 1022420480512458788) (lf 14161633475) (lf 14161633475)) (node (lf 16712016041) (lf 855768596964950042) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476787339) (lf 15033491552) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 119860458373196) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131049612) (lf 639588118269378572) (lf 129756131049612) (lf 129756131049612)) (lf 958563)) (node (node (lf 1220629) (lf 837769590141796380) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 8486466157483194499150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 5682272792713718054926) (lf 1777753) (lf 1777753)) (lf 1729451534465302624)) (node (node (lf 1946378261) (lf 13825064990) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559987) (lf 1130522263255973902) (lf 105016045559987) (lf 105016045559987)) (node (lf 14698602703) (lf 738671708118220820) (lf 14698602703) (lf 14698602703)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 113258757996572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 8412724202890844700724) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1044959919260631078) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 828750297735561248) (lf 1958059) (lf 1958059))) (node (node (lf 918828891447050372) (lf 1026932874287022156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 123159530176596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 6789077436038792790028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8389566565)) (node (node (lf 84022336846697872777953286) (lf 16643981340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 9372081014206750490710) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 7305604285601620901902) (lf 123709622509721) (lf 123709622509721)) (lf 3260687)) (node (node (lf 34636831121435) (lf 1144030862041055262) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504349) (lf 1022435872601735188) (lf 33539064504349) (lf 33539064504349)) (node (lf 794657) (lf 6936669408524805292054) (lf 794657) (lf 794657)) (lf 3178833))) (node (node (node (lf 1630343) (lf 810742499986800684) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 139650191573046) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1022424880169648188) (lf 7047028805) (lf 7047028805)) (node (lf 1941677) (lf 6936804525309719674918) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 1008923973335646294) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 139652607492186) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 7305631306099873546252) (lf 14698569875) (lf 14698569875)) (lf 8120901689)) (node (node (lf 3825475609) (lf 1135023662652096540) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841239) (lf 1022408384273760268) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 792711605111881742) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 87046200935750735069642768) (lf 138550008840236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 138551150198964) (lf 1130491477735243802) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 7010510428015306260502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342681))) (node (node (node (lf 1253521) (lf 1116992772206690358) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 138001997496390) (lf 13758980235) (lf 13758980235)) (lf 1958095)) (node (node (lf 11879587985) (lf 1135043454599921784) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 9298086866831360507980) (lf 3959857203) (lf 3959857203)) (node (lf 117112082825364) (lf 7969840193544191967244) (lf 117112082825364) (lf 117112082825364)) (lf 2056379)) (node (node (lf 50029859676187) (lf 11677319198) (lf 50029859676187) (lf 50029859676187)) (node (lf 136901614297269) (lf 1022401787338113038) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510256205) (lf 5903651739295679725588) (lf 6510256205) (lf 6510256205)) (lf 3457327)) (node (node (lf 12013887651) (lf 116559910174766) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309487) (lf 1022413883174158368) (lf 105015911309487) (lf 105015911309487)) (node (lf 1071984270166999206) (lf 6789122479731647971354) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3539303)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 113261777895476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 1022425978070679588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811083) (lf 6936714450018637217824) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 15301927012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 136353133035596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 5903624713299868942348) (lf 44535523106831) (lf 44535523106831)) (lf 811059)) (node (node (lf 83418980840614172431630340) (lf 1008908577555300380) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 9298122900026426048596) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769429) (lf 6789077437138304417806) (lf 66526963769429) (lf 66526963769429)) (lf 3383707)) (node (node (lf 18143888187405) (lf 15033171998) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648923) (lf 1130488178797658132) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465285902542) (lf 7305739396888977145876) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3506491))) (node (node (node (lf 565253) (lf 125353386082332) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 102266795671606) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 124806381568048) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 7969840204539308245024) (lf 2056363) (lf 2056363))) (node (node (lf 43433863667727) (lf 1144026464598868044) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 138552693194836) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 675616915288408076) (lf 1728595) (lf 1728595)) (lf 8523817079)) (node (node (lf 963853893275631750) (lf 981896874993221660) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 30239992635415) (lf 9372063007504822370404) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930389) (lf 6789122473134578204686) (lf 136904298930389) (lf 136904298930389)) (lf 3227925)) (node (node (lf 17044242358287) (lf 1144034160575987742) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 1022407285433204758) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223393) (lf 693636811356061718) (lf 6510223393) (lf 6510223393)) (lf 3293521))) (node (node (node (lf 335897) (lf 1116988374160179246) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 9298122883533751631926) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 1130522266342981692) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 7305757431078695960632) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 1035947770123173978) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 138553498501216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385285) (lf 6936714439023520940044) (lf 5973385285) (lf 5973385285)) (lf 16712007864)) (node (node (lf 10805780631) (lf 1117012562409111580) (lf 10805780631) (lf 10805780631)) (node (lf 855785096552431766) (lf 1022421578413490188) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698504347) (lf 7969822180245194080270) (lf 14698504347) (lf 14698504347)) (lf 3326241)) (node (node (lf 10625756950164750401552) (lf 98967723868206) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564735) (lf 1022418280818081818) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 6936804516513626652694) (lf 128108474179749) (lf 128108474179749)) (lf 3490139))) (node (node (node (lf 1646745) (lf 1116994971229945914) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 9150548933142830039098) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 124809065988176) (lf 14698504387) (lf 14698504387)) (lf 16040911023)) (node (node (lf 1812111379) (lf 138546786844700) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8412670172889455689804) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 891789697402585100) (lf 48934106488855) (lf 48934106488855)) (lf 16980590828)) (node (node (lf 120409073868939) (lf 837768490630152222) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614280857) (lf 1130494775464869902) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510190621) (lf 7010456383720266088468) (lf 6510190621) (lf 6510190621)) (lf 3244337)) (node (node (lf 88255274414891845003001860) (lf 136351119769646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015844192430) (lf 1022421579755667488) (lf 105015844192430) (lf 105015844192430)) (node (lf 66527500755045) (lf 7305631313796454940698) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)))) (node (node (node (node (lf 1204359) (lf 3277185) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 123157382692916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 1022420480646676518) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958125) (lf 7010510433512864399392) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 16912539772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 117661569302606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 6936642381429482881036) (lf 13893198023) (lf 13893198023)) (lf 2056403)) (node (node (lf 117110136316053) (lf 13690830876) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 8486511196778003169364) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048106303450790821912) (lf 7305586271203111387150) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3260681)) (node (node (lf 2214830093) (lf 16912449566) (lf 2214830093) (lf 2214830093)) (node (lf 105015911211163) (lf 1022418280415428628) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010866382) (lf 7231970434992514236436) (lf 139653010866382) (lf 139653010866382)) (lf 3350935))) (node (node (node (lf 1613957) (lf 138547525812252) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 113261912113206) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 1130507972423172152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 855771895499833376) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723245044590043142) (lf 1117005966346223694) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 126458199326806) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430150867) (lf 6789095450437302304780) (lf 14430150867) (lf 14430150867)) (lf 8523800631)) (node (node (lf 1253401) (lf 1117004865827602460) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 1130481581190922252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136904298930377) (lf 7305631307199385174030) (lf 136904298930377) (lf 136904298930377)) (lf 3162391)) (node (node (lf 10551816850933027127310) (lf 95669054717996) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570745373) (lf 1022424877619511318) (lf 68723570745373) (lf 68723570745373)) (node (lf 843875) (lf 6789122477532624715798) (lf 843875) (lf 843875)) (lf 3473751))) (node (node (node (lf 1187975) (lf 1144013270459334708) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 9372062982216054931510) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 138001460625470) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 882806687403638840) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 139653278580836) (lf 11879702701) (lf 11879702701)) (node (lf 5704818709) (lf 7969786150348663422988) (lf 5704818709) (lf 5704818709)) (lf 2056315)) (node (node (lf 12416393365) (lf 1135030259721961500) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813337) (lf 124803965648908) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402715) (lf 7305766415188206534670) (lf 8389402715) (lf 8389402715)) (lf 3309861)) (node (node (lf 15033704592) (lf 9150404811357684154414) (lf 15033704592) (lf 15033704592)) (node (lf 34638576082975) (lf 1022424877887946778) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892455) (lf 7010609507207108591638) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 1006739467) (lf 13691314252) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 9298140900131284402234) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 5460875833932270125068) (lf 44535388872717) (lf 44535388872717)) (lf 16040927409)) (node (node (lf 12013707411) (lf 1008900880973791260) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8265123241897275113548) (lf 12282388627) (lf 12282388627)) (node (lf 14564384979) (lf 5682263785514463297550) (lf 14564384979) (lf 14564384979)) (lf 2089087)) (node (node (lf 119859250946186) (lf 1135007169977434142) (lf 119859250946186) (lf 119859250946186)) (node (lf 1116994424628641944) (lf 1022420479036063758) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389304349) (lf 6789122476433113088020) (lf 8389304349) (lf 8389304349)) (lf 3473717)) (node (node (lf 99517413531813) (lf 8043699246124900122670) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796011694) (lf 1130512368859136032) (lf 139650796011694) (lf 139650796011694)) (node (lf 15638257893) (lf 7010555466210603302938) (lf 15638257893) (lf 15638257893)) (lf 3391859)))) (node (node (node (node (lf 1597579) (lf 98965106622492) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1022425978204897318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 792721500716531744) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 17046757502) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 138552290541646) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 666609716033650700) (lf 16040714383) (lf 16040714383)) (lf 1728691)) (node (node (lf 954862087049461892) (lf 14630469660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 846777897163571348) (lf 9372081013107238862932) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 136903762043093) (lf 6789095451536813932558) (lf 136903762043093) (lf 136903762043093)) (lf 3244301)) (node (node (lf 4093878293) (lf 1008918473160097822) (lf 4093878293) (lf 4093878293)) (node (lf 9224218816401005428890) (lf 1022424877485293588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794713) (lf 7969849205141493235732) (lf 794713) (lf 794713)) (lf 3260743))) (node (node (node (lf 581639) (lf 136348502523934) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 123157516910646) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 138001057972280) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 828752496758816804) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 1008922873824018516) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7010555477762724118670) (lf 123159932829786) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 6493974566855176880140) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 5972893719) (lf 1008922871206674460) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091751) (lf 1130488178260787212) (lf 105015777091751) (lf 105015777091751)) (node (lf 9150593986187843240088) (lf 7305649321597894688782) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3293463)) (node (node (lf 18144022470673) (lf 117659287601196) (lf 18144022470673) (lf 18144022470673)) (node (lf 139100906021037) (lf 137998776270870) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 7305631311597431685142) (lf 1859747) (lf 1859747)) (lf 3211609))) (node (node (node (lf 1187973) (lf 963870384875814966) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 116560715481146) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1022435875822960708) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 7969849227131725791292) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 1144039658738401380) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 139654620758136) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 7305739392490930634764) (lf 119311307415701) (lf 119311307415701)) (lf 1007675)) (node (node (lf 14564139161) (lf 1144052852273938460) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750265880) (lf 1044959917515800588) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6107602973) (lf 5903633724897170210836) (lf 6107602973) (lf 6107602973)) (lf 3375405)) (node (node (lf 11208532131) (lf 9150422825756193669166) (lf 11208532131) (lf 11208532131)) (node (lf 69823216672815) (lf 1022435873004388378) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563297027211302) (lf 7969849206241004863510) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408231))) (node (node (node (lf 10403029131) (lf 14362402902) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 9372080998813587701818) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 6789041407241773760524) (lf 130305886822541) (lf 130305886822541)) (lf 130857723297968)) (node (node (lf 14161207443) (lf 918833285130780700) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 8486511192379956658252) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 7010429358823966933006) (lf 119311441649815) (lf 119311441649815)) (lf 8523849849)) (node (node (lf 33537319477275) (lf 1116994970222805022) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 1130512367651176462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603739) (lf 720657309608706068) (lf 17114603739) (lf 17114603739)) (lf 3178809)) (node (node (lf 8412526037914533249156) (lf 9298276001523035996206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 1130522264463933472) (lf 13624713411) (lf 13624713411)) (node (lf 16712016101) (lf 7010609509406131847194) (lf 16712016101) (lf 16712016101)) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 9150404814656219037748) (lf 56628540153895) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 1130506871569350692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150634525732254580904) (lf 7969849208440028119066) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 15301640197) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 123158993305676) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 7969633027961332547596) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 958547)) (node (node (lf 46732801187861) (lf 12214255644) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 9150548944137946316878) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 5903633721598635327502) (lf 53332287348821) (lf 53332287348821)) (lf 211114689232992)) (node (node (lf 33537051025421) (lf 14227767326) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559979) (lf 1044959917650018318) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114554583) (lf 7969786154746709934100) (lf 17114554583) (lf 17114554583)) (lf 3391803))) (node (node (node (lf 106501) (lf 116557292929052) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 9371972909123995729972) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 1022420481317765168) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 7969822190140798730272) (lf 1859787) (lf 1859787))) (node (node (lf 918828891648401540) (lf 1035940073541779532) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155307) (lf 125358553464916) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632502292496) (lf 6936651388628737638412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8389566517)) (node (node (lf 84023517438318590189256710) (lf 16912449564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 9298167939321234718810) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 693632413309550606) (lf 136903762043081) (lf 136903762043081)) (lf 3326223)) (node (node (lf 18144022421519) (lf 1008926169741606942) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 1044959918052671508) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510288977) (lf 7010456384819777716246) (lf 6510288977) (lf 6510288977)) (lf 3211601))) (node (node (node (lf 204817) (lf 981879285827190828) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 8043699250522946633782) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1022425979681292348) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 7010609516003201613862) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 1117010364392734806) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 125359358771296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043744303020015894674) (lf 720652911562194956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66527500640313)) (node (node (lf 5972959257) (lf 981902372551442460) (lf 5972959257) (lf 5972959257)) (node (lf 855785096552530086) (lf 1022413881831981068) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765696388194831515674) (lf 6936804512115580141582) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244321)) (node (node (lf 10625756950164884652056) (lf 139649520484396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 138551150198956) (lf 1022407285701640218) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 7305658333195195957270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835))) (node (node (node (lf 1384593) (lf 1135007170716205110) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 136351925076026) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 1022435875957178438) (lf 13893198019) (lf 13893198019)) (lf 1958063)) (node (node (lf 792721505079378060) (lf 1144050653854679160) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959873587) (lf 7896161338824648720460) (lf 3959873587) (lf 3959873587)) (node (lf 118761551593620) (lf 8560136003903971360780) (lf 118761551593620) (lf 118761551593620)) (lf 2072701)) (node (node (lf 50031738724379) (lf 918829986595848222) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297257) (lf 1022405085873045518) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389402709) (lf 6125012668180596998164) (lf 8389402709) (lf 8389402709)) (lf 3522863)) (node (node (lf 8338730055520019054755) (lf 117659421818926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 1022418281220735008) (lf 140200551866551) (lf 140200551866551)) (node (lf 8781695141208057757862) (lf 6936696432321592819738) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 116560312827956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289283) (lf 124805576261668) (lf 117111747289283) (lf 117111747289283)) (node (lf 811051) (lf 7010501426313609642016) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 15436144742) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 138552156323916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028331806735) (lf 6051198665889813790732) (lf 61028331806735) (lf 61028331806735)) (lf 679987)) (node (node (lf 83418980840616371656237060) (lf 1116994970222805020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996995733) (lf 8265123246295321624660) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048137830297584173128) (lf 6936651389728249266190) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3178761)) (node (node (lf 33537319477269) (lf 15301640222) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399583387) (lf 1022405086275698708) (lf 103916399583387) (lf 103916399583387)) (node (lf 123159933796558) (lf 828743700665794580) (lf 123159933796558) (lf 123159933796558)) (lf 3522875))) (node (node (node (lf 1155205) (lf 126452897726492) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 9150422830154240180278) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 1022435874480783408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 8560136014899087638560) (lf 1663147) (lf 1663147))) (node (node (lf 81604190059559036492267526) (lf 954876379760590926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 139652204838996) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 7969669056758351577100) (lf 5839167571) (lf 5839167571)) (lf 8121147447)) (node (node (lf 7896026202252887867526) (lf 1008918473160097820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 9372081032898448162936) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493337) (lf 6936696425724523053070) (lf 123709622493337) (lf 123709622493337)) (lf 3277077)) (node (node (lf 34636696870935) (lf 1135030259721961502) (lf 34636696870935) (lf 34636696870935)) (node (lf 33538661785629) (lf 1022420479572934678) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272225) (lf 7969687076654419230742) (lf 15101272225) (lf 15101272225)) (lf 3342673))) (node (node (node (lf 598041) (lf 12080701492) (lf 598041) (lf 598041)) (node (lf 11745468587) (lf 9371954895824997842998) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 1044959920737026108) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 846777890384609336) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 1117012563415990362) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842879504) (lf 139653010145376) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7852466261) (lf 6789194529629104635916) (lf 7852466261) (lf 7852466261)) (lf 16711876792)) (node (node (lf 12416393367) (lf 1135026961187029020) (lf 12416393367) (lf 12416393367)) (node (lf 855784546461073558) (lf 1022424876948422668) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1126020317460381850) (lf 7010609502809062080526) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178789)) (node (node (lf 10805772432) (lf 6863008546213539004462) (lf 10805772432) (lf 10805772432)) (node (lf 34638576148527) (lf 1022420479841370138) (lf 34638576148527) (lf 34638576148527)) (node (lf 1062977070778040516) (lf 7010591492808599076886) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3539291))) (node (node (node (lf 1646761) (lf 1135009369739460666) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 9298122885732774887482) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 138003205521488) (lf 14698504331) (lf 14698504331)) (lf 17114718415)) (node (node (lf 1812127763) (lf 139646432690204) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8486457149184428113996) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 7969885229540465754124) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 139105000063164)) (node (node (lf 102264984453258) (lf 12080021534) (lf 102264984453258) (lf 102264984453258)) (node (lf 833265998702641304) (lf 828740403405979662) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402653) (lf 693635711844433940) (lf 8389402653) (lf 8389402653)) (lf 3309873)) (node (node (lf 99517413499043) (lf 138550143057966) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196298414) (lf 1130507970812559392) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273498697) (lf 720660608143589402) (lf 57731273498697) (lf 57731273498697)) (lf 3539307)))) (node (node (node (node (lf 1597575) (lf 3309953) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 125356405981236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 1022421580158320678) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941731) (lf 6789194540624220913696) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 17046683653) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 119860592590926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197967) (lf 7010429357724455305228) (lf 13893197967) (lf 13893197967)) (lf 2056371)) (node (node (lf 810731505810817156) (lf 13825064988) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 9298167936022699835476) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 675618014800035854) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3293449)) (node (node (lf 4093911069) (lf 17046683678) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029098) (lf 1022420479438716948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652608213198) (lf 846758099175309332) (lf 139652608213198) (lf 139652608213198)) (lf 3547567))) (node (node (node (lf 122887) (lf 1105950) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 116560447045686) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1022424879901212728) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 7969849211738563002400) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387275) (lf 1135020364855738446) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 136353804124246) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698586323) (lf 6936669403027247153164) (lf 14698586323) (lf 14698586323)) (lf 7986798679)) (node (node (lf 1677910037) (lf 1135019264605519900) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 1022398488668962828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930329) (lf 720654011073822734) (lf 136904298930329) (lf 136904298930329)) (lf 3211543)) (node (node (lf 10551816850382935736334) (lf 98967589650476) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11658900734477227950108) (lf 1022425977131155478) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876195) (lf 6936696430122569564182) (lf 1876195) (lf 1876195)) (lf 3490135))) (node (node (node (lf 1253511) (lf 12214919222) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 9372080996614564446262) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 1044959920871243838) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 972878680488017976) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 1035951068658057312) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 6936804511016068513804) (lf 119311307530437) (lf 119311307530437)) (lf 1024123)) (node (node (lf 14563877013) (lf 1135033558256893980) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136309) (lf 137998105182220) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510305309) (lf 855761999895183374) (lf 6510305309) (lf 6510305309)) (lf 3162407)) (node (node (lf 123156108083344) (lf 9297978763947629002798) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705583) (lf 1022425977399590938) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 846759198686937110) (lf 57731273252903) (lf 57731273252903)) (lf 3424613))) (node (node (node (lf 1812045835) (lf 13825531982) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 9371927876426256826426) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 5682236762817187397644) (lf 5436448781) (lf 5436448781)) (lf 15906709681)) (node (node (lf 14161191059) (lf 11677319196) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 9150566957436944203852) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 5903624714399380570126) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 981886983751221386) (lf 1144014369366392862) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 1130506870092955662) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389238813) (lf 6936696429023057936404) (lf 8389238813) (lf 8389238813)) (lf 3408183)) (node (node (lf 125906229502117) (lf 8486421103894734667822) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196298414) (lf 124805307826208) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 136904835916005) (lf 6936804518712649908250) (lf 136904835916005) (lf 136904835916005)) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 1089564) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 8265060178308352278580) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 1130512369261789222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958115) (lf 6936804522011184791584) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 927853682484691020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 139651802185806) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 7969660049559096819724) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 137454121795762)) (node (node (lf 954862087250813060) (lf 15033171996) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 828761849185206420) (lf 8265123247394833252438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441764505) (lf 6936669404126758780942) (lf 119311441764505) (lf 119311441764505)) (lf 3162383)) (node (node (lf 4093878285) (lf 1135019264605519902) (lf 4093878285) (lf 4093878285)) (node (lf 9224227823600260169882) (lf 1022425976996937748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288929) (lf 972858889278717972) (lf 6510288929) (lf 6510288929)) (lf 3342663))) (node (node (node (lf 1171591) (lf 138547525812254) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 125356540198966) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1044959920468590648) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 7010609514903689986084) (lf 1941733) (lf 1941733))) (node (node (lf 7600842263877932630150) (lf 1035944471588290644) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 6789122472035066576908) (lf 14430134467) (lf 14430134467)) (lf 66528305946681)) (node (node (lf 2214797333) (lf 1026937269984591900) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091735) (lf 1022405085738827788) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150562459341049888920) (lf 6936723447322287325198) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3408159)) (node (node (lf 53328528793629) (lf 119858310889516) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971885) (lf 1022435872735952918) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 720658409120333846) (lf 1876069) (lf 1876069)) (lf 3227993))) (node (node (node (lf 1253509) (lf 981884783385329718) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 119859250413626) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 1130522266879852612) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 7969876248729490063420) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 1117019160485757030) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 139654889193596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551708356) (lf 828739302619283468) (lf 118761551708356) (lf 118761551708356)) (lf 2072827)) (node (node (lf 7969822190145161576596) (lf 11543085086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511308765289616048152) (lf 1022398488803180558) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389353549) (lf 6789077440436839301140) (lf 8389353549) (lf 8389353549)) (lf 3440941)) (node (node (lf 11476967587) (lf 9297996778346138517550) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672799) (lf 1044959918455324698) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777095) (lf 882787995705966614) (lf 131407277777095) (lf 131407277777095)) (lf 3424615))) (node (node (node (lf 11476770955) (lf 14630821978) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 113263388508236) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049668) (lf 6936615359831718608908) (lf 129756131049668) (lf 129756131049668)) (lf 15973843120)) (node (node (lf 12013756563) (lf 954862082686615580) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 9298167931624653324364) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134423) (lf 7231790287708884205582) (lf 14430134423) (lf 14430134423)) (lf 8523849825)) (node (node (lf 2214830107) (lf 1135009369000722462) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665754) (lf 124804099866638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101255887) (lf 7969714097152671875092) (lf 15101255887) (lf 15101255887)) (lf 3227961)) (node (node (lf 8412526040113556504708) (lf 9372062977818008420398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 1044959918857977888) (lf 14161584323) (lf 14161584323)) (node (lf 15638241449) (lf 7305757414586021543962) (lf 15638241449) (lf 15638241449)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p26774 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b0a437c6b30daa18ac31086e5007e010c022886f11c228fc24f8655116f1bdc7ac88b691a318ac03880e3090a234276fc7a713d7200c38d48d1955a156454748678dc61b944338b2714ea23444f54ad181be01c2433cacd1eb617e437286210c561a5c36a82050b6617ac364886714d227ae7ad88890c0a2a9c364869715a227ac1e983d71cfa05441a48a429cfb01c416c89ee95a322247ad860515a2080c16485f90dc61b8436a862b0c420f3415585910a5213e403880df093e2a744f78ad70cb609343588ede95a3181455386c90dc61b843728a3f13d61644294807105b20fca553c15b14c703940384a3f8d2e0f341e98347148527ae62a85ad17dd219e020803f0086011443788e10696127c32a86b110ce22dc1e986f7101a1fcc3f08f33119214742a888c09387225403842058c420814445c5fd0cf1081644486211eda081412186050cf5222631088878c0619e2102cf55147e3dc456986e51ed22a9c36585f9189a312c22385a705921b8c37086d50dca222456a8abf14c6222c4438f6715a2031416e80e505b2195435889c317d627ac125814707ae39f476f81cd040a3ca27b4cf6905ba298c1d589c29edb3db43674f718c4219fa7aacf710bfa3d527b8c6cb02ba1b327aac6e115a63dc40ac815d0b623d527b8c6cf0a6e1b847aacad50dfe2b1a51fca3f0d9e3d547b6cad3154f1b8c7b686ff158e2afc296855b154d3db63708ad4947f3d5437086211eb6091c30185f91eda19fc51f8ad49edf082460c4a3f85921b54372888914c62b447b386550d620b6416e89eb078609341eb83651dbe082451f4f6d8dca3db260cc6e10dca0fbc60c4f6d86da0f1260cc21b18313dae73687769ed322247b3c88d00e13d9628c871580a61c543e04f5f9ebe1c4a7b1c447028e16a428c84ab1ec31efc7afc7fd0f513d7616e80709eb7188433c4ead8c5a18847568071007e0b1a7aac6930c421b942fe8f550cf6174413d83c29eb3203479f8f3282eb0574038417382ea00640b94f5785020f1a7aac6930bfa1b3418985d09ea7092c1d583809ea30b547a7c66705851e3e1c0878f0a8d3d3625e840308593d2e79b854f0c621314261825504a200927a4c40307f6137a7a3c2f905ee3bc277fc6e10ce23bfa3c7c78f0f2e1f3a7a2c6e10cd21bea79ac6bb1e691bb637186ec9e871b7c37647a38fa61e8a7a0c7970f1d3cfe3f987e09e7b1b7417383d106f93cee77686309dcb16d47724f3984260b0279bc6270d32153a79ac123066d3cce21385d89e6305fc0c88d6c9e5f090c1bb4f2d88be11fa795c45500e13bce23184b70a9d39a63728e67073a39a417b82f91de53ca63a48f278e2a014a733c6e50c5e097412f8e669e4b1d1c791c7fd0efd1f0e3e187838fa21e0a790c4b309e13c7e32186789e3b199c33f47ed8fda184a78dc6451e3311a47814f178cce0afa78ac4c300493c4e32284849e23096431847b3883211fa235c46b0f653c3e34e84e09e1b1b9412f816d07393c2e034806d03a13c263328eb08a7b03e409945398a7201b429e4f07897212ec0124f05848a0b7a781c6650c6111ae3ff880a88cf11ac23380248bbb16d42ee4f0188be3baa77fc3e90df53bf61f586fa9df708ec11a85d08fd316e42de82168e1b1c343f486128f9b08dc15582de8e131c243e64ef98a5e01c277bc8050f8d3bce2378ef29deb022c0b58ef388da0092778c46508c20092777c02102e11016045840502020092773cee710153bb62dd85bd00493bae3288eb09dd3096416147678152127a385c70b0ecd3b9e3ff87de86e70dcc3094ee5884e1772771c7e10fe61ed276fc6f71dbe0a8a73ec6db049a0f5c0b38e7d0ded3b8612682e7070537d606180c10106037406f8e1b1b9606846fa47658fe61d9276fc7650fe62032336c043042a19b47434edd805e3b2c08b4edb86ba014c3c087158fe21c5276cc3fb085d3b5e019823503ba07f276ac33f06dd3b4e07281d8813f00bc140809e9da31cac767c8030e893b3606781c29d9703dc07a869e9d930bac1cb4ec78cce029c04f86430102096c3184ec585d20d22761c03105d20bd408b4ec189ea1a7a75fc03102aa01c275ec1dd03f53aee022840108be10b275cc043049e094410b4eb78b6e16ec20e4eb597e610ec5fb4495892a10042164eb3889a11fa758c6e504a618c2757c15d08ae3ab274ec0431d393ab6021823900e13aae07981169d5308bc1ac4ea782de05c41ca8ea58a9a18c2751c0f302aa045a750c24f0ca23a7e23186309d3b086401184309d3705640e74e99808a11440384e97896e05c274ac5b91d271b8434f4e9186420dba747c38902dd3a3607081ce9d1700bc04f475190061d42743c2351d0d3a260ac81d69d0f010c0ee82188f0f0aac021823704351cfe3c388050e7d3a161ea80ad03693a0e36c86b507be1bda740c7f70ffe1e22735c0650a751e1640387848c7b18f47354e7f83ee0a4273ece6f0701171e2d986a90c72171a73dc2eb064139e62db85ce9cef1b8c231854e8de71b7c32686f29ceb114c3654e7382d20e0a738c1f70b6e10642e94e6f901239b640287869cd7024413647eb85ca0df22e3c1e90b8d0dce40287ea86e30dcc03583709cd3153c34e839c9ccf153c26184c5004907562dc866d042617a20e9c1d300ca0752732c4010869124622c84270921) (q (ReplayFast.packedGroup 6 0x2b443d287ab17de20043f8871f102a1c1c39a807902e62f1239ac03701620f8405946d58bb21b8436a862b0c421b945b1807101c60b6454c852d16822fe4371862b090a11dc540855b150917665fc86e30dc218ac31085990dfe169c54f8bfd0b22217c27c87668397123c1028f5b0fc2216c310867f0c0a16cc444873503961d2437186e10bb22e045b181a703462ef45ed84fb01f204b23a4c5f90c0a17ac37086d50c5618843728985132e264437f898d0a6e01c406f82d917022df446841cb911208147ad87e10c4219fc42d87350c0a1b8c37081cb0bb3037c5ab80708397035c2d68889040a16cc7ad87e10d4a188433f885b091e1cd45b981450c6a17e42f586bd14b6072c3a387490e961ff43f887d10efe1eac40b84a90e0e014421d844106ba170c35a87d5100e1f6c4c886550bb1296e2d68889040a3d6c3f0885b0e6a18145b18071111208142d98f5b0fc2188433f885b091e1cd436485f90bd61b8c37086d50c561b9403282dd05b20f1c54c85230a5a296c0108431093e165a52dc6970dca04b408c831d10ce2ec40d38b768e6b123c4448f5b0c0a188433f82050fc2216c53185f90bd616fc2d986e10daa18ac37286cf14b61cd406f82d90b622a6252dc5ad0b5631ba39ac07106d20db40a781351d7e1af45c68c6f17462ef40758bf501922e0452d8c0918aa06a439a81c698131b8437282af07dd296e372818f078a312a39ac0390dca1d0c3a588010fa21cd440b8127024a1c1c27683d318ca126c52d4bf5829e2ef401c8369026a2fd462a81a903961d0c4008735024e049427484ed065e319474e8c22971b01c41b6814f026a3afc37186e501ae2fd425387ab0fe21d240e683c502e630240c7817d1719129e25484a7088e10ec220847118d2317c1fd841c9813035c6268bb11886111c0d484a903961eac3f8874897eb1b843728ad08e271ff438980528e9b1ebc0e287950e992ee62548b859ebe014a5b9c5f90c0a17ac3648c3d0b5a2d8c03880df05b21b8c37086d50c5618843728a990a5a2dcc562855b155d2dce5b986e10dca2df41f98c3496fb06ac5b6c96507ae25e254cc9e915322b3c5648a6107ae23425b1c6e30dc22d5e29485370b212d4e37186e10b212cd61558216891f22247ad86050fc2188433f820510b6123c24585f90866298c37186e109f216c42c94ad187e60fc416c836900e1298e553885d0d9d217e553852915a22da2247c48f10bd218e3dd87bf90021cd2247c8891eb61814310867f040a1f8442d848f14c61b3c42e86950dca1af42748503029e01c406282dd01c6037c4318c6f17f22d5c21e81470b56145c3df87fd0e8e2cd40c983c718952cd64448f5b0c0a188433f82050fc2216c42e81cd17f1218e21d848d170a2da459a85a7028e145c3df87fd0f52218a531c6050dc62a9c42f85230a52147403880df14c612345b485ad1811298e3718c1917f113be29b8070891f122c1028f5b0fc2216c310867f0bf218142f585b311121b8c3158c6514c614145538bf50b5a2d8c771853700e2038c06f8b5316fa123c242847715062a2c54284b309dd2d8e291851d1811298e63282051eb61f8442d86210cfe181444486950d7a1b3c63485a7088e21745fa80d7028e217c27485030a2e053c3df80710ffa038c3d48b5310c711dc255485f89161b8c370859690bb0564531485b8c421a9431a85f90bd616cc34a862b008200fc022849f10b61b242818877111e195c43e842718ca31a435b8f330fb6201c3ea85c3081211cc266847f09be2282196c6570d723ccc3ee832d0feb20143fa869090b718ac01f8621008a127c02180410dc61b8434b86cf0696216c42e8bbd16c62ee4246887690bb18ac01f8621008a127c43b885d008600fc42f832b184612345b6485f987a12345b9485d808a010c61c832b183d216e282886910be218c42d86551d9e148c42e84b3084e13ba7b4c48d10b522c624684ed1161219e43389b9074e26da433c3ab0762282239cc1c510ce1ce2401c7bd0e57200c3954f6788162a1a7acc4430a313d564f587109e531d1c0e64e7d8aaa39f2771c6e30dc21632767c8610dfe21a2756cb0f0ae22bd273ec55f0ab62baa60cc5a518132af4603c55b15491f8631087e10cfd2e6e5cd8c0715fe156458b4c078aa2154c5794b9b964e2be42b28b1093870544095471b9d9e1c6a3bcc7ff0ef1232637283c68fef1ffc3fb8690916f1ff43df486f90021c7a433c7fd0e8d1f867ad85f90c0a17ac10288890dca219c367886f116e015c032836d02aa053c1b488c90fc20b5460c8ad713de082452147e18dca23242df82df04021f8456b48c994d20f4c52147e18dca0f0c4e182af0b661b5434a862b0c42232446887e11571270e6048b9b18860c0c50d48c98d621954464850291a31ac432a849f1193109437b8ee70bb11f8635886550dee20343f987e11e662a7245bc6050bf21b3c43785eb0b661b5434a862b0c42234416c8ead00e23a641e682af00822384281849f0caa1ac445b88c891a318142fc86cf10de1b94468836514d2225473e8ad714860f5c7b748d191a2270a51fcf3f0f1523462df86e505ba080453486e50786271450d83a303d2301a437c6e115bd13be35b84ef1dc61762433c6e115be3d6c36485f90c0a17ac10285b311121b8c43385370a4614b455c886f11a2) (ReplayFast.packedGroup 6 0x118c3d94f75896e137a7b9c1e103f13dc61fd842c9edf12d426f4f6d847608527b1cecb0616045a3cac40d0f2a014a7afc08301753d6e078812a8fc703e43dbc14f02551e8e121836e8927117425987dd0fc63bdc3d187b70a8e124c0d684f29eab1c5c3ad820a9ea7055408b4f5184b20e5a7a5c08301853cce76581169dfb1c5c3b782d09dc307dc18d4419883212d428d84de8f6719243d94edd810602f276ac649083239e2248c4a10921191e3238f429d8f19347a14e9d81f204aa747c7170ede0b4a740c0df018139ce1fd84308ee31aa43b8432d8b6a0cb2611c03d1d392cd63718f4a8f1f1b743c74889807e3a0242ec1531db9216e0178ec6900b035c7b148018d6e3cca3ffc6dd1ce5124632b84908ffb1b8c61147fb8dc222223fcc6e11df91e8637287a08fe7063c42d47eb8dba1faa3f8c04316691fbe121885c8fdb1b747a947d3829e3b523e8c3cf1dc11e7603e8e8e87031b741c045c38b66170a084c029021107b601581ec83d700ac0f5440d805a103204bc027012d024e0138092812b009c04a4099804e0262094c0390251049e01c8126824b00e4092410d80520432057c037015d02ce01b80b2816300dc05840b5806e02d2106c03b0419083e01d820e841700ec105410f8052043a108c03b0421042e014810a885300f421447998fe21e623a9c7f10ea51c963f887248f2f1fc43ce472d8ffa1cb23bdc7970ef51ede3e987b68e831f4c3a0479b8fe61fb23b9c7ff0ee51e563ca879a8f8b1e543e247af8f2a1eba3cfc7950f3d1e463e887908edf1f443b7475b8fa21d6a3aac7d10ea91e4e40087928eaf20043ab46918ff61a4238cc7f90d21184e3f7861280a71c6402947178e2e014a388c71100a51c3e38780528f8f202440287c70a8d0df636e837c87071b741c1437f8dba0dfa37bc6d90ded151e36d85468b8b16cc2e24401808a1002637c03f18dd31563228c54938701044e1471f8dc21c7a36ac5b90da93d363218a9896ef190c5bb41cb8dbe072a79bc0451e993bee1278f508cdb08d4336409f81c6027a779c5b71df53b660228ed88a7b010429e4ec98dca3b2224ac04509293af611a8ebc9d4700c47514eab80623aaa10ac0430429085e02182168433010c10c421d80860872218c045086110d60228434885f0114217442d808a10b2219c045086539960228e648df71b8437d421b8086086a0fdc03303f50e7e372839e8a9f1b8c2a746f18dbe1bc2052c02f0149028601780a083cf16f40f344078b76101a08ec031023904660188118822f00c408b40bf807e02fa061c03f018517a62dc85e8825b0104096412f808204ba099c041026504c60208130818300fc06040bb807e02ea05ec03f0179028e01780a2814f00bc053411b8062046a095c0410255047e018811e8ba316dc2e845e78b72179a2f2c5b90bc9178e2dc85e283f300cc0fc4201806608020fec03303f907fe01981fe883b00d420e441b806a106a210c0350841107e01a841e884700d421143978dca0e5a1ccc6e507310e6e372839a873b1b941ce45d38b6e174a377c6df0ddd31a636b8c689dc71b8c77945cf8c7e173a767c6e31e6d1fa602187e89d6f00d475b4e9d81b210ec5dc4e8181760214730c0870c6137ae21885bb08061a7a25fc62904be097434f84bf098200926ddcdbb1c56169c7164dbb8b5a16ac7304d338c52189c0468eec880310042174c6f810e02f25abc03f00860b02109c5b904262d5a634c6db0dba29d2632c63903d209a262fc5330d9d315616e8a9886cf0da41b34c4d8a3a1b3a625c4ef0b61310e0ad81d889df14d42774bdb97b624dc579855d15f130f60a8814f0d9d30e62948502986b1b2c366815d06dd308e25b869e86cf0d9c0384ad795ae109c55c4c1f8c0a0d9c3664c199986066c6bc4c099c6634c42468e3497fb0104021834e97f334cc6dd81ad1bd52fd6009801502e12f6e5ed85730ac22c425edc9450ab2253a5dec995159a06fc4934bb18a621b2a5d1c665110d176e2da86590d7208242ed4b8d82823b6a5c0c4f70d9d1dc62d987d50ee2171418285eb06a21b325bec5b916ad1d863f9876096ef00bc01a848896e706045e14b698b5e075a5b1c03100662e5c602830118651fae12687ea96af17e436a4ad184e218c254cc6650cfd296e2fc88d18cc219ea444c3e70e3d207e449881f005e00d42bb848910e5217e42d8cc10302379a42dc179031a32da3ecc33d0d991f5e36e824d079e0df23bac3050fb21fcc3ba475f84d21f5c3ff875e902f189433f48158eca1e2a403ce810d211f8617487e08ec7201c3b147e186ca0c7a3efc1e918091f6e1108c248f573d5402947a185520abc1cf477f8cca19e23b3c2d507951d2e333825907ca0b1a3a4c05d00c20b7a38fc6630df51b5633085e48b9f16dc2e745d98fbe1ffc3d045cf8bfa173a253c7f30fb1072e0e5802f006a18ac24188930dc621fc2af8872891f14b42714205806e200438f80b08397072c2478f5b0c0a08143f0885b0bf217ac2df85b31112188433f8a630dc21b942ec84a701be01c43838bef0daa29ac567899707a214dc52283690d9d1c1e37086e5055e0fca36ac6e50daa14dc36783690e0e25e439ac3df14591c1e1ec83d312e51b5653083d91319129e44486210cfe298c2ec8bf90dc61b8437286bd16d2033436a86cf094e))) (q (q (ReplayFast.packedGroup 6 0xb0a854c3fb083d1e663cc87c0a14f08e410c50a583ba07e2851c0e31d1542862f48f6d0bc5427e2e982411cf142760ab8eaaa137038c24150998c86038424250978cc217e433c4fdb8b723f02341c6411fb51a0634186150d0120062da8800a12b06cc6975093829a04b2848c69d0a96399c1cf508f829e04c2846c54b1cd13ca63898f28a11710242e15089847a0b7a843c9eb0ed542161788396a10717d433086789ceb108c22a8e74a1031154211507f89721b2c83ec455083941ee2fb86d0a0f318fc2fe85d1062e1b4a83bc6e120eb0ba434f507384960df2838c1dd04293de634e90591ef20e72738c6511ce141be231846d083941b61758e7b0636055408c506b83ee192c1474ec586ca3b127d6c64b1f5941a62ed82090fca1dec19b5067a0c2054409689c309ee0d161a2869ea0cb181440f8070a0ab3b2c82a50638542082a7ffc431085a3aec7ff506181fa03ec34f4e3180f6036c74580a1205a02ec22f86731c61417e0a5812b1d861a7a82ec0dd039d416e30a862309051226244861b09011d3606b874d0945416617b825d0739415e08483590f061cc282ac1530231414e06b87a90946122c81650518eae082c827c29901751c3e01380d30e1d413630e862f090902660c68098a08f03b40bc810aa07f1154321904ea07b1b2481ac63f0c0d0b3638b876f059940ce03285409f8711442194e398c2a188c2424e318ca23f0a102c07904092fb617483468eab08ac015803902763c9a38ec14301d613b409445bf83b6011c024875b0f061d54107835b0bda07b2028c4d70d3d012e21b804b009e01442df8e3717da386c81980df01c638d46988cc30876110403a8e331c620fec71c841b099213746bc8c19208e11dc04a871d0e5a042c07480eb025a36e271cc4370b7e38dc5f68e1b206638d42248e39087638cc33b80e3090a13e475d5033a06a2fb470d8051006a38d421d84491c6638e41228e9897db40cc5f647199e7e1c62819d033207e16fc71b8051086e411c29f903d206940ce2df8e371c6a413427c9032a09f172420e504d8b7e38dc71a84411c62413428d8e73207e110471883fb059210dc2fa8f4d0839413671a84411c6240fc2df8e37209a14742fc8e72a09b16fc71b8051086e411c2a0504b81fe1a7a824c0eb0215411e2df84f91c6d41167658118a087137408c504182120024049503f9c72112471a50359c62110471a502f81e6046219dc33b0d3d2fb6719843b1c6901460288e370b7f111c71a442b80fa02820f2c08902e10146028843702a205740ab8db91c4235e481790351c6a10ec22084491c6638c471c8e73085617842ea8e1506560794297841f0b7e1734707830103b607b410787570e9d07960ae8e2102a236e48178e35088238c421d8e331ce6112471c85e11c2a0cac81a866b0baa10dc21581571af203ac02b805f00d6013c0288bed17de17e42fa8539083a132426b845f0c861a7c242863103ca01fc01280ff05de37a40fe81851c1e042c0ed87290eae083a81ec3fb1ce617dc20f503b80ea02c404a89eb0e4140e65658a8d0ad62b6a81bc6fd0e022b3281ad02f206638d2800c1092002049a819c437087611047198f711c6140be71a843b205d40c63818adea05f13e471940b380ea02ca816c07b01b602f2815c69b069540a611e81fca04f08fc0fd4f2b8abe158c497479f81ca3a22029c0351e55003679380530e761e7c094800d0851409650d89c5074629a2811c0cb01923872810c155062a0dda80fc0790161407606b80cd1a55360e014802d0056360a80dc15506414066268810a9ce71134739501783b607aa80ac27d03f5404e1d488faa02340441d183a511e140464dc83af1215403e15780df05bd40361d988f09d0b0cf41558f9c8e7f0f541268e850e7e0e027ebc6e51fad402e0ab811e9fd30bc47f4500985f20e72803c0e1014d40160a68130a007037406050018e561cda7ffc66b0c613ff603e81709ff7020c0b84ff981b6029a7fbc3e11feb197437b4ff3835a34c27f8c39f05f204ca7f7c2f106913f7617883e71fba3f7a7f6c39b0c4a1bea7f5c2f107ce0e627f4c3e51fcf09641cf44c78202131c00e81709fcb03e40964fe385c60cca7f0c3651fa13f7e1f386fa9fbb18941cf4fdb87761bba7ecc64f0ddd3f5e178869e9fab019408c45c583d21aa42e24fd38c220e0a7e8c2e906391fe633887f89f9f0bcc10b4fcd87aa09343ff4fcb86ca1b3a7e4c2e906ca0c6a7e3c24f05253f1612782c29f87093c318430583d20c127e0c4b50d3d3efe29686ca9f7b07dc1904fbb8cd217a27dcc38d0d3d119e23386308d231dec3484613815a1164152870b0c253ede25f839c9f6b01ec0124fb38cb63a0a7d8c14b02553ebe175839c9f5b07dc2e84fab85d60e627d4c1a1034a377279ac2e71e693e9e037806b0a853c8609186bb1e413e96173837e9f4705440984fa18c9207ea7cfc45f0b1d3e7611c821a9f37019c03581d09e7705b40b583951e753e6625a84e09f2f05641ba4f95881e137a7c9c16306fd3e46175831c9f1f0e240b94f8d829a04aa7c5c1f70c96174a7c4c0650a853e1e324841e9f0b0e241f84f8384a60e5a7c0c2eb0d3d2e1612c83f4894b2e142524f7f810a030a7bec2531d913dee12e8f7984be3c1a7bbc07f1d1513c634f83ff083511ae23584f08f67) (ReplayFast.packedGroup 6 0x405e1109016a22b00bc88a503b818e40ea81ec4572079404e1d190129e571554795500d87624032006c24100190eee1dd9188a217115489d50ff8c2e442a86ec17b21fd2fb61b28bec9003195c40050838c7e420a059c0c70165405611e9014a0470334811501d81b240723f8c2370fe11f4636e87d08ed3032c16890dd0ed13ab603d8eaca0e308d483851a582a640ba854c44d215102fe06d80be9ee311347b841cb8c32072a336c1dd0cd9468e2268ed89d7b00cc75e519384960f4c1be516387ce42127e3c2ef23251e6616a8fc682eb090c0ba451382aa4112287c59b0f31136e287804f0a25003622a9162800b136c34f4001801a0014000873b0251398601c813d0e250aee12d82bb1cc140660768143030a40628d0c6450cf9467e0718b16a33b037c7af519b802e107a821c1572085466630a8625051d24ee4a289491276159c4a7519781160224318409b813600928cac1572089464e1768024a323199422f86430c613dae0b58024866f0b9c19b8f6b06f91e6622084cd08e610363cc840c9f031b947c0518f8566463606f8888a317054c0e750338c823d0a162c06920650af6162862505794626764861d0ddd45d68ba847ea30f0eac4864f879f0e1212240c481090a1924854518585e23d428c0c5bb0b6e107a0dad1810369460e06e8edca3031d04407517f82a6046481780f70a9d45f600e8021098605bc2a7517b81c22c5e03e8e8a928b2c5c2a885570aaa2512587c949161e15d459351798c860914029847ea2ef45dc49e8571125d45de2bb857515d545d63288e8b09112c5e58b89550ab624f258bc5630aba2c5a824c137209145ce0a7833f025545c679387c10a2d45be31f85d0a28310b48a08430812b01d404a5169854245a204ac0c7012909de13b8630a2db01ac03381ce8e371c6c04a516b889e01c289cc0792271145636085188217042c4018514a2d3175c108504b8b5e074a14bc10120950a36146861d052d459e0ad8e7ca2cb007c10a82f50d3d458e2e68606a2c3006474547998f3214428afc15d06e9457622a841ea2b7114421850db82ba1b2422b853e8387436c0e1515981c202828abc0e11d1545561fd844d0835454e229853a8e7304e40d08739024d454625b854e8cdf163c2c8866f0df5453e2fe863f0cf54536227842ca2971cac3a281cca24303ac8904e9980f6036c050433986721a7a421c2411d312106421884100e1452612383768023004400a8070801f003c0098070a08327ac820514780ca01a42a084b50a854516830912c87fb0ff420e4795807a0fe43ca5143848e181a08dc11b06161a7a8a0c66b0bc9411e09f9046a27f0c54751513d80fe0204318513589f644d23e1c5190f860d7a89dc5cd0839429611a90a4a27312340585137a0c204b2883c029220d410e0799042a18b1914862513582a23f92756c0db1d1539f601780e100e12e6e1ff842095d339f45cd8ead0ace15ac5744e7d9cfa2e6a5edcbdb226744cc89a85750ae224b289ad133127615dc57451338ac6156c2af892a85670aa41598630a26303b41808108a25f099404b440188a21784200512d82a213ec096512b89fe03f40965129892e31ba893c0f91385449624d842c9cd701a473551238b221654234854e8f2f091c11f85d08853126c76e40058f2e3c9c0028428a2430644768c1c51da2042a88fc079015d1fce3f98c8b02fa3252880d101032605f459d511d851e0a5407180a0a23718a42db85bd2216028403380e303fa0a3a88cc4ed178102660678098a22f020c7765115984a42ba885c6292215444e1b290b6a2230104021902aa21f43cc6018c3306062e52886c0c916fd442e14a9029052528862eb8a20a21304dc0758124a1e31124630844118e11f6e87887db1821405e1819016a20f3c9c397810aa20b036c881c07b017544065e7817b169543fe06790fd80ee024a814c5b70b7a40a287dc14b01e2046287cc16714cd43de0a981d8a1eb0cac50250f3a1e62e5c17e8b90a1e70bfc1808c04a0370dc480d8374a1e308b41138c00a1df00b40158c0a889311242228c5aa1db43b40c7817d171543b65cb8179179d43ae06780d716a941063959040926724cc2f68930a1d300a40168b9c984b004c02a80a0862f0c5c85b40bf80f602fa609cc131862088c6124c138462089c60950bf889e42fa873c06700ca0dda872c06d00de0dda577c14d039d2bb65788aef0bda2bb2871c12710c61442870c0f30239437e75580572161248648a89190816248250bca0f142e102c50550d98296436286ec86f015d1c6e38d81c4a1b71d0c3df8124a1b303c408b50d78b6e16e4123860700da0dda85bc5b70b7a42da86acbcd178e0c045c545c18b822fc2869c03d00722eda868c5571545433e00c8116927f25042f6893ea19b115c30350c1a17a4302865c5b70b7a09040fe50c984820a42863d0c317e1431616e867e9d6f3b1c75b50c38b5a316a860cbf70b4e2fea85fc5b90b7613e421842cd853a0b3285ec5ab0b5a31b2858c03121610dfe4048e6d06fd42ee0c88195166d42e685c8b3f02fe064459d909d166d42e60ca818903362f0c84e8b8e974f05fc5d350b7847e07f285acbe717c20c045c750b385aa19ea611c48d18452e9e5ef8191032a2e9c5ae90b181e642be03e8eeca15b193c7a147158e2a1442855c6150c3a)) (q (ReplayFast.packedGroup 6 0xa924e6c35713991f5e17387d6a00303ac800437d849a0df27e9c61b0ddd3bde1fd841c8f9f39b477b87ce9f67191433390b29f4b199424f42cba10e0b2a233c66508cd3be609e90e2882f139427084171df11f4627084e50a5610723e7cfd30a8d0dfe0cf819719850cc67d286fd06fe2b0c3808acd07a61abc93383311e8218244088ab90afe4992198cfa50dfa0dfc933892706621f444e289ef0e13191433382d50cfd0dfe1bf86fd1f4a1c04566870907a61bd41bc8325124e0fc44ca87cf08c615e484c8ab9200a073c09181531baa06746b1437f8dfa3e943808acd07a61bd435782e706f20c9449383f1132a1f3c32184630af215ec23f8485153a3dc4816837f032e30223e7cfa50dfa249c0b18701159a1c2419292610c8a1f3c4f787d11e8220442bd8fb3153949867d286fd124e1c0456686af05ce27141d4857b06fe2a728e9c64308ae114c8e98f1ea07b091c81e525f881213927d2c7090de11e36127866705aa0afa384d033206e1bf481983a107a6497c2bd8fa524be1bf481986af0af62b0c1e9892702ce4984304cf4110221e3438484b30dee18242a34fa59f4a499e5618167124d497e37e90330d5e0b9c1d08a9d24be249a932d25b1539498e33382c08ddb190437652618afe2ae292fc37f1329182e30586f6a4bb199478f525b8cb61bda92cc0d90e2127e632e89f8a4af09bc13f863093f3196c4fc45e78cc2179a92acf3f0bb5494e6bc81971b2510463248ef1004a104423f4fe386ae3f8a928c571150d493e12982dea49b40dc567520988be4822925c167134d487e330921ea2fb0bac19080f320d90cc61d4917c839308243c487790661007e00f816e838f071c02381c8a493418409952419d320a4251fc7d1147e176a90fc63f243d184e1048612900f490455e47ff8476086a308c3d105ce1b7425881692486151c306c6110c1a201c3ff5247957a49162ad8acca4870f4417381690c1d49062ae891ea47f3af41a5515980fa456291ec91f247a15cc543523d9d8e48da904c665241242a423f437f8cb6058c1ec837f0ded36060f483af1b0148ee8dc834aa473465c0b747d58f0a1f5291bcacd0aea247a91ac3ad123d197e22e865e852718941494e798c7e39e2919c645052148c6322829285eb037405e42f385e60bd23e7c2d50f9d48be05291b50102153a4a9c92f0816254a916c77b0f7148ae0bc8d98a4531b8c25e90749b9700cc0188320825b052c0964d419c36372c0d38d40944b102c51245dd841217728fccecf23f2153a904d20923e13a8637186671d41489e3338f10812f01d40638096a34f199c8d3522582da05ac77646718dc219c4750522382c61cfa902d205073d48861c78630a43f17d433e51f9898613148fc8630a3e3190c8f8521d88be120a90dc1631bcd48660cc8cb0a42f094c8b1521587d23d42909c6690bc548462298422a41f190c906c4630909482e33383f4a4133ab424f5207a27a0292902c2530795480e7e3869e92a305a40b18950a4030d9436851ff873e0e6c17583ca8f3705ac2a58eed1fad197e32f879aa3fb010c02285e89dbf3b7c25141dd83ba085a38dc077019e05ec38d51fb9d9604728fcc25b04ae00922e1c6390b8547de25e869e85eb0bd4012417780fa05da8e0c41f09113f1666f847319b526b60b389ac8f9f093c8e08fc50cda0a3a386c2ed0e191f2633485e48c1f1b743e487cf0fee3d043078382a0a71c4c8294493884e124c400470d84a21c323c7c16908ba1e3a8fac01d004205ba8f9c3ff08aa106a8f8c45f09093a7e3218e9ea3df439c74d51ed80d6019416f51eb81c6028a592c509164947a612182dea3cf03e48b951e582aa40ba8f1c1831bc9478612982eb07720e727bec3b91ef9477e033806506e9477626a8d9c88fb11ec23e86309fcf0fa47f351dba27a02828ecd11d00fa0a528ebc0e3014d475630a91d38c4611fa8e8c24306e9473e229841ea39b17dc2f2518587ca4612777c01d1ddd472e0348c1980da073a339cc190322065464b42bd857e0af43398edca39303940e751c781023a2a8e2c08b00fa12128e1c29702e147061498e9905793f161498e991f893c56372839f0d3e0a5c0b68f149de73bcc10c51bf803a02f28dec2f722420e7a8ddc53f02a205741a651b99de6085a8dbc657084e124c2ee509f8ba6427c0fc51b580fa02928d9c2eb236603cc73d9027063946ce175906d03f601ac11f8119063946c6322867ea35f096476440859e96030c042839c825b03c409651ad88c6190c2214eeb88c63baa8d5d01b0635100e011840321411c360f781e68c7b448482c46378c6e16cc0f48249075e1c343ae863ca3533f7c3129162a10b094c84251a7849e1914318519388a210b2784c64508d23c220dac65d015a06d437b518985e20e72890c01b003e05c2666c091075e3332839c2e5074a3e4a832c2e5074641ca309c65f0c251f0e0a487c29f6f180c83240018072000279dc6e51f6d110e3728f3a881b110c2064ed1827e3b4283fc13922411e5685f869e8217050c085443988721e5208dc1550235135e26b907ea0af050482b44bf8dca12fa6f5c0451bd537d601f8df48e7303bc39c5169844e45a28b2c7e922c9446e30b911aa0bf03c482f50698d7241a28bec2e72325428633490a0a26305048985139819a44e289dc46d22f9) (ReplayFast.packedGroup 6 0x1fa4960834687630ec43ef52c98bd64b12963c1bf12514b1630f86170cf14b0e34d85b90b7a0d243f8902a8b8317045f052c18c52185c14882d507e54afe0f489c6a57b08ec3f452918b7216ec94852bb88a6460295cc69b055e0ab41a352b78b6e16f413d92b5847a07ea959c6270d3216dc30b85bb08a6121427084208f572fc45a78bd5019e04fc3d552b1835606945c38bdf222f03e488b52af970e315c14f8c30a55b16e42dd848b015a109c21a8b7aa06340c45674b1b92b628ac0838b1a9453041c50e4a279456289c2f68a28a49b1874312867aa06f40c49268acaa06340c456d86ff15b940c681b9030962348f4552445b88b6117453f493b81ca47a23e5c7cb128a24ec2b48b10a4f71bfc5615267955a1bfc5525265a4ca49ea902c807123243468688aa4900f499c4034399a40a0e62955c4b51fad176628e86ca892312442ec8800a3fb180c30280709e6b1994022803f1e693b6633491fc9a0317e42f148438066210a67fcd011db233fa954c2b3111106d61f081b490f321e443d8070a54f0284053864522793ec60788fb0a2d701148b54f3588be127a151c6590545182e1e88f348c131bfc5654383896618243e783831012182a952c6b30ded4a8e09183369dcb1adc77252038dc6189c23792028d631ac437b52a19d9e1b8c2a7846d08de0bcc34f41c98d72072240ac5b90b6e181a3ebc5870a810a8e1e787d704122054151529f848207ea94ec2f704ba0e7a94dd13d013d35866b081a719f54a666a78e29034e3752804c31b0472406a7decd47034e3732772c6571dc93b8608e90e1201139c61dc91e105d63ef47708e7123c94a5e03e802494fb0ee453e51f78dc647da94ac03300620c7a949c26b1489372e18d8513064129f61758dcb14f9397e6cc84d51cbd29be69c81b31b812936526855914dd197e36e865e9f9b198c78f47cb8ade24ea347c4b302d2151a32fc16908ba197c3c587cb1f9a1a3c2a34a7d94fa4782948c451085d1e663228798a51f190c946c46308fd4a2e13990a2a51329ac77ac3ad125129f677a8f7c94af29f42ac8a56945b0f5c1ee8a2c84db1bf44ca426984da034413452878aca15a449b52838a1a48f24edc65b0cba276a792c145039a3c941ac49dd8cce0b5493549d593aa0f4c4ee4af1a506250c2bb8af08cbf093432f52858c1e151a8ccc645233219fa249c6b709254a0e2b8857512694a063338e9e9deb0e5422191d903de3bd293fc6770c6149f63219226a4f72ab448c85631545499693285750ab6247293cc52d0d9d49de851867ea4eb17f434052738cc6222a938c44f086149be041816e911718fc44552418a3a163a355c2e30d561fd28c6c075015d44ce13d90a4a117037c8c6866501813bee830812a9b93114c01a803f01be05d2476c281233d1f760a98eaa8eeb32fc0cd8d748ec702948da825f07391d7600c865380ca045a31dc20915b109ae1358373a0662b7a135c929211623b435e861114d61dd44e383b50c761b5c3738dc90c4a194c30f86650cce198454f89f115b209242da82091c7209ac34085eb0bb61f741b9857508ba2abc56284b71f0109ae04782490592467c13591ff0eba0f343b182a29b93190c372889d1e3e19fc77d82d92266189c42d8dc8a267190c33f82d91e3e091491385b90b6e181c03692689df7091432182df01c637262b1848508c62b12476c6430eea184453583251efa23b433f82d507e923b6192861114d6482c7be4775a2661b9c3ba83cb11da0c9435e83710c2229ac2b185770aea2b145488aaf0af2118c2bd8ee315763c4c4cb902d071214f414081231df637246e78d0d053e27c23baca1d076623b419286bd06e21844535877522671c0c5674775913a22641928563158a39a42bc8abb132e14f40918dcc8c231af419283790ab20b9c1988aaf125240cc56f86a1075a18441b888ed143a0f1492089c7226617ac2b185770eea2b1454887b315a9490649483ad24de199c6199240a4df0de419283ef13e20f3c7254611866240cc56f89290ab22abc30885eb22663eb456a85ed24dd44ce49485630aee2b145488ee308c6190c242919f0d0118462ac8331155e40cc56f89290d4244cc4e38611211715dc54846118c76190c308878b094e158c56287b308c62b54845847ea2670cc48198adf12520eb438489f1079e44cc937cad90b721984920c6450ac615dc5628a911d3e19fc139904c8c230ea430850dd8cce093c16a92408f571eac86e5241a4820b02935c6430cfd49561d38a1ca44f1b9491351bd84ba46f274fc6e31d3d4876359925a9f27190c90e45c58c7217123bac6390b8a07a43ba4ed58bea3b52308cf93132d1566308855924c248f2899c6af0fae07243c586c324a91566899857d0ab1072617381c90fad44ce3088331152215cc49445598ab2184426491328ab340cc56185590aba184448a48ed86ae2872351c485091238e4230915d1e3d1846308923d0ad2184491e87031d8e249a308c6110d46156c2be857512391a8e30883310aea24a2308cec724d618442be8ac28c231a8c357855d0c2223b2936c4530a7d49ae763833115bd49a6321867922f219fa933c5510ad22472932cac30aba249a859d0b30aea15c448a52618ad2438e2b28914a1672a3c2b989269f1301a47c44f9385ce0f447c950879c6e069c6ac470b8e16)))) (q (q (ReplayFast.packedGroup 6 0x19ea103c2070d360c7c18d83bb08860f3430f8629057e0b1c01f89510c750eee5e58443079a081c0dd861f0c521a6c2db85bd215a0eec53583cf0ed24a5444e84eb13e21b343c3929f057e0b1c18f80df0f411da62de90ad0b6e07fc3b48442877716f485685b708860f341dd81ff0ed32f2c10381bb09d61da436685eb18063044193878718011e8636686cf02ae47f231dc7a1078d110e0dd8a45037613ac31d89f1259e0b24221889d0c2e0b5485782070d9a1b3c95b869b1f6e055c18f83ca96c716e42de823704312cc606e918a95ab2eac0d68b66935b1e1c33dc61f0c2e19ea4a8c0310b7a16ec04180f3004923be1c483c48f0b25444d688ee8ee31e143b84a27a15a0f023c3c5b90b7a1d2611d82188887185c31d90b50e92310437784428ed3287495f8ad48887081c6198b310c3e189c314869b0c2e1da41ce878716c6110c96947878376081c50e869b186616e418d831d1d0e2f8a3b4c20703761a6c3c38baf0ed23ec418e47698ed228723c3c769040e30cc0dd869b0b6e16e42de832b182a0864743823b0636313c3668a268ed3081c61981bb0b7216f417d8353182e305410c821d056e1e1c743806b16ea309c8878f5b175e1da47558bce8ed301e40d68768982f081c619835705f606ec2db85bd06562ebc60b812b00d6052c0fe90f2982f0bec1038c330b6e16e42de85bb01e203e48798bcf219607f4627806f0bae311c217843109fa161436889b3165605a453d4b318082010c59847498e92305c8568a1d138e0ebc4944c17943a2b7c1d989288e9318ec103869b0b6e16f418d831d13e2305c94f90ad15be1d243cc4c17837613ac10386cc97c73ec4598463b8b7216f40dd8299043a18ec1fa8c1696632ebc1958c1494af295c58e4ae980da01bc1ba48e380da01bc1b748b99172318a44cc89917e5237624591a29197090c31386990c2e121427080e31d7d22e663885d7184122665f185d717fd112e222844b18b920662dc85bd214d204e2178c588fab3b3c5744705969e2d642698b36840f081c96244eba5262b72196ca6b1dea2b7a103d0310b321f5436486bd0b7206ec2de8247043217ac44c81bb0c3e189c34c85b70b72010401f8045103221a446e88e3093e140c45c88cb084e2cc46318c1d16f6319c5db8447040e03342758e61065a204c352870491334b3c3ea8603048e45cc44c8a62a2e71f5481891138d9216c231dc63b148942d62dc8ad8a15f187c30b82d90cfd40c68188ace8023053c0089172a0631f5436490c10f3e4b3a810ca6b18af0f3c5224c3f848e298c9674bcb837629123eac5b90b6e091c0dd860700da0dd22e2c5c50faa41925b9c00f1d151d7e22b83b08c6b2dcc23ac18d02f62e2a1d8c24510290da62db85bd25690d1e5a7847718b506ee0dd82c98c2e3d0a0ddc61f0c4e1a642db86170b7206ec962824715be0ec41648607068e4084034845709c62abc2b88a91090611d433f42c987620e8456f85b715aa18d444c889d258a06ec964861f0c2e0d941b491fd143a19fc16482dd05b2271c4f881e90b8a09243af43b191322b7c44e85b715aa4b140dd8bcb22260d941b491fd143a4b3c16e83b097972f2c3758ade979716e42db92c50376091c3038457206201a45c38e9b17d12e1e0dc85b08fbf2b7c92a8a6a8e932274314869b21620e7494443478b6e16e4123834688eb0a0447691e91fd20f1a1f1cb4b188a11d4624434788aa181a147cb3f17ca09945f041bb932e06ec815869b069224a49688b87063e30fc3a4828f22224b243ef83c714d60fcc9608163056e42c40decba916ca069c5e141bb92524b4434d8b87063e30fc3a491110c52185c4cb81bb17c22f940de8bc321620a4459f8265138d06ee49481bb037b05840b28ecf158906ee49481bf159e4b4434d8b87063e43ec096851b037606f42648899222203c477682fb112e226c61f8749051e4b24192861f0c52185c2dc85bd18ae0a444e383c717960e24041834707c60b0c754c23b042d2f2e5e38bcb04ca2cea62bc12d09d242c45e58bcd17ba08bc38a844717b12e1e44c92d1187e1d241479111259218a430b8a1d078a0f2c14889970fbe436485a8b8721aa03e48574b8782fe24a23efc69b0b7216f41a4902b07120f9410b823b17fe2f040d08bde851f1a6c2db831b15aa0a3c56f4749a5a24b0c3a4869b063643648878a1c8e934b0c61f92d10e920a043ef83b921b22e1c50e4b7396e62e3a5c3d0b5217624a249cc45710291f7e3a492d10fbd1d261e392c3187e4b4488892c90d36315c1e5831f0e920e241a382370fd11d26078874923da18a434d85b70b760e7c5c38d33201e3a04037824523e22ffc5ae841d174e318423c8938970f189c07191d71d5a45e45ff8bdf170e2e9c0d188ee98af3fa496180f922221a6c1e592951dda05b49694c3fa59e4b0c618c14d23911e4e034806710290f8e1318c3f186230445ff8c57028a3aa413292b10efa2d743c98ead255e0f8a96ac40909c54b4630f861725a240a4865867aa5a300cc888869b0b6e16f4968831d259e4b0c11e80f103f63bb416a87e9068e0fcc78692d395be24a42b18ac4a5a34adc967c61f0c2e19fa147c6290c2e0a3c50e83b18762271a966c5a318c53d762db85bd006608f47ae81fa89fb16e42dd84fd08614b2e26e92ba8fbf1a6c16a82db0502) (q (ReplayFast.packedGroup 6 0x2ed40598c5118524424161813701d606a40d7812917e22f5427480dd0852316c62c84e501b21c743888c5d0462436c630400f820a00a460d803b001e00445da813704ce02cc3888c5b01a62d3c34d85b70b7a036406680d718522de45f88243202a18ec0ac8e90816710dc2db85b906ba316a008c00f0e42053c1508c51041e17cc61480b300222d3c1088b79055e02ec00c812a80231c841508c51041e17cc6148011086e018c059814f001e47440208c1b00761d6401485b70b7a405460581db044208348fe8c610bae31642278c5d18b6050c105871084231c841508c51041e17cc6148011086e053c00791d1183600ec01480c70262149c62e8143042100460598243002102ce2dc85bb00d2037c0718b7918b62d3c059848b091a204a2f9c5f301b2316a2f9cc1b0446083c3b582d0889713ec098420f829e003c60d803b005216dc2dc8299041e30a4111829d16f204ac00c80bb00d2031406e8bf118b604fc388835d888e43c462e86c922850a860a7800f18360f341ae82a105362de461480df089606ec1218299079a47a41b78f7d1459112e30f86fa86bb306c3b5820f1852088c62d822781b20b42107c243029e003c60d803b0fce00a41ba8c5b0416083c62e8143088e08461338710841f1af485f86c918b2318487885d7044e17ca105c0d701a62fc4026ce8d169d003e60d8745067e314419287590d321a6c34985b70b72003c026813f02862fc462e8795225a316400c820b18c21b2422b9142841745a42eb8b7904220374827400f867e31441928759005216dc2de875704ce003c630844b0892082c0ed8c0b006642dc11f81fb06263df4622820f16f2032c063875a841f01042dc85bb222e2f541bd8a650bae316424d85010869082e831820f04162de42eb82990182126c62c400f8eae0cfc628814f00820c9401d8759048e1da460581db20c6082c5bc8299017601ec0078b4f086e0d743884769848e16dc2de803300e210dc62d871101a603643adcb4f202a30a2133c5b70b7a01241108223044e302c6148c61256e40541338b4e8eaf053c02080690eae08841118c0b1eba30a23abc0c500d200ec2db85b90e22112c63091430d9231742238c5a8e8b0c9460d803b0e6e00a434d8bb5069e04dc0759109025213a438b8c2904461da43ad87570e8a2de40d38bf08ed304dc075812909d21a6c34985b900da05746f58c5d0e3a31623adc69b0d2616e403480c51bd6300c38847578e8a2fc406a81a10e222f5462d842917951d160eb85af18ba316c22392588e2f1c5c5bc80df055e3d7c5ea81a11d362fc238bc1a70e1f2fc433dc159239117be12185b90b7a086474287e906820ab41928c51176a2de40d99108889300ec113871086d300ec01c8c1b06822ed2133c105188a066422487a70e8a023c30b86ef0bde2fc40ac80e506d242dc79790ff1816099c18188451f6d0da6072815918b61a6c2db85b906ca0c848a1876906d2210c22b82d518b231742d384a9091612347408b788893316c12187bd0e8a1a6c2f78bf102b2039474891d11086112435e86c918b231742d3851709d213b40988bb4889316f42db823f03f6187c2248c61218a316c4218bca8bdf06e486381cc80072e741928b6318361a6c2dc835100062b541048c0b063e0c04480435f81ca0d7c1958aef17690d7e33d80e504060d7c2f781cf18160d4434d815b02a605343688b9d063e40ac1808a068bdf09142f7806d00be015c53188148bdf0d4430f86270bde1df401f80452222316c5bc849f1ed231622f7c3510bde0d7c60581db21de03940018299044a114422b8c5b18b231742d3870f169e1c5c066910316f11c5e01d871722e22ee43ad89ac8e1f00ec387835d0eae45c45dc89ad884e083a3bec24501ca185c40a8f431f6d17be12285b90b7610dc40a86cf02b6316c21d8c5922b6148c769435f81ca08941a88203007616dc2de8033047a405456a8b4f02a6009c1ae8edb086e3044038902b10ad0d760698c5a80070d7c0018bf10293054c8e44003935a052433d85ef044a00ec2db85bd06ba1df43c087570416000c0ed8f271816033c80a8b4e829304d40a2814917e231742d78ed294a300ec60590ef03b63d524d6c35f064a0cac7d88bb48bdf0d4410185b70b7219ec6088bb520560cac4d68c610d9a29442f78a52935b0d4421b83b10d9e316c21d90bf18b10d7e1a88ad5135a0cac5da835f182310dc2258c6107621b3c27e8c0398b62f2e21d8c5886bf0d4456a89ad064e31445e58bf118062e746058301028243a4112803b1e4e1e0433d835e980703240678b79169e0abc03d80c5017530062f68c60889710dc225843f17c713f462c4bcb86a22b544d6832b18622ed256ac69b256e0c7481449ad973a05041128c0b03b60c0410587570efa0d6233dc67b0f431af41d884570d8a31723b4c437076243c23b3c07b214519ee3618c608c7701ec04f4443a56e0da462282630326024a150c5b90b7a0a64150821d18350eee0d38b64857f2b54103c1a103462d820ddc1bb0c76110c1e6867b13e2081c1dd8bcb0c3e18a434d82bf132e0f445358767072d19ee5e5867b0885081e5e58443040e19ee1ed8996840f27c422183cd0376187c31485b9040e3a1c15f82d506d1081e22183cd0376187c314820705aa26b415f42078376081c31dc78716c6) (ReplayFast.packedGroup 6 0x2fc462d8c5902fe068c89c886f038d04a65a7807916f2082c85f8c5b068e3164246903a80f3082c026859900062e7401f895117aa01e45da85af17e204e40948211169e0d1c38d42118c2e189c107c47f1d3101e60018b9d00f2082a0e3c743038d0836276873884171a6426f820b0b620132105c6170c4e11fc0018b9d22fe07b67a18bda83d701a40e741d98d3201040228502825700fc7da404d83a62fc42d281d317e2000c5ce804d0d32189c2a7800b16f203cc09588eb034e2ed487d912d09bd06660018b9d032e06546228b4f227e42c461b8041008644445da8c1b0656215a095c12b009a000c5ce86270d32185c2a7847f032a03cc88a8b4e8257074c5f8412980062e740d081a717aa002c5bc41058c4e185c23f404d85920134313861708fe024a058c0f11dd9024e79580b1012502d62db85b9126502ce2d18195125d02c62ab856115fd024e79589550aa624da03cc0f122590136164804d1292189c30b8b270aee11fc57a4077929e15ac49640758ada15bc57c404d8592189c30b804d0ada15bc23f8af8809b0b243138617129e15ac23f892c801f2c7c4a3856f1641002e01f89508013054c003c0e103b1000e0038003001206445f8400980122d3c07080070006189c30b847f00e90026003819b0005001e0078c37020a08bc1158c2915aa302a001cc5b001e30dc0a08003176a03ac0048b4f0016042439780070ea6036405a8c2918364b0c5b1400b801e30dc2db85bd05f60c0417f8c0b188a0a1c0ff400980062ed4075803918b6003c61b8141020a00a42db85bd01a6001c08482fb0602302c56a90cb03fe30a487882631d1d001e075803918b6003c61b8141005216e42dd87290e5e1efc793843721e210ec62c843109d204a4192832b0f0e306a001cc5b001e30dc0a0810500521a6c2dc804100ee01e43c0872f0162001c5bc80370e221d440048c0b063e0c04898810917aa03a400581eb03da00cc5a7826518522404001835b0f423002019c5bd0b7600bc94b400998b602c40148077001e30dc0a0800716f200dc38889eb00f21cbc02081050c3e16dc30b85bd0b7600cc56a804d05f60424074800901da00945ea807d169e024c131929f0cf90136007810515aa30a401b8c37028200a42db85bd1dae07fc60d82630599001e62d80b100f21cbc03b8041001e30dc0a080290b6e16f40598c29000e302c019911717aa03b408482fb05fe3b5c86581ff188a306c6308263050e11245a789eb0099001e03c872f016630a462d80b100ee01040078c37028200a4180913102122f54003800b222e1c440178751169e09940f540b38082003c61b8141020a2b546058301226204245ea80e9222e017c8ce92b9025502c60078c370282031406c80cd01a6035c6148b79169e2fc41af807b18360ab405d407998b61d4c03c80d9019a02d46148b791836026611b82ad0fd101e60148c5b00ee003c61b81411e4e00ec60d8007001e30dc2db80791dae302c180881a80f3041434d85b905f60c7c82b83251d0d01de21b844708762f8c62e404d80ee03440494011855e3d7a007c00f0ea200a40088c1b007602d403c8c29044601345f8813f01620a6414e8b79220a06640268011183601e46148223007602cc0148b4f01321eaa0ccc0791852004460d80290076003c3a880b5044601345f8813f18b602cc058829d16f20a6438987a91e96122c86184a8816302cc77e4075830a066c5ea842b169d01360268e9b01c2066c5a7404d82b201e4614800f0ea2004460d80b513d601d402640af81c23a6a03ac099012601d45bc80dd1d3502662db85bd04c609948138c0a80f31c3c04c8b7900f22d3c03a800f0ea2004460d80b5007602cc62d89eb005204fc221818d1816025411087130e8e1c8c05881ab015e3142058c0b109420712057c71703462ed48f38bd480f302645bc8243001e1d440088c1b016a00ec05980290b6e16f480a80e3181608840cc828111da0b7c5ea829900f23a6c5f8813f03461c4c39180ae833316f42db90151816026412180111836003c3a8872b020a187c314869b188a0c84181901704c6428c03e8bd501da060c084813f026e2fc45da893b0fa60b1a04cc00f0ea2004460d80b50e5600fc0cc8c0b0cf62fc409f8099005e01ec77680e90c763114181818f0211026601480111836003c3a880b50332302c11080b3007619ec5f8813f0e261d1c4f58b4f031a082c13183470131082e605822101be090c16f900f05323144528871f03760f7c7664199807e090c00789eb0b6e16f401990b703f6405418982fb04c62d3c6228199208243f409b8bd5222e2ed205acc5b0b6e16f406c80cd01a630a45bc8b4f0c7640543b38c451816098c80b40118166316c11c87e9002203640668c29055a2de2008c01110320d045da813704721fa414c836900521c4c793876d0e7617bc1138c28802308e43f4829910320cf46288341176a16dc2de80110e7a1cec3b78725041630a41568b790366463405a8b4f0916123480a8c5918164a441168c60841708e43f482990b6e16f41148c0b03f6098c167401190320cf46288341176a08e43f483250c3e18a42f7910918520b0c0d481af045208c45f88bd51816318406e842900663164757871d18b9003e08280290c3e1a643148737001e206411c8341067a17bc19283690fd2))) (q (q (ReplayFast.packedGroup 6 0xf4088809b0e290446119822d18760c5c607409b89d213b40968bba80a7000400180350d321a6c2db85bd0136031406b80d5055a31b4616803f00f64054776809f181e31240cb8053022213845d0832109a20c0c47f41119d5a42b401f803500f63bb404c86270d3216dc2dc800b0a9e044485488b907610446088823a80a716dc2dd915d038e091408880528763255c4a0855b1295026e04d92c4853b068c14e436982fe06445c5435d83222e92058c041016108ee00c80350c3e18a42db86170b7a19f411d809f202a428c20a911c8477006400a861f0c2e19f485180e305b601c204dc0030b6e16ec22a915d038e026c035815518be205204dc5b70b76000c22a841d08e2457426481c7000242f42dc835d028e026c02291a31ce642c424584e9041a2f640bf87390a022eea106c44709463d84288409b80020d740a385b70b76000c22a841d08e2457426481c7217a026c6318447041a016410f823b048242c460e8c0d17ae00ec015817f1e51026e1ae85b70b76000c22a841d08e2457426481c7000242f40dc869901360da41068bd9006642c42818bbb09da16c44624369887a00f40a38059043e09048588bc700561c5427484ed025a2ea204dc35d0002000c0e390bd02fe026a106c8150d7a201204dc161087a00f400081470b6e16ec0018455083a11c48ae84c9006a16f41b483b1102a1af4106804101e2026c02943b1843e09042218c0e86d310f401e8001028e16dc2dd800308aa1074238915d099216e425588050f521af445b8607001a144410f84e909da1c4c096802b17590d762db85bb0006115420e81c7000242f40dc835d21622f741d8836918cd110e0158f28876300040bf80030b7239cc27487390a022efa1b4c003038e00040dc90bd08aa16dc2dd841d06ba42c45ee8c6d08e2189c21d84ab0f4a1eb4437876f06be2e0c06d8ead00a645e4131821f05a630ba1afc1a322710d76636803f008a3cd45c18c67091a16c4459420d900a2f64631820d17750d1e1668b5d16b22d0c0a3859f045a1c52167c4ed0e290b36015802716850ab606b910c85432d7c5cf8ba1053b12343a64267805200ac5c84199962a17b4589407998e6446463540018002000c03c819916cd082e1238ebe83334b1401f86270b6e185c2dd845522ba043420e8eb7033214cc24280db1f6d06662db85bb08aa1074086915d007e187c30b86cf119619fa03cc003006a187c30b92c508aa066433f40078b4e2b2a000c003000201e41058003000e16ec2db915d2589001e0018267000e054c30b86270b6e16ec20e848501c2187c410926884cf11549624231a21e2072105c5b90916468c5f9848d17ed01e6000800300f2082c5f985b70b76113420e84712152011434c8bf7217e2fec223822709c242c42cd82051785089e31386170909082e00180350b6e16e42dd92c508aa45741058045234639cc2bf8f9b0c0e30fc626420b8c4e187c054849f0b6e16ec00192c508aa457401a85b9104a082c3038c3f18be000c412861f0c2e014c111c0e50cfd082e054861f0c52091411d8c2b183a0b0414e88f880f3000421280a90c4e187c24f8916801f1a642db85bb084201e420e40018152000c30f86270d3200040078bc304222fdc066854f030a2e3c9658bfb0b36111c1058471040a127c5f9848d09461e94437913902ca2a5a102c0cd015216e48d18e730916128c28087a5057e0812105cbf70152187c31385b70b761074034844d014e127c5f990ad041508465e18189167d003e0008211000602a401a86270b6e185c2dc85bb044e468c111805b086e114c9598d33090a03a40788421001e166426486170c4e12147a1823103122ce45a88b59035a13b477c400f8d32140c30b8627090a153c7a182310312024c59c8b5116b213b400742318d32189c2a78bd717b2082e246820a8447185c31385b70b76088a113c0a90c3e189c24f86270b6e185c2dd844d0447121420e42118006038410885af18850846070821118324602108c0e10d32462c270420b84162b942b18ae0841715842bb8b0a83d7054c746410d8c3e185c1d8867e809b05347f24033808203e40194001809a000c000800723964602003c6990b6e16ec086841d09c2189c30b85af02b6001c2424199848a0ec4531814380ae4722086c69900f3114c2704001809a00dc00186270b6e185c2dd8b8f17ee03340008453257642fc89a841d09923ad45f98bab08e212148e2819d091a04dc0758be9013e2f9403c87a90b42128a03cc0290b6e16f43968713021a087c11482fb03fa2f82000c04d0152000c30f86270d3216dc000849f09c242a2000cbf717f6111c0268b8f028601e406680030d3216dc2dc91a317e612340cc803301f2140c5d584ed16062c140e38bff113217b42f88b0700021b441928818838f1a642db85bb09c245720ccc04d02532e3c0cd8b3e809b02a400180350c3e189c2db86170b764b2c079804d17f62fdc03c8eed2162471459f841d033e11dc22a844d17d22ffc24f8bf3227e12345f386d10d8e2b8a03ccbf717f602a430f8627008201140ec8bab093e22c45f9404d8c4e16dc30b85bb02a6013420e8e8d090901360a981ea8007000c5ce81c717aa03cc03c8b790416013431386170b5e44d45f8847f176a06640d391150251071e03c8b79041601342cc85af217e) (ReplayFast.packedGroup 6 0xc0078047018a000420486270d32185c23f84e5200e10ac856854f17b5012650d86fd1431011e00181eb001d000e007800300021024313861717ee03341078b66805f00bc2de85bb0255003e0248047001e034406380d30006031400084090d321a6c5fb8bbb16fe30b4636809918423a2461d92c30656075c0a984e317422b5418f84d3181e0c045024049801e034c0018bf7008e056c0244047801e011c06980030b5e2fda023c61f0d32185c02385030afe4a4433c404f8c4e185c2434047808e003c06980010812189c30b84831776318c63684ed18da0004204869909be11e42668ae6808f003c06380d30b7216ec21a849b16fd003e59c800f16a2031400084090c4e1a6430b90bf16b2121c26f8b5508e613340668b330852266459d80c5035e06b45a68b3309362d5406080d9055e2d1a007c00f00020fe459c8003167e011c204804f16662d5406c8b4701322d1403d80530b3216bc3828b5908e613b4206407b966e2ce400084090d321a6c0ac815b15aa2d24961870509c62d0c18f830121e9014e0018049167d013e0668b54801f2ce40018b3f001e13b45ac85af00062cfc0a98049818a075a007c00107f22d540018b3f02a6011c06280010a1e2da45ac4003a1d6000c06b80c50c521a6c2db85bd005e4054156863b181e00fc03d809918923084007804f17b20e7402480b1038e0c845d08c5306060dec0d2896c809f16f42db9015181e42c45d0901704c6467a024c0d71776000c1568099184218ec62480c50c521a6c5ec839d02fa0124629834f065e0dec482404980f6071a007c0d70b7a000c2db9015181e0ab404c8c2103b600fc017807b1dda03a431d8047018a1d3c3a9872f00922eec0078146809331240178033016243b45d083030211003e02480c5065e4142000c001259d000e06b80d51859000600180532596003c3138617090a00042d2811111da038c2de85b7202a000c02992cb257613242298001006a1a6434d804f01ae0ab45d08c0f17b200fc03d80991b92411c7768c2118761cc4081830102a201c41228c7109f616fc1928130809f0444476800301e2014c965800f08e200040dc809b17422e2c0768b5f034604bc393886f0f5e1d0c0e2804f094608142468b9e825f00040d1800300a64b2c2dc835f203e23745cf40ed8b7a16dc80a800300a64b2c04d8b91174204444768267001e11c42298001006a1a6434d803f00f602646e48eed17262e54081803b0442051427e8b9f0876414a04dc11111da038c0018053259600d434c869b013600fc03d8dc91dda040c0a880bb2572112a04dc11111da038c2de85b7202a000c0788053257613242298001006a04bc0ba81cd013603b45d485bd0b6e405400180532596038c01a845302ea044447690d517b21a6c18f861f0c4e16e40a884fd00e2127c122823717922f5c5ef848d144103b607681a31da1026e000813f0006014c95d84c908a62dc45b28b7f16d62d8411584fd16f600f421d809a839b000c02992bb0992000409081cc825f000409f800300a64aec2648041008a087c09781cd81d63b4410383ba825f000c02992cb001e11c40008bb716c22ea421d829c8223038c2de85b7202a000c078805308a64b2c00080350c3e189c34d8321022204bc6e48175055a0104022849f039a087c1168bb716c22eb45d7848d06062142116c001027e000c02992bb0992452c824421f80020ab40018053257613245bf8bbb034e41fa0e6c6270c3e011424f8041000204fc001805325961a6c19085b9259a07346078c4916fe2eec18181a72002214c2138850839b168c000412f8002169409741c7855e02ea097c00300a64aec264811101e2000409f85bd0b6e4054965910f021e1cc43c180e3025e012406b82ad187601ec04c835918420c9c0a3c0bb055e314a097c00300a64aec264811101e2000409f85bd0b6e4054965910f2296043a088c00300a64b2c2de85b7202a099c07180f108a6000401a8ba10b46035c088804102a213f40ba8071173e2e5410f803d0876051479441118002000c02992cb1742035c2d185bd0b6e40545c880f117120444961910f172a2d8c1158b9306563c92088c0010272000c02992cb1742168c07180f1001e11c422980351b9205d45af8045034e2e7c21d82a081e3000c02992cb000242ec07888ed0222065c5cb411183220002078c00300a64b2c1b48000816716dc2de8c13202a1f6a008c0df0021026e0bc80ed220d014e02980010372189c30b8485013603c45ac84770b6202ca078c0010136035c00185b70b76185c0298627090a10742268455086e01b421084c9001e42f40a380f10a2222dc3a38111032a05fc0cb8b5116762d2c01e8eab06320d1a088c0d7039903c6000809b000616dc2dd861700a6189c242841d089a115421b806f00da1084264800f09d203c4096807881e3185c313848501e208cc1168111025e1b440ca8477016a24d2097c5b90b7a0c5c3ed8c0d043213b41a08bac82232d0c18b8b4881e3185c313848509d203c485e85b70b7a071c01382cd062e07f45a482fb0d8e1f0a078c03d21a62d4408890d901e204bc0ca92011061071e0a380d7217a3c9c3e0851482232d440ca84770169026e00185b70b76185c0298627090a10742268455086e1084264800f000242f46368b5518e2318c0a38027019e)) (q (ReplayFast.packedGroup 6 0x1d9e34f84df0812000211fcdcb00d608fc822831c86df01941b745dd8cb217723accebd0eb23a1a3adc241048e0c7a3acc5f51cf10ffe22a83ff083d1d5e072827b2111145e270841a868f43ec1b490d8827b024c57a8471068e15dc3924127827a145c43181268ea728b44e883d313b11d462db869e8e9f0ba418d474d82ae13748a9474787ae3fd23a2c23d06351aae35588088d6317dc36646558c7a07ea11ac6550d61077611a81dc8e871b7c33086410c611cf689e80a283ef0ee40fb473b88be426c06f87399ce6127a39bc0f300fa3aac02b8065004a10ac230840681330cac04c472f814a029c00c8fd483ef07dc73882530c9647648f0472d8c8612140f585b08e5701f40b7472988de4542235c12308d63a0a19ac3dd06691c9e44382450c751c960498075164d00c60188c3e8e4700c48fe47218062480a38ec03122d51c6e01892a0882f00c420b44678062119a208c03108210bce01882f28e2f00c48fc44bf806212fa38ac0310f351c4e0188f148e2300c48d6470f80623f1a0bac03102e91c160188ba68db700c484846c780623dea35fc0311ef11a8e018908c8cd300c479d44058062101232bc03118950d9e018836689df00c4277463b8062298a319c0310fdd184e0188f468c1f00c473345f380622cd22d9c0311cd1151e0188ef0866700c4783402580620092038c03100e10b3e37286e302e5092609e82ce84330f342a3918b234a054c0e991c900d2019c06e90330a5a3f2c83c868109e617ac2fc92cf24d6431433f861d0c6617cc10c82c107da0fd42c1857d0b023e0412485b30666259c4fb89f3092627d2199c98314660ccc54245b38b66249c2fdc55f123916ce2bb85611585092654189bd13ce092455c8a9513122acc51c8ab50dae16cc30945f3804644842f7c41d1ee9151e2a385ef0712074c0b9857d07e6199c86285f1a0660f1a2f7c54701c2039406e8fe109e617bc1fa83f10f320e5473d82c11d7a487c74345ef9fc213cc2a380e524e61a0486281d30afa05cc890929f1cf5175631f81fa8a8f3a6c0e981cf0a6e1b3a282c057039d0cd6104833489e7198c90544ad93aa0f741eb8a2e88b71a6492f8000884b00c434b82f905ee094c23343359dca3b9c90e43338666080c19a43338a0a2a2c14c8325080619a436d8123095a1aec27491cd0bd21f24544842508a213cc21687b10b062a1c22d83331415116e2d986a905c61fd2199c33314b2141454583db0246116a19ac50515160f6c09184ad0d76151c909842509e61b343dc83510ef60cd22a3c5050bf22a2a282c3db05320c9409186bb0baa08242a391b71e4229fc28285ef0bb61f943bd833506a217c43678a8c8be31aec1ed832502460a642ea82090a8e3c848db8a7f0bde176c3f2877b0d8a0cd22f7c50509d20e0c2f585ef07ea160c3658a870a162a322f7c5eb0a0a37147ce86d11b9e1b1c546454784120f6c09186bb0f6a1ee479f877b0bb60cd41a885eb0d9a1b0c546445b895a17bc3418a8e87071a6434a924886670f441738123095a1aec0b483830f9e2a443bb87b106663c841a885050d9e2a3428586bf150e183c2c1845b0a8d17be35d8703151a2df40e285f90d9a080c212835109e648b419a420d827a13b4246820c8b7f01348d284b520bd026607780988b3713a495643838d660e0a28ac64521b90fe604483f885431a54150409b87c2026a03ac55700e9143e2b392868927195c24941c9879e072226bc4d7173508ce1758232885312d421444fd82aa055c36944e3a32e3a9a269c6430d4510e63219208805b00b421c44ab8062115c1228aa689530c6489944a384fa467a250ca2b1636272c4ad8d8116590d061a083b5076626da229c031244a3b3a226cec300a5112e25a851d09c1112630a861b093d110e44e88850dfe10de8198894886b06ac0d98dbe88530114020851d0a05108665584771bbd103641c8555107d0fe6018825d1ed50eee92e8f4d048a190c332845f23e211fc071840900023c0491382de8763127424b863086f70f1c1e5838d063d0cee27d8fa2829f053c895833b1df50da61748fc086bf190c84b43598bf623421a3c09312aa25248a8917680a7055c0299044841f083c4ac8b290ac22c02107c20f0aee157c4a64341a01a23ea18bc8cf1066158c472430582820b361808358855b1b941758fda85470d347e783488543055c26c9044853b0d941788fe1063e0ee475e426789763a5a11dc0310d2e3d1c788423387720c6a093c13d024d08b6018807102ea091436642218c7e17f42e8421f86921fc41a5420f926a158c57b42078c2a189414a420587da1c7a0edcca1034e31da0ebd141093d07360d581b31b65071e2c185810859070e83281e90ee1051e5be85f90fb21c7a031c0630b4e16ac6be40639b3e16b46bf4061849a0a8a02fc6a9060900d61848c34806300c401a405d870e18c2018c14700be0174030806310f2070c018855f10fd07163308d0083872ddc43941478dce207c321857110e504be1018b7c825717e43654035a066224a018c4b7006200d4272411183d23332084c4b709c9040e70583031c3d03c66f48ff31b7103b664a8d7702f635aa04ac095091a3b7a074c44d1ded02c64f8809b87b2276204cc1a10272070a03dc6df0dca0f12029c4d90d3d011e1988908801f1f2c4a28b0e8007) (ReplayFast.packedGroup 6 0x383a4b3c91f24c22462256c967123911a62c8859508d24542065c0cb1c1208ac70b43cf895a27fc53d83cf14a927fe25689fe945706445154a519f8a11dc23c8e5493eb46241fa49af81ce27d209eca51135e04f40c58d6494a326bc09e8d769467065c0bf8bd0917341c410e82ed06351dde3bb88b88e730e4c1f8466b8cd61ce2516d19f027d28ae0ca8c9a9027204c5158cb103363592515c189030a3232513c029171905160c281448e73117c71c8739091128860b1816514e9076e0ca81da9417433c05d486790ce4092503c0f31ff928161e383c5050e0c7a4fbc5611475035651383c4818f035406349f5a19201c24f9c3a9075a2712074c0e907fa127a305ca3d0c162ac24f0c91f150e15cc55249d5a3ea41f24e7c2f70049272e03e838d02dd26f626e926c935f067409e81851bcd26b62318f9e837b0afc0de4813832205fc0ca8c8a81ab035440949678aaa249a0a2c19b033a32da01ec145007920664b389ad034620624d6cd270342345a08dc6cd1d96046a4d3cdd71aa606b470047bd8f7a15dc3de85611355267e1578e80933b1ec43e5422d81c608b24cdc497255126662ad898a83db185c0f6497b862a1b3221acbf9086a068c0d08d1292db1354239892a92af00fc4ab45538502475a01ac69f006a1b32078c0f10aa6267c2aa899a92af037c116490d92ae24346be49679b7e34dc0d68dee92af06440bf8d6e8e4b01d4392490d832224324a8d1ff078d01de03a8076861b06a40d58d0e827b06440cb817f1ad5024e1868f7280ef024c03b813c929f3e04439494d8ace24624a5c5e10695251e71a8dbf035e37ba4a2c945032e067c65e49459c32065466849419412283c5018559143124ee95d8104926f122400e84651f0d24ce17587629203065c480485f8316067c65847bd933e158c4cd4777832e0654671432386460c722a3c5470f7a217a191c777064524b61c483c68e4b024c03b894880eb01d439285770ac62bd2487c6e1238524360c28dee92131c3c18e490582ae40ba481c2ed063d1f9e03480650a7d060e1418ad081db1f9c07681832432359231ac979037e298223ac635167e11d459b8179167524060ca817f196d23fe029830f10e523e649288fb06ae241a475c959121e0e9c48148e5a2022fa40c58bc28f6342fc3d848dd832217da468c3a5076629a2467c07d04cd232e30b8629052922e6715819f198d22de13982850c6122c64588195032e339a458cccb033e38ba449d17501411856873907723bd0a4e30a8292827f224c09f819d033e3232449c1970322065464a413f9982066c6bb4137827e04da43fc6e1052e48e243cc44f086521ce0ab8f3290c7021c061473587b21cd2197c3e71fdd0a266e68e4b065e391213bc28904ed217e0128333080d0c0e56b8a9c8207040c6b98d7505fa35da06cc30301b2365c1808e408607036417f82fd1b09036671e8d8f0606393a064c0c901b1214e0d481a71aad04de09b8d5d027635d2064c0d50191036606480d901a2331a428c3930d3d21166ae8d79036633da078c99d108a269a067c0cf01e121162af89ae8aa7154c2b589aa8133394c7028ddb013239223fac039108910d669181a71b5106c668b84351bb500ee01c803a828b03543fa40f181e206c468d81b31b4100f601e87f4827f04fc0a24229870a1a7a065c229045e382a01ec0d9019500ee01e803b1b8d211601d80371a1120fe01c883e8207040c17f83011c19210e6a481a91a19206e39987c50f4d035e06b881a907f00dc68347d99b5e06a47034137828204fc09b8db481af035c0d181a119e5035e6ae81ad19ed033e0d887d9035606a468240c98192033c06b8cd2819332f40698e1c818f032469580c7197920164028d36906337ac24f4805886a38d20a2c1450272357a06dc03f01b601c23fad023203a35121e9c97907a6265a2fbc8050fea33ca22ac23d04860c7a064c0cf019231ea217c45507f603a42fb842e903f186431584848e7b1cf489e80550e1d20766af8d75034e33e240dccf51aca069c6ad40cb819634da40cc1a71b59204e06580d118f1092601c8248900b069c0d58d628feb06a467e42b7856e0fb23f9c75313e11fbe3218f2c8fd305442a041879992061c6f8431186221a7a11bc237042912fe17884be88d71acc23547e781da064c3f947db9a5e379c0d68db68307060c0c38c8c81db217c07647d99b4e37a40d38d2083631f640d881a5035e341a3ecc0f10346068468847d3921623a40b4891c8f9f34f46a1826519051f2e8a892408f87038474d86ce8f7b103c01247b98b7241d2325c5b70c9618c211dc69b04751ed634e84de8c431884315849e8f63189c30f849e89370374892849b237d1ebe022845104150d1e09683471f61042e830909281d713b4075810a8f5b056c29d47aba0e639bc952418d9ada37a40c68cb88f531e144c04181830205ec6bc47a7888e14623d2c7a111d6492c4bd47a18f4224340b28a708f43058c0b489488f371e6c71385a71c491e6e2d685ab1cad19ae22f866b093d07fe0df922283c307840ff41c385ca0e8c0e1479993c2258c1ef89ce8f2b0f5c62b478780de01ac29d4783884e35423bece3f1c960c046c9477b97da3af43f0477785da07ea3b8c4bd1d251dbe06180c10036019c10a476986ca1b321c0c24d07ae0e02390c46d0e41))))) (q (q (q (ReplayFast.packedGroup 6 0x275c19889fc95d729ac573c6fd14cd2b9637e8a8c95c31bf454d4ad78dfa27b2568ceb308652b267e5844d1fc12ad61d2818c956712e47ca423b8cce2d5c11d47b98dc612dc3dc4719895e1c624a7c0a71d1611f4321808108fd1fae12c924e89e31b944a7436ba1da2fa20c6c3d709e21faa0c0c18d0302330c0bc8c96806b1da4366836b006929e6071827d16e5097612e82f703cd25ae34e896a94e3186c311867894df42ac78e4a598d324b54000496b8d8e0e7a4b0c6db0a9d251e34d86990ecd16a61fd910a81b3040c2d480d8834b06944a343b5876a37c471b81af1b8123064b0896a83bf077c95a48318cca17e441848ab94b2230452c8565115529662b3856b114123c64788a6e93930f6452c49bb95160fca47ac5a71b7d069647a81a50342376a47ace05035236b23ecc1a30342343a1dacfa90fb10ea647a83a9076a0eb44dd43a993920ea453c4a65998206246f348f592aa461c47a466b890219aa52ece5f099a13446ca4a57a3ba398a4f9c697069126e67e99150936f12dc771922e92cf172c0f9923a922312dc27048f1835206ac68c47178cce1c5a3f7ca57165d011e488804712b1182e50689b08407182c10185950002102434c869b0d261d9c2db87ef10232b1c7b38aa48c17080c2ca800108121fbc3054797a23601f487f460b8d321a6c34987670c1514360ca8e288a0f141c550850d156d1de68089013136d09961328e0c8e8f0ba41b2923f1f91182e4b3850b8ad215b454042038de2080a283c50b0a0e2aaa101c591146a080c2d98acd123e165437185770aea2a1c55287ef2322103c1fc43b3959a247c1da89c087032b3448f823587662852109c2572501080e51a8797070226344e08a61159e40dc1ec824b04063cf48328a3d1f962852101c3d915621acc3c48f410ef220447fb823513d22b245be82130406182a1c0ca350b2229845678acd15621acc3cb891f0aee15d45438aa51d423b8c4f4816107ae1d1c73783808f2f2b3491a8a60875f0db43cb43418682249c4e283af14350eae1d589f313720ed453443ab921623c41d5892694b71c8c365425184a2009251ac5a10b4a167471d49b381e648e24d2d19123e2189413991b0929b25342b78569155925364a6892693031b8c78d47c788ba1f1c92d49778c062aca4aec95d123d25a64d9898112ee15644d249638c8a3c0a4b0c96912c215644b14a0d92fe0cc44ba42d78cca0b5c7a6495d957a158c5664047808e257227ac09d09e927fe4ff87030e0225724ffc9590dfe256a4f2c00108f211cc5aa410d8c3e185c08686789147198c8d847ed82ba3cba294c529132918de6d18d1d034e3792300c4570cf9154622b86808a531c0c4c94527946a0d5c50644f58c862ad222cc8bd11aa102c451403b88b20b2401d449f954a4944566445994e2161c22185270a5229c401d845301324b3a064c9570cfd00ee81980c9007614a4293849f08b213d425e8f81079513d62938529007603241e3849f910a024a22cd0330192147455280c9157a032492242d7a31e127a064d033019200ec294852714e212f47c081ff0b0e110a0ffc0930795032681980c90a3a161c00740c9a06603220f0c2d705b201c2064c5270a5200ec30083c701261bfc44a4099878e024e16d82dd00e100ee01d86e1013240cc01d8663012619fa04ccaeb0e3d024e27c81c509ea198c8a7871f0dc214a428e861b0c3a190c32292110786101c83b8ec107da0c2417782ed16ae1b343a480250e4602dc160403b8a3a1fb455280990aa2074c3208a5b0b0a47dc763851d0dc646543f684bd0a52149c0648f81077a3f5c5318a65070a0bdc04981e11e3a087428e803b155d03262a880990c8216143f6851d07423c744c38a5d12322a4c0ff89e481331fb428e8aa50fda2b8428e8aae80773b1c28e92111b061164067902d0d0213e4364803b07be0f844e8403b826e00ec06480cf1bea026402589ff01963a3a04cc1bf0b5a026222cc6d915ae260c474896512be263c4b7865b08b218da4ffc9ff1c351fb68198ad1246d0e063f6838113823a844f44ad195ca2b4437f928695a32b942a88ad11e9a2b9c37f8551097a3e04371851d232a074c231927d14362ef449389ef020e0f846bc8aeb870a3b02573c6ff074229a454e8bbd124e0f1c9118ea113dd2b962b38ade95c7186c311867e95a31bfc4ca45518c0215448198ad095c3147437f8aac8aa31804819855095af190454c89848aa3491c2a8927a95ab0f6453446018a3a1802568c51d24cd2ad682d867e8f2f0dac0384601959e2abc2b4892889e339bc3a34093839618fc04987970c01007e00d801e838718e40e140938442173c04984f0956717f48cd8722954f00042048104856731bc1594a97952e1212114c07b04520f1254bc46123812a2e15382b10c612a2691e8aea8ea71d4c3f9d0210fe529fe53f8d351b7a06b46f64a7f94fe34940d38daa94ff068c0d08d1494f7117c6374a75897a39da4d0d23d1341109634d8424812b10ec04a48b99f3a22e2182c22b0609272e07f89ca8e8716e43a1409581a6025238bc6e30e2d1c560b68714839b35040e68d0b035234aa3ccc3e107b21e62538c51d001d1cd639a8a4494cb3f5c77d40b18162026c1ea8a6a8c0318043664a638dca3ee252acca303363572529cc79033633da4ffccc304ca) (q (ReplayFast.packedGroup 6 0x1de423a90d90de51de61b884a117ce2f340bd8b488de7187c30b8fe90cf24af45a6410d86d6074c088847521b206f404d869b0c520e7c32083e9021a01a40368a0a8c830b2481b46018c620ec4431436b83a60804088809b0ff60dc41b584a116150dae1b5809b04023bfc37286f30c821802379c1d302221bcc32283cb10bd1bce1b5809b04023bfc37286018de618043ae46f383a6044442f809b04021fec1b8836b21b204440e981a316521b9447f86378b3a26a231ac0c30c03422c54c45d38de240da294c63f213d12864b7899306ae25ca200c5911e3216521e0c6010fd10dae0e98111102509de0e98812840340cc81b41a38c6e068c69681ad1b69068e0d181a11a19044604d86e503a605e413b86f1206e1c7c0e98277206e198c09f8eab00d64274079809b0dca138c31f86450c8608041a08dbb02210afe045854d02e109de819809b07120f2c32290370cc629942a68b690796191404d86e5206e198c8cb8a650a9a05c407980f907120e3c0e983b101b2061a0bcd0b9128e4384094d0bb0251047e33a867709c5036606c8673035606cc52a40d993be294a04dc1d304ee047c3bc83c101362cdc1b58bcf1d5a43644be8b0f0f4a0afc37985288137100436f811f170609dc320809b16ca18d204dc6410dbe0f043bc81d313721bcc4be80a7014a481c034806721ce3e2400e801b0cc6199c20d8b3903f20fcc2e984a101b2026c0bc4401823e2e0c1e0827703a610045ac813c88032e0c2008b651706047c1e0827703a604f458790370c861b8431ad13d24ed100608f8277136d047e13b81d301aa047c20090ad11a22f3c5f487a50c6a06fc3d7440181aa3f6420047af82ce262a200c11f001e2e0c08f8b91206e1b8486c8b65171221cc4d0821d0b161c7c281809d236209cc45b82d508fa29c420083ed0f6a1ebc1a549a196ca163c1ee8f4c830f14a44c6411f97222e2c08e8019023e019480580d5030e02843798b7a830f03547ec827701aa074c5c58b912016061c81b85870a0e2c4206cc1d3134203644b74b9181aa09dc5c6c1d302792dee0e988d116f52e2e13b8ecf01aa09dc4dc90370dc609dc7718b831713191433190c523b52e0e06a827703a6217a003c637000e37c2360c43508e6206213bc277078205cc00f82cf03a61bc436080f31d56438484e897102de01ac4a3808903f240dc33192391d3e18fc51a81108d831bc42a68a2d027e46d458b90370c8601a408687ff0cc618c213bc2cf03a609dc0798ea321c242744b8894701aa3f64468816f01120b3c360923096ff00b4623427782e6074c06a813f0a9a0b3c378903711a2161c13b853916f736ec58842778de240dc331845b116e09dc8cc46c1946a2b2c5bd86c111612dee33a8677232d1b0636186c11ca12de67de8e1e96ef058c6f38b719b4a069c68f4b6b833a33da3aec0c30eba0302591c681206a19fa515cd4f1baa06b46fe40078d8a001a180c145192a06246b542fd8cfe05f634086610c0d040e5158d7b0336331206cc10316460c0406c817d05fa37ca59ac1bf0fb525f65878ee316b125c6079872a832725c44be4187966a061c0c9817d19752da638f859296cf3e4c22f8e7305ad2d9633186650b252cce0b98acb0d8a26a258ac9a90d8a167456549a9935232ec0ca8df0935305fc0c48cc892e3059c4d4496988b62c52460c45b001d0f7614280e316a6476c4d688b6856b0ad41d843d7918225a41ee83d712e127a64f789f10dfe27a2591cb3316452c7e58f818b033a35a25b1cd93030a37f250dc2531eed0c9e56d8a1b06ae290a144c327051237541958e46902f061468d421d8d2a1a6425a91fa842b087410a47ff8c3a205a1acc67f0d0219843ff421d86b20872563cec7161d04465438a1513820444563432785120ca41938dc296c317847544b5f9b16066c66c4b59823e04740329160940336240cd8cd693bf06540c88c748663280419889de969f067c0c58c8a8c2741342428613073d2ca65658b2914292cce599818f23c52d3686b902a965b12d4281429b85362cb2532c6e524410e961d28a149297252c36849cd93a227344f64901920206240c28c92920332d40cd8d6890bf240442f8a648c9f37a40c28d788c9b193c32691b4968f207c5ed4b43805200ac6b94b39967238b259ace2d166a380a250c4a125062aba158c0e30562476a336d0710cda3ba20bcce291bfa05e46c943a5874a298259cd22b1c052cde8808be8966b05ec67242659982099470c4b339ad205f46ba4b2d853e34fa180c0d906012ca61ab8a3c964f387c0c88d888a4f149c54d4b239bee36240bc8e1e900f201c86843019b320c047214b1f9bee06146c4436f80ce0dba58dc1531e652c5623e84e69627057429d4a09953e109c56c4779a0221de450445578ade155c5614a3786ce307c62f807091a3234450483ad1435283e5078aab06ae28da587c0a50eba029a232cf7108fe119475d80691d152c2e585819502fe32d2585cb0b1bc92c36586819102fe35a2586cde5030a35d23bac775032206546494b0b831232fa583cf050cf12c1640983890ce52c0e011843082eb14d40ba4a3b942628ec1ab8ac093fb1acc4fe4aff8c86121257cc3331fad27f635a89fc949b2c8c5268b0c95eb0ba418f4aef8aea15dc5404a4b875e1b3a4fec6ad1495275e37e8ac08663) (ReplayFast.packedGroup 6 0x185c0ab84570d920b1430f869b0b6e16f429d811304223d0c00587b10b2a1bec33f836b06361ddc94f8f5d05aa16842dc88b3118a212c46b859b10750dae1c4816f00260262017c03102ae115c30f8617005e0ecc230402f86d600c416280010812189c0898105005e44544ce436b80620b1400084090c4e437c80587cb020a3a643d84129825200c4364869b0b6e16f41ee836a88c308b433f436ba1960b1400084090c3e18a430b867f1e8604141b5848723b246d2206c241063500c636780310d9e10342308693128e4792230c6cf04221034162869308c2251c767800e88c3185c8568ac7062a1bba206c6cf081a00c6230806900aa00c43654461858a3a221eec75b063e0f7418e440d8252103428f8001081201f431388930c3e4312206ca59058a3b3c40343dd850e07ea1aec35d17f50b161ee840d0002102423a82c50a5a402c482810508c111d6206800108121a6430b848f1e860414612845317b50b1616285b088c34784397440d881a0b1400084090c2e3b3c7a185b10a5a04145ed440d87ba147c3958015058a187c2d885370a6a08b48d843dd858a0f74108c6f304210f76162869302520da4296894686d324148f286ce858b16bc367823382b2187c30b91c90cfd031e003809b00e6031c11982c509fe1fec29e42338136001c063807304660b163708347027908ce28a823284fb03e43954233859e0d1c09f4073800e026c03980c70cc608cc13e82eb23c20e743b1807f214649aa13ec073018e08cc04d80070de2198c3708e31058a038c953813d0c8644f485182d504fa09cc45b83dd1d3e11841b483b30e1e372a1b4c3691f820fb438780cf081a20ea162c0c7000e1bc4162858703050b1600380c70dc201cc37886630cfe1ffc8d88643129e0eac1628dbb0f2d08ce04d80070a2a0bac33187fb08ea467c25182db203608ca28ac07d0cc605bc4b882ef0642128c23a43bf84fa42220cccacb247a06621d9c01500ae0462188ca33178a062c5f542d18aa21502039c00700e6217a08fc88d112217b444740c7800e174a039c073000e1c7c2e94073800e026c167864101e6174c03986f920661d9c008811f09c622c432281870a2a0ecc565923d0d862a9408a91d116f101ce32080f3059e001c04d89450ba61be481984e30c8a061c3b383bf037e1f5c0b9816f07da152c039808305321a7c18880c70616032c16883ab0ed6330470689eb0ada44ba3ebc09b0c820b3c175805314690efe04d90330c860b3c91e8aa5022a01d42a58f810d3e47d41df87b50aa21f5a3b3c3e720ee152c0b94641800e04fa28ac5a10eed0a0e1958cb2843f2b2c46a85ed11ad00ce1bf850d19c1001e0e980330592001a019c21f000e0a0c28a809f003244b40194515800e145410f4283843e001c14180338d2614544a3803321f60daa141c61f0c2e0a0a28ac6990d361a4c094886321f644d43b3421fa066026c10f8315000e1fa4243c12911da0daa23dc05b00b2205210fc0070d3616e42de87e9043e0b2400385bd0c821c7c2dc87f1256e121c14088ed1d5a11ea243c0010812189c30b848710c624b41c4851490c7000420486170c4e121c76780748a2b14541f647e9a59e001a379c17f032a2cea320c641000f074c00346df8cc62c8a088d0831645001e08880070dbe232231ac54b098d18060b2816314bd125e12d83ec800f40cc100811101360f1c1758635000d01763318643092e3dfc30040078de6044402e8ead0136001c18a88ff162a2c2a02ec007068e08043798111078e1fa44d6805c8fd3001c379834701360c540888187034623fc58a855700e9001e04d8111078e0bac10080070c6b161c7e0800e800f08043798111078e3f7400389ad0c6a49243f4463581360bac7f386630c8618c412f86348fd30f1c02ec187019e198c321805c800f08043798111078e3f7492482010de604441e38fdd030e001c7fc8812800f035c40980a70322061416291df000e24323d2cae31f49125e24b8665231e19fa27fc4ff1f011e5e5668577150d1bce379871f04011de651a8b108de70444326d033125918de33a927e8aaf26dc397440196a610021e0d07112063db21dfd03f0d010e06219845124990cce312862d0c3a26ca141c4fb0781087619984e08307155c4ae411183060a0414583810221060e0e9809b077204441df828304e2193437086630306087404d831516160c3c37083b90d3e23fc2a4863716650876079821c8c9b204c331810d02e50efe4518110843b1b8433186452471044604d83bf206d04363718ea48137043410e869b0c52026c088839d0a3e087404d81110d3618a41ce8aa70f2d147e0008409020a46d2088c1110592087223dc1bd030d0dae76788c0843b40cc28f811106d6026c086903703a604f47f686f90dca190c89e926b01c6428c45b83dd143611ec10e839d1dc213c43da451f81360434372836b022240dc0e9813d17122c3a088c10d07960a2c1408110877b164c53a859486d704341b5864d01361bbc1de8ec723690e06331867e86d70dac0e9810d01361b9428f90370cc61fec1b88a3508ea0e04594919f116e2c9c07982be8a3f043404d86e5206e198c23a919f116e0f742a68a7117ea115c049851f001d11d633f91b10c8646d21b5c10d11da0f2c14581118cfe198c81b410d813604441b5810d03a6))) (q (q (ReplayFast.packedGroup 6 0x4109461180024a022f6c00113490b5e00082d68bb3000445b45d7800226022e9c00112c5170600090748453000411445bf80022a2a2dec00111fd16ee0008a628b73000489b45b78002266a2d1c001240d046e000811a8b3f000430a459b8002243a2b6c00110fd15a6000873c82170004085456580021dc21a3c001068d08fe000823e88fb000423e4543800216fa1d8c0010761147e000927c8a33000492b451580023a4a150c0010541014e00080528a270004914450f80024652281c001254d13d6000929a89c7000495544a3800247da24fc0012115119e0008466892700048cb4491800219c2247c0010e25121e0008e9e890700048d3447b80023c2223ac0011dd50aee00082ba800b000400244618002464222dc0011f011166000913c88a700048a2429780020a5a19cc001067110f60009044885f00047e0442580024182205c0011c610f8e000905487bb00047ff436b800241da1aec00120cd014600080508593000444442c580021ff2159c00110b90ac6000885a85230004760428f80023ac2142c00109c509be000863084db000434f424986ce49e211dc3db148908de0008fd68467111c28c8803209108c630e86250cf1053e000857f189a17640a7842f0a0506ae0d58dce844f00043708850843f18043d78978842b242c3088906812b249c04a89288423265c1368992841b0f844f641ff85d20d2a0afc11502bd07b60b287a883bf00040aa8f630d3d0766740800101be0aca0e0c6f50f3106f61ef8a42833300040cc41bb8002144a0ccd1d7050a0ac20bccb2f164a2c7209cc4511e6d04161ef89d081e300040a740eb846e085205ac259047502ce7328ad0814f0b7427a40998c8a109203cc26f03bd01de066820c809f10f4124402d945a04f2005c43d01d5000e1ec87aa8003000c0e9800080072a9c00085af05921a4c4a380010016189c0de8bdb1d9e15f48bf9159037602644f286fd15e500060058001081216dc2dc85bd044e01dc02c8043008a11ec001889917fe235c46d85c103f642b4470856f105d000e03b800b0b6e16e40168003105a20cc2f6882e800701dc021800b08f60004204822700f20ecc01685b90b6e087c053804f016611c42648041000601140cb81c1000e2dfa053c055008a010c00980010b7208c4050856d08f22d145a885d7105d00b603b8079076613240208003001611ec0228043000210245e08c6b0272029c238804f016600b2053c0770016089c23d8055002600040508b5d014e11e4411407980ee015c02d82270016116c2a1807901320d742cf88bc80ef0004204810500ed029e0058197032a001c5a5407780ee089c00580a713ca0f8c05a80f1167e067c0038be881e3168c0ca8b54814f029c22d85eb0c3e185c8588ecf0e4a42b48eb867c814f002c2db85b9033207b42b6856506d60b1203bc2330816116c11380a717fe08cc1ee82410b6e002c2dc8457228600045fb84730ebe089c314869b0d26185c03b828f052223cc1088179000e0c6a053c00103fe1c1463884730b4624ba03bc0f10c4e42c40ec80a7215a01da205c233044e002c7d383dd17fe31c400084730b462a221f1c00b159616dc2dc8afb0bda2bf21eec00b12710dae2db85b9127d0b16005894283db07b42b480b5816a002c49a4233800210240828693128e089c86082c9093d08c600585b70b7222a445385ed1149089e96285b103ff002c30f86170ebe19fa0f6c00b0b6e16e457641d99d9e000420481050c3e1a64917842b01c603c48d041bd95e22c044ac8573163101e60ec800b08f6011402085b70b7220a4419882d105e17b403c40f180161e4a064c3ad14cd025637e892480170254005846103a5025604a86ce8133102c00040958466002e0de92cf01320f74005869b0b6e185c2dc85bd0dde1b342f58095007e1ec4064831b202a089c23a80f10a3a208c4158829105e124441240f1800216dc45584588193025402b8015022e4b3c81481bd012a02640058230812b4b3c0de86cd07ba115c04c86170dde002c04a80c9205203c40ab822d058903c60008409020a443c22d80f10b4a2e3c4b68bf681931a6c18e831b02ae3d7204ad2cf037a1b341ee84570132185c377800b0c3e1a6c2dc85bb0b32148c29b927101923d74049822d06360d0404a41bd87ba1b2496240f1800216dc5118a25143d02660008409020a07b430b8f43259e07fc1ee815701321b344bd913f1d9e120c298895721b206f4078409987ba07b430b8f43259e07fc2a981570016115c4f287251046114c04c41ed83fe0f7429689051d9e07b20ffc3dd08b624ec22d81ff0c2e3d0c967800b07c6154c28789e5125507fe1ee92cf0a6a14dc30b8f4308b64adc005861f0d360dac0ff86790d920c7a1b5c0010b6e0daa241c9050fa911d61ee84618a5a002c0008409020a118201dc52300750f762d890c107b9118600085b71241102e26684d517490f8e00085b712a624f21eec00b123d0dae41688270816208a04ac00108120f8c6248b4b16ea025462342c5919618a434d8eab058a0e741d542c59196000420486270c2e120c2db83e3180a24c447e81e911e504a648e892311d2246c2498916806321ac42783a7112900be2668f588017002c16281d280174b1409480310d920b14017800b189a00ec1b488e4801700c4094802f2172) (ReplayFast.packedGroup 6 0xc432e843683a3233445f8ee3114d01ce2bc8e77096e22ec21388ae8087010c01886f1086d010e0218057002a20840ff811705e2010401f8031086e20dc06b807310aa041c46182c50852164446980210abe22b2039c4370dce208438280210aee21d2021c4370dce010c0e8875100e507460218031086e1b9c01f8041019e0fcc38983c6808700c421b804300e6074443686fd10e10746410803f00820eb45bb4073806210dc02b805500b2016c3938840808707fc4108057002a045c09e4031886e1b9c410805700aa010438c883703a201cc1d980430bf607fc3b1886b078a00c490d43b390421c6402b805503a21c7c331801500260afc0b78bf507260a3c1c482c51d160ecc09f40438e3220dc3b1805700aa074476c875f0c92010a3b1c821037e22123afc8370e32015c410805503a210dc37380410e3e00fc1f4871307560f1c59a88848c931924447475183fe0f1238cc57d0b06160476c84370e3220842b188388e33015402b81cf002600540b88425111e21f421388768087010c01f80410e311cf6331826e8e4f1bf441e47199b6234a40d68de28e27093c16a866716ad1c1644a86ff1109179e02280430bea179a2fdc3e70bf51bce24681a71bb11a9637386f110fa02d435288848de3227437e889083ff010c02081fe8d633cd443a46a5912a197637f889c8c93215c10488488c77199c37745fb85e22ff22efc3390e9d0f5e1eb87f28bbb15ec2bc8877100221f22ecc649241907fe1b281fe884b011401f804114fd0cfe19f84250f6d174635c85dc8b6b12f4371875081ff03fc4e7816e8a6b2b9454845298d622aba064c92501922b6a291c5f50f9109461288f8a89df1c3c13643dd8ca20f721abca1114720d5c55b44d38bf624521d3c8d1074e249a24cc663090d120632e92a4874f234424083a71215120646888fa88a321e47e186ca889f058439f43ff93922a420d8c80510a606c20e0c1c10fe50d760e980c684a3104c12841678076059a19ad07b0e8d0b86370871f07da0d9417487691f96180c1ae829106961bc429d42c1804a104c29442b381f23e3214dc5df09323f0a144c44f162509ce187826c845b11445b085e1160505de240915482eb2e8c51b414f87ea13cc16040b58af202d206dcfcb09e502d62918021039602d425a814f1edd02d6819802117b5029e321845f0cca3d3422c85d92145008601085b100421f0c0bb40238cea1762010c24902ee029c0ba86030c0a17f41af86431d8e072c29185370a5a1b2438280db045a118c946857b22ba0ffc4bb90990a9e0074010802304da02740719043139605bc3a4929f016a0c8c1c9833506820a240e68a0313a20a6c3be422d82ee05d430185370a460924139822d1e9a165a139c2490a463cd42cb424982ea18140bb866324d6038c124865700ae15f430181cb16e62fd413985b108fa14b4287853510410926331926b02ee190c37980e30a0905de0bb852d0b622bfc57180e51d3649e20bbc1750bfa134a053c0a702ea17f40bb82b3014e05d430185fd0c862bfc54b8ae301ca0922159c2b300ae01540e742b3814e05d42fe817782ee49e42694177a22605d2053c2b30b62029c79a80570086005400b8041056605d42fe85eb06be3b1c0e585230a5a436c22691cf06964a3c17082f118d205dc27785358c86475409e84f524d513be41a8829105e20b441388250d4a16d2053c2b30b6214b40ba8ec70566181432b85b10a46038c93586630cce01942fe835f23aa45741ff82372276029a159c1750c06181407082b309de0d9e1b386ce856714d493581750bfa005c159852d22ba4752159cfcb039605d415980570a6a49ac3318f4d01c247544bb84291222165a29ac1750c0618140a1c1430c750efe0ac87a28443038c1df41758d0229c457f80e304421b2c0ba86cc844308843408a7115fe038c321847f00b6005c29a85d1083e14b474d86d28a6b015c02c805b14f108863408a7115fe190c23f85b10a6e14b429a871300b2005c8e78a7904411c4e34085b10a6e14d40498a7115fe190c23f852d01c613bc11e85d1083e007485143d387a60f7c1e88a6a8b5b16b46e0469982461a62382c42513851bce33f87270cf116e661e85b88267109409946f182ae07743f046d58bea1b54852916e8d6f27d41cd40879efe021c06145b58b6a1adc38c88008d2b093435b82092545095634a84e084a3095412841ed8f0a244c0f68a768ddf1ffc16046b18dfa2aaa263c45505bd0af63738210854708e415e429d8dca0d941788769053a1f842dc86b112cd029e0e5843d0d021ffc93a86050d921c8c2dc82a307e60bc414e8237098e0ffc1ce80a707950a761788365053a16e41a54335930a25944b9899113120cd44cb46c383ba0d2a34fc5bf0cfd0a3e322828e8d3747b495a91d106350f5e0e083d68d331abc7f1469381e21b3a043c08704dd085610a8924835332e40d48ca08ab325fc4d889a30ab225d233ec123148519c60918a4082cf1b3c18484a2821b05940b3897e8003000408642b580020ad227fc00109fd18de00086368c8300045b344018002100202ec00100b90cce000833280e7000403940c78002031a318c00114c918a60008b1a8c4f000457c444d80021132278c00109e1187e000894e806b000401a461780022b221a2c0010689185600089ba8427)) (q (ReplayFast.packedGroup 6 0x64e0c990f902c629ca086ca2102190d6e0ab89bc844b0e7c30e8f430731068601d86ce821b04344d5418189d2126a09dc3150c51034e066911e817b2bdc2ad8b00814316bc3d64039a4a606440ce8e28804f05ec167898d1f62074c01380391986102c4b88a0700fa152c05e845b1a6201f46dc80f321c2427408b84c91c6e01b40328a1b01423a2c0d8847115660f7403b8e32817b0b3c22d90e1213a10bc5968f49002500e64c6817b1f62009c079891f0072069c0698a3d02462ac409d8ffb0106152c2c2845b0ca602f209dc0d31902281c2a581970b76353a069c0f312e205bc0418c808073247c1678ca912e2281c07581971baa272c136402782f63ec40e981810072009c35e82cf131a247c047913f032a012c710813b0b7a38dc06981a122e23d94793812309921e0487082fb06b5068611581a11c1d034e0698e34811f023c1bf850c8303247c0ca8db882f7074c0bd898d0b5a247c0c083470a09060648f898d1bd216b4067840b032a32e20bdc98d123e17740e981811f6205ec0c48cc2834308bc1128e1b095238520bdc1a102f632a22eec1d3131a16b420580090a0a247a004cfb10012033a2d6c6e50dc616b22d9c5b307be0f6c4fd45b393a60f8452745ad8f422f4a2d5c19d1ad908d611a8acc8b3713142c386e712b913168198acc88eb15b4771445d898a00920b4c3d508ba05a432f868b0d0a1a24346928485e711d417945658cca190c5838f4c88cf0b54127923282fb00840be926a846f0f9c2338236897712ec17c826c8abf47b48e4454788be190c13744d78bf21d2437744ab89c2135c2734429895601b42144383825a3e8c1c184e08a8b0224771417598aa05d225ac58f096a313419c83ec8a2b1ab43598ab68a0b3cc432744f5852e1caa277c33d0e9d13060588b6d132d0a5675c81dd05290db60e285f902561b3427c87871cd60db438e44bf8bf23efa0efcfe1068e3b1207fc4b5189a077c2254013802603fa128c01304a112b600984ee86cf004c1b342c180260b020bac01302e912ae0098a4a843b004c10e448f8026189a233c01312d5110e0098960886f004c38b44298026296a1d7c013075d080e009820283c3004c0f040938026024a213c013135d10960098908882f004c2a34099802602621fcc01307f110460099166880b004c255420b8026082a1d9c0130e450eb60098720862f004c38d42f3802629f216bc013082d09ae009846684bf004c208424980260bca122c013097d08f6009871483ff004c24741d180261c4208fc0130e1d040e0098e7c81d7004c36d40d980261b1a048c0130d7d01ce00986a280e3004c202405b8026195a02cc0130c650156009860e80a3004c2f94045802616ca012c0130049010e00980708083060c256403f807e0ee433186430cfe19e4122804101ca3bfc16f404185d61b840218291008600fc1dc868305d6011433186430cfe00fc3708040808b004c33186430cf2115c33f82450dc213d47ef824922be01147a286070c2612242e6904306f5011612486630c8619e422b867f0dc20fa48f6853f00a21222021c5b1146a010a020c643135a09bc3188040808700fc0218055135a011202ac68312aa0bac3708565085e301c4a440438c86198c33f8679048a00fc37084f507720bac38f83e905be010c03480c7085e49cc54b40438cc61b841c3848708c2163a01fc01305d6190c33186e10086015401f405780ae16ac47a40578b5a378202ac5650a2a19a4260849302e100fe00982eb242a198c7ef864300aa00841af845b135a22e4351803e80ab0bac90a86631fbe190c02a905923c20e7407591ed0d3618bc8e88523063608f416f909b001a19e202ac71f00261b8433186430e22124c2cd40458dc2198c321826f0c620104021c66324d501061c3825f013e004c3218612807f1b845be858f174637ac16b4031902604fc1c480d8802701542828012802f014c18e40138082004c5fa40158a5a16c2009c0310af6010c21b801700261bf445a4013806215e400b84370086004c37e88c68027005c21b80430e4e208400a8041002600c40b780550a9a005c0228aff14361b8c947847d0cc2016c02b805916e610dc2ba8043007e3df41e6921d101a3cfc039403f80861acc41080150082004c018816f00aa153401f857b002e011457f8a1b0dc64a3c23e86610812147c0b0805700b6045c048884d11be02b40da8427032233fa048c4370dfa010a039c87b111e17743d9811e808b208421b85770122010a00bc821086e15dc2ba8015002600c42bc857b00ae0154022801700b6071401080a1114e2a0c450889f084e14b40818f75022e41e420e40318062110a021c0311139010601884371042010402185771159010e018804103fe23640218869004209ac473404183fe010c21b804110c201cc01086fd10c901ce0218041086e20842bb8858808310dc3738705106e109421b8821002e016c02085450af615d42bb8317251e3b8c039841f0bce074218bc821086e20dc02085770aea15e42bd8545084a0114541889f084e07440e280918dfa22a2020c041004210dc37386fd062d010621b8043106e00fc02080cf0026015405083ad07661bf40188091115202d43588596876710dc4108563108d0eb6018871307e9024621b80311042010404886a51106048c0b28ca083ff) (ReplayFast.packedGroup 6 0x15f42b5898c81df00bc2be86ed030d0336017871f004212dc066854f01a70e4c16240cd804215340228385058900be01782bd0dda26544cb86ff02162632010c021206615c44c340bd82b20dda010cec7004226344c38567132900be819899480433b1c4ca8021005e265a010cec70dea0084108402f930e15f44cc400b8016054c0ad80bd001605340ac815300da03dc4748103030a03bc64e8447005e31d42cc83fd024e13a4276849b193500be0a98185193a111c0a6810301de05640b08901001604d40668153193a111c2cc8159026a01b41fe812709d213b464d84950f4e00bc26481771931033606680ef0f761f0443787bf0eaa034c0928c8f05320c941959071192103de005859d131902f664f818511d1002e0ad80bd19e201b414f81ad017a05640a98c85193a337c0c2901909a21b142ce873300161f14676818109b502f60ad80bd053e06bc0d6806b01ee321c1078ce881ef02f414f81af035a03dc0a9806b18ea325c107c1410d01045e2688aa4817b0a7c0d680bd022e08cc07b806d126e38e4826881f02a6083c63a423380da24dc71c904d103e056c643820f8a8e0bd207bc29f035a056409a85a109a2061480c82330e66110407b4117817a0a7c0d6815902a6056c09a80650992190c2428a7b18ea321c07b81850b4208ca05ec49f053e06bc0d6816102a6056c03280bd190e2d6c64f8ce9225206142d4815902b604d4032806d150213541578116817b127c14f81ad02c205340ac815300ca01b410784c909a2133463a83fd193244a4211915523e6191c64d854f017a13b461c8a82841f168414f81ad02c205640a98a81041e03dc1fe90190e6611063e2851087fb1b14649420f82b2056c0a986cf09ce0194035806d08822b2c1fe903305ae1524107449f82c20a7c0d6853302b2056c09a818508e6168408b849f18fa321c80c84d10d8a206a24fc0652252127c2d4d15109a740cc269451182b204d403684470a2213a4276849b0d8a337208bc5a119d6045c80c84d11035127e036849e8a6705640a9815b00ca01b464f8c9318ea11cc89486c51932110424fc42323e6191c2a78532888305640ad91510d9e0ad6819820e855f108c20d85c9003a02ec15a82f4853f05340ac815302b604d46448caf194a406426887330f8a1b142ce87a719590506383900f055e191424f41178d8a336a081c185191103de3628c7c806f00dc30291cb22da472457186810ffe1d0c323860681eb02b44f64097812e02b44f886fd13dd025e54f86fd153900de8e481cf239645b4081860501ea03dc1bb8117006e2b8c84c863103a618a40c4819f033616bc6b88d991b3e361c47783cb08ee08bc6ce8263012d00de57190990c621ffc34080c503a616642d78037053e1b1466a8cf1193e08bc0148141033a308c6728cef0796098c9198e8f0b5211046754633953e2b8454e463195c603740e990990c5218c42d78c868c6316bc0cd8d028c531b1414fcadb0aee2a32106c20d15b9045e06e811719f2066c63e4117822e333c64987ff0d022b8c4809099033a28041e588ef246646c43848cd90cc20a7c0068a5113c5045e5719099022e11dc10c41178336363a07bd033022e03dc3ee80f50c0a073c8e48ae30a9e183c57190990ac61584547460f8ab62b121e2c3f11e720fca07ad03303a615f493281d30b0616042be85af0c0a472c8b6810306ee472407a84e71ee20f140b991211fca0cbc77f90a10dbd0f161e289011fba0c9c2b18a3a81eb074c2d7811701ea03dc26f86e1000918161bb81d30b5e1b3a1e2c3c511a20c02298c53108350dde8b683770a6b042c0e944bf99f6066c63f42a380ce0a8a255c1730af6460a02dc24305b2016a165c6e10e7903462be83f2812f034414f82cb012d0a560e985af09cd086629a8a8e82771914384829482530f4c4b9410b8c4e0054318867b0c62189c29684bf0c1e40cc0e58021016a166431981590c9e1a042f586030c0a17f408184ab15c61ffc314810b02760c2c9188deb058a20c42cb871f04320e741d581290f7a269c32b8ca718fe06b465b4657831211dc329ce031bfe369403b8d1e8c9f18c4319815901ba19261d986808c67005431344d389a6249a318d2790c4f40cc3078aad0c1e008457789188c3f39742688d928ae326542b889828c271b6435a86ab1d05183e01090332165182e8438ddc882b320465481a7198503ae075845a881f0c048ab813c843b3fec041912101e608721fcc91d081e247c37180a71d8e0fe42ca80ff13fd029e05391f0881f247494784150f663b8c907919f162e019c0be430f885e0c3c22543f99dc6190c94786630932103c1fc856c878f0f1c01f83ca8bf71c0c49245f38dfe247a2f2c5e9232617922f3c6451532228c2cb41db82fe076a2eec5a11c69176e84086808b770ce47e845b79f9611343bd45ad8b422062164c0c10cca0b222c2c0531fa115a6173824d0cb208242ed8a3f20d21f940d6870a8987130c20340418b3201021edc3db0d29156e4eb8ac2893b2c1409f40df893a037a10fc21f0fa511360ab844c89e30a8427844bb8dca12ea299c47117b514c622f866a8223453c088450d84aa25a206fc0df0b6d12a634b856887bb0c8c2fe86cc879f14c4299804287331b3c20286cc86ff3ddc30f4145828a2d3c18041c1879e1fcc0e086fd0c15)))) (q (q (q (ReplayFast.packedGroup 6 0x7768bd8a0083932e1c0da40f18b0213ec078834721b23ec40e4856120663f2c315872d0431072681980f121b213ec7d88fcb0b0215e430741a5a066183a0c3ccf702fe33d2078d03301e216042bc81870d7a183a0c3c0f10b0215e405a8b2b2066156a078c0f1030e0534746418789f616c2078d03309f615e40c38f99168e03c20c3d03309f616047cc86cf0aba057a0bad0331f322ab20b3d03302bd051e333864313ba49ac244847f05b2471a095c6430cca04aa097c51d0a1d04ae7a6873b0ac902ce3fc80b2825300ec7e54121a0f646e2047c08f04e619ca02bc05b00ad02ae1d2891e80c3282455d405f87a61cd40944051876a169c0d2400f80a2003c14c8379040901461bc86ff001e01443ca85990dce13ac01087df00be01845be85f90d9a08e461a4061849a00845228f3d0f161d943ca837905320fdc56c865904121ae472382a5066e086c05481211f364a6202fc24d06f21f7c5228f3d0f163cfc3b28a1d1136225c27583c304c6191484b8ad90cb208240e4856900c21744152835506a610fc0558e8e80a3003c37f859900a20d4402f83a10612291427581c90aaa2b6456281c50256059c162828880bf003c3ca837905320fdc37f86e700bd0146007879506f20a641fb86ff0dce014402fc0210b320cb40e992c71c51014627583a10f2a09340d08a4500422aec1ed81230d762b640978336801f1c0c028800f0aaa2b02007c1dd0e3e0f343708051064a166414c83790dce49cc059855514260b9402f864502ea003a02fc3790dce219c381855506fa284c4df888100be2afa059c71f0dc20dac17483651f9601740a3818709b202ca0eec0510dfe155456240b38d860c7a02ec14705c1014638186ff0b321b9c2b5856f0ace1bac02e86451252198c2c380b300a226b4237846d03ba2a02059c6ff0ade1bac49480210b1216940f4405d8b4a166402e895b0b12008455590391536113c771405d92521b8c14c83790b12161c01081ef15022a84549864300ba02b484b82e101662aa41e1878283df00842c484b7062e07a60b0873f122d017e02f85c483bb0924162405f83d218e4354824b07460b943c58789094e1d843b985c718ca09a402f8307088a08bc51340db81b636d469681b31c41075e3f385b0835f199c34f41ab82ae16c20c3c33f0b722e041a2417582ea12d20bbc021037e2af20afc52915590566123915e826b3fe438491b10cca02fa093cf4b1a620e2469741258dfa2902089cf490861043e17383d10966183434784b3248504167b8907d0bc5040e1758347063d036e42181a7035503368ab900700363e8422c4091a20a0aa481682d508c23fe2039c4f70b8101c6184826c80c70cf415b405b87c208ea02bc10513e1005e03985b1002e01c4039809100ca01b402d87ff0206036c0af80cd0b62045400b806b099204d476482fb06f236ec02b80c709e62c8c1568063021e1cc43c88113030e0082089c703076d036e03980d8812301cc04880d98b621de2048c0d900e616c404840d985d6016c34080db002e1ffc1ce8ec915c6228c3fd82cb0c7e036206dc06f00ce01e43ad40d985d6056400d8267044d01ce0d780728123005c09240798086082c206407380b6154400b82eb0d021b9418e875b02ba010c039914704d901ce175805b0d021d6c2a887ff1d920c8403986e50a3601e48d485bb096e179c2cb86650222195203cc2eb00b61a043ad831d002e457a039c05b0aa2005c17586810dca01cc18e829121b501ce0ab82910a7d005e02d82eb0d021b9400b805b0ffe0bac1ce8079236201cc17586e5085e128c14b812680e7016c03c867f0c8646c449987ff1d920bac1ce85b102ee089c214863500e60874073407980b61ffc76480db05d61a0437280178d92005a02dc05b03ba075c365405b80f20244372805b022619dc33a80d9050a3b2206cc2eb0dca0364136409185d61b94048826c80f3016c0ee82eb0dca07bc1ce8625111601e40dd831a83df016c1b481dd81ee075e02d81af85d61b9402940f78b6228d4038c0c7123d016e175831d01ee016c33192150ff606bc0eb837515d247b40fb864500e219e474a860683af0bac02d92150cc60c7407b81d705be0ebc322888683af016c33182eb242a1fec0d780f703ae3b24113854b11160c8416e865483af0e5438f41af85d60c8418e80f723c20e748f6807911160dd202dc2eb06421a0c02d839d0c4a096403c8221111603b404a405b85d60c8418e80f70d06016c7be8ec9235e47b416f8625046201e4034888b210617341ba81dd048a06bc8dd80d909c906be2d8903680b7016c0d785b11f321de20d7c05b05d61b94148405b85d60c7407b86e5035e07bc13680730b2e075c8af805b07e9075e3328073020200441ca86e5067a18d415f8eef0a5618dc0eb41ef85d61b942c881c380e609b20d7c5b102ed061e3388ab6830319f455c417783a6080a0acc1fb2355049e8be82eb0dca05c431e823f0baa124a038c2eb051e01c40f790090e190496341903682070bac1ce8ec923ce052c7c840f784861d12077c157040503361b08363008500be04991b0804340cc4ca80211316158c4744021805e008425b80cd12f203bc939871f131e0f3407b9151062e0eb41f6896f0e12070c4af40f7805e1c7c33186e3052e03dc4c18643050903de01786ed132a) (ReplayFast.packedGroup 6 0x1b240ac424787c21202021c24700850de623684c286ef190c3204375a05a0d221a6c59d1b8103e607c810113e645941a641a79a9637440d38e2486d300b4007431ba13a16c215ec2eb0635084610882bd0e3e0dca15ec2110e3e2b3c2b7892884231bd401083d907c20f7c108837514c20af41b48a3c86eb1bd410042118dfe1c040f0802107b21bfc1ef83e10dea084415e823906d3199c384918506d20822039cec51f9601cc2dc43699efa1b9444585b681db03b40074363936a0f844e341d98b4a177206fc0df03b10d3e37e860884ab1e7c34041c1884211e42398cac82272bac108410d9d7a13ba074c15302b601b4270851714ba059a06ec6e50dc6072c167810d17a101be332806f054a03742d8852f0a5600ba06ec06f054a19143bf86652362315474d81cf080a054c2bf8f0f001e0c7416c406f86c6472c037857b02e619942bf800f06d203740c981eb01c20954286850281bb15ec0b9806f06c6472c2bf800f06d2008433291f10602054c09691c9039e2a643ff86810222037422480e9022617843da85f9078a3c5c1a781c114550da6050841106010d8e2bd8173002a02540d2810d17a2029c1b0c561043101be2bd81730cca01bc033806b22da00bc00a82a5012a04345e8837f10bd01668728a9900b21fb42d84355a43e17fc59143538bea148c838916e86a30db4170425784ae096c19343498fb61f645b843418be2116c10441af8dc21c7c32189ad035d02ce3fd80b2867f0d74157c2af123d003e007891a85a30ba40f58fd103d60a220b4c2a9154a05a42ba82a9098905a60b4891f23c22464494830921c5093619b809482d317cc10d400f866e0254007810f821e15f448f400f801e2472087c21b066e17ea007c00f043623a448586dd0e3e0fac19b8907124a1aec087400f843623a448588f7049a0f54007891d067e247c2c1891702d21ba4168433f867e242a007c8f70436242c2be800f123d043e350810e855b3f841b285cf055a1d3426e851324090cde485833711ee042c48f833f801e086a0d0c1cb00ba3f2c17483650342161219bc7090436042c48f85550ad60aa41fc8914864b1b8c3dc843c85f70bbc176811f07f6105a17ac563148d0b761238f9685a312cc3c742b78712005c75542318ffe3c1411842af8bf6086a0c6c18d1e960e7a156c5fd0da10286156806902a602842d785408143028429681d281430ab403480a0855b16bc87b42758cc600ba125ca8704761bfc54842338c920b420e4c52d119e13820c6c2591efd05762bd91291dba4542023c57d0992011c26481c9055d011e2be83f70af615e4023815d03920bd2023c5790afa15ec37e89fd07ae0ab416e82b704963fdc2578509101211ac736823320e6011a0aec9fd05f60f5c0ae81c905ba063455a827482bb27f436c89d9145e29b44ed8ff705c6048c257880b08d6184c5d98fb10649010e22b815d00850cc632483b30f461b4a196c3f10a3e0fd2193c6e308ba12b2192c4d1099e132c5cc87f6864315241d64317a06618ca184d033078d08668198218830340cc0c04235a06608d20e0d033038101068198040860f40cc1d34047a066011a181d033064d0be68198f56819340cc06442f5a0661562173d03315a905e68198178812b40cc04a42e5a0660d0216ed03306610b6681988d0857b40cc4f442b7a0662932157d0330fdd0ab68198a0c830740cc0c142a9a0662532152d03307550a7e81983a8845340cc1144291a0660c0a144d03314090a16819895084f740cc3924275a06623aa03ad03300e909ce81988ee84d340cc1bd4049a0660122133d0330659092e81989f8849340cc8ff4245a0662f6a11fd033177908ee8198a8e847340cc5214233a06628c2110d03313dd08768198b08843740cc4934215a0662c82108d03314d1083e8198ab8841740cc5614209a0660f2a102d033079107d68198a4883df40cc55641ed94ae13342688d9a80ab015494e8443073e11b4237802585f200920f4c5b3131906ce09e84f5027d028e6eb8e5b0366354a04fc6e30c22120c051407fa066027c140807f12a101761b281ed03d23f441dc827503de07d43fc805c83eb191420041ef83de0d9462f41ef9f9607b41b281e91fa209ec0f785510a7507be0f6836503d23f441dc81f505d20b141e78c55016616320f4c1e91f9503be0a980ee83db3f2c1b282e9063e07a60e5844c83c340cc56d415fa066189c0af41c98aea08520c9c7ff00fe4a2a086d03303da043437e8192830f061c5e281891681061e0bf8186837b36840c48ca2830f065459e41759a36062463c4147830e064440b40f597a605fc5f74097a066025c07a40f181e216042bc80b50ac60692078d033016a16042bf85790c1e08440b28a9d15b62b7c35680f113de0f840e487c70a3612c455640f1a06606f42c08adf016a08442bc860f01e2051c56a8fe9230a07a489f81e10aba05d20a3d0330cce160456f80b515b61ab42bf8a9d0cb608442bc860f02ca1bdc3e3880d0d0e12c42538aad0ac2086420c89dd028e3c7c56981ef138906f6819858115be02d456d86ad0afe2a7432d85790c1e08440b281bd0dee1f1c40686870962129c55685610a3608640e4841913de1c245698667028e271478f81ef881217ac2e141e18cce149429084f903c2075433f903d0d0107a617883e50691)) (q (ReplayFast.packedGroup 6 0x3cc03280d501bb05747fd40d581b60e240cb8fbc817f00843728775161a102c06d881d0712063c7de4097a1b214f458640899e5a4a342cb4055855e0254045802f06e2000c47d86e50cc63bfc2c185810e3e15f43228087004223dc1e689070436245c492891d12360b8c35786d7026a02b4259869916de1a42017c7fb012a00bc06a87fb01f101260448316805f1fec04a80cb00aa1fec04580bf23de472c8b6803700ca054c0a680dd0092025c083802f02cd025e02a83e501aa00843fd8317012e02fc0458037029a032c825900302a601948b691cb23de340c67c802f02be15d436281e081bb02fc0458037029a032c82580210ff6015406a831707ca025c801857902a601948b691cb23de00bc0b380dd1a0615d40bc402f85e212dc14a82d7069641bc147854f0cc20e24017813a817f01541f280d500421fec18b809701960f3407b80e90af2483c94791d3017e0d6c000853f02a2051c1c48161804205840c881971ac105865b5812681d303dc02a83e501aa00843fd8317012e032c1e6808b043203a484e849d085600bc2bc81d681d300842bc80e9017e051c86c835b0d8103a6010849d21b21d7407440f78b62032a074c1db02e9035612985d70ff6094c3728461012a03461b081a481971fec100405581a20a64065825305e20e7c3fd80210116080402a8317031a025c06a837301d215d40b340e986e6080407c8577043200bc90740dd9452059a06ac16107c203c428a81b50372064418d8cfc81a30344384822080ab1fec372870904020bc4129839f011601542eb91bc81a31fec38489f081971fec04a40b184a61b942e984830319022e0fb83b90116472c8b68093014719ec8e481531f21024e32282fc81170ee400b40898916025a03bc6450dca1c24164402f800216c4070918b122100062bc84b70a5614b4297808900ee000401780930d024664330862505360904303800d20d607c439b84e4811316bc297852b0af61b8c044852f0a564544311802e8113153401786450906024c34086251e96109a000c5af0a5e14b401085790afa15ec25b86e304c60e84816807705020a2c1438279226a000404481cd0e120c5c04a80970d020a6c04583b9213a452446e80db024e341c19480ca811700844b880b111ba3022044c79d04e63e14079833915e901de297852b096e454473b846f0c462b8c01791ea80db00848168971019d016694c801f861a022a009c01f03a601b406e817301a2037400f84ab00b2412c03680bd01aa0b6401b8077239645b48fa81730afa03c42bd83f1085a0754009814d06960ae40858b2280ef0a9c8fa81730a9615f4367861101d1004e00983430112498a036c0dd003e1f7402c80d505b200dc825814d00d7074c2cc91cb23ea05cc010854b01e215ec25580a3085a01ac6a78e5d1cb2375430f848d09da01dc2bb821c80d71c7c01084e102be15d4173837280b7065c0ce8844803f037402d86650cce3d2c035801f01aa016401082d9098203dc86c929880b707f402c81f901ba01ac00f80d5059e008416c805b00da38a409f80b1081642ac33f41fd83f203740b9854d00d6007c06a82cf00b2008416c805b1c5202c4241919f241e33043bb847707fd07e606e801f01aa016416c831b01ef0b3c010813f007209f420588dd011742546db406d80b20b6400f80d501ba008486c80f3066649bc16184c1253101ae38f801f81ba007c16784f4803f016406a813f01ba03cc02c82d901aa05cc0b7808b21c23aac035909d066647d400f82cf1b7601b40fc80f70b62016416c80d500b609944e040f7811618dc27e80f680db01ac0368f1303fa091c103864b0bdd091e13f85190df218520fec293051a192c0fe41a7859e06ca065cb43019620fc09b803d05a63a3c3b68f23048e10ec6be81a7060a384a123ce231c220b346bd40dd81aa03720d4c19502fe06a206ec0dd060e0164010885f027a0c4486c840b069106fe0a6803682ef2b8c84c40dd81aa074c06e871f0df215f4370830700b203c42d785990042472c01b8065029a054c180840b02cb269c180819306fe140c32284710a1a11f41378a5d1d762a8c0b2865281bb0c1c02c8177006e01940a983010e12037415841b79c061b1415a4177860e01641f980370982054c5b141259b9a37dc0d68d4681f3164c07885968157153c09e82a10405016e02c8021037e08fc53080f90cc6016c02c8577150e190c2ba84751549016e010805902c602ac02d817300b203540e981771bcd03e602d8abd00b22b3c2bb834f0dc615d455280ff0496029c2ca405b8ac601661268337001e160415740558c8a2a6402c826b05b603e2023c10b0007008402a84eb074a28ec100857b0a4e196c18180470cce15e41ab8049012a000c2bb8ae7043209642434055867e0e942be8a3a808f15ec29389cd094215f41fa805b00aa011c09280c31e961ca2092c307015a03546a74047941e011c4a040558af20d5c25089cd0afa13ac123880f0e82149c1fa805b015a0c0c02a8161036e048c09241358d4204d21d2c3030ac623e209ac6a7143102460488134841f2adc27586fd041d088656b8220804b0bdc01243a38a162782112c2f104490df622d8045096e05a20c1c0ff240901060208183123d0dee89081fc854713c4367424384860a8a03fc8ed00fd040e372810282b3) (ReplayFast.packedGroup 6 0x40140228583004200d40388341080604140568181038208ea056c5630aee2a12048c9f705ea07d2038c02f073a024417582e4808f042c2c0871f006a198c3708583026601c40234091824a0ad40db86c503123392038c17300c616bc00780210b320fb405691cb0e120a9403880e52392267c0a9816480e30a948b691cb02e616bc009802124d604441918b31024a18040db40638cf60b74340404782e604cc0078021015a217c20583ed06921c2415240458b063bfc3fd85810cc60304740876f018601a4033801d0bca2c8a021c04706e22de201ac57d03a6018c021854b0b0e00d402286e10026003c06386cf00e247940d94063808615342a580450cc6116c14790e103a60824031813f0e3e021e0e891b480c700d4021854b08b6074c331854d051e0b941048dbb123d010e010808706fa018c2c48587006a01143fd8eff01222c4400180b701be40142838042816f400c3cd409180c600d4367408780c600d406e810e80c7018c3fd8035013e018c33186fb067a037c2c486630f3e3a247cd825500d2167c36f81390bd1018e03184630932190c2c486630dc202440748437010d02463cf87fe80c71624031837d06de3a2477f80c101d1018e03191df1d12037a031c1d3006a161c2c4871f07da039c19086e1008a49cc73a836d08a20de42418429211e00840dd806301ae0a7c07b406384ae024403180b701da0c9c08f831303cd03de2f8834881cf423c1b787091d120cc40aa80e681d3011458880d7804200d406980df0dc200d434940d38b4a034a046c3710006068a021cdd31a9a06b46fd4035806a3f3401a84990e3e1b8402183870722070a021c0450b0e14e43c38e6b188600d4370845300860ecc0ab80e90b1249cc38f85870dc20fa42488213253e0234136831f0a96039a046c71f09220fa42c486430b0e1a7404680e706820f72046c6630ad900d602286630b0e14e42c4871f1cd61b8406b808d0ff200d434080f70a963b74136863b03c6135a07bc0450b0e39ac29c8589006a08cc0ab855116261c7c06b808d0ff20cec38483e918861e1c07385f107b9039e0108307040a0dd40764035808a161c29c871f1cd6035c04683e90dc20a9c01a86370642004a01ac0450b0e14e49398e6b18860084908871f01ae02341f487f90e120cec3c3814101ce1b843668b1311c6046c01a836881cf152c21a85ad1021035e2fc8b7d212e1a0432287cc811b01142c38e6b0a721624060927324220084621871f0dc221e41bc808d0aa208cc589815102ae039c13680d701d30d4400940d7844e0e1406b81a3086a0d2417f845b142d039e2a585ad0d822a1a046c0450cc6161c29c8e6b0f0e1b8416f808d00260a3c2378549004a09b2046c645008a198c17982e0808b1c7c37084b7008a09b431f92730cc6039c00983ad06d60bb417782cb011a094407484ad04c2104c2df84070b0e16241c040e9808a18fc25b86e10cc649cc0738013075a0b2c1b5849681cf12dc136863f08b600bc25d82f707220b04237826e81a716741a68d39035a37c2050c2e506910116050801301a612dc38f82290089034e050801301a61c7a06fc0c7055d035630d80df15c5028625b83ad22a2035425b80e709ca12dc2c380a109bd039e25b845b01ee1b841d6826d05de03a408a857d0dc2161c007926f0e560ccc06386cd076618dc07340f781aa0422074c0d50dc212dc136830b09c9035625b83ad01aa454206ec6cf06b9035625b86e104da035422d89d50dc212dc13680d508b615f42c380dd003a10740078f0b1762031a06ec4b70dc209b4177845b02dd035617d85450931023625b86630dc2148c31f85f506a63b5473c826d082603547d684a9095a0eb412b84930576023206ac5f51f661b5205fd0051f1a0fd405a80fb01fa09640178341073902c653d8afe815b17c438483ec809b401484980fd009a05348e480ad0dca47841a287ff049102b60a681cf01c2472484980fd009a04b400781450be22b8c2a785e6813f3f2c009409b8de6302204bc8f10c15022e2fb884480ff272c167826c80ef07a40bd405587120e341dc8645005e094c372840b0162188c02a82c9233a3d2c033914f2466175c1bd405585aa119c3c6914f1dad00be017808b04a60154010809f013603c40018371012e472c825803701ca40140a9807700fe02fc77f85830c8a0b2c24a80dd01ee06b406a80e909da279c0568a9481ef33e40c2819d1a3a09cc6a340e99b2237ec0ce82731ca103766af8185033a368c1398dcc81ab37e46c68273033a393205fc07f005e026638483f4811311f4044407f80aa022c017800306e2027c04b803702a60084129870901320e5c03f8b5f0e3e015a04cc08b00aa1c7c04b802f00060dc404f80e5006e054c03b80210e12412c04c8f0f0092059c67c84d11a99027e02a8097011600dc0a9806503a645b48e5802f06e2000c12980f1013e2c7c480828b0e122b8c16585e707ea110a04fc0f104a6191457182cb0bce024c0b6854b013e0b5c10c857302cd027e328802f02d64a34384868106b205f42e6825d04bd025e045802f06e2000c02a802104a61b9404d80f1012e035405f80dd01b60e245bc819f033a32fc40e807d140e3aac2be854d00ca027c1fa40dd88161dd475590e101e6019406e40d58042068c2058b0a817f02fc0108eab21c2))) (q (q (ReplayFast.packedGroup 6 0x462718202801b001c0068015059e01ec1788011006e46942a187dd089a0b147628365240244841c483e506960cd47544037802a01ec11e8015000e00341678037041201263268072806f0054890801122da003403d82f1230a3f8482580bd037e0d2c10b894b0389004600a8007006e00440418ead1e9615ec0b8810101e60d0409f4037801a005403d82cf000e0f948c280730411004601b800d002a01ac006801500f60b3c003802101e200c40e486350b820d04172801100b100de00a91350b61005601b80f1001a001c00a85b10a6e012400985f10622185a024c0070dca3fa421e813d053a082201bc00d000e16bc7e58036801b0034024806d009e054c8e481eb0d022cc402680f1000e00fc3ff8ae315fe01c407c87a51532021430c83e30be201ba042c2e91fd20e7418a822d069501c68a8805280db001c01bc209002600dc8c282f1073a0194118404f801a01242d7916d000e013c030900722ae038400d8e9b05a22bd437280cd03f647542e6868080c300fc5718aff01a2016e4888052809f0ba433d855f063a3fa42f8404d809203c402681be80930034003804f027a17c47f487fb10263ab40a380490041013e00680f1000e0084096804f0be20a9442f8ead0691013e00686e50ff63fa402785b100b60354038404f809e1fec006800700b626dc39780c31ced013e0068fe90ff60084078812d03b605d4024c0490af6013a006c00d00f61fec02dc0f9009f0eec068400d8a96001c1a0800d0af6152c03d87fb05e20b3c0038021230a0214027917b0abe01243ff83970b760b9425f404f8af601ec8c282f1010a00340b587fb004216c4896804900b60582006c07b000e013c00685b1002e4272006c00700f6013c2a585af02a646948e487dd09be0c94030800d0d01018616787dd02a647248b687ff0151013e2a58340805715ec219859914de01240308d3b1ab235546888d49005608ac027406180920d8c10687cf05221bf4030400780da02d400380dd0165001e03680b300f6001c0089084816702cc00982f10192138c16280e8819302cc06482a90469032615480b30026094c0038ee103a6285455281071aee15d411f40b380da0b3c2e080b3034200ba059c1d3016601b40038173034e144c25b80ef205d02ce0368007242e01ea036c06d007e01b40038feb002602cc1ae406d8e12001c03682530d6d01b6003870900ba008400984c107e6077c03680c91bf901b600980070e1201741f981df004201b4064c163022501b600387090192004c02e83f303be1304010833f0af603dc03640c984ce004c02e83f303be032407c833f034a1bf4037855d03dd017637286e10dc613041f9821f17a5001e02e8007016b00bc03dc0b50025001e02e802f0042001c01f807b0e120fcc260811302c603dc5e9857b01d903de02490031a4101ee02e800700f601b6010802f007e044c0b180ed0af61c241f984c10a0a37a41a3806d035103b607c81a50bda0d8203dc03f0c8a1b8c0c380f905022a6202ec07b021603b402e801281db042c03d80e90ff611ec2ca40e98cde0f9c2c840dd8b5e3f2c05e86ce816b0b3c0b9809d8a96170203dc1290026138c05a920505e216d425e807b007603a406e90e101ee027407640f783a6084424e40ed83a60a042ed8a35154a08440f640e9897a004c1c48e770745024e32287ff1cfe024a073c5bd1f9502ae28983210155037e371827a81bb17041128012813b0a0404e86810c060d9a06bc2a50183120c1f7405b80420f3409f9105003f016c00f40958a7a3fc2020c21b008217cc0858094816f042c0174095924a1bf4020c929006a00fc020401181e20b3c008806b8b6200544824011827e072431a826d072606ca007c011001e004c03582f1077e004438f800f002601ac17887dd2392056c3678003005e077404a406b80263d447c1855e801f004407291c92316074c051815b029a05cc2bc806b001d00460728e9b2316074c0088f91063a3f440b9857d0e7100468b691cb0286074c00980e523163a6c008802f22f61f342af803f0e960254057c003140102a617591ab0bbe0e5a04dc0a9013606c2046c209027d01c62bc857b1e9603048a887e680a715f40858167043215cc04a404588aa1d6c34040238b16160c370835f24ba3d3422f81af0256008c1bb404389d6290437e8238807f160401a86630dc200fc3fd87f9008601c402280af00a501c638f803f0dc2198c01a85810ff6010c8b691cb0216004c1b5858307c6054c25c91c904ea2c8c08885f1021a1792029c00f02e6011433d85e70be2011e1528300808b004c1748af5063a17c43ab91b08087004c174800f02e616c40298813036617c417c91b0807f008438f83cd0b0200d408580471dfe00bc0228071008602dc8f68131011a00fc22d80170aa6134c24e80c3854216c205bc581006a198c93580b70706091205bc66324d6010c0388047021601142c18eff004200d4122808d08b60bac25c85810cc61b842d886810aa24534029835502b21d6c1e08fbb2199010e038810b008e011401780210b021c7c01a8f8f0a7a005c172804280e3042c023802f1dfe00d48e5916d0abe1b7c03891211dde071c85040718cc6011c77f810b005e157c935803509a6042c023802f0cc63bfc2af926b200e472c8b681110ffe1b7c03185af0b02) (ReplayFast.packedGroup 6 0xb400a805280030144000835c8007001c00183f10006002400580f324de25c40038fb102e6004c16780210a96017c04784148017002c001c0070006026400082010012000c1c48017001a3a8c151400d8006001c2798009079a000400680870939000e00080030402002400380110032006c89387e30d9d006e02c80210012006c104803b00aa025c045859d022d006e00482cf004204fc01c840b003d0066008800300120b3c00085950b22029c0b6847b014a0232008c00100060804004909d21c23a8c62685950b22080c23d82088007002400b838f1efa0bac00184a3001200042008643236a031c00382110ce60764013400380020024167859308c201d2000c0090006004400c897102e616c44828001000e017c2f880328033000c27885b08023001c1f88003001206ac15b40038216002c3728009000e00bc001801123be2c5c09f864d071e006476e80b1010602ec2bd83b10036090c777863f0202457c3e880d88023002c0088009005e000c7c8838f0c9a1b9400c82970037002404180eb02e100660108007006213fc04a4011801600bc0018f91001209a43268011071e0e84372800711da3ab48da8b170cda00f47a784710c86118403280211d3a04dc0e681b101161fd446e80f100ae08bc01481270096119404d84a4802300243ba8ead162e0194004800700423a7406d4003800e0dc4001820905ca2c9a005c009000e0fc402f8173007219cc2a5807e8013002c384801b0032002c00891e1007e0022008c01d0016006c8f08019007e004400380f10042401438483f70ea6044c0b180f717a6369c2bd84610091007608580188037006400580b7002500660e9801880130024003802280330064004813d0016002414088128033006c0058009000e006400e91e100471d4c1f78504803b031c0e580190036002c3228011000e004c35b840107ea01dc01d86930045006e384800a8033228c005c019001209dc085800a8033002c08580070032004414284f3001617c4372837f01c6453c033806904120bac0048169085e00dc052801d003610740fd84e7004a0c7a01bc007135a0c24196402582b21a02005c019002200942f88285006e00642f8805100220a140128009000e0d742d78063017e0fd44808043008e0aac8e4800b009a066c6b3832b1ab501361418ca080170624005404780120182012c009102601441008ead003208242f882eb0dca00441428009000e03c427983f506fe01740cc926323be168c18f863f1d79006600880251f5e00240238011009a401c321915701020b2c00380191f1a3ab401080251f5e0a94196805f1455009600980110736009401b804d801204f201bc6e5000e0384279837e804b002417283008023064c026801102161ffc3cf8398802318bc3168007006e0094008802f09061d4c028c03f06b9004602886250c3a088c0048011041217c41c58259098e1ffa008c05100d600dc004830100220b92035c0e11eed01460c9804d8012204a01bc35d000e00fc0268b85007e00dc317862d0012001c1f780d704b6103a026c62f0c5a001c01780c0806f001c1c383ef049e17c2012c6250c3a0024282803722da19fc07282710fd617c2011c0510041002600481eb004900260128007001200fc0108fb101e2008c75680cf009a1b9427983f504b201742ab804e80bb00fc3218088809b001c7d88021004a00240118ead019e00fc1f840238216008401f8007005e0fc402f80cf01ea102a004c05d004a008c003804d0042448c23480090b22152419683a280bb01340128b5308150136063804d00b3072c07f404da40a29d41d14023804a001c37080230b3600847d8840b018e04bc0694023806a031c2c7802304f5009601291f100b201340a4817721ed01361de86e10099016601f920f01f101361de80c7006a060c2c74025809a037c03a83a3006a4544234846f08da016442f80c7061e10bc012801280b3013403a83a322a20524571404d8216016407880071f62008402685af15c601c402482b500da001c7d8805d0d8a01aa036ccaf031236ba035cda30312329202ec00700c5013602c80f1000e3ec4010804d009216c41508ae30a9d0166078803f000e3ec40108149009a010c091820e809f02b41058561047501360de817f032a3282024c0070122048c54185610aee085201bcb63031616aa016c07d002647d408f828908490056244841f083614c42ec80f880233eac152400d8b22112c9024007806e004400a8fe100261fec024800d03a6001c09f802d236a01f4026912101f22d94247914f087101360248015002200dc7f0823d0025012600a8011001a2e3200ac00d000e17c406585f10dca082402486e5002a05a4162842f046e1642008c007002208242f886e501ce001c0088209062a17c418c8103065e0132008c011006d01360068200806f00341ae4011801a074c008844d059e0c42008c01500220d1c096814b21b21b8437182cf00ba140490080f90c42180c05c8078802b0bc41748012802300340e98015006e013404f8feb002101360069204806f00340e9800700421b8c162843d00ca00dc7f58fe91e1a02ac05d80a0806f00340038013055a1d1a00ac00d03a6001c16780f3002a0b1404e811c802b03cc1678173224207948b19185002204740dd91b320da48041a585cb0241)) (q (ReplayFast.packedGroup 4 0x2438f83cd044e0a5c467849d1ea60a8a003c0050006002c0028009002e0e2438f400580161b940048007001a0e241c9839503a6004401f800f002a004c7c882bd01e6054c08c8b31029e00143ac4015801a001c0e9803f0131004e0058009001a0b948bd81d30fba00441c48007021602ba007c00b0012003400381d3007e0fd41c480a3001e0b54172400d83a6002c004800d0022042c01780151f220e3c1758045063e004c07284c722f647240ad8019241e016a00cc667001600bc3728007237a07ec31f90831de609bc06a82c6802b004c004820905ca003a009c535002200340038009001600bc8bd801304120b940574013801600bc8e5916d03a61a04008800d00120bac18f8013253e05f4890805320962442009c00d0022002c175831f0026074c01f87ff0c7e07cc54c81ff0b2d004e07881d28023001c0e9916d02163e5a006c00b00121f7407982bf03a6462c01f9099001a03ac07c400d83a615ec027400b80220034085800a8023002401a8172801b074c001400b8002002c01f81d2801700048258007001200041598013001603cc0a991a520ba13241ae82bf01e200840f5814922da472c0b991f507e2462c7ba8aff01261a047cb80c5221641f490f802a80170004004800703a645b48e5817323ea12ac2bc8f971222) (ReplayFast.packedGroup 1 0x41000a001c001803500020024870800b0dca1c7c1e6849d00fa0a5c0b84001801a0014000400d8016001400380030dca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26774 : (runProg 6 (evenMask 217) (s26774,get4 s26774 0) p26774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26774 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,Z5312,Z916,Z916⟩,⟨(R u65 Z1698 65),Z6350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2707,(R Z7356 u104 104),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4439 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R (R Z5588 u32 32) u96 96),Z1116,Z1116⟩,⟨(R (R Z1972 u104 104) u110 110),Z6722,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4794 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,Z5705,Z1302,Z1302⟩,⟨(R u111 Z2233 111),Z6894,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 Z3270 64)⟩,⟨⟨Z657,(R Z4978 u79 79),Z657,Z657⟩,⟨Z1471,(R Z6080 u104 104),Z1471,Z1471⟩,⟨(R u111 Z2433 111),Z7085,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z5368,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1763,(R Z6426 u104 104),Z1763,Z1763⟩,⟨(R u117 Z2743 117),Z7435,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4476,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1146,(R (R Z5608 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2032,Z6748,Z2032,Z2032⟩,(R u57 Z2947 57)⟩,⟨⟨Z493,(R (R (R Z4832 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨(R Z1339 u122 122),Z5794,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2273,Z6923,Z2273,Z2273⟩,Z3384⟩,⟨⟨Z706,(R Z5014 u79 79),Z706,Z706⟩,⟨Z1500,(R Z6146 u104 104),Z1500,Z1500⟩,⟨(R u64 (R u46 Z2468 46) 64),Z7173,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4118 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5440 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z6534,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7525 u104 104),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z332 u79 79),Z4584,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1178,(R (R Z5629 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z6783,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z560 4),(R Z4863 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,Z5972,Z1375,Z1375⟩,⟨Z2293,Z6973,Z2293,Z2293⟩,Z3465⟩,⟨⟨Z771,(R (R Z5120 u32 32) u96 96),Z771,Z771⟩,⟨(R (R Z1547 u78 78) u96 96),Z6226,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2576,Z7197,Z2576,Z2576⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4344,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1070,(R (R Z5514 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1903 117),Z6622,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7754 u104 104),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4704,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,Z5655,Z1235,Z1235⟩,⟨(R (R Z2185 u110 110) u122 122),Z6839,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z599,(R Z4922 u79 79),Z599,Z599⟩,⟨Z1422,Z6034,Z1422,Z1422⟩,⟨(R u46 Z2357 46),Z7043,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3531⟩,⟨⟨(R u65 Z845 65),Z5234,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1573,Z6294,Z1573,Z1573⟩,⟨Z2649,(R Z7278 u104 104),Z2649,Z2649⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R Z5327 u32 32) u96 96),Z935,Z935⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,⟨(R u53 Z2728 53),Z7399,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4446 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1121,(R (R Z5592 u32 32) u96 96),Z1121,Z1121⟩,⟨(R (R Z1976 u104 104) u110 110),Z6731,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2920 57)⟩,⟨⟨Z461,(R Z4811 u78 78),Z461,Z461⟩,⟨Z1315,Z5723,Z1315,Z1315⟩,⟨Z2245,Z6904,Z2245,Z2245⟩,Z3337⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1476,Z6102,Z1476,Z1476⟩,⟨(R u111 Z2441 111),Z7118,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z5411,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,Z6462,Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z7444,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z4504,Z281,Z281⟩,⟨Z1158,(R (R Z5612 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2055 u56 56),Z6755,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2955 57)⟩,⟨⟨Z517,(R (R (R Z4837 u32 32) u78 78) u96 96),Z517,Z517⟩,⟨Z1347,Z5835,Z1347,Z1347⟩,⟨Z2278,Z6933,Z2278,Z2278⟩,Z3412⟩,⟨⟨Z711,(R Z5033 u79 79),Z711,Z711⟩,⟨Z1508,Z6170,Z1508,Z1508⟩,⟨Z2472,Z7180,Z2472,Z2472⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4204 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z5452,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R Z6546 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),(R Z7599 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4616,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,(R (R Z5633 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2136,Z6788,Z2136,Z2136⟩,Z3098⟩,⟨⟨(R u4 Z566 4),(R Z4876 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1390 u123 123),Z5986,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u111 Z2332 111),Z6983,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3472⟩,⟨⟨(R Z782 u32 32),Z5176,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1551 u78 78),Z6242,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2598,Z7227,Z2598,Z2598⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4368,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1098,(R (R Z5519 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1911 117),Z6636,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2843 117)⟩,⟨⟨Z387,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z387,Z387⟩,⟨(R u121 Z1265 121),Z5664,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6851,Z2189,Z2189⟩,(R u64 Z3173 64)⟩,⟨⟨Z615,(R Z4927 u79 79),Z615,Z615⟩,⟨Z1430,Z6044,Z1430,Z1430⟩,⟨(R u46 Z2361 46),Z7057,(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3545⟩,⟨⟨Z882,(R (R Z5240 u32 32) u96 96),Z882,Z882⟩,⟨Z1594,Z6310,Z1594,Z1594⟩,⟨(R Z2665 u123 123),Z7298,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R Z5343 u32 32) u96 96),Z942,Z942⟩,⟨Z1744,Z6394,Z1744,Z1744⟩,⟨(R u53 Z2735 53),Z7404,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,(R (R Z4460 u32 32) u96 96),Z248,Z248⟩,⟨Z1125,(R (R Z5597 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z1998 u47 47),Z6735,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2929 57)⟩,⟨⟨Z470,(R Z4824 u78 78),Z470,Z470⟩,⟨Z1322,Z5766,Z1322,Z1322⟩,⟨Z2264,Z6908,Z2264,Z2264⟩,Z3352⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1484,Z6114,Z1484,Z1484⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7123,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5429,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,Z6486,Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z7453,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z303,Z4520,Z303,Z303⟩,⟨Z1164,(R (R Z5618 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u57 Z2089 57),Z6764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z544 u79 79),(R Z4843 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1363,Z5927,Z1363,Z1363⟩,⟨Z2282,Z6937,Z2282,Z2282⟩,Z3418⟩,⟨⟨Z719,(R Z5054 u79 79),Z719,Z719⟩,⟨Z1518,Z6196,Z1518,Z1518⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7189,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4272,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z5496,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z6570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),Z7692,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4644,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5638 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u46 Z2149 46),Z6819,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u68 Z581 68),(R Z4882 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z6002,Z1394,Z1394⟩,⟨(R u46 Z2349 46),Z6994,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3489⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5209 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1565,Z6256,Z1565,Z1565⟩,⟨(R Z2608 u122 122),(R Z7242 u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4420,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1104,Z5559,Z1104,Z1104⟩,⟨Z1924,(R Z6666 u104 104),Z1924,Z1924⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5669,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u47 47),(R Z6869 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4952 u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1442 u96 96),Z6058,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u46 Z2365 46),Z7063,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3563⟩,⟨⟨Z897,(R (R Z5246 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1602 u79 79) u96 96),Z6318,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2670,Z7302,Z2670,Z2670⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3970,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5349 u32 32) u96 96),Z967,Z967⟩,⟨Z1755,Z6416,Z1755,Z1755⟩,⟨(R u117 Z2739 117),Z7424,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,(R (R Z4466 u32 32) u96 96),Z254,Z254⟩,⟨Z1129,(R (R Z5601 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u111 Z2020 111),Z6740,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4828 u32 32) u78 78) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1331,Z5786,Z1331,Z1331⟩,⟨Z2268,Z6912,Z2268,Z2268⟩,Z3359⟩,⟨⟨Z669,(R Z4992 u79 79),Z669,Z669⟩,⟨Z1496,Z6133,Z1496,Z1496⟩,⟨Z2454,Z7132,Z2454,Z2454⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4092 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5434 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z6508,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),Z7459,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z317,Z4552,Z317,Z317⟩,⟨Z1173,(R (R Z5623 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u121 Z2117 121),Z6770,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z551 4),(R Z4848 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,Z5962,Z1368,Z1368⟩,⟨Z2289,Z6941,Z2289,Z2289⟩,Z3425⟩,⟨⟨Z758,(R (R Z5102 u32 32) u96 96),Z758,Z758⟩,⟨Z1531,Z6208,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7193,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4324,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z6602,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),Z7734,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4672,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1218 120),(R (R Z5646 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2166,Z6830,Z2166,Z2166⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z589 68),(R Z4901 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),Z6010,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2353 46),Z7004,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3500⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5222 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1569,(R Z6270 u104 104),Z1569,Z1569⟩,⟨Z2634,Z7258,Z2634,Z2634⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4430 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,Z5570,Z1110,Z1110⟩,⟨(R u46 Z1942 46),Z6716,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4773 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5685,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2220 111),Z6890,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z653,(R (R (R Z4966 u32 32) u79 79) u96 96),Z653,Z653⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨(R u111 Z2428 111),Z7073,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3575⟩,⟨⟨Z911,Z5266,Z911,Z911⟩,⟨(R u1 Z1663 1),(R Z6328 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2697 120),Z7346,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5314 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2709 120),Z7357,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4440 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,(R (R Z5589 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z1973 u104 104),Z6724,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z436,(R Z4796 u78 78),Z436,Z436⟩,⟨Z1305,Z5719,Z1305,Z1305⟩,⟨(R Z2239 u123 123),Z6896,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u64 Z3276 64)⟩,⟨⟨Z658,(R (R (R Z4979 u32 32) u79 79) u96 96),Z658,Z658⟩,⟨Z1473,Z6082,Z1473,Z1473⟩,⟨(R u111 Z2435 111),Z7087,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5375,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1764,(R Z6428 u104 104),Z1764,Z1764⟩,⟨(R u117 Z2744 117),Z7437,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,Z4488,Z277,Z277⟩,⟨Z1151,(R (R Z5609 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2052,Z6749,Z2052,Z2052⟩,(R u57 Z2949 57)⟩,⟨⟨Z512,(R (R (R Z4833 u32 32) u78 78) u96 96),Z512,Z512⟩,⟨(R Z1340 u122 122),Z5814,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2274,Z6924,Z2274,Z2274⟩,Z3385⟩,⟨⟨Z707,(R Z5019 u79 79),Z707,Z707⟩,⟨Z1505,(R Z6148 u104 104),Z1505,Z1505⟩,⟨(R u46 Z2469 46),Z7177,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4120 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5441 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z6536,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7526,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z333 u79 79),Z4588,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1179,(R (R Z5630 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2126 121),Z6784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z561 4),(R Z4865 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1378,Z5974,Z1378,Z1378⟩,⟨Z2294,Z6975,Z2294,Z2294⟩,Z3469⟩,⟨⟨(R Z779 u32 32),(R (R Z5121 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1548 u96 96),Z6234,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2581,Z7217,Z2581,Z2581⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4352,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,(R (R Z5515 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1905 117),(R Z6630 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7771,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4708,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),Z5660,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u122 122),(R Z6842 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z602,(R Z4923 u79 79),Z602,Z602⟩,⟨Z1423,Z6036,Z1423,Z1423⟩,⟨(R u46 Z2358 46),Z7044,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3536⟩,⟨⟨(R u65 Z851 65),(R (R Z5235 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1578 u32 32),Z6298,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2660 u123 123),Z7294,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5340 u32 32) u96 96),Z938,Z938⟩,⟨Z1729,Z6370,Z1729,Z1729⟩,⟨(R u53 Z2729 53),Z7400,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4447 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1122,(R (R Z5593 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,(R u57 Z2926 57)⟩,⟨⟨Z462,(R (R (R Z4813 u32 32) u78 78) u96 96),Z462,Z462⟩,⟨Z1317,Z5730,Z1317,Z1317⟩,⟨Z2248,Z6905,Z2248,Z2248⟩,Z3339⟩,⟨⟨(R u46 Z662 46),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1478,Z6106,Z1478,Z1478⟩,⟨(R u111 Z2444 111),Z7119,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4024 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z5416,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,Z6466,Z1803,Z1803⟩,⟨(R u117 Z2749 117),(R Z7447 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z289,Z4508,Z289,Z289⟩,⟨Z1160,(R (R Z5614 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2056 u56 56),Z6756,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z540 u79 79),(R Z4839 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1349,Z5836,Z1349,Z1349⟩,⟨Z2279,Z6934,Z2279,Z2279⟩,Z3413⟩,⟨⟨Z713,(R Z5034 u79 79),Z713,Z713⟩,⟨Z1509,Z6174,Z1509,Z1509⟩,⟨(R u64 Z2473 64),Z7181,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4228,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z5478,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z6548 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),Z7688,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4620,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R (R Z5635 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u46 Z2137 46),Z6791,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u68 Z574 68),(R Z4878 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1391 u123 123),Z5990,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u111 Z2334 111),(R Z6986 u104 104),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3473⟩,⟨⟨(R Z783 u32 32),Z5191,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6246,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2599,Z7229,Z2599,Z2599⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4372 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,(R (R Z5520 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1913 117),Z6646,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4744 u78 78) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5665,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2193,Z6858,Z2193,Z2193⟩,(R u64 (R u46 Z3174 46) 64)⟩,⟨⟨Z644,(R Z4934 u79 79),Z644,Z644⟩,⟨Z1435,Z6046,Z1435,Z1435⟩,⟨(R u46 Z2362 46),Z7058,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3546⟩,⟨⟨Z885,(R (R Z5241 u32 32) u96 96),Z885,Z885⟩,⟨Z1597,Z6312,Z1597,Z1597⟩,⟨Z2666,Z7299,Z2666,Z2666⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3889,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R Z5344 u32 32) u96 96),Z961,Z961⟩,⟨Z1746,Z6402,Z1746,Z1746⟩,⟨(R u53 Z2736 53),(R Z7405 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,(R (R Z4462 u32 32) u96 96),Z249,Z249⟩,⟨Z1126,(R (R Z5598 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z2003 u47 47),Z6737,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2939 121)⟩,⟨⟨Z476,(R Z4825 u78 78),Z476,Z476⟩,⟨Z1325,Z5768,Z1325,Z1325⟩,⟨Z2265,Z6909,Z2265,Z2265⟩,Z3353⟩,⟨⟨Z666,(R (R (R Z4988 u32 32) u79 79) u96 96),Z666,Z666⟩,⟨Z1485,Z6118,Z1485,Z1485⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7128,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3606⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4040 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5431 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,Z6494,Z1816,Z1816⟩,⟨Z2753,Z7454,Z2753,Z2753⟩⟩,⟨⟨Z304,Z4528,Z304,Z304⟩,⟨Z1165,(R (R Z5619 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z6766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z545 u79 79),(R Z4844 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1364,Z5954,Z1364,Z1364⟩,⟨Z2284,Z6938,Z2284,Z2284⟩,Z3420⟩,⟨⟨Z722,(R Z5055 u79 79),Z722,Z722⟩,⟨Z1519,Z6197,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7190,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4296,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z5500,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),(R Z6578 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z7699 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),Z4648,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5641 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2151,(R Z6823 u104 104),Z2151,Z2151⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z4883 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1396,Z6004,Z1396,Z1396⟩,⟨(R u46 Z2350 46),(R Z6995 u104 104),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3493⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z5215,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1566,Z6260,Z1566,Z1566⟩,⟨(R Z2611 u122 122),Z7243,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨Z175,(R (R Z4422 u32 32) u96 96),Z175,Z175⟩,⟨Z1105,Z5563,Z1105,Z1105⟩,⟨(R u46 Z1935 46),Z6682,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z418 65),(R Z4756 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5670,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2215 u47 47),Z6884,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4953 u32 32) u79 79) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1443 u96 96),Z6060,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u46 Z2366 46),Z7068,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3566⟩,⟨⟨Z899,Z5247,Z899,Z899⟩,⟨(R (R Z1603 u79 79) u96 96),Z6322,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2691 u56 56),Z7315,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3987 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,(R (R Z5350 u32 32) u96 96),Z968,Z968⟩,⟨Z1760,Z6418,Z1760,Z1760⟩,⟨(R u117 Z2740 117),Z7425,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z258,(R (R Z4467 u32 32) u96 96),Z258,Z258⟩,⟨Z1134,(R (R Z5605 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u111 Z2021 111),Z6741,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2943 121)⟩,⟨⟨Z490,(R (R (R Z4829 u32 32) u78 78) u96 96),Z490,Z490⟩,⟨(R Z1336 u122 122),Z5787,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2269,Z6917,Z2269,Z2269⟩,Z3373⟩,⟨⟨(R u46 Z670 46),(R Z4994 u79 79),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1497,Z6136,Z1497,Z1497⟩,⟨(R u46 Z2465 46),Z7137,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4096 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5435 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z6510 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R Z7474 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4556,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1174,(R (R Z5624 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u121 Z2119 121),Z6774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z554 4),(R Z4860 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1370,Z5966,Z1370,Z1370⟩,⟨Z2290,Z6950,Z2290,Z2290⟩,Z3427⟩,⟨⟨Z759,Z5108,Z759,Z759⟩,⟨Z1533,(R Z6210 u104 104),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7194,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4328,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R (R Z5510 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R Z6606 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R Z7735 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4676,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1221 120),(R (R Z5650 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2171,Z6831,Z2171,Z2171⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z590 68),(R Z4902 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1418,Z6012,Z1418,Z1418⟩,⟨(R u46 Z2354 46),Z7037,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3505⟩,⟨⟨(R u1 Z814 1),Z5224,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1570,(R Z6272 u104 104),Z1570,Z1570⟩,⟨Z2635,(R Z7259 u104 104),Z2635,Z2635⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4432 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,Z5585,Z1113,Z1113⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5687,Z1288,Z1288⟩,⟨(R u111 Z2222 111),Z6891,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z654,(R Z4972 u79 79),Z654,Z654⟩,⟨Z1450,Z6074,Z1450,Z1450⟩,⟨(R u111 Z2429 111),Z7075,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3579⟩,⟨⟨Z913,Z5297,Z913,Z913⟩,⟨(R u65 Z1689 65),Z6330,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2699 120),Z7348,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z5317,Z924,Z924⟩,⟨(R u65 Z1703 65),Z6362,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2710 120),(R Z7364 u104 104),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4444 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,(R (R Z5590 u32 32) u96 96),Z1118,Z1118⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6725 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2916 57)⟩,⟨⟨Z440,(R Z4799 u78 78),Z440,Z440⟩,⟨Z1310,Z5720,Z1310,Z1310⟩,⟨Z2242,Z6901,Z2242,Z2242⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1474,Z6084,Z1474,Z1474⟩,⟨(R u111 Z2438 111),(R Z7089 u104 104),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z5397,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R Z7438 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4492,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1155,(R (R Z5610 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2053 u56 56),Z6753,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2951 57)⟩,⟨⟨Z514,(R (R (R Z4835 u32 32) u78 78) u96 96),Z514,Z514⟩,⟨Z1341,Z5816,Z1341,Z1341⟩,⟨Z2275,Z6925,Z2275,Z2275⟩,Z3386⟩,⟨⟨Z708,(R Z5020 u79 79),Z708,Z708⟩,⟨Z1506,Z6150,Z1506,Z1506⟩,⟨(R u64 (R u46 Z2470 46) 64),Z7178,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4128,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5442 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z6538,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7578,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨Z1180,(R (R Z5631 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2128 121),Z6786,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z563 4),(R Z4866 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1379,Z5978,Z1379,Z1379⟩,⟨Z2295,(R Z6976 u104 104),Z2295,Z2295⟩,Z3470⟩,⟨⟨Z780,(R (R Z5125 u32 32) u96 96),Z780,Z780⟩,⟨(R (R Z1549 u78 78) u96 96),Z6236,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2582,Z7218,Z2582,Z2582⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4360,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R (R Z5516 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z6632 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u68 Z377 68),Z4724,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5661,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6843,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z603,(R (R (R Z4924 u32 32) u79 79) u96 96),Z603,Z603⟩,⟨Z1424,Z6038,Z1424,Z1424⟩,⟨(R u46 Z2359 46),Z7053,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3540⟩,⟨⟨(R u65 Z854 65),(R (R Z5237 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1590,Z6302,Z1590,Z1590⟩,⟨(R Z2661 u123 123),Z7296,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5341 u32 32) u96 96),Z940,Z940⟩,⟨Z1734,Z6374,Z1734,Z1734⟩,⟨(R u53 Z2731 53),Z7401,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,(R (R Z4448 u32 32) u96 96),Z225,Z225⟩,⟨Z1123,(R (R Z5595 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1984,Z6733,Z1984,Z1984⟩,(R u57 Z2927 57)⟩,⟨⟨Z464,(R Z4819 u78 78),Z464,Z464⟩,⟨Z1319,Z5759,Z1319,Z1319⟩,⟨Z2254,Z6906,Z2254,Z2254⟩,Z3341⟩,⟨⟨Z663,(R (R (R Z4984 u32 32) u79 79) u96 96),Z663,Z663⟩,⟨Z1479,Z6108,Z1479,Z1479⟩,⟨(R u111 Z2448 111),Z7121,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5418 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,(R Z6470 u104 104),Z1813,Z1813⟩,⟨(R u117 Z2750 117),Z7448,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z301,Z4512,Z301,Z301⟩,⟨Z1161,(R (R Z5615 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2083,(R Z6758 u104 104),Z2083,Z2083⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z541 u79 79),(R Z4841 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1355,Z5861,Z1355,Z1355⟩,⟨Z2280,Z6935,Z2280,Z2280⟩,Z3415⟩,⟨⟨Z716,(R Z5035 u79 79),Z716,Z716⟩,⟨Z1510,Z6178,Z1510,Z1510⟩,⟨(R u64 Z2474 64),(R Z7182 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4244,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5479,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z6552,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),Z7690,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4632,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1205 u56 56),(R (R Z5636 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u46 Z2147 46),Z6796,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u68 Z577 68),(R Z4880 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1392 u123 123),Z5994,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u111 Z2336 111),Z6987,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3475⟩,⟨⟨(R Z784 u32 32),(R (R Z5195 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1553,Z6250,Z1553,Z1553⟩,⟨Z2602,Z7238,Z2602,Z2602⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4412,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,Z5556,Z1101,Z1101⟩,⟨(R u117 Z1914 117),(R Z6654 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5666,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6863 u104 104),Z2198,Z2198⟩,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z645,(R Z4938 u79 79),Z645,Z645⟩,⟨Z1436,Z6052,Z1436,Z1436⟩,⟨(R u46 Z2363 46),Z7059,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3547⟩,⟨⟨Z888,(R (R Z5244 u32 32) u96 96),Z888,Z888⟩,⟨(R (R Z1600 u79 79) u96 96),Z6314,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2668,Z7300,Z2668,Z2668⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R (R Z5345 u32 32) u96 96),Z964,Z964⟩,⟨Z1749,Z6410,Z1749,Z1749⟩,⟨(R u117 Z2737 117),Z7414,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,(R (R Z4464 u32 32) u96 96),Z250,Z250⟩,⟨Z1127,(R (R Z5599 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u111 Z2014 111),Z6738,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z2940 121)⟩,⟨⟨Z482,(R (R (R Z4826 u32 32) u78 78) u96 96),Z482,Z482⟩,⟨Z1326,Z5769,Z1326,Z1326⟩,⟨Z2266,Z6910,Z2266,Z2266⟩,Z3355⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1487,Z6126,Z1487,Z1487⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7129,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5432 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,Z6500,Z1817,Z1817⟩,⟨(R u53 Z2758 53),(R Z7455 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z306,Z4544,Z306,Z306⟩,⟨Z1169,(R (R Z5620 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u121 Z2112 121),Z6768,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3012 57)⟩,⟨⟨Z546,(R Z4846 u78 78),Z546,Z546⟩,⟨Z1366,Z5956,Z1366,Z1366⟩,⟨Z2285,Z6939,Z2285,Z2285⟩,Z3422⟩,⟨⟨(R Z729 u47 47),(R (R Z5060 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1520,Z6202,Z1520,Z1520⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7191,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4312,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z5507,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R Z6580 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z7706 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4652,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1212 120),(R (R Z5642 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u46 Z2154 46),Z6824,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3105⟩,⟨⟨(R u68 Z586 68),(R Z4887 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1397,(R Z6006 u104 104),Z1397,Z1397⟩,⟨(R u46 Z2351 46),Z7002,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3495⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5219,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1567,Z6262,Z1567,Z1567⟩,⟨Z2613,Z7248,Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4424 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1107,Z5564,Z1107,Z1107⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z421 65),(R Z4761 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5680,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2216 111),Z6885,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3211⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4964 u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1445 u96 96),Z6062,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u46 Z2367 46),Z7071,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3568⟩,⟨⟨Z901,Z5250,Z901,Z901⟩,⟨(R (R Z1604 u79 79) u96 96),Z6324,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u120 Z2693 120),Z7334,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3988 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5351 u32 32) u96 96),Z969,Z969⟩,⟨Z1761,Z6422,Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z7428 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,(R (R Z4468 u32 32) u96 96),Z270,Z270⟩,⟨Z1135,(R (R Z5606 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u111 Z2023 111),(R Z6742 u104 104),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1337 u122 122),Z5788,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2271,Z6921,Z2271,Z2271⟩,Z3375⟩,⟨⟨(R u46 Z671 46),(R Z4995 u79 79),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1498,Z6138,Z1498,Z1498⟩,⟨(R u64 (R u46 Z2466 46) 64),Z7140,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4112 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5436 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z6512 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z7516 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4564,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1176,(R (R Z5625 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 Z2121 121),Z6781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3052⟩,⟨⟨(R u4 Z555 4),(R Z4861 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1372,Z5968,Z1372,Z1372⟩,⟨Z2291,Z6952,Z2291,Z2291⟩,Z3428⟩,⟨⟨Z760,(R (R Z5118 u32 32) u96 96),Z760,Z760⟩,⟨Z1535,(R Z6212 u104 104),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7195,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4336,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z5511 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),Z6610,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),Z7736,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4692,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1224 120),(R (R Z5651 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,Z6832,Z2177,Z2177⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z592 68),(R Z4903 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1419 u32 32),Z6022,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2355 46),Z7038,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3527⟩,⟨⟨(R u65 Z840 65),Z5232,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1571,Z6274,Z1571,Z1571⟩,⟨Z2639,Z7260,Z2639,Z2639⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4436 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,Z5586,Z1114,Z1114⟩,⟨Z1969,Z6720,Z1969,Z1969⟩,(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨(R u65 Z428 65),(R Z4787 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,Z5688,Z1299,Z1299⟩,⟨Z2224,Z6892,Z2224,Z2224⟩,(R u64 Z3265 64)⟩,⟨⟨Z655,(R Z4976 u79 79),Z655,Z655⟩,⟨Z1469,Z6076,Z1469,Z1469⟩,⟨(R u111 Z2430 111),(R Z7076 u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3581⟩,⟨⟨Z914,Z5310,Z914,Z914⟩,⟨(R u65 Z1692 65),Z6332,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2703 120),Z7353,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z5324,Z926,Z926⟩,⟨Z1706,Z6364,Z1706,Z1706⟩,⟨Z2716,Z7365,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4445 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,(R (R Z5591 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z1975 u110 110),Z6726,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2917 57)⟩,⟨⟨Z459,(R (R (R Z4800 u32 32) u78 78) u96 96),Z459,Z459⟩,⟨Z1313,Z5722,Z1313,Z1313⟩,⟨Z2243,Z6902,Z2243,Z2243⟩,(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩,⟨⟨Z660,(R (R (R Z4981 u32 32) u79 79) u96 96),Z660,Z660⟩,⟨Z1475,Z6094,Z1475,Z1475⟩,⟨(R u111 Z2439 111),Z7113,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4012 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z5407,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z6454,Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z7439,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4496,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1157,(R (R Z5611 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2054 u56 56),Z6754,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2953 57)⟩,⟨⟨Z515,(R (R (R Z4836 u32 32) u78 78) u96 96),Z515,Z515⟩,⟨Z1346,Z5821,Z1346,Z1346⟩,⟨Z2276,(R Z6926 u104 104),Z2276,Z2276⟩,Z3390⟩,⟨⟨Z710,(R Z5029 u79 79),Z710,Z710⟩,⟨Z1507,Z6162,Z1507,Z1507⟩,⟨(R u64 Z2471 64),Z7179,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4160,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),Z5446,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z6542,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),Z7588,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4612,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z5632 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2131,(R Z6787 u104 104),Z2131,Z2131⟩,Z3072⟩,⟨⟨(R u4 Z564 4),(R Z4868 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1389 u123 123),Z5982,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2321 u47 47),Z6982,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3471⟩,⟨⟨(R Z781 u32 32),(R (R Z5126 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6238,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2585,Z7220,Z2585,Z2585⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4364,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,(R (R Z5518 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1909 117),Z6634,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R Z384 u104 104),Z4728,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1248 57),Z5663,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6846,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3158⟩,⟨⟨Z609,(R Z4925 u79 79),Z609,Z609⟩,⟨Z1429,Z6042,Z1429,Z1429⟩,⟨(R u46 Z2360 46),Z7055,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3543⟩,⟨⟨Z859,(R (R Z5238 u32 32) u96 96),Z859,Z859⟩,⟨Z1592,Z6306,Z1592,Z1592⟩,⟨Z2662,Z7297,Z2662,Z2662⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5342 u32 32) u96 96),Z941,Z941⟩,⟨Z1743,(R Z6378 u104 104),Z1743,Z1743⟩,⟨(R u53 Z2732 53),Z7402,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,(R (R Z4452 u32 32) u96 96),Z228,Z228⟩,⟨Z1124,(R (R Z5596 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1987,Z6734,Z1987,Z1987⟩,(R u57 Z2928 57)⟩,⟨⟨Z466,(R Z4823 u78 78),Z466,Z466⟩,⟨Z1320,Z5761,Z1320,Z1320⟩,⟨Z2263,Z6907,Z2263,Z2263⟩,Z3351⟩,⟨⟨Z664,(R (R (R Z4985 u32 32) u79 79) u96 96),Z664,Z664⟩,⟨Z1481,Z6110,Z1481,Z1481⟩,⟨(R u111 (R Z2449 u79 79) 111),(R Z7122 u104 104),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z5428,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,Z6474,Z1814,Z1814⟩,⟨(R u117 Z2751 117),Z7451,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z302,Z4516,Z302,Z302⟩,⟨Z1163,(R (R Z5616 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u57 Z2086 57),Z6759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3003 57)⟩,⟨⟨Z543,(R Z4842 u78 78),Z543,Z543⟩,⟨Z1358,Z5872,Z1358,Z1358⟩,⟨Z2281,Z6936,Z2281,Z2281⟩,Z3417⟩,⟨⟨Z717,(R Z5040 u79 79),Z717,Z717⟩,⟨Z1517,Z6194,Z1517,Z1517⟩,⟨(R u111 Z2487 111),Z7183,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4264 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),Z5493,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z6562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R Z7691 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4640,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5637 u32 32) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u46 Z2148 46),Z6818,(R u46 Z2148 46),(R u46 Z2148 46)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u68 Z580 68),(R Z4881 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1393 u123 123),Z5998,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2346 u110 110),Z6992,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3488⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5208,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1564,Z6254,Z1564,Z1564⟩,⟨(R Z2607 u122 122),Z7239,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4416,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,Z5557,Z1103,Z1103⟩,⟨(R u117 Z1917 117),(R Z6656 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z4750 u78 78) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5667,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),Z6864,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4939 u32 32) u79 79) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1441 u96 96),Z6057,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2364 46),(R Z7062 u104 104),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3550⟩,⟨⟨Z895,(R (R Z5245 u32 32) u96 96),Z895,Z895⟩,⟨(R Z1601 u96 96),Z6316,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2669,(R Z7301 u104 104),Z2669,Z2669⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z5346 u32 32) u96 96),Z966,Z966⟩,⟨Z1752,Z6414,Z1752,Z1752⟩,⟨(R u117 Z2738 117),Z7423,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,(R (R Z4465 u32 32) u96 96),Z251,Z251⟩,⟨Z1128,(R (R Z5600 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u111 Z2018 111),Z6739,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1328,Z5772,Z1328,Z1328⟩,⟨Z2267,(R Z6911 u104 104),Z2267,Z2267⟩,Z3357⟩,⟨⟨(R u46 Z668 46),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1495,Z6130,Z1495,Z1495⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z7131 u104 104),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5433 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z7456,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z310,Z4548,Z310,Z310⟩,⟨Z1172,(R (R Z5622 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2115 121),Z6769,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z548 4),(R Z4847 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,Z5958,Z1367,Z1367⟩,⟨Z2287,(R Z6940 u104 104),Z2287,Z2287⟩,Z3424⟩,⟨⟨(R Z731 u47 47),(R (R Z5075 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R Z1523 u32 32),Z6206,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7192,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4320 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z5508,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z6594,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z7718 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4656,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1215 120),(R (R Z5645 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2164,Z6829,Z2164,Z2164⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z587 68),(R Z4896 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1398,(R Z6008 u104 104),Z1398,Z1398⟩,⟨(R u46 Z2352 46),(R Z7003 u104 104),(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3498⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5220,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1568,Z6266,Z1568,Z1568⟩,⟨Z2623,(R Z7251 u104 104),Z2623,Z2623⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4428 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,Z5565,Z1108,Z1108⟩,⟨(R u46 Z1939 46),Z6715,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u120 Z2898 120)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5684,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6886,Z2219,Z2219⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z650 u78 78),(R Z4965 u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1446 u96 96),Z6064,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u46 Z2368 46),Z7072,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3574⟩,⟨⟨Z908,Z5253,Z908,Z908⟩,⟨(R Z1605 u79 79),(R Z6326 u104 104),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2694,Z7343,Z2694,Z2694⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5356,Z970,Z970⟩,⟨Z1762,Z6424,Z1762,Z1762⟩,⟨(R u117 Z2742 117),Z7434,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4472,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,(R (R Z5607 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2026 u104 104),Z6743,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1338 u122 122),Z5789,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2272,Z6922,Z2272,Z2272⟩,Z3382⟩,⟨⟨(R u46 Z672 46),(R Z5000 u79 79),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1499,Z6142,Z1499,Z1499⟩,⟨(R u46 Z2467 46),(R Z7158 u104 104),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4116 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5437 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6526,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7522,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z330,Z4572,Z330,Z330⟩,⟨Z1177,(R (R Z5626 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z6782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3068⟩,⟨⟨(R u4 Z557 4),(R Z4862 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1373,Z5970,Z1373,Z1373⟩,⟨Z2292,Z6961,Z2292,Z2292⟩,Z3462⟩,⟨⟨Z762,(R (R Z5119 u32 32) u96 96),Z762,Z762⟩,⟨Z1544,Z6214,Z1544,Z1544⟩,⟨Z2560,(R Z7196 u104 104),Z2560,Z2560⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4340,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z6612,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),Z7743,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4700,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6833 u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z595,(R (R (R Z4908 u32 32) u79 79) u96 96),Z595,Z595⟩,⟨(R Z1420 u32 32),Z6030,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2356 46),Z7042,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3530⟩,⟨⟨(R u65 Z843 65),Z5233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1572,Z6286,Z1572,Z1572⟩,⟨Z2645,(R Z7266 u104 104),Z2645,Z2645⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4438 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z5587 u32 32) u96 96),Z1115,Z1115⟩,⟨(R (R Z1971 u104 104) u110 110),Z6721,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4789 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,Z5691,Z1300,Z1300⟩,⟨(R u111 Z2228 111),Z6893,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u46 Z656 46),(R Z4977 u79 79),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1470,(R Z6078 u104 104),Z1470,Z1470⟩,⟨(R u111 Z2432 111),Z7077,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3583⟩,⟨⟨Z915,Z5311,Z915,Z915⟩,⟨(R u65 Z1694 65),Z6342,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2705 120),Z7355,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26774 ok26774)
