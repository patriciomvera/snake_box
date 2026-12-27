import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s43007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 811059) (lf 828759095103651888) (lf 90117)) (node (lf 11208532131) (lf 3178857) (lf 846777889042399264) (lf 11208532131)) (node (lf 9224218816401005428890) (lf 113257214492718) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1761367) (lf 1144034160576168026) (lf 1761367) (lf 1761367))) (node (node (lf 1384581) (lf 8389566525) (lf 999906876060319812) (lf 1384581)) (node (lf 15637815465) (lf 139646432821255) (lf 8117423179721670639676) (lf 15637815465)) (node (lf 106115691421873) (lf 1144013269855338548) (lf 106115691421873) (lf 106115691421873)) (node (lf 68725718605909) (lf 1022424876948422668) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 14027202705) (lf 3326231) (lf 7674674273965792755724) (lf 14027202705)) (node (lf 62126769446957) (lf 113258624122958) (lf 62126769446957) (lf 62126769446957)) (node (lf 1663051) (lf 102262903799866) (lf 1663051) (lf 1663051)) (node (lf 57731139018789) (lf 1022425976996937748) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14563877013) (lf 3490115) (lf 6494001592850987663380) (lf 14563877013)) (node (lf 34638307581975) (lf 94566321864748) (lf 34638307581975) (lf 34638307581975)) (node (lf 131405532684431) (lf 1026932872743518284) (lf 131405532684431) (lf 131405532684431)) (node (lf 909387) (lf 91266109194272) (lf 909387) (lf 909387)))) (node (node (node (lf 1597573) (lf 9224480056518695862450) (lf 1022439173015715888) (lf 1597573)) (node (lf 95119098552483) (lf 3482023) (lf 6789194542823244169252) (lf 95119098552483)) (node (lf 12953559227) (lf 8053981230) (lf 12953559227) (lf 12953559227)) (node (lf 119311441649815) (lf 1144040757645934694) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13624270987) (lf 8523849793) (lf 1022439175163199568) (lf 13624270987)) (node (lf 1417261) (lf 100064484589622) (lf 8560280156475442823248) (lf 1417261)) (node (lf 14161600707) (lf 9371873831031705026614) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 693632414584619022) (lf 1826911) (lf 1826911))) (node (node (lf 14161240211) (lf 3227941) (lf 675618011578810382) (lf 14161240211)) (node (lf 1466419) (lf 117655797940229) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 927847084408291392) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 1022408384944848918) (lf 1892455) (lf 1892455))) (node (node (lf 12550627467) (lf 3490125) (lf 6936669408524805292054) (lf 12550627467)) (node (lf 135802505322647) (lf 8486367059599694495788) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027448465) (lf 981897975981359182) (lf 14027448465) (lf 14027448465)) (node (lf 1663147) (lf 118753900298272) (lf 1663147) (lf 1663147)))) (node (node (node (lf 1155205) (lf 8523817079) (lf 1022439173552586808) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 3416479) (lf 7674737338654227218470) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 8043645206227906461748) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426882073) (lf 138001058127928) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 112711552835723) (lf 3514795) (lf 7305550241306580729868) (lf 112711552835723)) (node (lf 103915728511141) (lf 1144016568860000314) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840311491) (lf 1144014369366868022) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587343) (lf 1022425976594284558) (lf 17114587343) (lf 17114587343))) (node (node (lf 117110136316053) (lf 3457327) (lf 7305703364793423233038) (lf 117110136316053)) (node (lf 33538930286629) (lf 126451891093509) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912724033677) (lf 981890279399964736) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 990874388038123542) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 103364428988556) (lf 3408215) (lf 6936804516513626652694) (lf 103364428988556)) (node (lf 35737953542169) (lf 9371981911925203976236) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134419) (lf 1026937270790029396) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 855774095798157348) (lf 1957999) (lf 1957999)))) (node (node (node (lf 598023) (lf 8121147497) (lf 882809987213590590) (lf 598023)) (node (lf 3825541159) (lf 94566926385196) (lf 7305793455477668479024) (lf 3825541159)) (node (lf 35738356228145) (lf 963869284357554228) (lf 35738356228145) (lf 35738356228145)) (node (lf 52232909905947) (lf 1022401787203895308) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1187857) (lf 3211535) (lf 792710503452639244) (lf 1187857)) (node (lf 34637904994347) (lf 1144019867529101376) (lf 34637904994347) (lf 34637904994347)) (node (lf 127008023109831) (lf 9371873833230728282170) (lf 127008023109831) (lf 127008023109831)) (node (lf 14899970264) (lf 124804502126612) (lf 14899970264) (lf 14899970264))) (node (node (lf 7896026202252887867526) (lf 3211577) (lf 8560262105793049591822) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 139646433361927) (lf 103916265447573) (lf 103916265447573)) (node (lf 43435743043599) (lf 105561438748736) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528037642313) (lf 846761398985261082) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 104463940632718) (lf 3342685) (lf 8560280126788628873242) (lf 104463940632718)) (node (lf 833265998702641304) (lf 1144014369366392878) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510330785989) (lf 981902374833176662) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584194609) (lf 1022418281623388198) (lf 7584194609) (lf 7584194609))))) (node (node (node (node (lf 155655) (lf 2056437) (lf 855780692867924016) (lf 155655)) (node (lf 12013854883) (lf 3309929) (lf 936852081955274784) (lf 12013854883)) (node (lf 35738222026797) (lf 1144030862041055278) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232775720983) (lf 1035953266137808996) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 756688309946728580) (lf 8523800671) (lf 1022431477910601798) (lf 756688309946728580)) (node (lf 3154485291) (lf 927840488345157684) (lf 8560226102284798001212) (lf 3154485291)) (node (lf 869299194305118384) (lf 9371783759039157452854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1567320846287716436) (lf 972854491970469900) (lf 1567320846287716436) (lf 1567320846287716436))) (node (node (lf 1812111379) (lf 3277083) (lf 8560145011103226118156) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1026937272333533268) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5302214667) (lf 1144016568390221882) (lf 5302214667) (lf 5302214667)) (node (lf 130307766132933) (lf 990873288526495764) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 50031738707987) (lf 3260741) (lf 7305703368091958116372) (lf 50031738707987)) (node (lf 93696104730988573316399126) (lf 810742499248603180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8781650092566125297806) (lf 1035940072535146572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 614443) (lf 101161713991712) (lf 614443) (lf 614443)))) (node (node (node (lf 1597575) (lf 8121131093) (lf 1022420481854636088) (lf 1597575)) (node (lf 99517413531813) (lf 3473779) (lf 8560118002699601379364) (lf 99517413531813)) (node (lf 106115557138605) (lf 139646433427502) (lf 106115557138605) (lf 106115557138605)) (node (lf 135804653068487) (lf 8322482288) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1155085) (lf 8389599345) (lf 1022439175700070488) (lf 1155085)) (node (lf 33538393350157) (lf 1144014369970962486) (lf 33538393350157) (lf 33538393350157)) (node (lf 46734412128323) (lf 9371900852629469298742) (lf 46734412128323) (lf 46734412128323)) (node (lf 69825364418639) (lf 738668410858405902) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 46732801155093) (lf 3162407) (lf 7231799294908138962958) (lf 46732801155093)) (node (lf 12282405043) (lf 1035953267547095140) (lf 12282405043) (lf 12282405043)) (node (lf 51132727140365) (lf 8043735284817523802176) (lf 51132727140365) (lf 51132727140365)) (node (lf 65427989127207) (lf 846759199962005526) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12550627467) (lf 3490127) (lf 828744798566613014) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 9371810775139363586092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167571) (lf 113257751642190) (lf 5839167571) (lf 5839167571)) (node (lf 8389533805) (lf 122052435230752) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 1105927) (lf 8523800679) (lf 882808887701962812) (lf 1105927)) (node (lf 100616656707747) (lf 3539325) (lf 8560226090190170095654) (lf 100616656707747)) (node (lf 106115691405495) (lf 864790092555223092) (lf 106115691405495) (lf 106115691405495)) (node (lf 12691900403601495359512) (lf 124807724097604) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 13758734477) (lf 3211529) (lf 5534689831825006821388) (lf 13758734477)) (node (lf 130304812916909) (lf 954868683044978752) (lf 130304812916909) (lf 130304812916909)) (node (lf 1026932878448541828) (lf 7527136375461634375738) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202699612375) (lf 972855591482097678) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 47832447000599) (lf 3244337) (lf 8560117990604973473806) (lf 47832447000599)) (node (lf 64324987297813) (lf 126452763689062) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 8486529200181396406336) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870067985174806694) (lf 1044959918186889238) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 990895282450497676) (lf 3227993) (lf 7305757412386998288406) (lf 990895282450497676)) (node (lf 94300641436780481776779288) (lf 94566322470956) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1744981) (lf 1035944470044786772) (lf 1744981) (lf 1744981)) (node (lf 7584210991) (lf 891802892817186852) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 204817) (lf 8121032761) (lf 1022431477373730878) (lf 204817)) (node (lf 7046766629) (lf 94566321848327) (lf 7674737344151785357360) (lf 7046766629)) (node (lf 4362592305) (lf 8486529193584326639668) (lf 4362592305) (lf 4362592305)) (node (lf 104576584825608357357895706) (lf 1022407284762116108) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 5435957263) (lf 3326223) (lf 990868890009731084) (lf 5435957263)) (node (lf 61027123601455) (lf 963882479503720524) (lf 61027123601455) (lf 61027123601455)) (node (lf 1035945575865442438) (lf 963872582355566650) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859683) (lf 1022408384810631188) (lf 1859683) (lf 1859683))) (node (node (lf 3825410071) (lf 3326265) (lf 6789077440436839301140) (lf 3825410071)) (node (lf 134702322458773) (lf 139646433427461) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644899552838074382) (lf 954875278705459276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 108807751456828358694338600) (lf 882790196004290586) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 122058542596238) (lf 3342687) (lf 972867685371379744) (lf 122058542596238)) (node (lf 34638710399003) (lf 1144016568389681198) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510599237781) (lf 9371981935014948159574) (lf 121510599237781) (lf 121510599237781)) (node (lf 7583965233) (lf 1022421580158320678) (lf 7583965233) (lf 7583965233))))) (node (node (node (node (lf 286731) (lf 2023651) (lf 891809489886953520) (lf 286731)) (node (lf 55528894275619) (lf 3441003) (lf 1044942872669356064) (lf 55528894275619)) (node (lf 68723570860077) (lf 119854284357678) (lf 68723570860077) (lf 68723570860077)) (node (lf 103367511432038939215151174) (lf 125352379547748) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 2885787659) (lf 140203773386943) (lf 1022438074980466758) (lf 2885787659)) (node (lf 3959775267) (lf 98965107179572) (lf 7674737355146901635140) (lf 3959775267)) (node (lf 106115490054320) (lf 8486367065097252634678) (lf 106115490054320) (lf 106115490054320)) (node (lf 1810651) (lf 999876089734742028) (lf 1810651) (lf 1810651))) (node (node (lf 10134659219) (lf 3277089) (lf 8560262104693537964044) (lf 10134659219)) (node (lf 106114751766697) (lf 116557293256788) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698520779) (lf 8486421113790339317824) (lf 14698520779) (lf 14698520779)) (node (lf 128108474179749) (lf 1044959918052671508) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1270064576834265106) (lf 3211591) (lf 8560117993903508357140) (lf 1270064576834265106)) (node (lf 105015777091751) (lf 9371765739143089799212) (lf 105015777091751) (lf 105015777091751)) (node (lf 44535523156041) (lf 1144026463994773580) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056429) (lf 104460248924192) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1335443) (lf 8389566517) (lf 1022424879901212728) (lf 1335443)) (node (lf 8412490009117514285188) (lf 3408249) (lf 8560181053094384680996) (lf 8412490009117514285188)) (node (lf 864795044787683500) (lf 9371765743541136310324) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8191327264458147414166) (lf 137998105337868) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 9887797105876965343236) (lf 3162371) (lf 1044956066809143388) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 1035930177802911802) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 55530505183301) (lf 8486529194683838267446) (lf 55530505183301) (lf 55530505183301)) (node (lf 1576329145188270158) (lf 792711606386950158) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 10182981059645083369476) (lf 3309863) (lf 792711602964267022) (lf 10182981059645083369476)) (node (lf 12550856883) (lf 125353386180708) (lf 12550856883) (lf 12550856883)) (node (lf 100344827885064449117683724) (lf 954868682440998976) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108203214782563297027211302) (lf 855766399216762902) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14832328853) (lf 3260753) (lf 1044917583901622294) (lf 14832328853)) (node (lf 1515577) (lf 954857687324721196) (lf 1515577) (lf 1515577)) (node (lf 6107586627) (lf 1144027563506466894) (lf 6107586627) (lf 6107586627)) (node (lf 7315693645) (lf 747687704741068836) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 581639) (lf 7986798647) (lf 936852083230507068) (lf 581639)) (node (lf 819747502366670982) (lf 3473791) (lf 8560118009296671146032) (lf 819747502366670982)) (node (lf 140200686117047) (lf 9371864822732938641460) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564384921) (lf 138004279394403) (lf 14564384921) (lf 14564384921))) (node (node (lf 43433863536651) (lf 3326217) (lf 7674512144379207122956) (lf 43433863536651)) (node (lf 130303739076749) (lf 1035933476472012864) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834058006599) (lf 864793390553235514) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 1022439170734014478) (lf 14967038159) (lf 14967038159))) (node (node (lf 84023517546404981246148614) (lf 3424565) (lf 7231979438893234110478) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 8926462064) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898132620) (lf 9371972915721065496640) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 738675007928172570) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14966546583) (lf 3359067) (lf 8191201127926667378710) (lf 14966546583)) (node (lf 101717107974297) (lf 98963563118638) (lf 101717107974297) (lf 101717107974297)) (node (lf 51132995510293) (lf 116556286525524) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735119) (lf 1022435873675477028) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 598041) (lf 1024123) (lf 1044959920871243838) (lf 598041)) (node (lf 11342766245) (lf 105562176487470) (lf 8191291214212866113584) (lf 11342766245)) (node (lf 35738221944865) (lf 1035926877858742324) (lf 35738221944865) (lf 35738221944865)) (node (lf 122610245001371) (lf 1022413881831981068) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 3288604689) (lf 3277077) (lf 8560036924712169029644) (lf 3288604689)) (node (lf 91277957943850287122169870) (lf 112159112527948) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973286983) (lf 8486529196882861523002) (lf 5973286983) (lf 5973286983)) (node (lf 811043) (lf 1022418280415428628) (lf 811043) (lf 811043))) (node (node (lf 5972893717) (lf 3473723) (lf 8559982885914686996500) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 139646433460229) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609573945543) (lf 8486466156383682871372) (lf 122609573945543) (lf 122609573945543)) (node (lf 128108541542568) (lf 1022431474957811738) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 158333969637392) (lf 3424613) (lf 828759092217905184) (lf 158333969637392)) (node (lf 94905178124558541550665754) (lf 1035933474257109038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330671253) (lf 117656066654294) (lf 121510330671253) (lf 121510330671253)) (node (lf 958563) (lf 1022425978204897318) (lf 958563) (lf 958563))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056403) (lf 1022435874480783408) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 3285391) (lf 1044953867785797664) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 1144039658134208558) (lf 68723570810925) (lf 68723570810925)) (node (lf 119311441748119) (lf 1144039658134372452) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 11476770955) (lf 1148555359906676926) (lf 1044959921408114758) (lf 11476770955)) (node (lf 11611234443) (lf 1144013269854748679) (lf 8560226106682844512324) (lf 11611234443)) (node (lf 13356277955) (lf 9371810780636921724982) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 666610816820346894) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403111059) (lf 3424547) (lf 7969660050658608447502) (lf 10403111059)) (node (lf 97318323159184) (lf 1026938371845161046) (lf 97318323159184) (lf 97318323159184)) (node (lf 13893197963) (lf 9371864829330008408128) (lf 13893197963) (lf 13893197963)) (node (lf 9003074085041039229092) (lf 124804636344342) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1532059) (lf 3342663) (lf 8560226080294565445652) (lf 1532059)) (node (lf 135802102669463) (lf 7527136367765052981292) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396576851988690042896) (lf 9371900865823608832078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958091) (lf 108858295500832) (lf 1958091) (lf 1958091)))) (node (node (node (lf 106501) (lf 16443547861) (lf 972878681226281016) (lf 106501)) (node (lf 1368103) (lf 3187075) (lf 8560081975002093977638) (lf 1368103)) (node (lf 69823350956091) (lf 7527136372163099492404) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076798001593970114710) (lf 16845135904) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9731940491) (lf 3293443) (lf 5460875833932270125068) (lf 9731940491)) (node (lf 97318390292621) (lf 102263642062906) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926681079912863791333380) (lf 1035927978175676470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827035) (lf 846754801915494414) (lf 1827035) (lf 1827035))) (node (node (lf 14295408787) (lf 3457325) (lf 7674584203072756809742) (lf 14295408787)) (node (lf 12550824083) (lf 1144039658604183652) (lf 12550824083) (lf 12550824083)) (node (lf 114912724082829) (lf 963875881427320896) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805324288199) (lf 1022425977131155478) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12684796045) (lf 3424597) (lf 6936768487716607623190) (lf 12684796045)) (node (lf 66524816023607) (lf 1026915280557473836) (lf 66524816023607) (lf 66524816023607)) (node (lf 14295916739) (lf 981901274516242516) (lf 14295916739) (lf 14295916739)) (node (lf 7315497005) (lf 828752498033885220) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1630343) (lf 17114783927) (lf 990895278759051324) (lf 1630343)) (node (lf 1035927981061849222) (lf 837764092583575559) (lf 7674692308155511570480) (lf 1035927981061849222)) (node (lf 17114325175) (lf 8412670159695316156468) (lf 17114325175) (lf 17114325175)) (node (lf 52233044189267) (lf 1022398488668962828) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 9961593105863934074886) (lf 3260685) (lf 6493929530858903093260) (lf 9961593105863934074886)) (node (lf 8707655931444491223180) (lf 105562176946240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 98531217821732469624815622) (lf 918836586887086138) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967087313) (lf 1022399588717477908) (lf 14967087313) (lf 14967087313))) (node (node (lf 118209782161559) (lf 3424567) (lf 8191237152325639897102) (lf 118209782161559)) (node (lf 103915996995749) (lf 8322416647) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232238784583) (lf 9371981922920320254016) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454227529) (lf 792718203456716826) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12819030159) (lf 3490139) (lf 7674638252865355120666) (lf 12819030159)) (node (lf 106115288703129) (lf 1035927976698888238) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974726246480931749908) (lf 1144030862041350228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911055) (lf 1044959919126413348) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1253511) (lf 2089211) (lf 972885278296047684) (lf 1253511)) (node (lf 11879653541) (lf 8926461998) (lf 7674692312553558081592) (lf 11879653541)) (node (lf 4362543153) (lf 98964368916532) (lf 4362543153) (lf 4362543153)) (node (lf 9224362949183415074970) (lf 1022420478901846028) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11879456911) (lf 3211543) (lf 7674638245168773726220) (lf 11879456911)) (node (lf 62125695688749) (lf 1026933973664432206) (lf 62125695688749) (lf 62125695688749)) (node (lf 7047028805) (lf 1035930176393625658) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 1022421578950361108) (lf 1859747) (lf 1859747))) (node (node (lf 10268893333) (lf 3350935) (lf 972858889278324756) (lf 10268893333)) (node (lf 34638441930791) (lf 819749693805674540) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609573945487) (lf 981896876469731404) (lf 122609573945487) (lf 122609573945487)) (node (lf 893027) (lf 1044919782925426714) (lf 893027) (lf 893027))) (node (node (lf 2617548835) (lf 3408231) (lf 936845484885409824) (lf 2617548835)) (node (lf 105016045559963) (lf 1144019866924613678) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002018649834406036) (lf 1035947768579670106) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974947) (lf 1022438072832983078) (lf 974947) (lf 974947)))))) (node (node (node (node (node (lf 155653) (lf 679987) (lf 1022418282294476848) (lf 155653)) (node (lf 11476967587) (lf 3211625) (lf 936849882931986464) (lf 11476967587)) (node (lf 9224227823600260169882) (lf 113258019799086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232775721043) (lf 119855089909850) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 1253521) (lf 8389369917) (lf 1022439174357893188) (lf 1253521)) (node (lf 15637881001) (lf 139647037456430) (lf 8560172059089269456956) (lf 15637881001)) (node (lf 106115691389105) (lf 7084387493895012302902) (lf 106115691389105) (lf 106115691389105)) (node (lf 68725718605901) (lf 891789698677653516) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 936845489248256140) (lf 3162395) (lf 8117414146134136815628) (lf 936845489248256140)) (node (lf 62125695672337) (lf 113258624155726) (lf 62125695672337) (lf 62125695672337)) (node (lf 5302231115) (lf 1144016568390123578) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076773038304280644) (lf 1022431474555158548) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14564139161) (lf 3178821) (lf 8560036929110215540756) (lf 14564139161)) (node (lf 65425170161703) (lf 1144008871808188460) (lf 65425170161703) (lf 65425170161703)) (node (lf 8781650092566125297862) (lf 1026932873280389196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909355) (lf 124805710135328) (lf 909355) (lf 909355)))) (node (node (node (lf 1138823) (lf 2007157) (lf 1044931877553332272) (lf 1138823)) (node (lf 99517413499043) (lf 3359091) (lf 6936768495413189017636) (lf 99517413499043)) (node (lf 103916399665325) (lf 8322416686) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804250415255) (lf 126452159676518) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11476885643) (lf 8523817073) (lf 1044959922079203408) (lf 11476885643)) (node (lf 24741897609229) (lf 100064484622390) (lf 8560289170271767347292) (lf 24741897609229)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 52232909938767) (lf 1022401787338113038) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7748434236364146507923) (lf 3260709) (lf 6124994650483552600078) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 117656670666838) (lf 3691421747) (lf 3691421747)) (node (lf 51132458688525) (lf 927847084676726848) (lf 51132458688525) (lf 51132458688525)) (node (lf 65428391796839) (lf 792716004433461270) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 14698111115) (lf 3408207) (lf 7305604289999667413014) (lf 14698111115)) (node (lf 135801968320663) (lf 864785693971841068) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432081) (lf 981897976518230094) (lf 14027432081) (lf 14027432081)) (node (lf 9224444023323630321834) (lf 124809065988128) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 1220741) (lf 8121147495) (lf 1044936275599843384) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 3441021) (lf 8191246172719034187814) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 8412580087702768582708) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691900403601495457864) (lf 138001326563388) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 11611021453) (lf 3547567) (lf 7674485122781442850828) (lf 11611021453)) (node (lf 97318390243469) (lf 1144016568389681159) (lf 97318390243469) (lf 97318390243469)) (node (lf 125908377182403) (lf 100063880609846) (lf 125908377182403) (lf 125908377182403)) (node (lf 1827023) (lf 936826794463068174) (lf 1827023) (lf 1827023))) (node (node (lf 14295670933) (lf 3522863) (lf 7674638246268285353998) (lf 14295670933)) (node (lf 33538930286613) (lf 126452763656294) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510062301325) (lf 981890279936835648) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394278) (lf 1022438071759241238) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 120956615032972) (lf 3424599) (lf 8560117995003019984918) (lf 120956615032972)) (node (lf 66524816023605) (lf 94566053969964) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698569923) (lf 1026937271326900308) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 1022421580024102948) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 139269) (lf 66528440295513) (lf 1022424880303865918) (lf 139269)) (node (lf 7046766631) (lf 94567060602924) (lf 7674728336952530599984) (lf 7046766631)) (node (lf 35738356228129) (lf 9371909858729212428340) (lf 35738356228129) (lf 35738356228129)) (node (lf 52232909840411) (lf 76972457984012) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1140973581) (lf 3244303) (lf 891789696731185164) (lf 1140973581)) (node (lf 34637904994343) (lf 927853682350473292) (lf 34637904994343) (lf 34637904994343)) (node (lf 963883583311200390) (lf 954865383100809274) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 14899970256) (lf 738671709393289236) (lf 14899970256) (lf 14899970256))) (node (node (lf 1253401) (lf 3227961) (lf 8560280120191559106574) (lf 1253401)) (node (lf 101716973625493) (lf 139647037456496) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232104501263) (lf 1144019866925072448) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528037642281) (lf 1022420479841370138) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 122056126677134) (lf 3162463) (lf 747687700647411744) (lf 122056126677134)) (node (lf 864792845495894168) (lf 864793387331960878) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 117112149942421) (lf 8486529212276024311894) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161873) (lf 846767996055027750) (lf 7584161873) (lf 7584161873))))) (node (node (node (node (lf 286727) (lf 2007267) (lf 1022421580829409328) (lf 286727)) (node (lf 12013887651) (lf 3342697) (lf 1044938474622779424) (lf 12013887651)) (node (lf 68723839311931) (lf 117655261069358) (lf 68723839311931) (lf 68723839311931)) (node (lf 48934106488855) (lf 1035953266674679908) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1138699) (lf 8523604031) (lf 972886377807675462) (lf 1138699)) (node (lf 3020251171) (lf 98964972896308) (lf 8560280145480326545468) (lf 3020251171)) (node (lf 106115624304824) (lf 7527136373262611120182) (lf 106115624304824) (lf 106115624304824)) (node (lf 1567320846287667276) (lf 1022435872064864268) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 3422724115) (lf 3178785) (lf 8560172032700990390284) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 1035944471454072916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107521035) (lf 7822338327135587500096) (lf 6107521035) (lf 6107521035)) (node (lf 130307766132901) (lf 1022438071625023508) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 50031738707979) (lf 3293509) (lf 7674638249566820237332) (lf 50031738707979)) (node (lf 105015777091763) (lf 9371756731943835041836) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092566125265038) (lf 1035940072803582028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 109412288176133264657432618) (lf 124806918242336) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 1204363) (lf 8121131061) (lf 855785090914435128) (lf 1204363)) (node (lf 125905692598437) (lf 3506547) (lf 8117414159328276348964) (lf 125905692598437)) (node (lf 12953559221) (lf 139646433460270) (lf 12953559221) (lf 12953559221)) (node (lf 122609976533143) (lf 139646433427568) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 42334217674763) (lf 8389599297) (lf 1044953867785887832) (lf 42334217674763)) (node (lf 33538124849165) (lf 864793392096739386) (lf 33538124849165) (lf 33538124849165)) (node (lf 55530505150531) (lf 963870384137617462) (lf 55530505150531) (lf 55530505150531)) (node (lf 1576312102422495310) (lf 1022407284896333838) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 10182836929063844724740) (lf 3211559) (lf 7305586271203111387150) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 1035953267681312868) (lf 12550840499) (lf 12550840499)) (node (lf 51132458639373) (lf 8486457142587358347328) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273252903) (lf 1022420479572934678) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14698373275) (lf 3178833) (lf 846759197344530454) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 918828889500385324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107603027) (lf 113258020077646) (lf 6107603027) (lf 6107603027)) (node (lf 7584194637) (lf 124809468690464) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 122887) (lf 8523800663) (lf 1022424880169648188) (lf 122887)) (node (lf 127004935774371) (lf 3383707) (lf 6936804530807277813808) (lf 127004935774371)) (node (lf 12953575611) (lf 864790092823658548) (lf 12953575611) (lf 12953575611)) (node (lf 12691900403601361141784) (lf 138001997652038) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 7527046280383705464964) (lf 3227913) (lf 666609712812425228) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 954868683179196480) (lf 130304007577741) (lf 130304007577741)) (node (lf 1026937276495052932) (lf 7600923351756606799930) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140202699612367) (lf 1022435872199081998) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 47832446984211) (lf 3260721) (lf 7674692289463813898254) (lf 47832446984211)) (node (lf 93091568025198314593337380) (lf 126452897906790) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 1026926275673751616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 1044917585177280534) (lf 1908841) (lf 1908841))) (node (node (lf 120958896734348) (lf 3277145) (lf 7674692293861860409366) (lf 120958896734348)) (node (lf 94300641436780481642561560) (lf 1144008871808794668) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 51133264076869) (lf 1035944470581657684) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523735143) (lf 1022425978070679588) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 335889) (lf 8120901689) (lf 972881979761164350) (lf 335889)) (node (lf 3825606697) (lf 94567060701228) (lf 8117459201921619902512) (lf 3825606697)) (node (lf 35738222010417) (lf 1026919678603984948) (lf 35738222010417) (lf 35738222010417)) (node (lf 104576584816600607743361050) (lf 747674510601535500) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 2214731789) (lf 3178773) (lf 1044912086343483404) (lf 2214731789)) (node (lf 34637770711055) (lf 1035940073407561804) (lf 34637770711055) (lf 34637770711055)) (node (lf 8486466157489704943750) (lf 963872583160873018) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 792714904921833492) (lf 827491) (lf 827491))) (node (node (lf 5972893719) (lf 3359035) (lf 6936651393026784149524) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 139646903238776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912858300615) (lf 954875279242330188) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807751488355205487591464) (lf 1022424877887946778) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1297071879269580816) (lf 3514795) (lf 1044925280483049504) (lf 1297071879269580816)) (node (lf 33539064487963) (lf 918839882200645678) (lf 33539064487963) (lf 33539064487963)) (node (lf 134704738771141) (lf 117655798153302) (lf 134704738771141) (lf 134704738771141)) (node (lf 111225344864161882050265136) (lf 882796793074057254) (lf 111225344864161882050265136) (lf 111225344864161882050265136))))) (node (node (node (node (lf 548875) (lf 2023635) (lf 1022425978875985968) (lf 548875)) (node (lf 55528894308389) (lf 3457387) (lf 972886377069330464) (lf 55528894308389)) (node (lf 35738221977645) (lf 119855089664046) (lf 35738221977645) (lf 35738221977645)) (node (lf 103367511432038939215151126) (lf 125352647983204) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1812062219) (lf 1148555360443678942) (lf 999907975571947590) (lf 1812062219)) (node (lf 3959775243) (lf 98964972994612) (lf 8191246189211708604484) (lf 3959775243)) (node (lf 1597507) (lf 864791191529979958) (lf 1597507) (lf 1597507)) (node (lf 121510733455565) (lf 1022439170599796748) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 10403094675) (lf 3293473) (lf 8560280119092047478796) (lf 10403094675)) (node (lf 106114751766673) (lf 1144030862041055237) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758980235) (lf 918839884616663104) (lf 13758980235) (lf 13758980235)) (node (lf 130307497435301) (lf 693636812631130134) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1270064576834265098) (lf 3227975) (lf 8560136008302017871892) (lf 1270064576834265098)) (node (lf 105015777091735) (lf 7084387488397454164012) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434573) (lf 112158508515404) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941707) (lf 124807320944672) (lf 1941707) (lf 1941707)))) (node (node (node (lf 1597587) (lf 7852564565) (lf 891813887933464632) (lf 1597587)) (node (lf 8412526037914533249156) (lf 3424633) (lf 6789194543922755797030) (lf 8412526037914533249156)) (node (lf 1564735) (lf 7084387492795500675124) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 137998239555598) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 81000834017446539126980612) (lf 3195139) (lf 1044959922884509788) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 102263507779642) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 55531042054213) (lf 1026920778115612726) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 1022413881966198798) (lf 14967070935) (lf 14967070935))) (node (node (lf 10182981059645284720644) (lf 3326247) (lf 936826793187606542) (lf 10182981059645284720644)) (node (lf 12282388643) (lf 125353252028516) (lf 12282388643) (lf 12282388643)) (node (lf 100344827939109294114947084) (lf 9371900858127027437632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805726957799) (lf 882787996981035030) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12684845197) (lf 3342673) (lf 6936714444521079078934) (lf 12684845197)) (node (lf 35737953558581) (lf 9371900847131911159852) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107586579) (lf 1144027563506499662) (lf 6107586579) (lf 6107586579)) (node (lf 7315693613) (lf 1022408385884373028) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1171591) (lf 7986667575) (lf 1022431477239513148) (lf 1171591)) (node (lf 1035920284480454790) (lf 3506559) (lf 7010609521500759752752) (lf 1035920284480454790)) (node (lf 17114341567) (lf 8486430114392524308532) (lf 17114341567) (lf 17114341567)) (node (lf 14564368537) (lf 639588119544446988) (lf 14564368537) (lf 14564368537))) (node (node (lf 9961448974183116652550) (lf 3178765) (lf 7969660049559096819724) (lf 9961448974183116652550)) (node (lf 130304812884109) (lf 105562042662976) (lf 130304812884109) (lf 130304812884109)) (node (lf 56630687948871) (lf 864793391090106426) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114587351) (lf 1044913185855660046) (lf 17114587351) (lf 17114587351))) (node (node (lf 10256777044238889312262) (lf 3473717) (lf 8560145012202737745934) (lf 10256777044238889312262)) (node (lf 103916265447603) (lf 9060679792) (lf 103916265447603) (lf 103916265447603)) (node (lf 8707854107422429315212) (lf 1035933474928508992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243913) (lf 1022407285701640218) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12819062927) (lf 3391835) (lf 8560136009401529499670) (lf 12819062927)) (node (lf 106115288719529) (lf 1144013269854748718) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632900) (lf 116556554960980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735087) (lf 990882084619517988) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 598057) (lf 1040507) (lf 891820485003231300) (lf 598057)) (node (lf 11879653543) (lf 126452897726510) (lf 8560226095687728234544) (lf 11879653543)) (node (lf 4362575921) (lf 1035926878395613236) (lf 4362575921) (lf 4362575921)) (node (lf 9224371956933029675210) (lf 828739303894351884) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 5436088337) (lf 3293461) (lf 6936768482219049484300) (lf 5436088337)) (node (lf 91277957943849737030778894) (lf 1144026463994478597) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7047028807) (lf 1026922977138868282) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 846758100450377748) (lf 1876195) (lf 1876195))) (node (node (lf 3825475609) (lf 3506491) (lf 738671705165398036) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 139646903238780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131405666967751) (lf 963882477960216652) (lf 131405666967751) (lf 131405666967751)) (node (lf 128108541542568) (lf 972862188551864346) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1297071879269580816) (lf 3457381) (lf 846773490995822624) (lf 1297071879269580816)) (node (lf 94905178124558541550600218) (lf 105560632983598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704470204565) (lf 1144031961552978006) (lf 134704470204565) (lf 134704470204565)) (node (lf 958547) (lf 1022431475763118118) (lf 958547) (lf 958547))))) (node (node (node (node (lf 1138821) (lf 1859795) (lf 990888681689284656) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 3408241) (lf 1044956066809085984) (lf 88255274414891845003001860)) (node (lf 11658900736126696767540) (lf 126451891093550) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 122610110881991) (lf 1144039658134405220) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 13624254603) (lf 9408965512754617893054) (lf 1022435876628267088) (lf 13624254603)) (node (lf 12550758563) (lf 864791193073483830) (lf 8560280149878373056580) (lf 12550758563)) (node (lf 13624713411) (lf 918834387863830582) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 1022398488803180558) (lf 1810645) (lf 1810645))) (node (node (lf 12013723795) (lf 3457315) (lf 8117234003248553295886) (lf 12013723795)) (node (lf 105564995944592) (lf 1035945571099918422) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698504387) (lf 8412643144694621651008) (lf 14698504387) (lf 14698504387)) (node (lf 8707908163813707907236) (lf 738672808904917014) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1794203) (lf 3375437) (lf 8560262109091584475156) (lf 1794203)) (node (lf 105015642841239) (lf 7822284272944942678060) (lf 105015642841239) (lf 105015642841239)) (node (lf 12396716465226540187664) (lf 963883577471844430) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1958059) (lf 124807857881120) (lf 1958059) (lf 1958059)))) (node (node (node (lf 172037) (lf 16443547829) (lf 1022435875017654328) (lf 172037)) (node (lf 30239724216359) (lf 3219847) (lf 8560118003799113007142) (lf 30239724216359)) (node (lf 35738356211759) (lf 7600923348458071916596) (lf 35738356211759) (lf 35738356211759)) (node (lf 1777753) (lf 137999715950628) (lf 1777753) (lf 1777753))) (node (node (lf 112709673787531) (lf 3326211) (lf 639588115048153100) (lf 112709673787531)) (node (lf 103915460059301) (lf 102263507877946) (lf 103915460059301) (lf 103915460059301)) (node (lf 97926681115941660810297348) (lf 9371981917422762115126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038159) (lf 882783598934523918) (lf 14967038159) (lf 14967038159))) (node (node (lf 117110136283283) (lf 3522861) (lf 8560027918612425900046) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 126451354222597) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 112713566560397) (lf 963875881695756352) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288167) (lf 1022431474689376278) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14832279693) (lf 3473749) (lf 7305703369191469744150) (lf 14832279693)) (node (lf 66524279136297) (lf 1026915281094344748) (lf 66524279136297) (lf 66524279136297)) (node (lf 14295916691) (lf 981901275053113428) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 1022418281489170468) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 139271) (lf 16577781975) (lf 999902478013808700) (lf 139271)) (node (lf 1384489) (lf 864785695515344940) (lf 8117414165925346115632) (lf 1384489)) (node (lf 1144019871287689398) (lf 954862085102796852) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 52233044189259) (lf 675616916563476492) (lf 52233044189259) (lf 52233044189259))) (node (node (lf 13892722831) (lf 3293453) (lf 6936651388628737638412) (lf 13892722831)) (node (lf 8707709976289488486540) (lf 105562042761280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 98531217821735768226848774) (lf 9371864826031473524794) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967054545) (lf 693635713119502356) (lf 14967054545) (lf 14967054545))) (node (node (lf 12282159251) (lf 3473719) (lf 8560172033800502018062) (lf 12282159251)) (node (lf 103915996995733) (lf 9060712560) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523106831) (lf 105561170247744) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454227497) (lf 1022413882771505178) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14966513807) (lf 3539291) (lf 8117360110635189665818) (lf 14966513807)) (node (lf 7084382990303170461848) (lf 100063074762798) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 121510599237843) (lf 1144030862041382996) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114718415) (lf 792724800526483494) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1384583) (lf 2056411) (lf 1022435875822960708) (lf 1384583)) (node (lf 12416524453) (lf 8926494766) (lf 8117414170323392626744) (lf 12416524453)) (node (lf 4362543137) (lf 1144013269855240244) (lf 4362543137) (lf 4362543137)) (node (lf 9224371956382669815962) (lf 855760901658624012) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 14026940559) (lf 3227927) (lf 8117360102938608271372) (lf 14026940559)) (node (lf 62126769446959) (lf 1035941172919189582) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973352521) (lf 1035930176930496570) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 882786897469407252) (lf 1876069) (lf 1876069))) (node (node (lf 12416393367) (lf 3547567) (lf 1044916484389994516) (lf 12416393367)) (node (lf 34638441930775) (lf 837764092583591980) (lf 34638441930775) (lf 34638441930775)) (node (lf 131405666967695) (lf 981896877006602316) (lf 131405666967695) (lf 131405666967695)) (node (lf 893003) (lf 1044959918455324698) (lf 893003) (lf 893003))) (node (node (lf 2885984291) (lf 3424615) (lf 990888681219162144) (lf 2885984291)) (node (lf 9224227824150620029098) (lf 112158508154926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9002984002601856041108) (lf 1035947769384976474) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974931) (lf 1022439172344627238) (lf 974931) (lf 974931)))))) (node (node (node (node (node (lf 286725) (lf 111830139851395718072385586) (lf 846773493613166640) (lf 286725)) (node (lf 12013838499) (lf 3228009) (lf 972878680487821344) (lf 12013838499)) (node (lf 1548349) (lf 1144027563506122798) (lf 1548349) (lf 1548349)) (node (lf 52232775721031) (lf 1144034160576233562) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1384593) (lf 114852565098911132447113276) (lf 1044942872669610052) (lf 1384593)) (node (lf 8560118009301034123428) (lf 819754097288069172) (lf 8117459208518689669180) (lf 8560118009301034123428)) (node (lf 106115557171377) (lf 837769594302578742) (lf 106115557171377) (lf 106115557171377)) (node (lf 68725718556749) (lf 1022425976460066828) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1204243) (lf 3195163) (lf 8560136003903971360780) (lf 1204243)) (node (lf 62126769446953) (lf 113258758373454) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107537483) (lf 102262903865402) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076773038304280612) (lf 972858890016981012) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 972878684850667668) (lf 3195205) (lf 6789194534027151147028) (lf 972878684850667668)) (node (lf 93696104730989123407855654) (lf 6862999537914772619308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191291231262545068174) (lf 1026932873548824652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811083) (lf 96763667415072) (lf 811083) (lf 811083)))) (node (node (node (lf 1204359) (lf 8389599349) (lf 1044959919931719728) (lf 1204359)) (node (lf 125905692565667) (lf 3391859) (lf 8117360116132747804708) (lf 125905692565667)) (node (lf 12685107381) (lf 139646433361966) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631495) (lf 1144040757646000230) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 13624369291) (lf 8523817025) (lf 990910671921840216) (lf 13624369291)) (node (lf 33538393350181) (lf 100064618840118) (lf 33538393350181) (lf 33538393350181)) (node (lf 8338874188302428700867) (lf 954863184077553718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 78071969611790) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1220629) (lf 3309861) (lf 6493929531958414721038) (lf 1220629)) (node (lf 3959857203) (lf 117656804884566) (lf 3959857203) (lf 3959857203)) (node (lf 51132727140421) (lf 9371873836529263165504) (lf 51132727140421) (lf 51132727140421)) (node (lf 61029942616103) (lf 1022413882503069718) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14698373275) (lf 3440975) (lf 738672804677025814) (lf 14698373275)) (node (lf 7010591510958326464662) (lf 864785694508711980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912791199888) (lf 981897976786665550) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941613) (lf 120952923586592) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1351813) (lf 8121147479) (lf 1044959920468590648) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 3473789) (lf 8560181054193896308774) (lf 88859811120685952419553286)) (node (lf 69823216705583) (lf 8486367063997741006900) (lf 69823216705583) (lf 69823216705583)) (node (lf 12691760790363645214744) (lf 138001460781118) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13758505101) (lf 3383707) (lf 8190993956846249820172) (lf 13758505101)) (node (lf 130304007577765) (lf 1144016568994218042) (lf 130304007577765) (lf 130304007577765)) (node (lf 125908377247941) (lf 1144014369366933558) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 1022431474152505358) (lf 2089183) (lf 2089183))) (node (node (lf 7822230218758660702340) (lf 3178801) (lf 8560081961807954444302) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 126452897874022) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 981890280205271104) (lf 130306155323533) (lf 130306155323533)) (node (lf 8781695141208057757862) (lf 1022439171270885398) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 120958896783508) (lf 3178841) (lf 7010609507207108591638) (lf 120958896783508)) (node (lf 94298575369917379513745432) (lf 94566322405420) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698569875) (lf 1026937271595335764) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 882795693562429476) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 335877) (lf 66528440295481) (lf 891817186468347966) (lf 335877)) (node (lf 3288670245) (lf 94566926450732) (lf 8117450194722365145136) (lf 3288670245)) (node (lf 4362592313) (lf 981883682867068980) (lf 4362592313) (lf 4362592313)) (node (lf 104576584825608357357961290) (lf 124803965255692) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 2214731791) (lf 3260687) (lf 936825693675978764) (lf 2214731791)) (node (lf 26941189316623) (lf 927853682484691020) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035941177349128326) (lf 954865383906115642) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 14899937488) (lf 1022407285298987028) (lf 14899937488) (lf 14899937488))) (node (node (lf 1677910037) (lf 3277113) (lf 675621310113693716) (lf 1677910037)) (node (lf 134702591025301) (lf 8926494840) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465414) (lf 1144019866925105216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 108807751488355205487820840) (lf 855768598240018458) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 122058542629014) (lf 3244383) (lf 792723697592205344) (lf 122058542629014)) (node (lf 864792845361676440) (lf 102262634922030) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 121510599237829) (lf 1035945570093285462) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584161841) (lf 1022420480646676518) (lf 7584161841) (lf 7584161841))))) (node (node (node (node (lf 548871) (lf 2007251) (lf 882802290632196144) (lf 548871)) (node (lf 8338730055520019054755) (lf 3359083) (lf 1044939574134423584) (lf 8338730055520019054755)) (node (lf 33539064504365) (lf 117656066375726) (lf 33539064504365) (lf 33539064504365)) (node (lf 65427317907527) (lf 1035953266943115364) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 1006739467) (lf 115457101795695841518534718) (lf 1022435875957178438) (lf 1006739467)) (node (lf 3959791659) (lf 98965107114036) (lf 8560181067388035842110) (lf 3959791659)) (node (lf 106115624304816) (lf 7600923349557583544374) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832853205) (lf 990868890479984652) (lf 14832853205) (lf 14832853205))) (node (node (lf 5570207763) (lf 3211553) (lf 8560181039900245147660) (lf 5570207763)) (node (lf 91882494649641645491159056) (lf 116557158940756) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 13893214411) (lf 7896125303430559924288) (lf 13893214411) (lf 13893214411)) (node (lf 134705812644037) (lf 999880487781253140) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1270046982567772170) (lf 3342661) (lf 8117360107336654782484) (lf 1270046982567772170)) (node (lf 101717107957927) (lf 6863008545114027376684) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092016033906830) (lf 112158240014412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958125) (lf 103360737280032) (lf 1958125) (lf 1958125)))) (node (node (node (lf 1335435) (lf 8389566565) (lf 1022421581366280248) (lf 1335435)) (node (lf 125906229502117) (lf 3539315) (lf 8560136017098110894116) (lf 125906229502117)) (node (lf 12953559213) (lf 7084369478396991160372) (lf 12953559213) (lf 12953559213)) (node (lf 135804116066455) (lf 139646433460336) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 42334217707533) (lf 8389533761) (lf 1044959922616074328) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 927843786745823290) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 55531042021443) (lf 981884781841825846) (lf 55531042021443) (lf 55531042021443)) (node (lf 1576329145188302934) (lf 747675610113163278) (lf 1576329145188302934) (lf 1576329145188302934))) (node (node (lf 10182981044251920580612) (lf 3227943) (lf 8117243010447808053262) (lf 10182981044251920580612)) (node (lf 12148170915) (lf 125353251962980) (lf 12148170915) (lf 12148170915)) (node (lf 59928551661581) (lf 954868681635692608) (lf 59928551661581) (lf 59928551661581)) (node (lf 108203214782563847118798918) (lf 846759201572618262) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403094669) (lf 3211601) (lf 891795194289324054) (lf 10403094669)) (node (lf 9076653869361651826838) (lf 9371864818334892130348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107619411) (lf 1144027563506401358) (lf 6107619411) (lf 6107619411)) (node (lf 7584194605) (lf 127550328954912) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 188423) (lf 8523800631) (lf 891816086956720188) (lf 188423)) (node (lf 127005875314855) (lf 3408255) (lf 7674674293757002055728) (lf 127005875314855)) (node (lf 140200686117051) (lf 9371810779537410097204) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564384981) (lf 138003205611608) (lf 14564384981) (lf 14564384981))) (node (node (lf 1171471) (lf 3260681) (lf 6493920523659648335884) (lf 1171471)) (node (lf 103915460010125) (lf 963875882433953856) (lf 103915460010125) (lf 103915460010125)) (node (lf 1026937276964839556) (lf 7896071256936496496698) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114587355) (lf 990869989991612430) (lf 17114587355) (lf 17114587355))) (node (node (lf 10256632912558071889926) (lf 3309873) (lf 8117414147233648443406) (lf 10256632912558071889926)) (node (lf 93091568025198314593337364) (lf 1144040758115811430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 1026926276210622528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243941) (lf 84669039378458) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111055) (lf 3293529) (lf 7969840199041750106134) (lf 10403111055)) (node (lf 106115288719541) (lf 1144008871808827436) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133264076821) (lf 1035944470850093140) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449927759) (lf 1022431475628900388) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 598033) (lf 66527500640313) (lf 999903577525436478) (lf 598033)) (node (lf 7046832169) (lf 1144008871808172037) (lf 8560181059691454447664) (lf 7046832169)) (node (lf 35738222010401) (lf 1026919679140855860) (lf 35738222010401) (lf 35738222010401)) (node (lf 104576584825607806998102042) (lf 1022408384273760268) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 3288473613) (lf 3195157) (lf 7674584201973245181964) (lf 3288473613)) (node (lf 61027123585063) (lf 112159112429644) (lf 61027123585063) (lf 61027123585063)) (node (lf 4899528773) (lf 981886980865081402) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 1022413882368851988) (lf 843875) (lf 843875))) (node (node (lf 2214797333) (lf 3391803) (lf 7969669061156398088212) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 139646433427463) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609573945547) (lf 954875279510765644) (lf 122609573945547) (lf 122609573945547)) (node (lf 128108608659625) (lf 891797395259047962) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 158331889188880) (lf 3375461) (lf 792724797103849504) (lf 158331889188880)) (node (lf 33539064422427) (lf 927847081589604398) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311307415701) (lf 117656066588758) (lf 119311307415701) (lf 119311307415701)) (node (lf 974965) (lf 1022424878693253158) (lf 974965) (lf 974965))))) (node (node (node (node (lf 286739) (lf 2023603) (lf 1022431476434206768) (lf 286739)) (node (lf 55528894341157) (lf 3506539) (lf 1044943972181000224) (lf 55528894341157)) (node (lf 68723839311925) (lf 1035953265466703918) (lf 68723839311925) (lf 68723839311925)) (node (lf 103367511405016791359471638) (lf 1144039658134306916) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 9597722763) (lf 1148555360443678910) (lf 1022439174492110918) (lf 9597722763)) (node (lf 11611234467) (lf 1144013269854748677) (lf 8560181070686570725444) (lf 11611234467)) (node (lf 4765294659) (lf 864791192066850870) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 1044912086344032268) (lf 14832853205) (lf 14832853205))) (node (node (lf 12013707411) (lf 3326241) (lf 5534689832924518449166) (lf 12013707411)) (node (lf 864788446778294416) (lf 1144030862511161428) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 13893198019) (lf 918839885153534016) (lf 13893198019) (lf 13893198019)) (node (lf 134705543946405) (lf 1022401787874983958) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1269907) (lf 3260743) (lf 8560145015501272629268) (lf 1269907)) (node (lf 135802505339063) (lf 837764097012875308) (lf 135802505339063) (lf 135802505339063)) (node (lf 62127843418185) (lf 1144026463994839116) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941675) (lf 107758783856672) (lf 1941675) (lf 1941675)))) (node (node (node (lf 1597603) (lf 7852564533) (lf 1022425979412856888) (lf 1597603)) (node (lf 8412526040113556504708) (lf 3449251) (lf 7305703377987562766374) (lf 8412526040113556504708)) (node (lf 35738356244535) (lf 837768495059386420) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076770979996205891734) (lf 137998642208788) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9887797121270128132100) (lf 3227907) (lf 1044957166320771166) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 102263641997370) (lf 97318390292645) (lf 97318390292645)) (node (lf 55531042086981) (lf 1026920778920919094) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 828740403405979662) (lf 14967070927) (lf 14967070927))) (node (node (lf 10268876947) (lf 3375405) (lf 972855590743441422) (lf 10268876947)) (node (lf 12282388627) (lf 125353386246244) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939107644646129676) (lf 8412679173491640680512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777095) (lf 1022424877619511318) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14832328845) (lf 3375445) (lf 8560027923010472411158) (lf 14832328845)) (node (lf 31339772813353) (lf 9371909854331165917228) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430150867) (lf 963886876812034132) (lf 14430150867) (lf 14430150867)) (node (lf 8389501005) (lf 792723701014855716) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 1237127) (lf 17114783975) (lf 972880880249536572) (lf 1237127)) (node (lf 8486322021408760414342) (lf 3539327) (lf 7231970450385677025328) (lf 8486322021408760414342)) (node (lf 12819325111) (lf 9371873829932193398836) (lf 12819325111) (lf 12819325111)) (node (lf 119311374647448) (lf 1022395190134030348) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 9961593089371192508422) (lf 3195149) (lf 8559955859918876213260) (lf 9961593089371192508422)) (node (lf 6936768500368374268044) (lf 105562176880704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98530627489893313900199942) (lf 864793391358541882) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114587343) (lf 1044959917650018318) (lf 17114587343) (lf 17114587343))) (node (node (lf 12282175639) (lf 3522869) (lf 7305793436785970806798) (lf 12282175639)) (node (lf 101716973740197) (lf 8322416645) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 1035933475465379904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454243881) (lf 747682207182929946) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14966546575) (lf 3440987) (lf 8560280124589605617686) (lf 14966546575)) (node (lf 106115288719513) (lf 837769590141796398) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400632852) (lf 1144030862041284692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449731119) (lf 1022439172210409508) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 79791760605869320014184452) (lf 1007707) (lf 1022425980218163268) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 8926396462) (lf 8191345257408394657840) (lf 12416524455)) (node (lf 4362575905) (lf 9371981916323250487348) (lf 4362575905) (lf 4362575905)) (node (lf 9224371956933029675162) (lf 1022418279878557708) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 5436219409) (lf 3326229) (lf 7231916387398939181068) (lf 5436219409)) (node (lf 1450033) (lf 1144026463994478599) (lf 1450033) (lf 1450033)) (node (lf 5436416069) (lf 1026922977944174650) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 1022420479438716948) (lf 1892579) (lf 1892579))) (node (node (lf 5972959257) (lf 3522875) (lf 792714901499150356) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 139646433460231) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912858267791) (lf 963882478497087564) (lf 114912858267791) (lf 114912858267791)) (node (lf 15638249640) (lf 990876587061379098) (lf 15638249640) (lf 15638249640))) (node (node (lf 1297071879269580816) (lf 3506533) (lf 882802288551657504) (lf 1297071879269580816)) (node (lf 94905178115550791936065562) (lf 105561169854510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003002018649834406084) (lf 1144031961553010774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958515) (lf 972868785621631014) (lf 958515) (lf 958515))))) (node (node (node (node (lf 1204357) (lf 1859763) (lf 1022438073504071728) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 3441009) (lf 1044957166320730144) (lf 88255274414894044026257412)) (node (lf 106115557187765) (lf 126452159529006) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610110881943) (lf 126451891175526) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 10403045515) (lf 8523849849) (lf 1022438075651555408) (lf 10403045515)) (node (lf 12550758539) (lf 100064484524086) (lf 8560226107782356140102) (lf 12550758539)) (node (lf 14161584323) (lf 9371864823832450269238) (lf 14161584323) (lf 14161584323)) (node (lf 1810637) (lf 675618016075104270) (lf 1810637) (lf 1810637))) (node (node (lf 14161207443) (lf 3178789) (lf 8191020979543525720078) (lf 14161207443)) (node (lf 105564995911824) (lf 117656670568534) (lf 105564995911824) (lf 105564995911824)) (node (lf 14698504331) (lf 8486430120989594075200) (lf 14698504331) (lf 14698504331)) (node (lf 9003056068993060733092) (lf 1022407285433204758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 12550627475) (lf 3440973) (lf 8560280123490093989908) (lf 12550627475)) (node (lf 100617327796375) (lf 7896071249239915102252) (lf 100617327796375) (lf 100617327796375)) (node (lf 12396716465226405969936) (lf 963883578008715342) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859787) (lf 114355853721632) (lf 1859787) (lf 1859787)))) (node (node (node (lf 303109) (lf 16443416757) (lf 990893079735795768) (lf 303109)) (node (lf 56628540203047) (lf 3375485) (lf 8117414160427787976742) (lf 56628540203047)) (node (lf 69823350956087) (lf 7822284277342989189172) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426882133) (lf 137999850168358) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 11610988683) (lf 3416479) (lf 6493893502061884063756) (lf 11610988683)) (node (lf 95119232770189) (lf 102263642095674) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681115943859833552900) (lf 100063612108854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114587351) (lf 1022424877082640398) (lf 17114587351) (lf 17114587351))) (node (node (lf 12147957909) (lf 3408175) (lf 7305658328797149446158) (lf 12147957909)) (node (lf 1482805) (lf 126452763590758) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 8412697187890150195264) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608413863) (lf 972859989528608790) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14832607381) (lf 3490133) (lf 8117360108436166410262) (lf 14832607381)) (node (lf 66524279136281) (lf 1026915281362780204) (lf 66524279136281) (lf 66524279136281)) (node (lf 14698602707) (lf 981901275321548884) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 846766896543399972) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 204807) (lf 16577781943) (lf 1044938474623098940) (lf 204807)) (node (lf 2751782949) (lf 918828890909671468) (lf 8560136023695180660784) (lf 2751782949)) (node (lf 1581121) (lf 954862085371232308) (lf 1581121) (lf 1581121)) (node (lf 52233044189211) (lf 1022399588180606988) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 13892706443) (lf 3326221) (lf 8559964867118130970636) (lf 13892706443)) (node (lf 8707709974640019669132) (lf 105562176979008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 98531217821735768159698950) (lf 927843785336537146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832836817) (lf 1022401787740766228) (lf 14832836817) (lf 14832836817))) (node (node (lf 14429642899) (lf 3522871) (lf 8560181040999756775438) (lf 14429642899)) (node (lf 99517816152213) (lf 139646433361925) (lf 99517816152213) (lf 99517816152213)) (node (lf 61029271347279) (lf 105561438683200) (lf 61029271347279) (lf 61029271347279)) (node (lf 66527500738633) (lf 828747000475746330) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14966841495) (lf 3178845) (lf 8560081968405024210970) (lf 14966841495)) (node (lf 864792845495992488) (lf 100063611633710) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311307530437) (lf 981902374027870294) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913489) (lf 1022413883576811558) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1187973) (lf 2056379) (lf 990899676805562436) (lf 1187973)) (node (lf 15637749925) (lf 9060712494) (lf 8560136028093227171896) (lf 15637749925)) (node (lf 4362477601) (lf 98964368982068) (lf 4362477601) (lf 4362477601)) (node (lf 1810525) (lf 1022421578413490188) (lf 1810525) (lf 1810525))) (node (node (lf 11879456909) (lf 3277079) (lf 8191147079233580695564) (lf 11879456909)) (node (lf 35737416605737) (lf 113258624057422) (lf 35737416605737) (lf 35737416605737)) (node (lf 7047094345) (lf 1035930177198932026) (lf 7047094345) (lf 7047094345)) (node (lf 59930430971973) (lf 1022424877485293588) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14563877015) (lf 3359043) (lf 6493992585651732906004) (lf 14563877015)) (node (lf 65425170178103) (lf 864785690750468140) (lf 65425170178103) (lf 65425170178103)) (node (lf 113813078204559) (lf 9371927886321861476428) (lf 113813078204559) (lf 113813078204559)) (node (lf 892971) (lf 90166597550112) (lf 892971) (lf 892971))) (node (node (lf 3422855203) (lf 3457383) (lf 999895880608120864) (lf 3422855203)) (node (lf 9224227824150620029082) (lf 1144026463994478638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002017000365523092) (lf 119854821408858) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974899) (lf 1044926379995193382) (lf 974899) (lf 974899)))))) (node (node (node (node (node (lf 90119) (lf 2023669) (lf 1022420481317765168) (lf 90119)) (node (lf 11476983971) (lf 3260777) (lf 1044936275599491104) (lf 11476983971)) (node (lf 35738222026805) (lf 116556554731566) (lf 35738222026805) (lf 35738222026805)) (node (lf 65427317923927) (lf 1144034160576266330) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 1384601) (lf 2089087) (lf 1044959921273897028) (lf 1384601)) (node (lf 1400875) (lf 864790093561856052) (lf 8560181066288524214332) (lf 1400875)) (node (lf 869299194305118384) (lf 837769594571014198) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1567303803656110156) (lf 1022431474018287628) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 1543675923) (lf 3244315) (lf 7674701295563557027852) (lf 1543675923)) (node (lf 62126769446929) (lf 963886877550231636) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107553867) (lf 1144016568390189114) (lf 6107553867) (lf 6107553867)) (node (lf 107598678076771388835266596) (lf 1022435872601735188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1269787) (lf 3227973) (lf 6936768486617095995412) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 7084360466799689891884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781587041621250719886) (lf 1035940071998275660) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811051) (lf 124806381305888) (lf 811051) (lf 811051)))) (node (node (node (lf 1335431) (lf 8121131109) (lf 846777891659677752) (lf 1335431)) (node (lf 125906229436579) (lf 3424627) (lf 8560081973902582349860) (lf 125906229436579)) (node (lf 12685107373) (lf 8322482222) (lf 12685107373) (lf 12685107373)) (node (lf 118211661586583) (lf 1144040757646032998) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 7453250302387237781643) (lf 8523751489) (lf 1022438076188426328) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1144014369836744758) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 954863184882860086) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 124804099473422) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 46732801122323) (lf 3326245) (lf 6936651389728249266190) (lf 46732801122323)) (node (lf 3959873587) (lf 119855693824090) (lf 3959873587) (lf 3959873587)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 65427989127239) (lf 828744801452490774) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12550627475) (lf 3457359) (lf 792716001010778134) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 864785694777147436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 1035941172315209806) (lf 1728595) (lf 1728595)) (node (lf 7584194661) (lf 124809334456352) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 1613957) (lf 8121147447) (lf 855787289937690684) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3506557) (lf 8191291208715307974694) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 864790092018352180) (lf 69823216672815) (lf 69823216672815)) (node (lf 12691900403601495457816) (lf 138001863434308) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 112711552868493) (lf 3178761) (lf 8559928838321111941132) (lf 112711552868493)) (node (lf 103915728511117) (lf 927847085414924352) (lf 103915728511117) (lf 103915728511117)) (node (lf 954875284410613892) (lf 1144014369366966326) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 122610245099727) (lf 936826796073680910) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1237015) (lf 3211569) (lf 7674674275065304383502) (lf 1237015)) (node (lf 33538661720085) (lf 126452159528965) (lf 33538661720085) (lf 33538661720085)) (node (lf 121509793800333) (lf 9371927879724791709760) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076843046387410583718) (lf 1044917583902171158) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 120958896783500) (lf 3211609) (lf 7231970436092025864214) (lf 120958896783500)) (node (lf 94300641405253634983526424) (lf 1144008871808729132) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8043744303020015894674) (lf 9371972926716181774420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211023) (lf 1022424878559035428) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 598021) (lf 8121032793) (lf 1022425979815510078) (lf 598021)) (node (lf 3825541157) (lf 94566926483500) (lf 8560172052492199690288) (lf 3825541157)) (node (lf 35738356162593) (lf 9371927873127721943092) (lf 35738356162593) (lf 35738356162593)) (node (lf 104576584825608357357961242) (lf 738667311346778124) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 3288473615) (lf 3293455) (lf 972854491231813644) (lf 3288473615)) (node (lf 34637904994319) (lf 963882479369502796) (lf 34637904994319) (lf 34637904994319)) (node (lf 1035945575395639430) (lf 9371900854828492554298) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14765719760) (lf 747678908648046612) (lf 14765719760) (lf 14765719760))) (node (node (lf 2214797335) (lf 3309881) (lf 6493929535256949604372) (lf 2214797335)) (node (lf 103915996881045) (lf 9060712568) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644900102929465358) (lf 927853680941187148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807456308923179341512744) (lf 1022421579353014298) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 122058542629006) (lf 3318163) (lf 828752495148040224) (lf 122058542629006)) (node (lf 1531963) (lf 102262903357486) (lf 1531963) (lf 1531963)) (node (lf 134705007239381) (lf 1035945570361720918) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129454063665) (lf 855775195309785126) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 155659) (lf 2007219) (lf 1022424879364341808) (lf 155659)) (node (lf 1351717) (lf 3391851) (lf 891820483057057824) (lf 1351717)) (node (lf 68723570860085) (lf 1035947767908483118) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1812045835) (lf 140204310388927) (lf 990900776317190214) (lf 1812045835)) (node (lf 3959808043) (lf 98964972961844) (lf 8560289153779092930622) (lf 3959808043)) (node (lf 106115624272048) (lf 7896071254737473241142) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832853197) (lf 1022438071088152588) (lf 14832853197) (lf 14832853197))) (node (node (lf 1812127763) (lf 3244321) (lf 8560226075896518934540) (lf 1812127763)) (node (lf 91882494649641645356941328) (lf 116557159039060) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 13758980291) (lf 8043699256020504772672) (lf 13758980291) (lf 13758980291)) (node (lf 134705812644005) (lf 1044916484390543380) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1270064574753816586) (lf 3162439) (lf 8560081965106489327636) (lf 1270064574753816586)) (node (lf 101717107957911) (lf 7084369473998944649260) (lf 101717107957911) (lf 101717107957911)) (node (lf 1712209) (lf 112158508449868) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 124807186710560) (lf 1941731) (lf 1941731)))) (node (node (node (lf 1597579) (lf 8389566549) (lf 882806688678707256) (lf 1597579)) (node (lf 6641602578041397330052) (lf 3252619) (lf 7674701308757696561188) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 819754096549871668) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 139646433460344) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9887652990688889487364) (lf 8121098305) (lf 1022439175968505948) (lf 9887652990688889487364)) (node (lf 90673421184014633310388236) (lf 963872583764852794) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 46734412161093) (lf 981884782647132214) (lf 46734412161093) (lf 46734412161093)) (node (lf 1576329145188302926) (lf 1022408384407977998) (lf 1576329145188302926) (lf 1576329145188302926))) (node (node (lf 83418980840614172431630340) (lf 3260711) (lf 738668406630514702) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 125351842578439) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 954868682172563520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563847118798886) (lf 1130506870629826582) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12684845205) (lf 3244369) (lf 972859988789952534) (lf 12684845205)) (node (lf 9076653868811560468630) (lf 9371873825534146887724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151171) (lf 113258020143182) (lf 5839151171) (lf 5839151171)) (node (lf 8389501029) (lf 127558583386144) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 319495) (lf 7986798679) (lf 1022425979681292348) (lf 319495)) (node (lf 127005875298467) (lf 3441023) (lf 8117396151526836600880) (lf 127005875298467)) (node (lf 12953575607) (lf 918833288083767348) (lf 12953575607) (lf 12953575607)) (node (lf 119311441764505) (lf 138003474047068) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 43433863553039) (lf 3293449) (lf 7231790286609372577804) (lf 43433863553039)) (node (lf 130304812884133) (lf 981890280943468608) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630279) (lf 8043645209526441345082) (lf 1630279) (lf 1630279)) (node (lf 140202699579599) (lf 1022438071222370318) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10256777027746147745798) (lf 3375413) (lf 8560136005003482988558) (lf 10256777027746147745798)) (node (lf 93091568007182266614972436) (lf 1144040758250029158) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707800064226900869260) (lf 1026926276479057984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500755045) (lf 124804904779802) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12819062935) (lf 3342681) (lf 8117414151631694954518) (lf 12819062935)) (node (lf 101717107974313) (lf 1026919677798285358) (lf 101717107974313) (lf 101717107974313)) (node (lf 48933972254741) (lf 9371981933915436531796) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927727) (lf 972867686110003236) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 335897) (lf 113643491687329514818043960) (lf 1044939574134726718) (lf 335897)) (node (lf 7046897705) (lf 1144008871808172039) (lf 8117504237917893689392) (lf 7046897705)) (node (lf 4362575929) (lf 9371972909123995729972) (lf 4362575929) (lf 4362575929)) (node (lf 121510733373595) (lf 792710506875322380) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 5435957261) (lf 3227925) (lf 7674593209172499939340) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 112159112495180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416071) (lf 981886981670387770) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 828743701940862996) (lf 811075) (lf 811075))) (node (node (lf 3825410069) (lf 3440955) (lf 8559964871516177481748) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 139647037456504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858300559) (lf 9371900864724097204300) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638249700) (lf 1022425977399590938) (lf 15638249700) (lf 15638249700))) (node (node (lf 158333969637400) (lf 3391845) (lf 1044926379994693664) (lf 158333969637400)) (node (lf 94905178124558541550665770) (lf 981890277923356718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704738771093) (lf 1144031961552912470) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007733) (lf 891803992328814630) (lf 1007733) (lf 1007733))))) (node (node (node (node (lf 548883) (lf 2056419) (lf 972874283179769904) (lf 548883)) (node (lf 88253503491431971867082756) (lf 3539307) (lf 1044949469739221024) (lf 88253503491431971867082756)) (node (lf 68723839311917) (lf 125351842578478) (lf 68723839311917) (lf 68723839311917)) (node (lf 119311441748167) (lf 125352648048740) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 10403029131) (lf 1148555360443547838) (lf 1044943972181237830) (lf 10403029131)) (node (lf 12550774955) (lf 1144013270325116980) (lf 8191291225207982391364) (lf 12550774955)) (node (lf 97322144410151951708749891) (lf 864791192335286326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832853197) (lf 1044959917515800588) (lf 14832853197) (lf 14832853197))) (node (node (lf 14161191059) (lf 3359011) (lf 7674512145478718750734) (lf 14161191059)) (node (lf 105564995944616) (lf 1144030862041055239) (lf 105564995944616) (lf 105564995944616)) (node (lf 14698537163) (lf 918839885421969472) (lf 14698537163) (lf 14698537163)) (node (lf 9003074085041039229124) (lf 82470016122902) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1269899) (lf 3293511) (lf 8560181044298291658772) (lf 1269899)) (node (lf 101717107859607) (lf 9371783753541599313964) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843418129) (lf 1144026463994871884) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958115) (lf 124807723647008) (lf 1958115) (lf 1958115)))) (node (node (node (lf 7158066364012550996100) (lf 7852433461) (lf 1022431476971077688) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 3473785) (lf 8117360117232259432486) (lf 8412526040113757855876)) (node (lf 35738356244527) (lf 9371783757939645825076) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076798002144061472918) (lf 137999044861978) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9887797121270329483268) (lf 3260675) (lf 1044959923018727518) (lf 9887797121270329483268)) (node (lf 103915728511147) (lf 102263507845178) (lf 103915728511147) (lf 103915728511147)) (node (lf 97926090784102505085681668) (lf 9371972910223507357750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 1022418280012775438) (lf 17114587355) (lf 17114587355))) (node (node (lf 12147925139) (lf 3440941) (lf 1044913185855111182) (lf 12147925139)) (node (lf 12550824099) (lf 125353252061284) (lf 12550824099) (lf 12550824099)) (node (lf 114912724082885) (lf 963875880890449984) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407277777063) (lf 891795196235792406) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14832607387) (lf 3391829) (lf 6936723451720333836310) (lf 14832607387)) (node (lf 66524279136309) (lf 981879284283686956) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698586323) (lf 8412697198885266473044) (lf 14698586323) (lf 14698586323)) (node (lf 8389500973) (lf 1022413883442593828) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1368199) (lf 17114783959) (lf 1022435875286089788) (lf 1368199)) (node (lf 1035927981128999046) (lf 94567060062252) (lf 7305757426680649449520) (lf 1035927981128999046)) (node (lf 17114325179) (lf 8043735278220454035508) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 666609717308719116) (lf 1794139) (lf 1794139))) (node (node (lf 81605370723237347941498886) (lf 3244301) (lf 675616912067182604) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 105562042728512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217785703672605851654) (lf 9371810782835944980538) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967087321) (lf 675621314609987604) (lf 14967087321) (lf 14967087321))) (node (node (lf 14429659287) (lf 3408183) (lf 7674728318260832927758) (lf 14429659287)) (node (lf 101716973740181) (lf 8926494832) (lf 101716973740181) (lf 101716973740181)) (node (lf 1695823) (lf 1035933475733815360) (lf 1695823) (lf 1695823)) (node (lf 66528037642341) (lf 1022408385213284378) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14966841499) (lf 3473755) (lf 1044919782924877850) (lf 14966841499)) (node (lf 106115288703145) (lf 864791188308672558) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762974708232082422267924) (lf 116556555026516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718439) (lf 1044925280483565604) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1187975) (lf 1007675) (lf 1022431477776384068) (lf 1187975)) (node (lf 15637749927) (lf 9060614190) (lf 8560280138883256778800) (lf 15637749927)) (node (lf 35737953509409) (lf 98964100481076) (lf 35737953509409) (lf 35737953509409)) (node (lf 9224371956933029609626) (lf 846753702403866636) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 9731956877) (lf 3162391) (lf 7305703363693911605260) (lf 9731956877)) (node (lf 35737416622125) (lf 963883579015348302) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973286981) (lf 9371972912422530613306) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 855765299705135124) (lf 1859779) (lf 1859779))) (node (node (lf 5973155865) (lf 3195197) (lf 828743699054985236) (lf 5973155865)) (node (lf 1499191) (lf 139647037456508) (lf 1499191) (lf 1499191)) (node (lf 131406606508239) (lf 8412697194487219961932) (lf 131406606508239) (lf 131406606508239)) (node (lf 15638233256) (lf 1022439171539320858) (lf 15638233256) (lf 15638233256))) (node (node (lf 1335331) (lf 3539301) (lf 891809487940616224) (lf 1335331)) (node (lf 94905178124557991190806554) (lf 105561438289966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8117540287063797563540) (lf 8486529214475047567450) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007735) (lf 1022435873809694758) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 1728691) (lf 999895880944042032) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 3457393) (lf 8560036937906308562980) (lf 88255274414894044227608580)) (node (lf 106115557187757) (lf 1144040757645852718) (lf 106115557187757) (lf 106115557187757)) (node (lf 135804250415303) (lf 126452159610982) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11476787339) (lf 8523849841) (lf 999913473130086480) (lf 11476787339)) (node (lf 837764100167843978) (lf 100064618741814) (lf 8560280150977884684358) (lf 837764100167843978)) (node (lf 13624729795) (lf 927841587118587958) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 1022399588314824718) (lf 14832804045) (lf 14832804045))) (node (node (lf 12013756563) (lf 3195173) (lf 8559955861018387841038) (lf 12013756563)) (node (lf 864788446778294416) (lf 117656804786262) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8043708269824413548682) (lf 927847083871420480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9003074083391570215076) (lf 747680008159674390) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14698111123) (lf 3457357) (lf 8560289130689348747284) (lf 14698111123)) (node (lf 105015642742935) (lf 8043645201829859950636) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448525) (lf 963883578277150798) (lf 14027448525) (lf 14027448525)) (node (lf 1859755) (lf 124808529051680) (lf 1859755) (lf 1859755)))) (node (node (node (lf 565253) (lf 2023543) (lf 999900278990553144) (lf 565253)) (node (lf 88858040197222780681601030) (lf 3391869) (lf 8560136018197622521894) (lf 88858040197222780681601030)) (node (lf 69823350956079) (lf 7896071253637961613364) (lf 69823350956079) (lf 69823350956079)) (node (lf 66526426882121) (lf 138000521257008) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 13758472331) (lf 3482023) (lf 7010402336126691033100) (lf 13758472331)) (node (lf 103915460059277) (lf 1144016568389681157) (lf 103915460059277) (lf 103915460059277)) (node (lf 117111747289283) (lf 100063880544310) (lf 117111747289283) (lf 117111747289283)) (node (lf 1827031) (lf 891790798189281294) (lf 1827031) (lf 1827031))) (node (node (lf 14295441557) (lf 3440943) (lf 8560036925811680657422) (lf 14295441557)) (node (lf 29140480991253) (lf 126452897808486) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 8486484164185122619456) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143297191) (lf 1022435872735952918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14832607373) (lf 3539285) (lf 8560081966206000955414) (lf 14832607373)) (node (lf 35737953542185) (lf 1035922479812231212) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430134467) (lf 8486529211176512684116) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 1022420480512458788) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 335879) (lf 16577650871) (lf 1044959920737026108) (lf 335879)) (node (lf 3288670247) (lf 954857687928700972) (lf 7305766433879904206896) (lf 3288670247)) (node (lf 35738356260897) (lf 9371900851529957670964) (lf 35738356260897) (lf 35738356260897)) (node (lf 51133398212635) (lf 693631315072991244) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 927820697673220230) (lf 3162383) (lf 6493947545257412608012) (lf 927820697673220230)) (node (lf 8707709976289488437388) (lf 1144019867394883648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127007486173379) (lf 927843786141843514) (lf 127007486173379) (lf 127007486173379)) (node (lf 122060556402896) (lf 81370504495124) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 14429905047) (lf 3178809) (lf 8560226076996030562318) (lf 14429905047)) (node (lf 103916265447589) (lf 139646903238768) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232238784527) (lf 1144019866925006912) (lf 52232238784527) (lf 52232238784527)) (node (lf 66527500738601) (lf 1022418280818081818) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14966841487) (lf 3244381) (lf 8560226083593100328986) (lf 14966841487)) (node (lf 864792845495992472) (lf 100063880069166) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307530389) (lf 981902374564741206) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584210993) (lf 828753597545512998) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1253509) (lf 8389566557) (lf 1022438074846249028) (lf 1253509)) (node (lf 12416589993) (lf 139646903238702) (lf 8560280143281303289912) (lf 12416589993)) (node (lf 106115691421881) (lf 1144013269855305780) (lf 106115691421881) (lf 106115691421881)) (node (lf 51133398294605) (lf 882782499422896140) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 14026940557) (lf 3293463) (lf 8560081960708442816524) (lf 14026940557)) (node (lf 35737416605713) (lf 113258758275150) (lf 35737416605713) (lf 35737416605713)) (node (lf 7047159881) (lf 102262635364410) (lf 7047159881) (lf 7047159881)) (node (lf 59930430971941) (lf 891794096724164628) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 12416393365) (lf 3424579) (lf 8560027921910960783380) (lf 12416393365)) (node (lf 31339772698647) (lf 94565516558380) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609439662223) (lf 8486529206778466173004) (lf 122609439662223) (lf 122609439662223)) (node (lf 909411) (lf 124805575901216) (lf 909411) (lf 909411))) (node (node (lf 87650737709102135901454371) (lf 3539303) (lf 1044931877552914464) (lf 87650737709102135901454371)) (node (lf 9224227824150619963546) (lf 1035941170838618158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003002018649834291348) (lf 119855089844314) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811091) (lf 1044959919260631078) (lf 811091) (lf 811091)))))))
set_option maxRecDepth 524288 in
private def p43007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50061a589f393e628844a953ff851a102499a53fd88560daa9fdc9f1146a24da9f6c2f727d94fe619183b307094fde4a08970944f28d42d38a26a7eb1a6c2fb52dba5b620129f9c25d1ffd4f4e9e98074a7e301d49e980b6a7df0d148c153ed85120bba9f5ca2113e5237e02588de81ab012c06a48df9472237c06a48cb945e232c03a53e9936607b44bc8914a73f166c9cf8074a7cf10ac1b753a380ea4e8c10b53e593e228d452153e382f602229f0c9c511ef28e447b4a259482289440253dfa7ba2e4c2078b86a7bb104420c8c329b4b07b46d288faa7b703c40fa53d9807e173c9eb812d25d7271c476ca3b11d9235646a92eb061d2e2e5c5840f172d4f5e27b864aa7ab01d405793d3a75e232257bc60f0ac62bda9e8c107029d4c4698888d4a79f139c2c653cda79a111421c8bf6a79b30ac21b8d64a797111c5f353ab888230aa643cc872756331a9e4c325064e30ba4acca3512b14f1e41a93c5946a289e5138804939328bc4e453c392164f0651c88dea77f27246d2ca2f121d367e6d28d9f1bc1369635286a91b494ef635086e4a77727f44b853b980964ede03a88cb145e4ed648781eca767110466353b18cfe365a4d6c9ad275f28ec46a53ad88864eae2228bdea753110460c53a7929a07d44f38912a74b01d410c93a3923e23229d0c64b119b01d446689caa73f232c51789aea73b238c490ca2f12414e6e07d8088a733060c04449d990961a942d6866713b227ac4b98a5307e61e0c4464d9f8d4e367a9cbc28d08220fca2ffc3f3272219b22fbc5f7101a17fa9c2c87b0cee19d43cc9384a72b0664959c42725654e4e19c833726994e464ba897b13b54e3e43c88550fae22524a1c9431891270e51a89c2a71b0404044538b92f625d29c4c95b13fb28844fe52b18d8a4ac299bc78b266e25c29c3d2d514794e16409889aa66b21dc21a9334a6771bb499d53838f3a206c33c538189a61cb29bfc4bf006d4d4613f83e4a55314342a545c590fa171420092a9066e0ce49a849039472240a9bec1ed09e24dee4889379919a01d22e2c87d0f420a6c14e85c4a6ef243c4b1ca2f12c54db6210936ca6eb09f43ba496793ce259a9b9c5ad0c254dc610387a2918b231449a4a1394261e2a9a7c87d103e0cdc19c934f0cf528fe43e8691034a19dc33a87a1103e100a45ec8bd147d4dbe262854aa6db06649b3536b901e207c2fc53698f7e032416d49d1949627429b3c87d066211541fe431b8b7216ec01b43178636021418b463790fa115c44b46318c6e204c31853658a32145401b47318dda1cc29b1c6f50fb2138442d8748a6c3215c449535f84ee09c438c535d8dea1be4129535b87aa122a506c8c5141a1e2a507c78b05de283c520893ca6b31e2c51e8a4b14194d5e1398314918323044ec53558ca602229a9c0c905b9274e52089d2a6a314749a7c51b006d4d36289850f006d4b4696889d2a6971bdc37c8036933f28844cf5349834e06a401b53478d86079a9a2c5ab0cfe19929a1c6f30f7a4bda4b6c85f02be0ea245fc6ed12da25c445e88bf127a27e450982f30e6215843c54943915a31da461c8c312854d062358384a67f24fc4fdca3513f54cf614782ee87bf0f7c3c5533b89a61cc2992c88d264a0bba99cc78b13ae4cde5108a12a66b0c9c1f75333851e0c9c1fb53318b521842997c74d18ed4cb6332853313a2292c4cd532b931e2802994c9d1149628f24a0ca2112814c9e439828f088a0bcc446932592822884528532382220512128c05704a14c8623083c4a63f0f2403a8965119b2864466531d8932139239bc0570e6e094a98dc047013614ec0655319808a09c4100823286eb0e4c1ed436b86d6203c1ba531780ae09cc128531582da042409581ef262723b4988ca3b1219064e2de86748323064c0078190822f03ac0f54115822e0454410530f86560fea986c32907514c2e2b985a4a6134c248f8826f23fd4c26135826d240d4c1e021817f01114c1639e8628a6070804118822f10760dba980c20104614bfe13e8772a5fb016424f850d09c54bee37986f709914be6139827105ad483e907921509da4842907c4f309f2483a97bc87d052e1e8a97ac18325dd4bce28687a2a3c7478c8f7825d23d5478e131826923c54bc612f826d23dd18a602b8628a5df015c13a8088a5db09ac23583c4a5d728ec4a3462984aa00d427346258c52189441052e980b2022290bc7e50fd2485a973c485058e0c7a972c6f510f22154410491f9476247a971c27100ae080412a52e180ae09cc12b498f9472263a96fc6c50dc14b7696e8885147a23144b58a2307de1e1c40252dd8ef21df440283ef25b7289c51a896ea59f112c96752d98b6e1a34960c87b0d6a4b0296bc9a10f16230450a52d5949625aa969c15503d14b4645e8a4c8b87170c33d52cf90fa0a5c20f83fea56b1bac41a87b325694b360af8632a5970cac1b952c993a216ac25a88c5136a174a38bc6f30e2d4b1e43d85110cf14b160a181c4a587130401b46c790f616f436392c18a2e19ca95fc22d257b1bcc262871ea577293495cca4112d94ade19283eea56b085438352b3852e0ffa1efca41141d0f761ef808707b94ac643c845311314abe43a85ab0d021992956c14306dd4aae4608a52a55319e440f84008b8b19e42e1c5c30b8a00da953c85911354a960418087063d) (q (ReplayFast.packedGroup 6 0x8b41b65457949a274c50a5329a6522212349c5b70d2613142fa545591662382a29c8390e2d514634c84c50b6a193441c85f4a6df1eec9b7544f8b3e14342c1544d8d26512e2db8672a8930c941fb54478e0651162e99443937a27d2a20c7bb1072131438b53f18a0e4fc4957543f934e275aa1ec7db26c150ee2d686832873141433254378d1e19caa17c7db285d4fc64eb89a70acd4f762d593d18a0e19929e7c313062202229cbc5d3137227529c0c8c1255d4d4e464894d061d4d1635985bd0ce54cce25a8702a65b1ebc4425327851e0fda992c2810ee94c863ed8892934b26944e18610a63f0a2450945858f321612981c49909cd4b761ef89f8a5a71b5c44952cd82e64c7a95bc8b1117528562828a14917f1f5445f4a4b80724fc22ffc8770bfd29064399324947721d49964a3990e24b7251ac023279d276643b89d88b8721ec2e14a33808a4c0a517c84f270128b6135932094571f4c9934a2990be4b3220bc41727b9288e43b92b6944301349e84a1f90ee4e5a1bac17b06e928663df9352942f11049994a1590ea4d12503c0fd25cd281622792d287e721dc1f947038dd61c0a095c03b02551cb6376872c843b00f410e4219807a086210dc03d0435085e01e8216897b00fc25e44b9807e12e225bc03f096d12ee01f84ba816700e405940b5807202d2057c039015d02c601c80b0816f00e405b4151809a05420a7c04d029d054e0268152829b01340a6412f807604ba069c04b01a5035e02580d681b3012c06c4241809e0902121c04f048508fe027823e848f013c1234133807604ca10fc03d043d09160278244826300ec098412d807604b226bc05109ad136602884d889ab014426a44dd80a2137226dc05109b51cbe376872e936f29044db49ef948227ba4bfca4b12fd245e5258916919f292c46748b7943222da4c4ca19131124be50c892e9247286449148d9943223624f5ca19140d252e50c894a91cb286447249b1943226c24caca19132922d651788b4932728bc5024987945e261a496ca2f125923ee51788fa91df28bc477497b945e264a4aec97b12b925564bd8954927725ec49d491993d624624dec9eb137926864f589a09427288450941ff944207fa505ca21143d125e51a849691a328d446849f1946a28ca4a8ca3512a126e651a89b893d328d44f8497992f227a24f0c97913c126364bc898c941325e450549cf92f2273a4d9c979136526664bc899893cf279c504494d93ce2532498c9e7126124964f38924916728ec4594985947626124bbca3b12ed241651d8904916328e445849e39472278a494ca39125120165168804942328ac4024981945220124bfca2310091e2e50b878a92fb28543c5491b94221e2a24bc97f092d24664c08496922f25f424b41ff923607fa468c91903fd233e48b81fe80eb234403a48c9919e01d2463c8c900e922ee4638074803322ec00c48b7916e006245cc8b9003122d645a8018916722cc00c5435896a1ec4419853501520b74107870692eb25d44bd943394aa22321f7c87707dd0fde43b83f687e321dc1f843f590ee0fd2442c87111092236439888c8cd321d4334466d90ea19b2332c8750cc9199e43a86668cd721d433547058dd61c12383c6eb0e0d50a602c9428a8570164a1552b390fa4aca9cac87d27294d8643c93608e6f09cc39b543184e209429afc6f326bd4c8e0219322a63b016498e419390f6064a987c87d261d4c061389300a60b09dc982425380ae094a12ac05704a9096602b825889cf016427344eb80b213aa272c05909c9138e02c84e289d30164274489790f2225a44ac8791129226643c8898912721e4449489b90f2226a953c879254d095e02b825684630114118467790f619da33ac87b0ce9100e43e84028cf721ec33d467390f619ca33cc87b0cf1083637c820c894b1bdc25240df80a6037a3a4c6f50e91058602a81608197010406541458086051238cc6f30e311c76379871c8e8f1bd43a347458dea1d123a1c6f50e851d0637a8740845f01141174237808a08da119c045046508d602282348993011c26444c7808e131a265c0470995133602384cc87f721f41fd43fd90fa0ff21ffc87d07fd100643e84008e371bcc38d471f8de61c7aa13c871284d508e4389422a83f0114a0f538390f64e0a9aec05726b94bee02392faa85f21e4a17514189a64502458c8b1003150be3608892814302843d152498fca1fa49244b81a85e2e045fb82f9174d2e0617d8301170150be6ae8c2305ee2f12a16c4e70dee128441053d99042048c90045bf8b7e170401b52018f3e4802925c17127b148063ce80a7269547ce925920108f247ca925c47b08fa492a955c1cb038a025c0655285a50a1cac91e49a990e61f442b3888d255626a2a15c56b2853127c272542790ea21dc67754258f660854156542390ea21cc703542180b218c2966c6bf25994f3e0178519279d507e03d8027046550762228441154d506e37687cf10a2506a2d3c5a70bf9506e11e872e92d705bc98f48c5918a25aaa0cd33f05dd505e41687af0dd621c44f6894f147a1c1c1a885d1110950561a582ad2827254c49cca211271504628392aea81f240c0c652b7851e4adaa06c2b70f45269e51089a6a8170c941a5433b86762082a04c877051e11041f754078d3617f2a02c043008a500e195842506e5) (ReplayFast.packedGroup 6 0x588e18082aca8170f0ca0556218ca21b92b0fca0d126958765098980ac371b04a455619a91a131c24c862eac2f4fac4eb56158e0614bca6ec9a113e91fce13e82368fdf0c8c4bf46658fea1fc43f787f312fa284c46089710cca0fbc35094dcac2721e442c961186522082b07c28d07dd4aa62cf92a8a57f1efc95f560d902a0db2b05c3670bed58263ab8702ac0f04f41ec836aac0b0cbc09b836eac070cb41b65601898a17f2a65c7bd29950e26a0d823d13fe25741c455ff88b20582afec0fb0b1957eeace84c6abf30bac11f55f7868a085aafac1610237047408d8820abe71354af8c99911d115562aa87930a994fa607993e90b3157be19b829b080157b609595eb878a57a64b388f2abcf13b424a812d2b7a12daaf2c72b0481578e01680350992032c41c82252bc31ef438c55df81e64ed2aeec0070161576e0bd8275072e0f82979c4cb098e1eec97955d991ee0532aebc03901de22eaaeac7090a7e1322ae9c7390c3e139aab7d56f118d574614181832b51573e3ca87a10aa1573623a81f4ab970d8c0a255c993322402ae3c495096d162e09283450b9e17ec1b88c588b0b16142c5494d8fae226a185c8c9129a0c2a644c43f086e10ec644550d810e5432ae2c14d002a08faa26c5112899570e40388130bf157063c687990aa156fe9d780b4ab7b263447a55bb923e0862adcc09311bd56de27988caab6b216444b55b38f261e8416b43ad8a7215143d143a5875a20541d255b185061ddaad7c5dd0bd62082ad1d5a301a956b64fe8980ab570cd419783e0ab530cb419983e0ab4f03dca9e55a5aa6a04b4ad1c8ef11c5568624c84c72b3f1934a3f559d8b3e138aacdc7110995566608f8820ab2f00acacac0fb0aea037aac9c107025956461028232ab1f1c3c119558580da01ccac2558d80e201b40398217124a23cc46d958b8256003c057557b80e201b400880152af556261bb8242ab0f1ce43b955858996131c37d85210432248446b80b6ab070e641c78820ab030864abfc92511b555f649088d7015d55ee057950f025955e6084812caaef01b403982e5011a090405993af125555d62b8862b09c555ce510957191f255be476812caadb1c343bb556b8cba241aab4c00f0161559e03880730436557c09955658436558e121956192522472aafc92511e555764948242aab70dfc0fc8242aa9f0234aa75559a75e2382aabc0cb0f7a1e8c15e8718aa3704aca8d814eaaab0cbc01b5553811a035aaa7c0d52a9e2382483c10f031e053c47d8906aaa31c342f584caaa9f4ebc058554d903a20441d5554b84f208caa8cd3652a31552641e814306de0dccaa3c27b0461551619183b30695550e0238088aa831c442664c3598962e9c2068cd4971330d42048b88aa7f104c2038b94aa7b025406554898d3a522296dd2db144554ee1938a38aa73043c0a6553781ce03948fc553581260352a99c0f301d244c2a98c37707c554be8468ff70e5642b2a96c5cd025954ae49288c8aa530e4c0bd83e2aa4f25e4480552583f2085a9efc2c304612e1678883471fb1105e9ef8417081610545c25523852e0ffaa90c7d9049e1d22a8fc8a11a815476095951b91da23e2a8cc7d90f45545e3e9888caa2b25441a6551384d24de2a68c82f29a15446198844907f953b63d894ecaa1f2364478550d81060c72a85c5050a695426077859d135a02caa83c79b0805541641e882094831f4c5205503866211241fd55018fb2216c2708740a9ff085441a8704a9fb0c8c9e254fb8f120fda3fec7fd111953e62078a22a9ef11241e6841d091553d6681889d19fd525e20f9496a9e7210c9e252ad879a0ca441e842b255953c607580b6a9df08541a54bab8f6a2eaa333c5ab0ccd53b625a8706a9d708b41b954e9884a52faa52c1432949516641d9458a95f108444b8899102a52baa73c28f184953962cf850d29231f64a4854e38f76538641d8716a9bf1e1433254c390621edca6154dd8866225aa6dc095006d536642888471c394c3e226841d11321e6c98754d78fa63082a6ac85b0e91534e07981f4a9a31ed444254cf8c7a184aa66c7b52651532e1168718a99308f41774bab8f6e2eaaa63c851298b08f4a0d9389a7120e12a61c419110953063768851278952fe19583fca63f1f5498f54bd853a0ffaa5dc5070a0a359a95fc839257d52e6412882f1ba152de9bd81eaa96b1e8416d54b3864e0fc2a58c27504ad52be3cd83faa95b082c01b54ab907a050c2fc54a98bf217dc41c84c8a94f16d42fc54a5907a0dbaa51c4df006d5286195836ea8d3109ca3442cf859e1e8aa37c5a928dd527e19083f0a93b08b4a4dc7bd0e3d52662d485d2a92f0a5c1fd54958a221a5c33c5493852e4c3aa1bc511286d52462708582a91f1074987548d893a131aa45c8550fae224aa44c7bf01921542a43c837278952169f587028d2714443dd84c50d261b6c2a55483834a1712a40c205045d51fe24c84e2a6ff050c196937f0bf951f625a85d30a5e51ee4cf89baa8f31f5c42a87490e8209dc3bb54778b6a17d2a3ac27704a151ce1048250a8e312dc4c68074a8df18f4308546d896a4e5aa35c2830ee151a614b8400a8cf0a0c3ba5465884a1002a31c8071026518634d85f8a8bf16b431e92af0c22270c4ea545d84c6232aa2dd3290cd14cce3d89332a72f19fc9cb8a14a8b3))) (q (ReplayFast.packedGroup 6 0x7b2bc3c08f2f0d0b7e48581ec85ab0b543ca82deab0f00ac012801d006200ccacd8711063608cc197883d2b0e2082bd0c1512f3f572426c579d90ba1dcabcdc46303e55e660c183e0af2f1364b9084baaf2b1cf412a5655acaa07b2bc9c90b03e95e462e4959aaf1f08bcb2f8232af1b060c32a56a5ad4a07aabc5c8ed2ed55e2624c84c6af0f03bc29380b0af0b023c058576982da5da2367c8570d9e5c7abc1c4ef09a95e060b38da5029d5dfe1418088aefb1a542db8678aef7259c47f56d982ca55c4b6c577984ea0f6abbbc7930b195dd62af954eaee70234bb8c0e301a95dbe48681ecaedb07ac9bb83c887370e6c1d08820aed724340fa5769820e5c0abb3c495072b183c26a438b872a0e2c41057658b6e19d2bb1c7db11315d8614183e4aebf37f44558d40aebb0144adb40238036008c044575b89de15642cc558ba75e562a976c16f06864bb4af4d5e902655d6629580b0aeaf020c042838b06a60f6abaac04d296d5d4e24d84c8aea315c430d84e2ae9f151c2f284c6ae9b014424a9470ae9701cc153957b0432248449188d711e202bc007812cae930d541195747828a0d5c1b28820ae8b126498184e32b3b1f643a1461f8932131c30f959cae8709f402380ff0a825ce4aa0802926a95d060b69578ae7f026404d87a2ae7b00ec0fa890d121e23b4b9dc8cb001204b2b9cc71109915cde2af80d4ae6b220c345573385d6034ab28c2712ca15cc62ad80d4ae5f0b94069572d810a032c01784c6aadf00ecab7572b892a1cac26b572989020b2418b553d8a8a54f2b93c0950196169416582b92e4b15bc2bd87a2ae4712dcb90c98513215c7e3ed889aacd7101c21b8a22a87b1b3ca1e53b1a762381a2c0c7db2cd622622bec57d0b021e8ab8ec5d12bcd5c6e305814e8a7303fc29c809b01955c66084834502555c5e15380b2ae2b021c39e8774adaf0984b6b54298e7a50a2b89c5cd277f07b49df86448e1f1c3c98c5711809e13cc39588c91262090aa89c03d02d6013427f9512ae1f059c0878da502995c3608481710b9a4bae09692eb0c895c2e12e81f904355c26141827b0e3155ce0b281072ae55c1e0418654ae0b03c4a5b409f813e037ab81c1ed262604b2b80c57f28fd5bfe129802d01bd5bf601f84f726f15bee29e85f1098d5be604980d2adef182c7a456f58e0a27bc4fc56f388ce117c80352f9a5f2094ab78d6f1200e11dc81456f188da11c480156ef813a4d2ab76c4b5210d5b8e3cf96e2add7015402b954cadd3015408c96e7832e4d2ab65d6cb1f7640a41a38ef0adcb039476256e385ba5b3416d56e18fce3e7ab6fcee102e23e8ab6ec98f09ad36fe3a88dbe98a71cac62956db82ca5b66083814cadaf0de41e256c98ea235226e5c6f52d92372c25a8d8d1b131d346c456c98eae1d3c6c384b51b9131ae37986f518d231b43a88c6aad8f5b1c84384f521454fceb6493f31fb154961a395249e0f05d40b68f06adab23c409656d3808a010416e56d181d65b3e04780aead9b1bcc37c954aa65f4cbc63956cbad963bd41a08ee4ad970d0c1a28fbead9309a41318fb2ad8f13f427c9076a74707e49d156c581d603cc743558b91da562ab61c3632ce55b06027804b1d5d5afe04a80de86171f9c18556bdad76409412f8ffead7709b41318fdcad7323f40a7524b8212492ab5bca1312e20fd2b5ac2e51da95ace32e8f429b971bcc37a8dd11b87370c3a68dcaa7c3053c9f08644ad631d346aa56af81c64de2b56cc3d188612d461c56aba782034ab54c0eb011e02bcb53d31103d95a96aec890aad471bcc37a946aace71bcc37c9672ad434b544a74f5f9ebe3d4c1a28edcad3f15d4272569d8e023e5ab4dc167029d5a660c183e4ad2f01440268f38ad2b204440d86f50dee18d431996938ae21392b48d69110ce21a481d5691a08a21ac856568f8f1219aab46c6f30df209f411954478f6212d4a23568b9f2e173c7d156898de61bdc2f284caad0f279c46456858dea1bdc30d84e686170b941855683a75e02bab40c53d099159fe1bf8f188347010c0d1567d8e9a59ee7ec8f11068a4112b3cd04508ee4092b3bd0a30fd24092b3ac183011209fc13d82d8ace709ec11956719f163dfc1a28ee0acdf59bc7c584791f0d59be23d847d200559b684a90a90c163d12b35c1d30b1959a61398252accf0a0c1ed41a38226025c9a5419f8346067c01b52a78fb61b5495354cb9076532a466c8cd0c89599646489671459598e4ca89caacc34c64b28965f8f7a1c5ab2ec17d0c420582b2dc17d0c421952b2cc4990995595e313862d1041595648688ed0255594e13a8254a64705e49915651840208bab27c33705360feaa3ac74928ea1d02b26c71f04fa1c5ab25c7bb09821c7ab24c7bf05b958264139608ac8f0404246564581fa04042a745c5834a1a5c2e25643835659069a796408a2314443478676ac8306ac2e18402a69f207c9a745c38f420a6c14e85c2ac7f061cb1ec5ad0cd958ee25a9614ac7309ec11b5637806208caa82c6f510b65412b1ac5fb0a8e17e2a82c5b52a095336a1d8683299928be3768a2eac671f8c2b2534f8cf614749a7563189c2216c317562f894e1c0aaaac2950532555295ec839257958b641d822d08520db20c9c6b3032558ae3599436ac5303b418480af275e251ab13c32f022a0dcab12c1010629) (q (ReplayFast.packedGroup 6 0x3c48693af016214842c895a10aea449a090c11f024a02ec090866f0a7a072a39ac10105020c62337c66f1e5e126405d861b1e5657543d1804700b2028c01b8207236e082c0fb90db039246ccbc484c90df620e438a88210bc2072a38ac06d00e61ce427293250aae15d48dc9127054e0b9410c939d2aa519be05d84990a6e15ac052978928fe568428f85b50cde52a2090c4990176186c08f90db008e3cbc7958031024214842a685370a7e1e8a30dc7350ae613922a6c05900e25fbc47888d92f7a449c07d8575013d048608f90db039246cc24c807100da3cbc795978909921bec41c81210e724c94ba591b8823f02ec24c8059008e01c40368f2f1e56025c07f8541019613240d687bd22d646ac2d285730ad61e8c14a9703020a00da05dc1c92366126402c80471e5e3cac8e584fb09fa47348e995d301765e2426485c90bda56bc37d916b0e2a047c30d90db012e153401b461b9e5e472c27d91cd093213f48e995d31e5602ecbc495af0e2a047c2f291cf0bda45ac26487090df617240e491b300b2011c03685290a9a00dc052809d0146449c3d197750e6a474430d93028e2b472c27d91cd01765e242f685e5038915360fb95d12ace0d148e040bb8932472c27d91cd09fa474caa895d3008e3cbc795854d2e9e14ec2a480bb0bda56bc26287150242071206bc06d00e60b94049824101ae1c842ab84e48e2b016438a809929591c563d187350edd02ee2a685490932472c27d91cd09fa474caa895d3039201640238f2f1e56596405d916b030204540a280c5017e550c01b97092c0502ee8d59659239613ec8e684990a9a152429d84fd23a65544ae981c9236601640238f2f1e561c5430b882125e60d148e09709030656a4ad592e9017600da979c6fb239613f48e9807100e64bccac3970b043646dc0fb935f04a5561e038806d123e5dba979c0591e5e3cac39e8735236e5cfc3d1970b0416248c01b88f1020a04aa38ad6590df613f48e984fb239a07248d9807100da5e34981970723821cf43b68345236e5c2c48f890d03ea117423b831d2371153634e8499239613ec8e684fd23a65544ae98059008e3cbc79595c12b9e1c542a692f30a26185c41081cb030204540a29557865a00da38ad1cb09f647342f681ca8c9f0a9cac641c9893201640238f2f1e56555c0e491cb09f613f48e691d32e721c4413e95d32b3656bc2f282052b0e5704ae78231269a1efc3d141c9aaae126402c80471e5e3cacbf1853d0c9e5964acd871523a613fc8e6861f2b4651fc30b8821040a5fac01b811502420722bf5c52121b601c4036808b01624ebcbb791aaafcf040418c55a3afc61484aab90db00da155c2ba954f224d193ebf184992fea555c86d80471e5e3cac2e4864f2fce15ac26297eb23a613fc8e685ed2b4645aabf5c27d2fd61dc2bf1c4992e725fc4bf157e7a8fe4c742da885b2fe65f9cad08632afe751fc98e864f09325fd47978f2b0a6e5fac8e984ff0c9a4732bf5c49900b2011c13e87350f46080cac380368c9f1264bfa95571e5e3cac01697eb28fe4c74bf985b510b60a6416d810104f2008c32791cd0c6613fcbf391d30a6e1cd43d157f58a7e1c4c26457f3a8fe4c742da885b2fe6193431957f3afe651fc2da84992fce5d4429e84c50bf220f411a57f3a8fe4c7442d85b51e5e3cac2f685f3239a18cc41084ff2fce0d748e984c50fe55fae045955721b601b42ab8575224e035447197eb2a9d5fc624c955721b6011cbc484c90b9217b4389916b2b42568e02c807100da3cbc79585570ae615d42b587a3224e080c04695a32fdd555e24c8f2f1e565fc4bf991cb01fe1504264973910721c4c8e984ff239a56842b9856b2e7e555abf9c4992fe201640238f2f1e5613ec27e91cd23a65ce4388827d2ba6561cad782050462030401b57f1898e566c2a091d309fa472abf5c5212f121264b9c91d309fe47342f6916b09921c4c2e48059008e01c47978f2b11de5fac2b9856b0f46080cbf7d579025a468408297ed814600dabf5c52109325ce48e984ff2b424732bf4c03504615f9e24c97512e725f8e8e684ff23a51646046807100da14840f6890b121a243c9e093af12c6035405785570b22472cbf280d32fc646e2bf2c1010b495f8e150807100e60b9c17291c5236e0a9c17b91b3040259441388251067a0ddc1c883c523815bee24c96faafc31ed428286830a5d5f7e3c48783134e27f42b287e30e594bdea3492f72fbb06840ce934aa9331a14a4c57db8a0614babecc6f70dea206c40884e50c5d1fde072890f11c607cc21f80d88f171fe43fb878aafaf1bb43e18a0ca2830be48a057d586621124a4b57d3844a08322a6c54d0aa21eecb2c57d1a7d61c1abe7c6f70de6132abe6c5bd0d9219ca986c3cd2619488e10a9222af971b3444b56d9820e5b62ac9c1652b251896312947eaf934de4be3c9cb0c914bf62c293032f124bf43ec8588af8b131cbc4849b0b054bcea3f849925e55f0e2a080caab33138cace84e682430484acc57c18a525ef604697bcaf7f1dbc95ec7bb25795ef607180b0af771eec38c57b9857a1e8abc1c5592f055ede01580deaf6b00fc27a9378804b009400e818101115ece0499730af6300e407981672f495ebeb5380b0af5b21b432557ab8aea138abd4c99900e95e9e4338648af4b01349db57a39222) (ReplayFast.packedGroup 6 0x47248e680590dba473c8d5801721b614ac03081ed039624340218181275e022405b827d05021c32030c0bb238e13d48e584f7239a1b748e7801721b614ac8d58071020203ec8dc912708fa5ef49888116802f02ec8e384f5239603fc06b85a50176471c27b91cd09ea472c8d5806d00c2468403881ed121a23b427c91d3035a45ac36e91cf0ba204cc19e898505c2005c29080c9097a1bec3f995b123661f848e040d78176471c27b91cd09ea472c8d586dd239e01848d084ed239201c403685570aea449c06b90db035a07b48b5890b0ba2185cb8140d78176471c27691c909ea472c27b91cd0aea449c2ab86dd239e01b406b48dfaaf656323f0c3450265185e00788de89274ebcbde41f7a62207d206bc52b2a9d018605d91c709ee473427a91cb00e201b436e91cf235607b448693af00c203fc86d808f2eb1018603680bb238e13dc8e684f5239646ac36e91cf00e207b448593c101ae24349d7849322d6060402184ed239213e48e992e904ee0a048db91b900c2003cbac90db2d7e449c0c7c2e52df1018605d91c709f2474c249916b008613dc8e6818109da4724974827d236609dc8db81f9050246e427a91cb00da46ac36e91cf00e21b6c8e881ed12164f0406b8911120619740c7806103ed124e05d91c709ee473427a91cb00e201b408486dd239e46ac170c5d12e05035e05d91c709da472427a91cb00da15d430b8093224d0186049806700c224bc47288b70926035a08ad4790edd02ee08a91a10176472427891cd05c217b48b581090b9201c4036970323551ce623e81f48e1b46cc15391b885c3045405d91c909e6474c27791cb09e2473436e86db05c203fc0e342e1808e07140e381812e86150426684c7291a19543868029006618e40448145102a0a0c1b641158176472427991d309de472c27891cd008e01cc8d582e122d6044c2f68181028a06b419e90db0cb646cc08a86fb0e72243448f821f2e160a9c8db91b900ae09dc9c6473980e201b40f641158176472427891cd09de472c27991d305c245ac2f6865b236606b486d91ab00e201b42668521022a56c49d791c1121a1abe23d81f48cb71c4413e877685c302ec8e484ef239613c48e691ab09e6474c038806d05c246ccba1871121b6196c48681f508f656c48e0465b84fa1c4403888ed0cb60a843f98231067a00d4bc881328cb74ebc13e871100e201b4ac580b7067a148411980352e710b8605d91c909de472c27891cd0dba473c8d586db23a2129c038806d00e63cb4794820f0e7202a404b80ff0a8215341508913237256cc23e81f5121624444f1894b061e0c243e487e10b4a155c797858d03a616048e2848d05c2222c3578d190cb64b5c2984f2f8f1a1e6c16b49138176472427791cb0e72150407f91ab00e201b40398f2f1e565c9c2d291270aae07b4485890d278223b448f80d5001e004409682190b921bec26647398176472427791cb09e2473436e812503951c8649289128e2b01c4036974a8a7b011c07f85410112082e01484c8823f14fc38484cc822b047c05b40bb893202ec08a85c9098e150486d852100e201b42cf85a3235607b448693af01625ef40fbc08b01be449a08fc2a1054e1cd48dc411581761264036811f234204548e984ff239a5d448e881f721b6023c10585210a7a473c32e861f816223744f086868417047c8d080bb022a474c27f91cd03ee436c047807100da5e24ad085ed0c2e45ac47188ef2af107de24c85412e9e5e242f681c4822b02ec30f811521b6072607f81218a82169208ac61f263a1cf48db8721022a07dc01684990176575430d81c923663cbc795820b02421e8c29082950e6a46e41539577224e19be07d80de8c3f045401684990176575430d811f234207248d9806d1e5e3cac2ab85750ad6449c3d18093052a54d439a88e123724ebc2a690db02421484b8b454d81fe5f0a08ac4990176575430d811f23420164023807100da3cbc795811521b603fc2a0973f2f1200dc2d281050272155c2ba916b2b4a449a08ac4990176575430d811f234207248d9804700da01cc7978f2b011e082c3d181210a421534058916b11ae234c49693c10c2e51fc98e872110b61cf48db81f9048204548dc82a701ae0b8c30f9127238a178c2f681df0c650456a3f931d10b6126402c804705021cd414c956d022a00da30bc5570aea03548934121823e468404780bb00e201b409085570aea449c06a93c1121607b48d5459185024e32090c0bb039246cc98e85a50e421cf4090420b817607248d985370ad650ac2d294290e42048608080fb236e46e48d5912703f20a9c2c89576823f02ec0e4849900b2011c7978f2b023e436c090916b0226185c8e684ff23a6186caea866f2f12178c10580370ce3029405187a28417126426486fb2f1220e405d91cd09fe474caea861b039246cc7978f2b005a1c54410820b0f4615aca3f851f0ce218ca38ac1f70c363cbc79587390e2a50ac9b891b68cdf126405d8f2b1e5e072430b91cd09fe474caea861b022646cc02c80470a6e1e8c051803703ee082c14a873523720a9c30f84c50be6178c41087390edd187e24c81c92b0a46ca30bc1130932016402385ed0302131cb2c861f2bf6051429b853f0c2e20ec38c88210c360cb4bf687a2824346ac08f90db0242474c27f91cd017601c4036970303da)))) (q (q (ReplayFast.packedGroup 6 0x5956084816d2ca961de98981ecb0eb00ec01f85d8b0e726bc4c384b8b0e31ac44f189aab08f1bb4c23586f926222e235ac5170d6a19da19dc033006a0ceac36c5932fb5510ea218706b0d71764a85812501520702c34c4b510661bac282867f0f564fac4cf8a1326661f7429754dda9ba542ac33c5d3137a2842c32c19b0d7219d2c31c6ed0f9a284ac30ca3306d5617e3e68a0caa1719fca85585d885e20ec11694eb28b25c2416a80c3260d144635c8510b0b71afc0af81e4866b0cd401b540b851a101c1569413281561164149844b0b31e241fa5585896a5612c2bc46b08ee482ac2ac6b930a7066c2885851a722602ac27d5a703856136c1d980ab0971ddc3a158498c7a37b2c23c84f27895d5e0c39756a70b066c9c255c18d3a0324c1b95c0b08b1bb442197eab0871a74bba5841924a22e2c12c5ab0f920a3c43b87ab301660943fc8801307560fe3eb88550e8560f631e85d4b07721dc4ea89db278a4e2c3c383f6b01719fcc0555df9196577ac1cc0bd038d60de217813d292560d6283866ab04b19fc2829824ab831efc3cd95c12c925b4c114974cb0671e4c3d082dca70b1adc3489384b06318f46f0582f808a010416a54cf908a533ac16c4c7293960ae3d587a71b0960a62cf850d0aa153ae41d94eab00f19fcc0354fd908e53f28e4c6ed2391609e07e80cab04b4ce4c0558238c7a37d2c10c7b91425607e13f8314b03b126c28f581b9c520bec61354938d3a03240e544238846524ac0cc08501060f8abf1d7e318fa0ecc66157e387725f8a2e1c5c3269e1002961c83b2585605e7148e130e9e387ac0ac7571c45604e201879b0f42226cc08c8130cf5152629d85490f45603e3768851239308f48e45807906612d4c03980b8b56602ac06c71d1c3550d69f5899f2869602e282866ab00b19fcc02580992fe27b2c03d6170e0d601641987a70eae16ac25a85050e06585c3355803839603f495552c38f761c5c9618718aff7126c26357f1aff65fc45e343c3878631fc1d98cc4a44706040a244138826488ac00c27504a55ffe3cc867aaffb4ce433557fb86020bdc6124c318ea2383a1e1c3c3077230c2bfcc5ab0cd55fde3b682790e31128e25185c6afe738146d886a31be55fc617d8b82afdf1a8c6f757edac9a1dd438b57eb90ea16ac51257e3878630babe1c7750e315eee1f18370ac8306ac35c9640a587089c96157b38e3e593411757ad866211542015795851e0c9c11e895b870a0bbc4a0895aac1b201cb065791913a227c6e8578181b61612bbac0c9038d1c163d7882d0e095d5e0a381e2aeab093c1065751865651a2ba6c5a301115d2e413882d1bad506611e94192e315ade43b96b6ae93101c3d39623118a583aba3c41305ee5cf61449424a71308f49c497378e9e506ab11c215051a588ab98c59f0a1a5222a41c691290558ae2de962aaa971efcb24954b05b5516e282868328b55cae3c688071129587e43987d3051e1114509897113ae0fdc401866a85630be4144961f05615bd63d3874d2dea5c62b93c93b14915c6e428823d27125c663a6941aac1f0c94206960e89130ec42444dbf8eae36fab8bc16d2e795c4e0b39754aa331bd4a8c42e182da0b82b88c1752e255c0e276974cadff098cb8856e382fe5d1ab55c16d2e0557b60b795eca8bf2114a2f542d80b250b251dc5051475538621794e0897b13fc25e40d789e2035aa4cc82f2931598e08797808b031b542c0564b82ce07b21c4c85107111a4e34c8692a72f16ac9cb546d906651b298ac03b262928ce1388a32aaa70c9caa955518fae55428dcc17b237102ee27f80ba8fc305bc3f0562d82de5c62b10c0e92f6558260769716ac0703a4b9855f781d25cdaaf2c4f92e55574e0b5971aaa4b0974a9255d182ce5aa2ae5c0f92dfd56ce0b6812caa9f038caa755af84c65792ad5c2672bed56a635f9620922f1bbc48b48d18de223420ffc6f103fd233e37888ce92331bbc48c44978dde125a979c0fd25e547360be91cc8e1b09f4386558f84fa563aa9ec0f72a79569613d9748ab4711fcbab558d85065e62ac3c2772f2956163d39608aaf71e3cb71556d82fe572a517c7cd145d548642e9520a7bf09e49ef553781d254daa99c0f52a652eae3d48baa944305945104a1790ee285a503c27f140d2516073830d2d56251204fc0f9013d555e07b96bea54f1164953494d90aa2532a4ec83b293950c61009430a60301149805553851a110c1f7555190aa51d2a96c32f2aad4e4e9a69393033a1002a05c82b28154bae0b892eaa9c320ec1168a192c960a6414a8037065e04dc1b946698d4e19a29c8d39107e952b619483cd2c5950a642e8748a73b32fc680844118454e6613f9398a6e3132401780caa5e709e4161831ea3a309e411751cf85021dda8e6c62302c1472eaf78250a39328944ab83848c8f131cbdd84ca8c87190c0388646a38f13ec07a88baa38b20e438e51c193d6272a8dcc39907c146de2f185f3104146ceb318644a357216c3a351a1809a05ac465516b845e5384118512783f20862050c0f901be027c05050db8da218c2796c73d09c9244e13f84832a1a0f8a386c7110465185e08481712a5912f613784b782ee232a06bc6050c9102ee0bb97ac801b00fc4c388cb001a12da030c79b0f42163200bc06d00e202ec8e384f509f213b427b91cb23a6) (q (ReplayFast.packedGroup 6 0x255c11582831e5e5f1438d495781120f84061822d05a90e1e1d886c316ae2d6c42385a10dba515c0a38157070e02244ab8283308a540470f545783c615d486d4a11a8ae22320f8c1c503e21b840928a10b233654c6ff8d8f16ae21dc5e299351ba61a6ccb3938b14aa65646d586c332be1b8c6f685a132324aac415814318f1659e146960f07ee31e40c392c4b26b1ee4146850516b22d5443b88290b56613433f990b0316062470f98e51b561b0c61187d32c3a1bbc37888b11166242c4c881ef1f521a94c9a8decb1cb656435398e4b2bf1a6ccaf59538d22066c35c81932eca654acb2c4a70bf9650ea6a8847064e21dc41499430b564f12cb1c6611119658634d9960a9ab535444e88a3114a10ac6ae59618b6a1934a554781a71629544b988c10b5a1a9444687810cd96576319885b2639535644e88a3114a53542028443108e0c9c43b8d5d18f220accae92d91bfe10b434d8bc52aa664646f6864d0d761b82c8cd38b14aa25bc2d686a532324f12caec89d114a228c6ae84050886211c6d587d1085a2f14aa9938b14aa6564446995d1bfd657e32686e0b2bb1a6c350819b2ec9535644e94d532b7228c6e9594d8d725d92815c4812055535645294d5113a65164518d5ca90b26044339484a9ab10acca68405085a20a444e8443108e0c9c43b99450b56633c4518957149a31e45e283b72c1e0e144b7995904724f14a798dab0efe387c44687d90d4a37b427094d4b2b31f44353888cb2af228c6f68dab32ab1f44354888cb29b10b4c9e85c90a731ae4348819b0cee1b8437182c50a7206040e15943b28665342e499538d221ae40cd82c50dc206040e25951858a060c370594f914631e2ca6d93d3285652e042808307c10b1632a86e0856b0ad416287a2b29316943715947a62e1242ca2c8a31bfd650e451889d1bfd56b637695ad283565064fe941ab27f19440c2c157027a0f640c258678dd612d4c33593d8d22064aa72c6bb29c91c5e05f8197038d05763dd883b0e2e130438c8227258616fca968137032a0574091593b8fb2160ac9cc17902c163f6348819b0d7263f2c94c8290dd664a2c9bc28f270d64d626e84e11f3164ce96a8a2283e31bbc37881f11f49635e48581eeb0231b2c28b981131ad4e1e1f79387110964c60a28087046564be0c38a16b25b25441a5583d905260f2c95c27f260d5fae4e985ab0cd61e14bf55515aa2a290ac94d8092b09649e3b68088b24b06240c581f0b24708f44b789590709648637786f11f4207c645b81f0a9bf290c51e93c513a2537a0f8c91103df07bc03481f0b23f211c11e941b10d20e12c8eca172776506ac8dc17b02c140ae242902ab2331dfc446568fad1e0fdac10c50330414cfe99f82f2b10f08f4c4343ed87da284ac8bc6cd2c8564563ed99138daa2262508ca110c7626f42ea59118f4e0be4a7f93fba7f65092c87c2f50762123ac86c21529fe27cc1a856a1864a0a3410a83f52d420d424b6c44f12d963063d885050dd621cc41487d3051e6304506886713da4ccac85c8730dda1f2cb0e5909a5aa27b2c83c329079a0e9ac82d3393069640e1ea848eb133141cc4c5901910a1decbfc58ff916e2442c7ec1c70d6a63eeaab81e6b0bf1bb4c2f58c988426322c7cd705055963de21598f5879a122ab32c26b2cc963ce09e836ab1e31e9c50955cb84e6572ac77c2730631634640586f326020db2b69c0e7031d0cd619983348327066c0c945bdb1a2066c2de451d81ca07b228dc7a10a361474b6980368b7b1e642de5527aa4e1aaa9acc6ed0f9a4d62a64d2b9315e0f7a364c28905ee53222dec5bd0d9219eabe6d7cd0f326342c76c04500860dcac75c33d07b9283e37687cf047a283ac74c6a727b9633e43b92b9319d639e9e080d8b1cb4b449e858e38f665872c70c1e903ca027406f40b3811a038c05958df832a048ac6ec80d0c71636e0e198d9aaae078ac6bc6cb26415f2e42c84592f9563563698896b1a727c443758d18d924d82c09c6cd08ae06acc0958cfb15e2892c29c6cd30a54bde25c85d6844710bc195829725ee28641119392aa3b041c0b2951cae3f1b54b8f58cd97721d3c5df57dbb066154a3f7c8470fdd4b5e96b97dab183141433f85ab0dd61ec425a98c11235632e36a894cb09b16acc2658c983320ff2c63c45729d1631622b9394a8db16aca3658c38b564722c1ec5a9307963064dc85d2b17f1bb43e68507142562f60f393232b4e0702a79c6ed29e562ee09588b711e162e60bd9350a9d30664a74522b84da4eda881d103054e48aa6bec6850d0235f2c5bc79d10416256193882f312914460d58510b16b1a742179774b16704940e158b18b52611ac57c78710020fbac4ac5a9312962b645888d2b157181c9e258a98d465042c53c7010971629602080430385199e3408666aff31a04bfc546586565192c51c4fd0b3162860648316b0d712d4c35589f8d464f72c4ec5031425626e4968242b1331f5450958979242235cb67589590a628e2497c92f1221624e02b80590e9162463d082d8b11f08fcc46c92f11f91c86390821aab7756ec486553b908e54eac45d4e11b1960d62d59834b113141429949ad935a1662c43c7c30ea2210c3975885884a520ac41c691310306940c9587f81aa61f69e181ecb0f7059c9f457af811e03acbd75879821204aaa8ed51d0299) (ReplayFast.packedGroup 6 0x1bac3768e1b1c4e53540c381d7032a19b424592c313aa0ec43a598d2a9ab071c0e280c5027a04dca6a415d803238b4c2a8e070b562ddc5b9842b0e2e20a42e486e33186167cc9f8db32e9a141c3e383d702ba64ba93dcc63237a22ac34088a930aa35028ded855237a1b14a459275115e37fc2d591c9886a472293ac829108e35746ab8751332947264148847064e21dc1dc88af239146f6c2a8c6300326624cbc4c638b921a7493a8c630c02661c93d88a9115646f4623527ba4ea1a7463186010b92661c93a869d237a318c30085c930a64b7c362948b058a1b8c041817d0b3e63842198c4b0772627293ad1bd003232044548c7a900b16a44148847064e21dc40293c5130225744ea89fd313e369c6018441323d46f663186010b921a7493d91bd330e22a4455869d0c02172436282c5306e2fcc5d18441082262528ded27b0d3a318c30085c9330e46f2935cd45115e37fa8dec5c90d3a180496f86c529161b8c162859f306e4a940be84e9170249ac8de860f24e949ee631993524f622a400c98551c0164d6631927b32fe22a44148019108e0c9c215869d0b5218042e4887731861b0c6d698a913aa4f1437590591c2a1044c9a597f8032664293dc01924f6649ec2a8e06a4f718f44148019108e0c9c93d8d6508561a7430085c91c5a630c3618db3324e42941c38654b18710ac34e997ea4f70064cc44c63a4f60064c618c630b921a74cc39998b187630ccb799a11152006463d59a1b33e65bcc61599f80323202ccec27d06d549ee2e480190d3a49ecccc999b1152661c6f7599bb3321a742e48019330e37d2cccd997115622a469b59979a7622bc6f6527bb18665bcb158019332e22a493d85ab1c0149eeccb88a9318610ac34e882900321afc37186e124f62d8c5af85a30ca20ec4044848b092210cc18899992a7549ee215869d0dc61b845b18b5f0b46194404483d7092249ec188999988222f1accbd8c3085658ac34e88290032211c1938b7316ee381c35f993f0e2e1b8c716859f2e9a36cc1eb992702bb124437583110e6a057470d58c3ac5620a4423832710ee664c42b86bd112e522c219989d077221a4cca88a91a82354cc618bf2b32b0c9c43b8d4517ee355cc61c5ab2b5962764148847064e21dcc4e88ab115235046a998c317e562764148847064e21dcc4e88af1a8a2fdc6ab85ab32d9664e00c998d332322accc7c8a91abd663600c998b9aca66264578e2cb30f114c96f86c525621b8c16287db0b4605f4c705985881a2f32cc1c847064e21dc6f38c0d32da37b2cc0c42b0dc20b14ca8807f0106060424881cb06d60b0c955597f8dc60b14ca885a3010e60dc18c8490b2fb1a84cbdc59f0dc565e66a386811ac950de35b8691286e19cc37182c50a2e65da96bc50325ad65de04185a4b2eb11045e95737a7160fd299fc23d267e5cdacb9c847064e21dc6ff8dfb32da304acb8c9e7117165be42b845331a965b63a895acb2cf659c7d4596b8a5e65a62c786e4b2cf1ac4cabc5931f3950261939408b28722c4c6b8fa8b25f0064423832710ee4f144c084d112de2f34c21992f185564d65b18b5f18f653845e359278a0e1f1c2d58877278a260426889d5179a6114c1a59199aa21d5c6af551b820e546ac60c28f07dd627619388771bfe16ac362948b2393308c8e48e1eb08b061cc21584189fe2332bb2c49909914bde95c89d325ed5d5e41c965eab5323bcac946958d2a5d92a7dc69b25895356c9392c2a7c305ac9f0535590724d542fc54cf899217f2a2bc69b027e194c0e281d70dc14bdea7d866c96b308043864b558f6a62724d4d70907c11a4e349944c92b31e642a9461190ee1f4c1478a1289a321dc14687ad14250066451889d114a00646ae434f8d861b8a00cc34f0d3a227445194d50886211c19398551bfe00646e984d10d421b0c35f8dab32ae37b42838a4d0b5a274c95c866d32ce061cc218bc489a361546ff869d32be1b843718ded0c76163c2cf85ad0d4a36accab85071352293c52680cd1386274c9b997570cd90066451889d069e61546ff8b5916aa1a7429094d50886211c41485ab12b21a8436186bf1b5637b4cab85070c7a293c52689b91386650c4e994cf0c221bac37786f10cda052c2688187031600640e2898d024a4bda4acc8a3113a0d3cc2a8dff0b562d645aa869d114a110c42386e30b3e36accac86a70a0e293c526994313a61bbc3788fa9324a19b21c3c1830302122c0eb81c4869f228c44e8b5716b62294a6a8443108e0c9cca98dff32320a841c3869b069e1b0c611995f0dc21b8c3e98ded0c76194c2d085ad0d4a02249e7888d0922294452792ef050609ec4fe895913863cbcc8f86111c3e133c3a2434f8d3622744518d8f29aa654c6ff850516b22d542218847064e21dc6d599590d4e293c526895112b2270c4e994570d7e37b42d6866d030e062c0c481c5024a050c63c83b7105653f41a783850dd61bbc378825d30820862a2bc69b1b1e1414caf86e10dc637b431d85ad26e61694336814701f6061c0f14387864e211c22194d5114a228c44e991932a637fc6c78b5916ae2d6c5aa88771ba620a42d5984d0cfe061c0c5818931ca36ac3618c230fa6630470981f114221a946f6838728ae56a49e754578d861b749e7815728ad0e1e3de86c31ba6654c6ff8b5716b60ddc24883872b52))) (q (ReplayFast.packedGroup 6 0x60aa93ac8332e9549ae1999754a0db1ecca7f4de1840a56926d3d2e90112014c2c2458b8762162a6c5c80f26fd318e1eb999c98231afccaf4c0b8f7a10bc0a1949d045a0b74a7584c3017a54b2600c74b0e9e1d047104bfb810a1dda5dbc7b329fe0854a004bab82da55ba4f8d8e101f207a2402d4092776621a2dec3273246502229cc18307c50eee35e9360870f530448d40ab870e17241dd80ab0d6e1a44be6853883e31a14c4a40ab877607c405588a9070e20a45df85c906ee4ac4229996f0d8a1f6c3eb85bd100a2eac17a89f1051a10445db4bbf8d021a146bc4bb7864e22149c38a3d088227446058c11313e30024f8c877176e2dfc5df94bb0882255e1478a0e900b1234247842b32a2652c0db98e103ce05ecbdb81608b7b10b4245848d062663840bd859782c200ac08c83bd81be079a1ddc0ab11520e1c4148019064e364434287b5077638046128441051e4e1c2029952877702ac00c88a9070e36443428b5f16c607c44148847064e21dc1bb85ab0296385461284412a76103c2088c7b12ae2f1a0f8c1f1015622a445583871052172442383271a261ed41de8d370b520eec19388771a821414362948b1aa62fcc37687cf0b2b0a3cb0e43bd90ee16f442b943d0d7a350444994bb17e6522c2d587c1051e40ac6a941f1b2fe02ae1de81f1070e1724cb780ab0d221adc29cd4370dc60b14409808326421692055c0ab03e20ef4cb78de10b5220a495887d732e50ef6055926b03e216f42e483bb8d6e1a4496f819b058a60440c0817d31b507c600c998d0156381c2e481f1085a64f429c41f1803202acca98e06829720a43759867096a1ec4a424149915e35ca055c0ab18c616ac41486c52562114ccb7948b0fb6660c0a4814b0cfe20143768c1d1b4e1104351906c82970e1c4148847064e21dc5fd996d1b1505261c38d8f1c3e19fc3768804815716ac1c388290032211c193887716ea2dc47168d970cfe14143d580ab076e052435086bf0d8628546fa8db313ae275431e85930f8e269c4dc89f1278a4e5c51d8567307a21bc37786f1095e02340718129024e1d8c95b414998c600640a48df50c7a02ac1db8e2d070e365c3d5850516e22dd422e85ab10521724423832710ee30ac220828f304a1f240c581892c3a1bbc37888b1121607bc7c4978d1f41052605583b7067a318c22e8601003238b41c38d970f5614145b88b750b5620a4423832710ee0ddc615828f0f92587422086f10dde61340c58189116222d448589e503de3ea47c486b13296155c2c985a51f3902ae63180191c5a21dc19385ab108e0e1c6cb99291c361eac282867f16ee2dc45ba8b7310520ddc64081f11bea18f44ab8bcd07761a843618a15272e36cc4eb89d50952164c4cf89b913864f14299983d26e61bc40558149029662ea1ddc019275617246318387003238b40f8998106ee2dcc5bb8877064e16ac4238d973252386c4ab8bcd051a1eac2828b7116ea1174414984d0316062493a86dd18561f2417c961d0dde1bc445888b3121607bc7c28f911f3a120c2cb85951f120ef41dd88c6a4eb49d47164957885608b4b03895683e3006443b83270b56211c1c38d973252386c2158b7716e60ddcc9f81f112ae4eac5e6828d0d7e180443b85ab1b2e1eac2828b7116ea1174414984d0316062493a86dd18561f24b0e86ef0de222c445a890b13ca07bccb35275979a365c3d58b7116ea11743728c2b0f920be4b0e86ef0de222c448581ef1f423e147c8886710d61cd42419206a3930d8c0e041f180321afc1c38d970cfe2dc45ba845d1052211c19381f1275661320f8c5ab10ee061c0c5818903e1255e21593cf09220f5c4ab4c63b31a1b14a458c62a37b16ac34094df110a1de43bd93c513aa4aba815c6ed2c390e1e1c3815d076e1724c29902b115622a4362869d291653545f98441313940ae1c3985302ba0edc4148847064e21dc81591bd08a665bc9c78de11bf616a431e86ed144a28c443787511bfd46f6815838730a649aa815c3870b921b1434e948b29aa318a1c3c38711520064c2a8e01070e22a40ae840f105200642d586812a7611046124387870e0064c934387b31a21dc0ae88470b560edc4148019064e49d435f86c31bea36cc31e85072eea1f1c8de902b237a00643618db30f8e1afc6fa863d0d3a05741db833d10520ddcc979055204e0e1c8e483e0a37b00643618db30f8e1afc6fa863d0d3a05741db88290b92101420691bd325e2f341c3949302fe40e2bbac0191c5949d6cc6869d0b5605741db88290b920064423832710ee1b843718e2d0b3e168c6d985070f8e49d4ca88df50d4640fc4c0992f09a249ee2168bcca4eb18ec00c8b7716e605741db88290b92211c19388770ca202248de91c9205710b45e6828d0f5a58749d598cf205628c443787e5200211fc80451c982ba0edc19e882906ee64bc813958d04fe41743f29004a37b1a7419e8405081a2f34bba9493032a0512633c9d513b64f149c5878707e9318e2d58657239249d20aec15d18c619f42e48019237a22ac340985518ce535462051bd98c619f42e4927b29aa46f293dd99f02bb318c33e85c9003249ec0ae868111526154a6a8e0082bb19f42e4815d29ab65bccc3415d8032615470385ab16ee2dcc21587171052211c716815d0d421afc361999b1b6618f428387c7325e) (q (ReplayFast.packedGroup 6 0x19fc2ec438990e61f442818a1312e229443fe83ee86d312d4a6e937e86cb0da41b28cb51c050da61c48365101a227c6fe86670712227c6d483651bfa2d4c5a88c2106d2621467f436987121f4444f88a11ab60d946fe8b5316a21a5c41e933510e61bac4068445051e14246f5939714a229345aa92b91b1a1a3c9638187143e0da45e14509851e1ebc37586b32c56363434284b525ae163c1f6c6910dc50d961c48365120e0e2445083658712198c34b8823107a0d9428483ed101e227c6ad936119fd198e411883d0d2e0e241b2850907da203c6e48d6087db21cc37583ed0cc6375c7148cc30b561f144268443064e4f144bf8a4f13da22343528df129ca5404c4a8d928cc721cc37587af113e374465e85ab0d0221342218327278a28e44bf896f133a27542028411136a5a3c5e181872e6261ac6c643ed8dd632dc3d7889f10e6374465e8e1d0b561a044268443064e1f2c9e28981147225bc4ea8a4f2d1e223433183ec996f21cc6eb8e291986388c2d5884d064e1d34ad68c268a130d941c4883b298a38a46b08cb71a0a14243b78e230d2e1d3440786c3089e25b46f886a5251e4c362228c268a1353141b28d61196e341441e8dd716ca2d9ca6b8389100e54846138df1088a212c3528a111b2614342cf86c3089e4c342849906aa431f6441d880709c25484c8f54d787121f14a6b54c58712227c6598d5a86cb0e2441e8365266b5e446eb436587121a5c37583650f5e4cd4a6286a70a0e50444eb889f0c223082a62d71907114cd61b286970f5e4cd41c486eb298a5c6644f8da8a98b21cc35387d10a0e50444eb889f1426356c67f82872947112ca474365a66a0e244078e291b5e35841b28dc9a6c234121b2c6970dd61e9c28387c706ca275c3088c2686cb141c35385ab10e61a5c37598e90cda19f40c3842b1b920714509836514a2122c219844f32b221346615335871222841c48907914e38a2333c69125810e2633383891c56358c4568e2e8a13056ca5143898cce1b1434b86eb107a208c403942f31a6225ca458893314e10cc3e093351a5e356c6b08bf51a42334c6aa8c950f4e21c4147874d064e2144b8c823d298a56b41c489f9117e16ac2d4816907be285c2848906a66b4cd46d788ad1b514cd699a88ad184e606c6828e2319860a3ca0c53359c52308467f8e1d197a21c43d7840b051e536411e88bf2669199e4038667112238ba333c8071122199ac35c5ab30d5528e3ec824f0b12160c06e94a2af6f137ca3a466796de2dac41e8dd91c5632d470286970f5e21c4375880f2f6e291451e93eb133e2744c948d95316a341c20e844b07f60ff4614848b091a108c143879b0f42061cc4c83d707b20c643338db12e9a03e43508588b25312d499987e32fc162d665a8e051c565edc51e89d1148a20f46ec86810d2e1bacc938db10a0e1f1cc1a84d1030e62d45e559278d86167c34e86e2af6f20f46ec86810d2e1ebc43886eb1046203c44293611a0e10445e58c290f920a3cbdb8d952e6262d46d881873132275cc1a57b78d0216ac3d788710dd612d4c3485051376275c50685d90ba64abc4cd86a12f6d648e26b8614996b20349d5469790761a5c65a99231c32227c7085923996a20ec34b88071c2222b46a6889188a6631a34bc891107a20ec65a88a91b810da634b842b0192072c1b4813d279e0b5228bc5170cf5647e3a4874128ea09343bb584b889e4c32679c7bf19e55706a18822930954c3e21584909967113cc7b4891996a20ec4488cb3115622746a84cf3ab82088a659ccb3196f203c9b04cb3907632d44488cb3113a63dc65b4cb3912232d441d889d089e32da448ccf325621e6c679930f1122523c65a883b31ee32ca987c83b100e33cc65a930f112e1144659c8a9196533ce6798cb5107622a46a55917883a0ff2679c8ab196932ce67980ab196525b61e6896cb1b7228c70958d388ae631e36288969b8b1b14c534cb59076385c41e8dc531a6386cc6386c519ea629c65a58d39076385c41e8dc531b6634c225844f322d32d60558cb4b22f32d40558cf4b1b720ec70b883d1b8a203cc6998f7196a02ac9b08cf4b1a722946a758d1b0b6330a6e4c28f184d32de65b80ab19ed30163e387c91809370e6e08dd10e9e37226dfcdbf1b85633e2158486b1931d443a68e16b187140498f42a3854614d2c5dca152c2e4dfa365c5170d9619caa3dc839098a1554b26974c99fb51ec2e94cf999f233f267dc143292533e667c88a919f5629e22c95b4b13f16dc9d5589d90721c62c4ac74b2665621e32685b514514e8e12e93a2ab8b23ec49695c4b0cb0234069584d86be60f61609650b06f1484bc4582b808e014c07c9398b02306acca6431f81fa0c7abe6d333096a5372bdbc63b0b9e65aa96ed2dd2835356611e8d58834b069435a5775a986106410a992d14855d560cc9468a94310940a1883d29415d2e34d94aaa7a316b435193d0ac174af4262960aac0f129c09285fcab4b4f4cb685555941625c2a9dd3e100062332a7fc6a3299953b6cc78d64a9bf4c4c09954d5a756381a605c42f0286527460594eb09865552a60c1072add52ee5d4821518995216207840b189950de40e98d0a803115cc8b53bb89f2629a349c8390d254eae3489864a72f212ccaa537f906653b29b9c85731a94d8622598c8a66720cc99952b78f52) (ReplayFast.packedGroup 6 0x4fb45e14385929a387444c88972b6a30843e087db107e215c65e8da91bd608f443d89f913fe4ae4461895d070a52bc67f438588820c9c99e9409070a0bd42028488a98b631c71551e7864a20c49c3487b909e479a33dc87b316e19eaa51c24f2851526642885bca92b583c95d9396a90f16aca4345198a3203742c654758dd663c2a37c0bf0aa54b1621592c4a8bf1e2ccac54118ffe1fc43fc880114714fde22999148ee71bd43798772a7571ed4341988898c710b411694cb06d6318c1ec8089279e030c16a5377a6ee07d29d1ca4527d641b29abc4112aa54cee3fa8884893f1d2424f84e285df1104a04823d27ee0bba99ac28307c10cde13e8230853b57bc1fe83ff101e205419c87950f360a74bd99475093200da14dc3370536100a993c4c10aa54c7e14382f9141d4b5e26185fca51f08547e151e78f9a4cea334c5070cd1472e26197b299e7112c9ca4ceb812e00da4bac7d3087e2232401c8030ff611144ba932699bf1f3426986ed12360f7c4fd89a32c6628ba65ac14b008a010c1b84cab82960204022804300fe5eea125c24b192125b6194896c8d2f1144ada43658f7a6172125c0ab19f1052e125814b06ca201c34b86c531a6629c655883d115e2182655c8ab115226da647c6d3291518de369863698031d5c3a78d52936f26dc6494a41999a02ac64749b78156334241dc83b1955218665f80ab1a0120f666a80ab192d20ee0558cea9047013c9d1475f89661d743814747affe226a396c7bf2fb5092e125836511561a5c1258365107a22a46964697900e22440a5424b907a052c1b28807112234c44578dd2829720f465a814b1bb60d944548dd4844702ac2088b9083531f3c396415d8dd629020a5c14b196a0d9434b833d104606a412587af115222ac6c88d5f0ebe088c31e88450e8e340c0ae8cb319811d7e1b2824b115232d44558d5f035236445b18b5f0d2e1ebc0a58823101e25b435f94111982211c0558d03083a112c3a3848b0c760f5cba686e4849706a40a58cb506ca1a5c4118e2d3316365c3d3824b044618f442287471a1202ac6598cc68e8f10742258423291e122c24687950f420ec41eb886f063228dcb2293eb2c5d092e65a8365101e1d1a0d4ccb506ca203c0d482230496662c3a3c96d198e02ac9b08d0884970d9465a81a90446203c45488ab1abe25b466080ab26c2340a111cdf5115237ba0d4c14b0d2e4ccc4fa89bd096a32d41b28823101a18f42d49499288e19fca6a414b996a0d9434b883d067a208c4068757251e06a46c88dd502964eac700414b896a16ac34187af10e21d7c43088670296174c4dd89b513724fac4cf89d114864dfcbf0950b301622140fe80ef0556625c10b41a9a5ae1a5c94783650e9e1d5c3a58cb5107620f440788071baa38047108681049636b40d48def0e8e1d0c1119835030e22acc8c896d1982531499a422386ca1a5c3ab8cb525ae38041258dad0e8e141c9478b6316be1ebc43886eb13ae3094333931f1a062f1c3df82228e8f4a3c41e83650d2e1d5c65a8dd510761e6c45599190e8e330405594a31a051d1e65a83650d2e1d5c0d48def101e25b20d4c507251e20f41b286970eae32d46ea86810b561d3c71087af10e21d2c375883b10462034403863d31521a8c4eb89d50cc6517c4dc84051156133c2e985d532321d1c3a084a7024a1e6425281a9184a53dc3338d0284970d9465a874b0d2e1d5c9478cdf107a375496b8e010e9e388434085ab0f5e20ec411880f100e167c28695010fb237bc60087430c7a133c26f8869115664646798a43110a101412589c1136e175409281a9079a5224c3041a9998250c405581a906d6340c13a91ca84970d94422883d196a375431e85ab100e18540a3984b1982525405581a90496472c6814cf386ca32d43a586970eae1d3c710883d1baa201c60084cf1bde211431e8743251e1a042d588231372270c2e9946f0c2a1c043508147309650c4372978d23cd337e66f83650d2e1d5c65a883b107a37545af8b6332324d5c5e3842929ae33040558cf31a05535e1b2883b196a64642148be4a6af32d41b286970eae4d5c41e8dd519be20ecc8c8c25251e4b5c70086810b562d845ae87af0ebe1d74411828910ce535c66094f71a0610444428a45148624e44dc85d30baa1c040b698f8a9af4a3c41e83650d2e1d5c65a8dd50d021ebc438874b0dd6203c40380ab1a061074a6b87430f361f043ec84011b5a061c2839904a9af02ac681841d06ee5254225964ea92b525412854c5883a472caf7949587ae651a0d4c0ab1a062d8c5af844b0352069cb27803699bf337c94754118d7e2034403865102ae18ca9abc69706ca1d3c3ab8cb51c414cd60558d02a5af20340cd9494a58f34240558cc6a51f1a5c1b28cb50eae38b291ec0f926ad4536228938e99bf22ac1b24cb7996e33e2641c445088e320a65cc8a51a8932d61b2889d19690ab615980ed055932d61b288a51969327e66f8019193d32de00c8cb8996b32dc65a4dc9997e00646804cb786ca228c40793610856340400c8be5197d32d6ca28364920f11144834be5889e63d25eeca1528da275c43393eb266529063d9931e943f05cc0fa93770789241e1478a408ffb06d42a547cba4b64534172923c8d672f742218be485471e241514667851e6262331d4110d024ca2284c5ab096a))))) (q (q (q (ReplayFast.packedGroup 6 0x540c68186f31c2a1bd47108811103a1be466e8bc719d259a41d34ce987620f341c28c7b104e1d3c2068325176d337665e879f1786540c68186f31c2a1bd47108811062238b49ae990718f60e14207874f20bd32f637a86f30edd31de36d858c97871bd4379876f0de6385437a8e2117860f341c2967318f61d3c7ec8215085a2f1a631d6910709308608c96ee97872f0c9ae8811103a113c1d34bc3889e204440e83a704e6123a5a9c2d7178d2d46b5a8ffe8d1b1a3425c4aff8512644255ccd33115a375252aca55331638ba52aca55115a22a46b14a558da2357a51fcdd51bb21d5c6e34a399902284e4548c7e93ff03ac4ecc16d03d5257644e889f07092316cad8dd691871afcc7048bfaa2a2212444c78d2eed21fe55e8ab511522ae243dc7d710aa624a401ccd119aa1fd64548cd28c3f173430f4781acba188401984e28e8f43bc883910107221ad613a8250825f04bc00a821a834b1d1c3c081a5310638b46f686a91b5606ae0d586958d221ad2334c05500b218e22e1caff15fa00da0d2c8710f021d1c35081ab0fea19a45b18b5f08964d3c2e18c251abe10142888d910f6a1a546ea882f0d0a221452297550d2206945e397f1062e19dc80d98c31b591fd63c081ab0d42228451f844b0d22620435a8d370d52347a3f6d45501a91e0634887471a061e0466e86a9327a33a23c0c19b0d691dee3df92a88e8f4e1422b845319a23404368c8ab07091a4e0d59813102a207c3a346699a062d8c5af96428ccb0234c3f4611a61616942b587a28bff1b440f245bd86fe090a244c7d5064e10d4429823d10f627e44ff92b911862574a04934126790fbe07e81012b9d0cae195991687d759ac4629746870b122467f83eb1c5617fc65e83851ab610d47148e2b070a356c2ff8cbd0d8a122467f840b07de31dc1d98c211c56522c70e94d90b790fbe2448cff1c5617fc65e832707de2f0c50986110cca28f496a98c11841199633288848c232d4c5a887af0f6a21fa1f7c48919fe38ac2ff8cbd064e1b143fa8dfd10ea0a341f7896f0c222534a628e1d10ae37ac2d68665308d18462448cff051a38ac2ff8cbd0d8a114c6108d5b05ee522c70e82ef8f9e0bba2ffc4590d250fae6108e2907d62f0c3db848919fe104414687f51bfa11144508d5b0bfe3634282868323ce504463b842b100517fe714848919fe0fac5e187b708220a3422288a11ab61fd46fe85ff197a113cc7b8c7710620c948f394f90d0225c44b78dd112722544c4394d71bd6061c42587808bff1a742448cff1c520fac5e187d3088a1fd46fe884d26ae4e2c52a9959111a65f46d443eb9c52122467f87f51bfa2d4c5a885ff18ee284c45f877b18420fac6c694af2e6253846d48e110a0e19a437587af0c22275a1f5cc21117e1dec71485ff18ee284c3f68d5b085a122467f87f51bfa148428287b513b236a43618c630c22587c4eb818707d653ec6e894b9255e222451c4c6396a62d4437586ed1c2238746058c63293a532cc1687d90eda04f4bc495430a2a57f4be24a398fa60a3c43a86112c3e5874528996293b31ed42828be5197a2134cac98e514a21ffc30848bf89124fb467f477b9c5217fc63b8a130fda356c216848919fe1fd46fe94110ef636343da85051842200e4ec8611030e2914a7d94b911091dee71485ff18ee284c3f68d5b085a611445f45ff8fda356c2168e29091233fc3fa8dfd081e1dec3418d8d27da5cc4c218c211b52061c14787d30a0e1a9c40185fe8ef71dec6e8869b091233fc1928e29081e20c43f68d5b085a2d4c5a88c21088a0a3c940938728ae1e943d787b51c223634064947a8ef7122467f83251c52103c41887f51bfa1a042d58c21088a0a3c51c8a23270e22244b9877b2701284e21787f51bfa1a0c3408d8d19f637421c2c6c508a60e124ecc4452822587a45fc48919fe22fc4ed88c12716291c1f983f10efa4cea45fc7f51bfa122467f89d91bd61afc3348da90b3e308414783f32716292437186991ba252e4c804489891211543498e2b26da356c3f6c8a11c51122624487ed1c51220613f8318891338ac3628457070a12246ad47ed83321fb4210844b256653a4246848b04fe652c18c47f58d221fd2244ce2b091253123fac6b90fe921fec458e108feb066cc2a8193329a1ad4371997705891fb64508d5a8e630e9c0e783aa8d27221c42c94c48d1b5c8426c45698a0e4f44a1f85688ccb22043f686931b5219943ea8c208ccb1a346fe87ed11021a4c6d4887f257e21c461085070fe2199c14789710cca502442c8cbc8d274a9ca1786d50fb632f442a88991c3a308421984530f9e0a3c2de8d5b08f20bba346c881257e1fc43f6887116a62d4434697cb28021b34a6e8cbd19fe522c4b88e1d184225044fe87cf047a1104147873105e622fc50984cf019a36a428087db0b191a36440882d1c224afca5c87f50fe238ac34992d90d1a65346c68da93022061c28187d119fe4fe4b5b54dd96a62d44be59401197a33fca048c20a57f20c463b882d1c2252e43db87b517864afc6c654d78d3e535c1078215257a3842a6bc2b306a2535605498b2a95f061c2029842a7f30a3c61053ed888a30823c1c6a50b5a1e0497b83f7149a1e0c446448990b232f442b8deb107e253470e88990f821f6c6108da9087608f443d89ff118625749fc8c770846) (q (ReplayFast.packedGroup 6 0x342259cc3ab0dea0c4c541808893df4b1c6ed4705ac8a32f4618905f0f1e286431d8a5507620eac3cf86f30dea4094b3c83d716720b5c107934f1c2a38b41c2882d0e0a27bc5188cc129b221ba9a7c78f0f3e0b5cb6182db07ae060c408881b0de6202cb3b86dd0db614f49a785fd0cd2654259cc6f30df208c47ec82a516722f1ab3cccbd18624094b22905f07562d3c7ff878f0f3e1bd4b398fd905ae0a945e08b91047a2e0ab29c8510f9e1104bca564587562d3c52a847f090a32f46188fff204a41c417194af984a30ac60fc8a918512d4637986f5183e30943a68c18943329541d58b4f197a1bd46188fff16a22864242847f204a41c4a2b82e328df22a461554579c4a331411e8c2896732f2c54bc8a91799286665e880b1862417c5a88a9710361e7c37986f70d3617d42fc94ab21665b0c51c888309923f6450c8b3896a332f461883ab169e3ffc37a8e21198208f46124a97952e30c45a8842114a92d4665e83ab169e3ffc52a879f103a1e3c37a905f07f610045418483204a515cb398fd905ae074c1528b511705515e40e880b31da4e1254bccbd18622a5cbe79086952f32f461890ad152e5b0c78885cf26af376c6ea8b859152376254bccbd186242b452a83ab169e1e7c3c793f326ae417c5c2946f05ba2a5c4419456a8df32f461883ab169e4fcc9ab905f1fb22954379946f07ae52ba9abccbd186242b427b803f07562d3c7ff804f14aa1174242902526ae3ebaa37ccbd18623f641d590ad20be2e1411182a50556409474b97e728dd088e1118bcc97535fc45d48d5eac3f587c7cd554d8aae4c72618cc312a99590e27984f1215958be1538a4aac571bcc37b9680ac3f3e0c3958faeac0b13e427f907aabfb38449914b4f8dea1be4b294aa989ca41d2541caa9169e08f45414b85a0be20744058373170a3c442e78c5eab9f09fcb1255a5ad163b82aa9c5cf1e2155363798e150dea38843a78384aa4333041c28d032a2b02ac6ea4b5396a63ebaa74c47308ea3e1a6b1d4ed1ac543be64c8bf895732ae46ed5019a1de40626adce151ab631ea9c2c79f103a4e126acd975186d32a66e7823d195132666ac8c98a9cb335c2208c98a6930eac3cf881d0df21bdc53f8be115062fe421a8be92692100a111cbcb172e088c5d954dd993a35bc6ca80ab19b5535e83699092c1d531614087729ba31bcc37c8dd0a9733a042949076a95f2e2c59c8c8097172e2c20c8411186d51be0dd86e6a8af06ec85954559cf2412c2939052a87f401c23e8f8ea82339947c382a71efd50061728f82a7f309dc129538188ea4e029f6c27326b94f9e040807d06294e16bee8400a707099c1358fb6a70311ec814535782ea5c129a7c0450f3e1e3c16d8229268303fc044533daf5a10c2976c54109914ace37a86f70c42139a93dc5ed2f9d38a634c84c899ff1bd437c96692a992d4eb4e8f7e9427076490043ab96a630c49598cbd208a33fc19e8a1314aa204440e86f307560e9c98c8fd916720d04216905e8757284c3798e1b19fe29545a98449185634241d5840515fe49ea1d5ca1316e64acc65e904519fe0cf4b758811103a1bcc37c86f720be0d0c1a0840d1e223f645e693192af60eac05e8e2899ff1bcc37a876f19fd4afe40e8cb50f3e1bcc3c786f9101610ac1b69605066e4d2c05e82da99ff33fc5098a550856320267fd2b32dd6284c52a881d10162dcc640836f06da4afc11492ed19fe0c4c0bc8088a5db284c3cf8b7325665bac408881d0f1e1bd437c902505b6094c61583ab16a2044404a934aa57f202c959881d06da284c5a986f30df22f341188279204a0be461552b3942629541e68c8116a6295461886f50de61dbc1e68a13256610b4b398fd90de62ce2959c6f50de629543b78b5318620f34b398fd914261e7ca81905f170a2a5c59cce1b042a2f3254bd05f0f3e1e3c16b82dd16ee342424181a320e20fa47bd4a1394aa2d4c3cf86f30dea2a5c1e6876f1862284c59c950320be103c883c8a91a0d2ce65a98a55152e0f3450986f50de61dbc61896731fb210b4883821511522f2a54bca5508ba2d4c1bb96eb25664cec65e8a97257e41147888b392cf63f6413395ed020a04249a581971ef52ce63cf86f30df21bdcb668235204a10b482f936925da0d0c2648c512dda31ba54bc6f30dea011454b8b392cfa2d3299dc81d10164f9a883cb530de6441a959ccbd00865bac95981392696295422e8b53257e411434d8faf033e42cc0b9933b115238143418d94a677022c29080bf1d2e03ac0fb80b0a61700f413394b6a5f31e743c7946ea57f30c45a952b3a5662954408881d2646113c1d452b3996629520cfc6f90dee067a940c0f1143d441e4548e18a2030c94207834aa1df3bb42e7900e9c5708547ec4e29822200da618c6f51861067e0cf938297532fe417c8ba89c3b59e47d74e11835e04e40dc9200986330c43ab874d1c4930c637986f51862386267fc79f0f1e1bd437c8cfe9bfb5bc47c78f8b08d63e1a6f5c6f30df20b046e8c279046136a67d796e11f0d3636c8c8d629ab708545e34cffa5f2553267dc325106a0a3410a942528260d2a674cf971d023dac075816d2b49337600795b296a72d4c5e1c3851abe22ac7164b538de6385437a8e210f3e1e3c37c8bc32a06340c66e849107a60f34674823316a53376227879f1786) (ReplayFast.packedGroup 6 0x3e4c0f53a780a609fc21193af0de61be4022967304624f7c19e82a11d02562cb6781651ed6308479a528f85565492211c423183309d49ae442391f200ec7f6804f08463cd40b2928f17a6231c60c934f995241da60cc4231e6a23e40838811103a205c37a880b183241ecb4a942d2ba641d260cc4231e6a23e4510933b0db6420a5e9cf350dea1bdcb51908709e641d427386011441251e37986f517a5108e21190631832251c807534981c6619260ccc1901e23e5a60ccfed04be3fb4027803b0de61bd49d493a697a751acb6349478906523a211c4230866251c5e98ebd1832088c44581db2105306640887971129251e7f689472692403c12f8c1920ee11a607a84690fd20c3260ccfed2692403c3cb84330846204437986f5112a088c4459083269e24ac47086f72aea076c83a8ebd2b5e039c0088c18a69310cc408879726922254111534988663fb4495890d0f3e207437a86f71116420ca4784851f2e412c1fd816d251e525cb5195752692421aa4bd07701e65732a47c27f02f6108c1f15349a0ea1cac122844319f132a60798f9688473fb4408879726920e4c83184231951515e07981ec8847108c9d4c16d1f2d108e1c9906306ee24ac01d86f30df24a3c9d4908721de4b1ca4b81f91f8e0114b39827b04620d7c211904b291e3af407380e328ad523e02a86f50dee30847b583e919f21cac83a857f0c5613aa9d4d3a90726418c0bd805506ee24aca478fc703f2525eafc81db1d79523e14180450111515e74093df201d4a3e035825d04be3f1c8078deb251d4ea637986f52752098c9a753a981c2013c37986f5274f231c877934fa8d6421a9a4c37711f25b6c79a533b8c021bd437b860f09ce41d2963c04f04c6231a95fc04f009a3fb41cb8f34a51f243482595cd1f2d3ace75983caa1df5814279902da56641d27d9c81d101637ac1b796cc9d67531443490869c5705b40954d599ba20a840574d51811a1bd437b97711553155c2b18aa899ef01549004ca9a106226c5eac88b044510f621e8bd497a71bd437c82eb17a5306637a86f92e662f4e12c8fec96a305cc570c0f1274e0c2256fc0e501e23aca562c0432bf92a0e4ae98db1c2d286637a86f30ede0e147118bc9319238aa382c74f0e9a0e121e1c7e507090eae79281111dd9088e37c902d0de62d4411a8ca907860eac37a825904463ecc38283e7088230646ac42238df240b43798b51046a32a41e1822306f23eec57086f507562a0c65483c308661e7c40e8a19047a2b1420147058e0a1bd437c83ab04b240b43798b51046a2b7c65483c31f6610846ac8bd3042a2e5a382c6f50df20eac12c8b51205a32a41e184330f3e20741fd8a490e0a3f925a8cadf205a32a41e1843304460eac40e86f50df2525c12c8d5916a21c147f083b71a0d2d4637983c319521bd437c83ab04b2088c2208b510ede35425e9d3a919ed2b8660c8bd295bf43bc65483c308661e7c40e84410876335c5708adf257d40b665483c30866088c3cf881d196a40b494784410876335c57092bfafba100a947d02d21df0f0c2199348a05b1e7c1e18433291e40b41078ca907861bcc37a94af0882342467c8cf71a0620b4b7a502d84462074405842b06d9354682283791ffd32a61d58ca887870eac1e18ca9998e0eac66288a91981095637a86f904e609521fcc3f91f15326602186f90dee0274089803698eb0a349c34c3183b2048a60ccc19042a2e0a60fc6f50df209dc12a4bc181ca2e2e59c80d2969b5be459cd3c12f2529265c58d09330a32021e1c3c3295d209e7908f490e563ce2212cc1f18490fe6b3f8f8287871bd41d586f904b2209c1e1845b1fd2088c81690ef0772515a1e1c79f103a29241fc84011bd62ce41e1823d0dea1bcc707881d0f3e1004111842528d231d45e083b3042a3eea1e1cb39103a1e7c1fc84010dea1be41d5825904463f8421283c29673209c1d5879f103a0fe452484011bd61bd437c82590de6354464c8fb3084a51a4a5d43f9904e0fe45708adf2fb90fe637a86f9075609641118b391fc23fa41fc8fe508da3e0a59cc3ab0dea2a0c11e8ac5969a5f72524c82714921bd41d590ef044659ba524c6f50df20eac12c8fdd14921bd437c83ab04b2088c23c8fe09493358c413c223104e292421084909493209c1d586f5158a2a0c11e8b4d149212049c24ac58dea1be41d5825904463f847f48b3909022dbc5b59384904f209c37a86f90756096411187051fc22b146838b3990d253147ff4ac587561bd437c825904461c147f08ac51a0e21a41db8fff257e30da524c6f50de6383c3cf881d0df2523ca4b8c75178208d4947482798620eac37a92c7047a515c0558ca9104e4cec2408a491672389a99dd4c520e12ce611186f5081e2ce2524d4c520bd209e11184910dea0eac9639457015632a4379823d1c1e30c41938405318225c44b7938b27d6254452488271782535c2158c74904f101437a86f31c1e209c40d880b0852389c63a87af110a0edc1a687030cfa581a963cc310dea1be41d582590de61dbc7ff4b3998ea050c99d4a1988821c1667c823d17d1088e1d58a1903061c1413f83e12c8a32f46188a1914aa1c142419071103a1e7c1fd827f07562d3c7ff880b030663b459c8dd106e63f6482f83ab103a1bcc37c954904460aac74b81bb035a42cc7bd888307d2))) (q (ReplayFast.packedGroup 6 0xcf41a283431f8e412c16682348617002c79a8107009a108c83b8315206205bc092803b0de61be4077801502560cf41a28fc71f665a3411a900f210e5b1c15087e708f24d4a00ac107009a41dc18a903102de00ec37a86f711d623c447b93792d8e13bc83a84e70c0205441bb837f183e3fb2005c42320ee0c54818816f007601543af800b11e232a43748ebd0096231c9d7891f06163f1c1a2962d02563dac0828015042e23ec74097bd055652e4a35904a91f71be437b804119d50c2e2119077195200ec3af8315206205bc3748ebd0096231c9d7800b11e20154092881d0df21bdc405804506160cf41b7812b020a042401b8f6b012e3a04a4797bc86170c540928fb3201e012c818816f00761bcc37c93192d1a08d47f6908705420c2a374c42320ee32a400588f10ebe015418a903102de00ec37986f90dd2403c47d8fc7008a30847b5810902560cf41a193192d1a08d48258fed210e0a8416692c71d024ebc60c48fb801623c4374900f084641dc654875f00aa0c54818816f00760d14b16812b1ed6002400a8c21118e010448f8e81054e085a374c315206204947d98fc72c5a07347b5400b88464d3c01d842320ee1d7c18a903102de4de4028907500160024003892311b226c409286f50dee139427392b30aae180483d92eb0b36173483f86e911f656ac0578fc71d023ecc0df8dfc91f711740258ebd009e3fb41508301247a403a374c04f1fda002418a903102de392437486f311f64c647e3810b03ea3e5a47dc125103a1bd4405833d06e257b41bb92e28ebf13ec277902d20f5108e18a8125103a202c3af83711f66403c81884791f2e108c7b58109062a40c43af833d024a2074405837102de04ac476890d1f664f6c807475f88463dac0848315206205bc47d812b11da24347cb875f201e30c623b93da8ebf3e5c18a903108f60c542118f6b021240c40b788fb025623cc4b3875f1d65306604780ed015d23ee2118f6b062a40c43af816f024a00ec408881b103a205c37986f50df21bdc405834506863f1c82580451f665a34a0f823526320b34807908705423fb474080ed009e5b3c46b88cb2eba43bc83a969f27b1108e7cb8315206205bc092842301e203ac072900f1d023af47d980410366014c0ea8c212d96420c79a933b2a35108e18a903108f6108a3afc6f30dea096c1378771210d108e18a903102de07d418a903102de049472486e90de61bd4487891112c6252c0858fc71f66403c1358423067a0f2c43492ff210d108e18a9031024a3ecc807826b02de00ec37986f50df21bdcb4682352632421c1508fed2eba0c2483a82e509ca15d475e410b921e258c486891f11da05bc01d8267068a1f8409583cb078a002400a810d0216211c41488cb042e086c4bf87b313da1d7a18ac315201e3e5c0b684231832243c47d8d58983311749ed4bd38f62585247dc315201e09b47cb80f102da30c401d88fb119643bc5e94a0781e21ce2234c26d2eb9108e21193af062a281c2348c189593023405744699f2e0c54807847d02da281c234842311da049440d879f0f1e202c36c86db20fe17f483d85cd025a04cc5648d311596041419e88832fba4d2cb39904b012e0b642184c199f2e403c23e88110f2e420c44982231116418c60c8e81036a06cc83f904b2d46220c84387e51ab93066078928f015e0234a5d4315940e108c47686f30df20c547408041012e4f7c0d98fc720960d1c7cb816d02560414083934b00aa3cd218acce908464ebc60c8ebd011a02bc1508469020209fc6e88fc705560c548254c1999d23064503842311da014c9d3809d1f8e3e5c0b6958b02560a84155810520964d2c24293e698333064674c0eb1f2d30665038423275e20443cb8c19015e023475e81d52106224c111888b03a6418a60cc33d2ce63f1c1a3904b090a11a415095ce940f3e5c7b58a071d0211a421193af02da5b4460c82a1251e412c807827f02020c562428314940f3dac0848c31084623b47cb816d02560cf4b398fc719d2281c1348d59ad46421a674c4690dea1bdc03696a3210e43bc2798bd320ea23f427288e50aae15d4a9a8ebc9863013c95f8b4f1fd93066084842311da04ac19e83472ce63f1a503cf6b0212108c4768f9702da04ac19e96731f8e0d1c8258c19140e403a60cc03b1f2e05b44a3c0f108fa52da234c1250076206c40e86f90dee41dc4a38c191fda013c9a78d59201e097c7cb816d08d2418c97382e51d7a014ca6c8ce900820254618803699d3536460c8fed1ab2403c12f804f128e00ec740928f19d153666ac900f18323fb401d804f269e097c7cb816d20ee251c234906325ce0b94a5dc1d31d794b9e83b87e9128e232c4a4847d061911a612f804f119625241718468a51f1bcc37c82a1054e551c7e34d599f2e4a3c75e92e71d0202342118c191fda4d3c0278947275e00ec0b68d591f8e09749db52e784fe03f497386f90de64f7c7e38c191fda108c48f88ed20960d1ca9282a129b2025ca5d54d98f3a1e3cc13854b036a52ee7b58f971c570424715528f88464d3c4768053274e3f1c7cb816d251e010404a934b020a525c82594af868e04aaa4bc79d0f1e0b1c0df854b2b4d4a3e01d8c191fda108c48f934f274e3f1c12e8947009e3e5c9d78e81251e412c24293a9054233a4a78948fa97251ae0db907ea753) (q (ReplayFast.packedGroup 6 0xf0e08793e0802b17c4005881b0de61bdc4058ea700a60054b15897901f65f3c2648e650b9214847e38faf2062418c15083c31f4617e437496c31e9e3e2c047902d01750f0e8318faf008e1e7c3c7927b2cea3e2c7d9886907863e1a831cfaf0de61be41188dd104f63e1c7c5900f8fca403a818c0151f8e3ebc4bc962b103a202c7bf903124f6418ca08982b1f1659c41b888691b3d418e93d8ee10de61bdc26485212f9e1724732804720c623c446c8923016e02d407680111f0e56acc158f8aa0c73b8402995931e3230840e15031802a3f1c7d786f30dee132429097cf0b9225e4732962b01f6014c023881b0dea202c7d185f910ce1ba47a7859f011e4c741c294ab027e1f946cf80891f0e09cc13f961f1f16382c05d8215205b56fc4e34fc792f2399401c86f30dee132429097cf0b9258ac7d380fb00a6206c37a880b298a3e1c0768fc7205a3e8c2fc86e91e9e5b3c46b88dd13c25cd43438f8f0cba3eac2bc931d1f3601448188f7f04ca12dc7c5904b85064c1a818c3672d1940b64bc94c51f8e39947c380ed0de61bdc26485212f9e172493d96a31dc23e2c0b780b711ae23bc099833d2d1a59c27e3c6f30df20a8419b9410802b32f47cf8053008e1e743c786f90dee3ebc00a87e324f65a24be78ee125f615442e480f7012a00dc0828fc71f0e60ac7c5900f90d20e127e3c5211f3e3ebc27e879d0de61bd407a826d0b3a26bc4778993026204b4ac9816302de3c640448f8b256609d413d961f1efe38243b58215291263327cbc7e32ced3dae2ba931c9b3f1bd49978c6a93571bcc37a8a8312ba367c85490b710ce1c1471145f1801626ac2f84f4384be0aa417296289e6b428c2ad90989dfb0dfcb6c4945811a25124d5c6f50aae4c747cd855b0ac63e7c7d586f30dee132429089791cca5ef446b88ef2f9e1724b1589ab1dc2070cac981d11e3126ae4bc8e6501c600e4be780470de61be493d81431f4613c44d58f192342096c1198f7f0ee609a47d749ab8272033402a934b032e48022f8c00b0de61bd437b89ab1f364c74264859f0de61bdc26485212cb21bd4981931d00b203343cb879d1036202c7cf85892d0a18ac7d18f1909f617c4b1a81a319323d3a2f8c5210b921e743c78e650aa25ef42f888d72b523b8275ec6f51d67167c98e4d51832a5b9a4d5c00b13563542740c81b10165182724c165298138a649888e6896f13c425b4d518de61bdc7cf897909923994290954e969f0e5c5a749ab801626ac7d38b058de61bdc71484ca935b429c3058f429357133c277800b13563d3c58280e91cca023429489ad01612c1633e879d0f2e03342c7858701d2012c02386f30dee06b409a8ee11e3205940838d51160a1b9cbe784c90b92194c062956f04b602226a8c1b319ef220c7c749ab8de61bdc4d58521099126ae27780e90b3226ac9e09620995325741114c9981d21bd498e85570b3256e44d54aa992ba367a4bcc6f30dee4bb24bbd0af2122183c7a146ab888a088a20dd66d083618143048f38883742343078f3e826b015408c88fa802b3ebc7d18eb31f3d002e7cb86ab210604d47b5841b1d7a002c77e80e5035e06b48258e81002a02346a8875faab202ba355c00b1dfa04d47b581ad0ebd04d620d8ebd026a1e5c3ce86ab0db65a147cb907720ea161c07284ef2c42156c47493c11366242c2cd81ef115a22bc6d746ab9c92206c3ce81870cf2106c75e907f10221e5c37a86f7210619747cb889304462aa407287970f3a54d447493c112f2242c35581ef0c02228418a858d1b3d1d7e740841b1d7a04d4724907f0db65a1483b94b920ea108e2ad954e8837392483f800b1dfa014c64c8f6b0836108c79a8f9702ce1d7c74094b92f5d1d7e3af90830d86555a3afc41b20ee32a42118f352676014c0058efd19323dacb318f968847106c83b805300163bf409a8e4920fe010c08881db2696420c04580951d0252e407780b111ba26ccbad902c883704d440887970db6224c84182231116418c20d81d91e69106e09a8f9700a6002c77e8c991ed61b6c84180fb0086043c99d969b2cc623dc078890b201e07bc9cc875e826b002c77e80430df21bdc83d8f9702ea421c7b58cf70372412c20d8f35021e3f1c877814f01e2039447b900f1d7a242c029809503de00dc22e846d026a04dc9a890308837421c0058efd19ee06e48258f971ed6392440d907b02ea202c2fa907f00860154088932326960cf404a8ebd01ca07b4486897708460774831888308ea0fa420d44239f2e03948438f6b20f605d40f6890b278254d42ab90832fb2158c2114cf7a10e3e5c0058efd00863a0407590ef1e6a044467b8e491f2e3a0407590ef1e6a076c37050efa10e3dac7cb907b1f8e598a843d07b1f2e05d40058efd0dd206bc0d68ebd20963a040728015011a02bc9d7890d2b993fb630596629f8f180430584229d67219c3f183849c93002c77e81b1037a06ec7b5904b1f2e3a0400a96d1275e243423a81ee9bfb03acb314d599022206c02a80590c6933ae02994da99d311dcb824c1f82224d2a3afc47b20611ba60298c98884741d418ac6f50dee139a185d3af2d9d005615082ab05523f1c6e8900e8017002c18a9031024a09ac133900f1f663f1a005c423062a40c40b7800b1e6a041c1858e810dd204ac9a780148dd30c5481886f30df2) (ReplayFast.packedGroup 6 0x23a42a888110f2e1b6c4498ca89933002c06e878f2d124bec3ce88e91d7a1542635c78f00160374b4492fb0f3a23a42a886f51d8a367c6358eb31d0931ae7628d9f193200540b6800b01ba1e3cb4492fb0f3a23a42a894c50a425f3c2e4804715125ef4058808b000e003cab7976918d60154959934b02323dba635c6f518d63dac74f4ec580164bec47494c50a425f3c2e48015008e3a5c54497bd1ef63b540298c211d1f5da47a44d9f80a200540b6803b0f1e002c06e968925f61e74474855102021484be785c9008e13cc64c8e49118e55bc476800f026602c419e8e5d2d9a015473493990fc239d264cc78f00160374b4492fb0f3a23a42a88101008e09bc1318c991cea4bd47364c9980164beca628521002a53c41508dd127da4fca629c00b01ba5a2493d92fb11d2531429097cf0b9200547858e8f2166314c0b680eb212201442798c99016253c400782a127da55bc6e893f29933002c06e968924f623a400a8e8f01d63c2c0b696a698a7002c06e968911d23a3c3c792fb0f3a154429086f5263a3dac2ab954f1d9d2a2607597412a1e5e12474ca890366002c4bc80dd2d1249ec97d85212f9e172400a80471036207447480f3206242747818f7100a60254ba0934b11ea048c4f086870cba076c85048e9951206cc005897901ba49ec97d8521002a314c7818edd1b3e3a6c76288e9278226cc48581ed00e2166464c855b1e013b1600580dd24f61bd4b1095352a9a3c026cfc6f90de64f7c00580dd24f6314c77289791e062a240d98d9f002a011c40d881d00a602549f6982b26963ba47788123009e09740b992b31e0213bcaef4c5380165f3c2e48015008e314c029809526960414b554c53951206cc07e86f90de64f7c005897901ba5f3c2e48015008e3cac9cc928f1d8a3ce478a86f90de64f7c00580dd24f603f40239399151206cc7af89791ee2207440583710f2e1e7437a817d256602242c3828104e63d5c7b78f7b0ab6314a79cc1092d553b1600a816d00160374be785c91d6e3a8c7628eab1d3e099c9598ec100a213bc5824f2b802a05b400597cf0b92015402c923d2ed2002c97d8521002a3ce474f84ef1f8d2a2607e86f90de64f7c005897901ba49ec00a80470f2e1e7440e880b06e640b4854982b273240c402a80590b0e48f49478f391d3e3c74795855b068e2a22947c01500165f3c2e49768a47b0054818800b2f9e1724bb48f3aa34313bc9bc50ef89e64de2854c00b01ba5f3c2e4902d002a05b437c86f327be49ecb65813311da24344bc90a901e6429c0f750a980160374be785c9205a00540b686f90de64f7c93d96cb026623b4486938103e9429e81b846d20a540b600580dd24f61be437993df1b3e03f44bc8015008e3c0c77a80f3205a01540be92b3273202247808ef104b60144277817308da52da816c0150016037493d89791e0603cc77a86f90de64f7c7728ed9205a33fcb658ef104aa099c2368ee906fe287a816c01502ce002c06e927b12f23c0c07e92fb0a42011cc15939900b23c04277902ca10f1bcc37c96bd27be4fca582c1092add037606e8b05001541ee27f886d04de4e827ecc26d04ca09ac7ec96c3208941de23b81f49fef0a0caa14fd18de61bd43ab87511655307e02a8c1e9c232434b3781f481bb32f406e4ac588ee045a509c477296d037600a800b008e204440d881d10161b9c4bc97cf0bf204fc09c8e1100aa2b1406e8a1301c203c407580891caa39c49f6827f03b20e9a509c00b008e1b9c4bc881b10165f3c2fc813f0272384406e8377158a1bdc37c8055006e022c37984c90a42005437a8a1300de05d483d8ecb1d165b0c1cb8f6b01623f447fb952f11ae07e4c4d4a138016011c37389791036202cbe785f9027e04e470880dd00aa52ac5098d510dee002c02380550de61324290881b10165f3c2fc8979002a1bd490080fb1ed60224853825b0de6421c98c9077276e01447b797af1d09421e408881d074e5b0c83b907f276d037637b86f900aa00dcb748161240203740ed97d89427015400597cf027225e402396e914252b1600597cf1036202c2fc81390dee1be40238e1100aa00dc37984c92956033456287169c23002c37397cf1036202c2fc94ab0de61bdc2648979008e1e7c37c9087019a42a411a941f1c22552a854c01501ca1bd400596952606429c79f96972f9e17244bc907721523a5c7458e5d1d0a39a43058269119942a6005897920ee005407286f30dee132429097bd11ae41d446550878dea002c373969526065f3c40d880b0bf204e409f94ab0b9225e400a86f30df242a437481af210e55ec11a50a9802a002c4bc97cf0b92206c40585f90dea5a5498190a721de011c37990a9210e507c90050a9802a03ac01c86f500165a549819697008e014c07d808904b642a2877ce551d16397474286e90c160f0c73050af81e203ac73850a99e7e4eda853d643211a13fc84c4f3f82ea059c79f5087a0ee5a5c76a8ecb1d56395474f8ec109fe05d413480eb2107182c466507f80a2013c7f849ad935a424283dc175207705cc81d5077807a00e4734507584b64d749f95063b0fa5be2818c0f32dc940b674d8f011e063f1e2ad93e89b3f00ec01e8ee48b071e5c3ce955703be160a638d0ad2dee426250cc6f31432385a635cf4909e63ce22f8c6f518d6367c382875718e1)))) (q (q (ReplayFast.packedGroup 6 0x41401285570af215d406e881d1016204440d867b0f2e1e7c44d81e50806088c0ad81911116419a0c8c053008202549a58105002a4fb437c86f327be016c0c8888b1fd1064600584950dea1cacaf28cf9132206447e1844508862f620c8c00b007e1bcc37a81f90e0222cc0c58df681bb20744058811103619ec00a93ed00b6002c01f879f0de61bd47fd8fd51eee3d1484a90b703f21254380872b2bca37dc4c881d91166100c0c58cf0804b005404a805300824d2c40d881d028e048c0dc86f90de64f7c08281bb066e4fb4034806d01c2002c06f85570af215d40128ffb1fe2125430780dd029d009640d881d028e048c082801500d203840c8969b029a106c1bf802504fe4104307903483230054036806b11fe23e447e88f7124a24144ca890b0e7223a484a8fcb209e19740fc81ef03221024203821691d3002c24a84d52bca183ca6290b68e73002c7bb97671edd11a622f81ee866f038419b80de8757623c0a64337828e01a4036800b0aae15e42ba89772122053c24a80dd91fa265426a401581e203cc40d881d15be42bc80a8053012a01049a58015028e037480e81b50376048a06ec0f115be42bc0799015002a014c020809526960414034800b01ba174477681a31eb60cdc2ab85790aea4084809865d0c1e549c0a74337a15e2b7c07096be81bb42bc56f80530cfa010404a934b0016129c40d880b01ba04e42fe40dd81e242bc56f80f3202a038406e801500a6010404a934b020a0cdc810857901bd0cde0f7890b11ee5a6c300860f062a404a06ec0f115be42bc0799015002a19f40a38053008202549a5879d1036207406e900b03a6077c7ad81230cf2408432e81b9026e401c62b84151b790376b7980dd03723bb206ec1471036207409298de802b014c02080952696002c25388111036207440583ab1e4a049409a81db1eb619ec81080152e8223ac4768903121a07bc06e85fd203a19740c8815b03b2328c21a900a81bb06fca749006802b014c020809526960eac092800b094e174480c86dd2039002e00a833702da00ec474800b25f61484be785c901ba25e4857873911de29cc486890f0aa239c42348e8494e7005400580dd12f223a4857833702da07b2477c0dd00163af497d4739802a002c06e897911d242bc19b816d0e7223bc7088015001623a4857833702da4bec29097cf0b9223b42a881331cea0cf41a2968d1cd123be39c8015001603744bc88e9215e0cdc0b692fb0a425f3c2e48e971c3a1544bb54739802a002c06e897911d242bc19b816d25f61484be785c92d463a5c8128551121a1ce22a8d3af11da337405840dd91d2002c06e968925f61e743c7855118d632f44778a7321464094582826b208929ce47788e918a629cc137826d2005314e477800b0dea13f42798c992112243c02c8c53263929ce47788e918d6002c19b97cf0b920054b37971691df1e3c65e8c6b00160374b4492fb0f3a15445398d9f11de2c16654805109de2c126cfc8e90dea1be412d82532d792c1600a833702da002cbe785c9160a39247bd81351e9123be5398d9f09de014406e81830f1e23a465e8c6b00165a2497d879d0aa2005419b816d0a425f3c2e48047018a4bbc8438b051c9223bc7ad81351e49367e53980dd03061e3c4748cbd18d6002cb4492fb0f3a154400a833702da1484be785c9008e1bd465480c525de5aec477864d2606404a654c33700160374be785c9002a42649598e8e91df00ec27e87e70b3a26bc477973a94e703740c1878f11d232f4005968925f61e742a897cf008e1bd480a90a304da03149778ff3009e32a42798a73211132a600a800b01ba5a24635878f25f61e742a8833702da5f3c2e48b051c923dc409a8f3a993331ac00a833702da23a480a9077206d31ae474801501e603c480a4c5391de1e3c00580dd2d124bec3ce8551002a0cdc0b697cf0b92011c3cb96850b1202549a5810502590cde00580dd2f9e1bd419b8a738c9a4c0a19bc00b01ba49ec97d8521002a23a477680f11e020cdc78184ef14e616744d9891503de002c06e927b002a23a423e8eec94e723a400580dd24f61fa47764337802a23a400580dd24f63bb407892fb0a421bcc37c89791cb229cc78896a31de205cc23b81f5121a4ebc05b82a1054e0cdc7724a738016037493d92fb18a63bc42d18a7298a713cc474800b01ba49ec776826d12f2396401c801500a203c40b98a1294e713cc474800b01ba49ec776826d12f2396400a968900a203c497d8521008e060c5398e9b00a64e6c13d8ee5054e292c0e1816718423b62539c00b01ba49ec0c1804725de3ba43958e5911d23bb497d85210dea5ef417288d714e624b404495af04f607e477248e980160374b44927b25f6011c3ce878f11d2154408094c518a63c4464c8f0118d609bc1318ef125ea3ba2635c01518a6002c06e927b18d63bc40b988e91cb203ac01c92fb298a3c44290805109e65d74a5b88d708c65ef4bc28ef91d36074c76e4c6b802a23a400580dd24f6314c72c80eb00721e3cb4492fb0f3a1544a628f1102021484023982b27323a6c02a804900b25ef476c8f0111ae059cadb4c538016037493d88e9298a005440e880b18a603ac0728e971caa60ac7d983711cea39a41a285f098a7002cbe785c918d6314c97d852111ba2784345878f00160374b4492fb0f3a) (q (ReplayFast.packedGroup 6 0x1e3c00584a70f3e0b5cad392a92aad068e0128041002a002c253881b1016068c0d981b51dc23e9c2fe85d1066e3e1c0738ea700a6354219bc0151f1e3b84012800b094e207437986f910164f7c7bf837307f5068e0d180250082005403480e10016129c40d881d0de61be409181351dc23a9c08380e71f0e4f7ca6283371efe2d4c7c183f9037e3e3c1a3812b2abe5c2a1fcc0e1004a010419b80151dc2002c253881b0de6202c7d385fd0ba22c24b6c939907f1068e0d1801500d2002c7d18ee11d4e173c08380e9025a3e7c4759695062a23dcae98f9a87f70d1c62c94c516a5068e01280411036207402981351aa2048a09ac0410df21bdc6754025804a03b407180ef002a002c253879d0f1e1bd40d183fb026a0c5436e86db1e323e1c7cd8fa71f5653149f6860f0a56587c2a98d7087f73e7c408881b0db63a9c0c886388347204440d81a30c6a18cc35d80dc834700940768015062a068c2018fa307f63c62201c00b094e20443cb879d0f1e154c2cf86d90d1e3e1c44994c51356088a1fdc0ed002a01a4036800b0de61bd47c38f9b298a4fb424a860b2c3e13646b88de3131e12d44e286448347009409ac0ef002a3e7a012ce65002b01b400580eb01ca005401296c51caa53149f68e971cda064474284950e5604d472e81a31cc2043c1fd84d92b925a6a1fdc1911d0a183c3058e930db63a2a0d1c00b03223a1424a86e903aa3964749860f029b5e7c510413581d6009400a96c5298a3a5c0728e5527da39b40c88e850e5605340298c210269053600586f30dea01140a68b28826b0094075801501ca39549f68e6d2d8a531474b81911d0a1cac3cf881d0dea398409a8e79080233e41f481d91cf905363808e68826b0094075801501ca39549f68e6d2d8a531474b81911d0a1cac0058deb1cd21c040ec88110f2e1e7c40e86f30dea39f42018cf903b6226c3558c14804b005407980e10016129c37986f900824f7c0129031292e3f34029809527da414c7f983fb029a3dc409a8c1f03b23c0c834834708be4c520a6c6f90de64f7c7e6800b094e1e743c781a31e06549415087fd019504d607980251e76005400586f90de64f7c7e681350e02428c8188053008202549a584a7292e414c070881b103a048c0a688f712160e04234906887030a04020881110361bd437b858303be139c97481810c6505360798025002a40c40298041012a4d2c08293ed1fe601a437a86f7029e0534300838109ce160c83443fb81e6009400586f9002a1bcc9ef8fcd20624fb47f98053008202549a58105094e525c03480e110221e7c40e891d124623c41fd8f3b2bb21b1c1bb837f20d240dc24181d301be50bc200845a87f7414c0208738826b03cc37c80150de64f7c0128fcd20624fb47f98053008202549a581050016129ca4b905300d21e7c40e813520d20fec2c5891d124623c43638f3b0e73307ca578f028d8f01a41c095d88b1707e403586f32e16086420c840d19e904d600a813504fe00948188053008202549a580e1103620740ec81d3260e048a1a0c609029d04d601280f3002a40c49f68ff30016129ca4b90530df21bcc9ef8fcd00d201ac40e86f5101640dc853836d068231a4b85891f12c20f1411e8bce804b1be400a86f52cd20394012858b1d9604d4760800b002a531476a86f90de64f7c75587010dea3abc3958e0b298a219c76a458b81ca009409a8ec100160054a628ed50df21bcc9ef8eab0e02010407086f50b163a7c19b8eaf0e562cac9cc8cff1d6e0dfc658458b8b16002c0728025026a3b0424a8015298a3b5437c86f327be3aac380804101c201540be939901123adc1398eaf0e5619ec4c593bb0a42169233dc1f900da01ac498892513ce090cb8583b70ed1162e01281350f2e1e742c686db0082009437c80150de64f7c0728eab026a19ec02a85571d82002ca628ed50e0201b407084a7103620744058ecb0d8e3abc1398b4f01123adc0bc858b1d351b1e00584950e0257944c8891f130a5c2c25d833d0b92173c9918e9a8cf7155c0728ec101ca3a7c0058495002a531476a870100da038437986f50cf63b2cb4a860b09aa378c58c89910e56261475784bb04aa09cc2e78cff011205fc74d467b81ca3a7c0058701002a01ac07086f30dea0cdc75795e50e56265c59589312732556c75b433780ae09549cc8cfe826b009402c80dd0ae20cdc0728015004a002ca628ed50df21bcc9ef8eab0e020c5406e8571026a129c40d880b256619ec0dd85fa8cf73b2c76a800b0cf6173c0dd8e9a8cf71bcc37a8dbf1b8104d676880590016129c40d86f310163b3c3638337026a4acc7518ecb0bea19742e58db6866f078c0ca88fa832315d406e4025804a014c0208095032a4d2a012c09501c2009406f40dd8dea1bdc2724025804a014c02080952696041400a94c50df21bcc9ef88110f2e155c2bc857501ba06447a481d911362f5483841918df2005437993df004a155c2bc857503224fb400588110f2e1e7c40e86f51eae3d4c78a8f6f2bca07e40ec872b132e226c2018f6719f224c411184452b5d064637c80150de64f7ca62809500a601049a58105004a155c2bc857501ba20744058811103619ec9f6833703b2064219bc00b1036207437986f502463c7441381bb0e025acc6fb41918df2005437993df298a025402980412696) (ReplayFast.packedGroup 6 0x48e41a28485247514b65af80210d56107c9c784e5003e0204129801d00d2006c03e80df16062bc45a487fd166e1dc43a693731646134c922915d0a070bac946441f88a61aaa1efc83107bd0d2620794f905de25c43f29940803b00741a48b2d0d561d2c20f874f0709107e00f8081271e60fc2288250803b2d5c1a48b2d0f5e1bac00f801b003a2d7c01085c314ea1aac0408c7509ca1dc459e8385083e65bc58e441f90862a2c418887100d2006c03e8b5f01be010c0208045145e134c4fc89fd221a465c8ae9231117a28dc19f834701a2033c1a2886f130222142d6861e87bf103cc9b434980d22bb4355804501024af43fe938f08a21134586406996be01a457e8b0311522c0211ec045008e02043de86e880d301a453a807f94f622a453c406980fe01a45308a6711522992034c6d300fa020403f831916be14842d286ab0036037c5458021008e0a24a4584e500d20f7c20f823d069249c42b19268883f010402290c322720a9c8a143df8f72140c54585930a4a2d5c59e8871106210649ac888486931aac02282e705f20bdc1538ad308a648ba11ec0430082007c02290d121da43e41a282e705ca1d1a03fc7d50a0601f45af85210b4a006c06f8a8b008601040228047010215a411e8ec722ae430c89c91171d8633c42968347068a0d248a5914700fe1a842b389a3117a0f7c442828f1576107c18e8adb22861ade17d8b5680ff1aac03f88592b6a224c228894c80ff01fc04083e0847b15a403e8b5f0a421694355801f0042020435b86d32916094c27298a7164e2d2411e8aa2964f22a445686ab314e006c03e8b5f01be01fc00e8b2710ae058456b845303d12c9e4488893129b1e3464c46d38d8a1aaa35bc56900fa2d7c29085a50d562a2c5ab88310d6e1a8436986cd163a2c9ca66840f318a2aca35bc6ab16be007c0108081314e522c1288a9d09ca2cf411ec23d2482158c92345698d562d7c00f80210102164c2b4855f0ab61b14c53948b04a22a742728b3d047a490a2b4c5690b262d5c3da8a8b106221c43ea801b00fa2d7c06f804719ee2acc192840f051e53e49c389710a4a3aec5aa45698b262d5c3ea86ab086635c49c7894d167a1a8435e86b7163a2c9c26986830ad1253603e8b5f0a421694355801b01be01040108047129a13940348527218a15648604d7188661aac5af801f004202042af855b05d61b144a6825309ca490a67bc6ab003601f45af80df010233dc6b8844d063935c6213982e99ef010402391510a4e42fa678c041008e455c29590c299d70be4b9e46ab98d61aaa5afcc6b19d61aae5b986ab16bd33ae6758cf714f133ae67b8cf119d60bd417c8d7118ae29926b8cceb19e233dc53c82fb15ad33de67b8cf11ae233c467582f51b0a29ec17c8c5714cd36164548cf09ae322a456d4cf7915e33c65ab838527ee22ac5694ceb95163374675991519e229d45698451089a2a74559840f05de586c59e4cf1a85e64542198a8b19d620c4021801f008a011c040880710aa216412987750e3a22a453c8aa116862ccc191823d2e365bd438293ee99d733749fb8ada99bb2a3c5ab8a93915e2d92547c8ad0da12a2e5458a9311522a3a63ac01f0042453463a9550996b16b43354a27944e17f264cc07d00820114040879b19310bbe14782ee961b2acc1c28a9d01562c32560c74f158132c6903847d24a132a641a94ee994701f4022808105420be410a8319244d01a6034915722b215648aa4c99863a0b623a7c7570e9e2cf263ad48b0d7a138a584c8a51611226e3d9889a98d725745ab895d11462d9262bc42d305d314e2949262984301f4020804501021efc14b82d92c92107c18e452388321ed44f689f713d2283449d8a430566148ca614c158842540a20ec043008a052c20e92ca97b30c8c5534bd58d0220bc3da932914292f3e25a868516552d3e3f294249657530c9f292b4965310842464b15809a3922584c8a707091a3e194868e960b010c02385b50c9a17ea56fc0430082101434d81ca95831d445944aa78dd64f1a539c043008e17f496985fa92f31ed4a2d49778a4e5ef2482c81f0bf9240e40388130bf923ee55180ab157523be5538b1516d602ac56047b78f6e31d2474c08d01c61d7cc32489b8dd6283449a9424904f20cca2347fd808a011c3dd86e88e7341b420693fa8dd31dd438d46c7896a4ad2355c8a916d51a3e1e68cb48b1703e4c77458381f615d42d240a18afa572c39f80a088d300e402596ae88bf56ac22dd55f2c590c2617283088807070c0e282d301950fee0b396a487f31a6c37181c3314a4d021f4d3230bbe17bc410438184d64a0219bc8512b59068e22898d481bb1ec4b1d406980d24a5c2ad929280d3158c2af9290804b005478c8025002a038400584a70f3a1e7c40e86f30f1e1be40d181ad037606e47a78fa71f1e100419b93df00d23e7c2a580e90a4a3a9c67b8cd91b0a0fa45a983811f2501a600a802503461be4379833727be06b47a781b91f1e06ec7d3800b094e53145a983f91d4e024c03488830de61bd437c8e0d2cd2587a034c01500d20c5406e85710c0255ac7d543f98df21bcc9ef800b094e53145a9881d035a1e7c0dc84011f1e1bd49f681350322587c09b8cf918d2103c7064337804a068c00a81b903763e1c0738ea7026a04dc19b96c32d1a3e2c8078fae866f))) (q (q (ReplayFast.packedGroup 6 0x46f2158c7c905611ba602886e8955f21d4a43456984ca15a2556c17315890116075804481434fb4050430981ce0c222a8c0eb0aa10fee08783fa87bf0c941ef4aa381d6592a25bc051096d23164ae88c49543103c8f3478390961e0a411c03d10450a8e3be82a28ccf21d43334a9d90625dd2331c82f0cc528de3d98a368347215c0d14739851a1ce2549c40d19f52a2e418910094ff163c7cb449f8f32127a284c8330a1129ee3d897cc86d31ec41b44a79888252624fec40d13f929d63d898068e9f05943a74a7381ca5be2349c4570d25299e3e28c0494cb052cb09436d82960db21b9c14b06e50dbe0a5836e94c3052cac74a5f9012202c40688070bde5b8a52ec83330cd0ac63d682b090932124c854a3f90a24e2251bc4072c4528be4388b54944f20d45db49fd906a5a8228dc7930a3527e643a98988fdf20ac3f749a3905653f24cac87530d1260601f9702929b372c00548fb8296589a477c4992bf523963d5986c917b61f4afb47fd86ce60f23b8c26b19d11d3e083812a8e8f1c3c38dc73d28591c3e0a5870e8dd303cc8d046d38a4e08f226ac165020e183c26a96b88183006c26285bb06364d3406085528d6f174408381652bcd10fe21f8c828d5f2854b0b93328d5707e422f437182960dc2002c173259a0f24002955d12bd1a3e0ba81ec8c3f0aa460c45c380365dfa2d3c60f2cc515a61539609002208622b3c0e51e711586072906289ab23944ca80d500261352296c16f068a0f12291c49509da12ea281c27528e510a613d83632c6e55b220fc5ed083b060432a430d810a1dd2174c01b254a1642129c1730d5d08f60759784846713d427e929483ef00ec01c90ca810309841bf83c92ef6054a03fcdc7042a20d43d986eb10ee0c94146840d147e41b439c990d176e535c03e89ed13ee05bc13592d512760fd415682b32af223c44a588d92f0a376c29182e90fbe0c3203ec835081a0a3439c8bb708c2535a034c14b065e0dca023c16b029d01160fb96d080870b5416d82030465010600d805527c50086074855b01b1007e417868126525fe200ec01b3006123200dc01d0036052c00f8321085663b200fc01b003a1a3c034823d008e0084040801b003a1a3c034801f105a1ebc03e8c6b008229fca0e88ef051e2b7c9c34041847a00840408069003e20b43d7804108220a349c388a9088229d2020c23d00420204034801f105a1ebc0208885147a22a496a940914e9010611e8081015601fc202804300821a6c52f40418036052cc768815003a01040228c57090622543c6879b05b908f6010808100fe0ec400d801d0d1e01a400f882d0f5e31ac5b58a7915420a3c2209387082229941c28c572e36120c9c78b42804301a444180208087010c02081ca8043006c00e868f00d20084550804791522a72010c08100fe0ec400e8c6b008e2dac53c8021088252645a140478cfa020400d801d0d1e01a400f882d0dd601f4438814b18d6010c0238847115229d4a04823d12de00849e285a711dd08f604080ab108e01fc1d88069003e20b437588710036052c0218047088250249c4896f144e2c2a040c07d00d22adc4548ab280ff006c00e804500864ff200eccdd0039007e66e801f003b2b5c00e8ad2803f1aac034801b0296011402380810d1e007c4548b330e3a1dd4010d61b18e9007e3558b2d00fa006c0a5801f0042011402380810e3a1dd4586955129162c1436084e280fb006c0a5940480d3006c0a58043008a500c0348a7b18d62dcc00d8abb00fa2a8c220807f15b608f4129842b08a6494a129c06900fe2b6c62b8a6714f60be45ab423d808e010c00d814b080a63b440f807d16ca23eca038b0e80ff2aec0348041008a01fc202840905aa299a03fcb6518d62dcc55d807d154608f453d82ef16921f5c42a845d0036052c47d807f195508f635b8a7a80fb006c5b2868f003a2d5a034c01b008e01f4a4e806880ff207c5398b0e80fb01f4040831880d32d5c53d801b00d20bd417d82f915b6299c214982e80d32cdc0408b650eee007453d87c918d62dcc00d801f010210743478abb04a22a8c1478441307e50645a4401b803601a45ab86d115a501a600d806915b622a456b4069915a2a4a00ec8a9115e2b6a00dc6ab003a107c0348253047a006c03f4253808a011c38e972b0e35006e2968069003a22a400d40698d56107c9c780810ee9006e00d80810d56107c9c7801d151601a46108a6519461ff4599406980d22bba11ec6ab083e4e3c2b0801c80372d7c01086ab083e4e3c272801d00d2006c03e80df01024dcc28182530ffa08f45718ae715d60c648a08a5c84a71aac20f938f003a02043b88561083e006c03e8b5f01be454c00f80810d56107c9c78253003601f45af80df1516010c022913f2276447c1718347068a45148a784852291140e00e852d003e0204355841f271e094c0348b5f151601042818ae3155a2bec3fe840f0ee22be43a685672a9e4422281c6ab083e4dcc5af8021271e139400f808104a60074034807d0a061ff411e8ae715d60c6452e84d305f2497c17592348a071aac20f9373003a14b43d487c916be00849c784e5151602043b885030ac32b04599874d1685140e00f808104a615845588aaf09a6140c922456190e2103c1478567251a41bca7c8561266d159e021804505ce0bac91f921f2306) (ReplayFast.packedGroup 6 0x287e08c81608a7b050c0a594a506d6071440f8097295617f42a686530452532c29e410b8fca0bd4085920701e232c42e48143232223ce0b6833d1dd1042e23c810b02d209ac770842f0856050c19e85c9169a45ecac988f312ce287a5a6c33d021605a41358ee1085e10ac9ed890f12c6287e77c83ca821711e40858ee0831f05cc9bb96d68217050c19e869b32c2063c40f832f06b252ac50f83290ca605bc0b08f471e9646c48da80f102164f6a50fc26b22de45ec0788a1f06ee05f40b0418f831e050c7858370831f09ac19e85c9169a05bc76c813311d623b49e0890d27b646c48f78379241a073c8eb81d91e0207640c79136969b09ac0a1833d230645bc8bd80f102e6287c1bc9195039e45c407881d9169a447a785c26b02860cf42e48f151e163b6278ac26b22f603c450f8f0b86ee50c2770c143067a17247709207232249f4078816d08e23ba6bc581329dc3050c19e85c930ae3ba4770816904d63c2c76c959306fe23b48f7890d27b53c2e135918322f60dfc9404ee19dc253ea5a6c2e516993c0e0eb88929df322a45c04ee1867a09acc2b8ee91dc205bc2e4813311e6259c1e588ed121a3b64a52881529420bd478181d1039e121c44b8ef89e074f6c8d84ef180b23bc2770d4a50652050c8b7918330ae0bd40e78487232a0b8c7704f0181ce44da778c14303963bc40e24ef9b32653b444f8cd49de3207c0a1814b036a025c2fe849915f93ba60a194a506523ba2776c7e9221d3ba6a18836a9dcb1fa48cc4ee186f22f5a76ecc8317f13b660b795eb02653b468bd8b152361153e3c7879d0a9d0e861d091cc9d9f0b944744ecb82960d744104ec78586609a762cec51d8e09b412f923a9d8f3b14919826324a13b16130826f04d648e2761c39332350eb61d680ca8a4756f42914ec182e64c2a513d4bd006d18d642d86348e730c942068739321e289a1d5c2e5075513562b184d49d7b11ec23e9184810305a40404eb782ce05948ba4dcb851e372a759c4bf006d220607e8880967b093c044874305060e9a1b2c42f28b20d941ec8aea843b014c59e40118e9e23c446c8923043e08740358011015d3abe27f826f10da5f221cac4ef07293aae101822e8b0f1e743cb85869d47156cb1095f109ad04be0b78345025d3a7e38897e92e71251e02689469d3705d49df4de18e22378441085b519e1166627a98730b313a4e07d80530306170a747c2010e6e015c3889301056a2b8cba94e8b820e5a6a2fdc4e328fe16e42fd4e85a89a4b642d24cdda86209dc66e4a2589a628944e0933099bf5f7c66f4b7b8d4a28525bccb7916f52e5e1928c7a96f72dec5cb4b23af022c8a73ec0f901111fce38887f29ceb03e42474e6980aa015c1d24e6180ae09dc0444e5d82e61dc272cc8332592602a5ffc7c90f8e1f0c5ff4e558b420222637c833106e31ba724c26f02e64ddc1e549f3995227cc95a42ab855638763808bb8971b2e343f487e523bd2e368ec87e323b901fe62f8bb300fe339a5bdcb7b088e2e325bccb79172211045c14b79888a110c5bc4bbd865a08c25ddcaaf13a9284e1358a1297732ef45dc88a91775384641085f5094e002a6fbc08307b501f6192807c9bc71d3483643fd8672069c1fe4dcb8f9228326e3c9a10a5d370625a944526fd36de43a97fc9b4f09f414183709b3f13dc25d4d8b88820f7a5a2d893168934a61928aa69a1f343c69486831a15343e34086851a1d36161af822e9ae30a54be94d5190be21749814cfb85c6119cb144cf7854e5b42678c49d099533a607583fa99bb31d41b6832d04a132ae2a084c69947038cb674c99807203b49bc4c8591522fda641c43f17ae110c5f143f3851a13444b883f298eb0ca41b64c73807605b407888ba8757097cae288e301a6003c00883aa8683043c1a040d98abe0362584c45d16122952635c0e330fa4d2262bc4452a2d306e60d8cf9144631ca629c44f091531165118c4498431a04283801f306a1df49c84c1f881e061c00f4c0bae7e032a602c73b25c52ede5398e29047d2d1e942928a968303fc2d24abb8f5e2d0455d491583e6282448a4b0f88962c3a59dcb3b168d2dce01e803f106a1c1a5b5c5ab30e92d963ed845732252d5e1a8941305652d069f28b5696772d0459d4b5f905e1a042d598751376267c01c803f0f6a542a5abc03d007e20b43834b4191522d025aac2e714e52d261bf951c934b03b412f93d318311f3612c803509c9159642784d30f9a1a8c28385ad134a159200dc01b1aa12d0e00d8c1e967b006c9cd4b3780364e120cfc01b033d0a7600d829c9667006ca3d4b2d8036302a593c01b26a92c8e00d8da6866b006c19a4b1d80364b0a587c01b2c812c3600d98029617006cba64b058036520a581c01b27252c0600d94e095fb006ca964afb80364e622e2c01b0b89164600d859095f3006ca8c45bf803616fa578c01b1b152bbe00d92aa95db006c9004aeb80364f3a573c01b26c92b8e00d934c8637006c18d4adf80364d2a56dc01b25dd2b5e00d92f495a7006c9744037803600da044c01b01112b160b590828d671acc562926f0a4e4992562c52b18a51ace87d90f90a4a43d2152c2a9054a43b228fc6b3088e111464240a5814a147a560c81b32ca002a55dc82d26592ade00d938c90af1504b96822b099918de42b863695671f3c99f4ab190e2)) (q (ReplayFast.packedGroup 6 0xa0c17a814302960c1c215835f07c6295c38f80890f2a49ac18d80b90386027408186db29162ea2183c35314b6177400888df2b6252742ed8183103e0a0c0a1837303961c54183808916de29ac17c8a7c96df25744548b6e94b71a6c00888df2b620f44b05842b05061dd41a9824f82861b843738a5b00ee606407f81c303a2204c40f819703ae0c6c12783ae94b71b0c2d243538022237c14182f52e9656c4a33818314b60d4c1aa869b0bf74af40a1814b0bfa072c26185fa94b71a6c0a180111c3a052c2fe865b06e610ac2178ba88bf7205452d80770bf5296eaa1802331263cbc06548df8286296c40f83710022369c46f8777044e1c2c3ba94a5085e10ac2ed881b1032295c18d8f3903863cacb9f4f398ce23cae3eb8ba89e175cfc33881c29c3b052c6d392e50ee9296e52d842b085e2fb65c088a9115a2e9417c8bf495fb01dc57e4b4d961229544ae88a31ac1296e0088143169a0daa52bca5714e20be452d447388e647ca5a6c14302961a6c592c65b0bf9237e00881430d3652ac2fb881f0cb60dc23afc16d1e550f2e0b795e907951c5603b80b92b62089c18d464f81ce44ca2fdc0b915f90f460a194ab0bee207c32d8372865f164c5f640bf865e207c05f8af0860f1dd443d8088860b1504b9c430380560582008c011028617243f29217067a2d34772425184f60dca10fc17b072e058205bc2a7016d07de025912a82170a9c70e405ba1d603b446f40118022042c592835f085e10ac0a1833d0b921a6ccb085a10b3e016c0c186db15b607dc10f8251060a0f442ba857b0c9e1d1418380ed06062e845d2875121d50f467a583cf81ce03b485d43058b922d32128c5571e7217ec2ba87e50ebd087e36d859f085e06ccad381e283ef3d7c1e781c30056032a02dc0110b3e1684cb0869b02162c941a9835f0286052c19e85c928c652ac2fb85b90b76132437d87190f1a1e54182825103860f440fb803b169a087c035805a843f3cac09988f11246237c136821f162a13fc873871523d1087e86b91a5054e087a0fbcf0b03ee45cc8b29179219645ec13482a7043e013427f816b01da54aa1e8c053013a15d418d8741041a52c41e88ada9e173c5407885571ece15c43af826d1e1601347a291192172447427f80390c1223327a2c26d1e2a03c47a281ed05f6639c4854f0b9e2a45b4864911503da13fc01c804b26f51d7e07890d522fe447c78582a70ebe5dca128c10b32c200442d0869b295616ec1828b2506be050c2fb859f0b72132437d94630aae10bc19e85c90366032cad395e3011609445a68f2b026623ac47893c112463d4c1368f5b01ce0c0c10f912e9eb7155c06a91352242544c8974f53a3ae44dc073953484a33ce42d08f532e8a09d456d83d104a13d4e07887e522e245bc8cd8fed232d0c160bd83ce8023042c592835f085e10ac0a1814b067a172434d9961060a3d4c00886db173a169407080ff0bf62d347a5c7e511bf47ac8d890eb04ca0a9c46f8b1480233d4c18299610d36042c592835f02860cf42e494ab0bee16e4a3f85a50992038407f86fb1ece3dbc795813311e23d2c8f591b121d60a9c0084f4b9e5600ec1368ee124263d2c8d64f53860a658434d810b164a0d4c1af842f08563d6c36d85a530320e641c98f529edf05b4c3b81329eb705ec02a8143029652ac2fb85b90b761694264816101fe1c641cb81c30f2a065c106831a860b658434d810b164a0d7c217842b0286052c19e85c90b463d6c0e18f5f060a060c36d8adb173a17ec5a6864f1da30c1c1818ba711522e92327c7e523c63b448f590eb23de07e43274b4d88fa2d322fdc5fb1e712e76a3f84e3094312842fe45fb8fca45bc86a919722fe467c30782a708fa2e72182c10b32c2168c34d81431eb6070c7af852102962c941af842f08560cf42e485fb1ece0c14078830701da0c0c87390d721c6182c5ce43058fca0c148f591b1242a48641328f6e860b05b45a6813306020c1447888d929e2444488690dd1edf13c458a4f678fca3d9a562c04d15893d9e8bd916f233643548cb917f01e23c54026803909e2182c13288cc9ebf05ec78e4f5b8b46658434d810b164a050c0a581b3017e15042fb85fd03061b6c2dd83cf01be078a7a9c89717532ea44ae8b80879f01041e78160964b1a6c5924f398fca45ea02dc06d00b63ce27a5c4ff16293d1678a8f251e2a00040468f4509fe434a7a2c04b296d3ce6795813311e24de464c80e721753cae0b88165235d3c9659c80d49e2b059c0ba916c9e17447c04690d49de344dc0738ed094af0c0417d8a569d0b2b443a88ad89a77008c2a64b2582163c040c18143039603fc0e285c932c21b6c78e8e85164a1f9469d847308fa482a69dc143038a3c7419e85c9169a486c90e91b12416220c56e8d3b0112183c13d92151de20dca592c183067a11741eb8b4d01122b4c3f2921b243a46c49058b2524293a160858143038a072c07f8f010306658436d8e851e161f9478a4f1d80820f3c50f4f15a33a467c8c984731106358456e8d451a76228c04486a314aa09ec691942f102a0dca785c18305ea12341eb81cf01122b4c3f2919d233e45bc8c99197164b183c4418b249e03050c0e581c5012e52ac2fb881f0b7215042a694eb09913be60b694df13fd3b8602890ee969b05b4099931327b514f60a1853d0395) (ReplayFast.packedGroup 6 0x292a0d0c1a1006d1c2e465808d11ae5d6229ec04f0096448a1c8c91f043508a6026822886a7015c139808884a30b0418b424faee654d486f422980964482008c69b0021082e04695f683ab05bc0b681652351040e27a84ba817f1d8c3ad87551c15008e0298e7c8023050c1278023085e532c0088391039500460088143004610bc05f820b049e532c0a581cb0192030c2d286531caa040c409942f14d500460a18023085e02fc105845d049e532c008833d0b92072c06181d50ca60f441aa8afc841708a41eb836a83ab10bc0a180c90586082a05fc24f0046532c217814303960324061839103aa1694329853d0db602fc72a83e3254e0d4a05fc42f028608a412880bf1e5e20544498b4c872303240a194ab0bee16e426441d58286008c21781c5072207543714391804610bc0a181cb0186032412794cb00220cf42e486530722082c04482c306aa2bf42fdc8af115a2d9a1c8c143004610bc0e2822904a202fc797881507222d32105c14b06e60dac40f8183020717f41058088817f09e413f836a80d3450c3f19144804f43fc3f190f88047093c008814302960cf42e48023010a096c05f81cb038610ac01381cd062e01a40ea9961020617ec3859167231e43348c48eb7007203acbae890f15451c2e01d816d026623ac47888f70e1603acbb491bf1dc246ea385d0d921fa43dc3078e8a8bf715d45ce4103b2c210ac008814302960cf48ba91a723fa2d3475b81070e9e522c08188eb102623dc2fe930323ee183c0a74069849e008c0a180bf039610ac01381c3062e073412d80110b9207e40348af083f307e407580f321f107e687080ef23f1040e0e9971f31c1009e0a180bf039610ac0e18023010e02141278011067a172408181d103f2658478e802683f30464043814314ca0ca42fd4103828602fc0e5842b0046096c46f824f00220cf42e481030e161a1c36d802704ea09ec0fc9167230245f48c79175009a3adc0f6803d121a243c48f88cb0eb25c2a0fccf6f23fe469c8f691e5162a07e43ac95668e1702fc0a181cb08560c5a343c7492262038c8704103828602fc0e5842b0046093c0088103062e2bc2081c68704b6172418b8069820601a2343c6870e1603bc07490ba8e17439407191328d0f03ac07980e52185063e231818e87f3197434340bf817e569caab83cb8b3e0d3a05fc0230796021c46f8143029602fc1fc99610db62d34a4587770bfa204c2dd95ff112d0fe637186c5169902fe1fc8023017e06cc46f824f0022050c2e4870b11231b6c0f14777810a15342a085a50fb628d2385c25b067a2e341aa8af1021201a409888ed121a592c38545fbb2c205821fcc02307960c5a05fc08500f6050c05f82508797021403d81430856295c05fc0bf15dd0cb69398ee124d101a68fc91ff234e13f458a40238286008c0e5842b11be093c00885c90ca601a4029821d0112038407c8af1161a040e19e8f6e80d3194c03483170206022437186c506a50c7e0b9816722d101a6329833d0b921b6cb12802707c6629c5a64027804e2d34a458777226243848ff930923e221a40b783cb026622b44788e230ea611a2013d18f219a45d48c280eb1d7a21a4724402391be01a4011865307c637145a6402391be194c1e88069063e093c0a180110b920cb40d985fb0fc6008c5c68af123f2159c8a14023865a06cc329814302961b6c05c80ff07f217f401180cb004e207ca20823106e10f4602980f701110cb60a181c5012e0cb21aad5372a66450a034c24f0856050c0e28097065a117446f8011067a1724329806906aa0f4404480e101fa03fc57e4069828610ac1b988151122237c3298143029610ac1b9881f0bfa02e4127845d00220cf42e4806914d602240708afd95e22bf4586d1f90fc647fa57ec16d1dd12bc68c787e3231501a60a1842b038a01a41b9881f012e2c345358af0865b050c0a5836b294a207c19685fd046251042618afd15dd299613c827f06e109460a182512949295e21583d72949237e3738f0108564b7c5a6477782da04cc98981ed0e9303ac07290bc8e2b47fc8c78ef921fd1c2e8b391a70ace44922fdd1ff231e45142b391dc87a3050c01380772a92510457743919e062252183c82d29fd093e127842f060e56c4a338b2d10f629aa127c8df07a20d7c0a1946714ca16d440985fb0506052c12795b1030617741f1871f0f1a2d34953938f173a0e443a4424fa8ce0a0c3bb960b049d0f4653285bb0b72207c40c85fb11be0a0c0a5814315820f441b981cb2b62519c0c1870b044e1c5452b8353011129962fd88df0506052c0a18ac12956060c1f18a65169917ee46f82830296050c560842b07b256c4a3385fb1032207c2dc85bb06e61c2c11381cb14ae1c540448a6b96de2d9c4518b768bf710aca3395b107b20a0c0a1814b0bfa196c0a18373029617f42628b0d0bf5237e0a5814315820c1c21588df1032207c2dc85bb1b4e0dc43bb87750e16089c5a68a5790f61f5c785803691bf050c0a585fd0cb60dc419488df32c202141968815060e10ac5a6942f14ae1dbc26285a514b71b1437148df8286052c2fe87750cb60dc41968329102a0c1ccb088df14af50bc5ce955091bf10ac5a64353961229544518ad8860f050c0a594a506d6207c59240b981fe34ea008c35314b6177400888df2b6252742ed818328ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512cc53871519ea522c274889703a607dc3cd84570866241469184050c760f740ea8197032a10c408a8a5b05425d5c2c785a52fca4adc04280e104ae3b1426a8ef9059e2bbc9db83071a36332c57e84b1171e2b8238ac69b03850cee37180a581f6169202dc0110d8a629c7788cf507ba07542f592fb0bca129ca4584e9080a172443c863b032e066c0cc8195014a10c41508a5b0b1e1694bf280fb010a01dc070830d03d2095c5d284331d8a0cec95b888f05760b3c1838d1b19962e7438a8b8f15c2016a167c2cf08f622b46068cb09df33c0c3b04ef18bca070a697c0fb0dc533562c98cd4999f115cc698899102a541a343c3f12aaa1faa08dc87902fa046a1cac5590729046e08d95fe879f0f3c34342cf9a5e47fc16784f323ed3336282801e999733e46658ccd0aca333a772cef923e530ce8fd91f5186645d226ad20f059e4bc43f28ef12422486c2e8917a859f47f48fb913122ea13548d342299d8a0b3c8f7822905ca44da577c1f70fca2bbc9db82289a63023cb5481ed0542242c7a184309a5f22b417d8c028d671acc66a4d1d86ba09f4ac84c3f9a622e9e4548d2e974b2e541128ba480d301a46244b93a71e4c9477241158eea0454706937500f609dc1068ba4970f105c61f8c4a96fb2df45d38b9307be2e1a119c233276e382c68e45c7893a171a3f4ce0d0eea09f4bdf40698fd201a27a2c47b19613d0e1f3940e9e730afc3d14b49a34e47c48f68b4922e92ac64178ab0894b0a542524ea7a8023a9a1e7c0f1079d3cae79581c49e5f03140e34f2b8386032421849598f7e0a5416c464f8f1a25621aac3550c9d3c763f292491e864a22785c0fd15f5335666a8f03915a3c064578d9299ab33544548d169df311d423791f09ddb2e744568c0c9dd324340f7438b90f20f7442c838b1129009e01387e51dd93b969c79467091d2bc657887e51dc93b0613f80229a1f11f461ecd0f1a62345c33f8d448d671fa43594c3b987610c23f1cc3d0fd21f8a75bc42d063131268a187e522bd1f8e3f19276987b49bc3f292a094ff59dc53f87e520292c3690b8b0c8a2f16dc28b435986b25202286c50d26dd1b2e2db86ca986717442c44c2d986630f461680ab18910cb68c5803b06590eae0b483aa9d17025c065449fa57a127c9b74e7183c639c40f3449faca2127a2a8c5512edd152e3c7879d0a9534ae3c7879d0aa52ef65de836e97d72b8c75984a4944f593c1fe8a26977b2ef41b54751907a34c2125cbeb0ea2092a5f5cd5517d64a1256fc81d10362b7a125c24b1a5539f608899389ce305f4aff41f19892358469c8d2f1a2a334c64a81f117d735842078cd2865f1d845f5832e87570dfc1d541f7809a07da705c2331c164eda724c0790ca938363ba8d7f810e195269ed50d0ca934d624e864699eb05f450f46aba31a48948ed924f0d5648da5b7c2c9281929965328b6f244209a49284c438f7a5fb2236c281004511ae236846a85bb1e3c3cf82dc9883114c0f24c398f2652d25d2c31b188123a622b81e8863f1d5c3a88d7e83ab0c7c0ea42cfa1d623a489b42bb85760b3a2a4c2bf0a922dda183cc43060e30e2052c0a5303a2e9266acd210b263452620c83925ae00da5cac8392bc1104e20b8c3f19ea2e542098cd4987f105c203840d174d0b4616897b898771e4cc484ba58b7217f2183cc4b187630fc1838c408677177419d84c897431ea43d38d4e900b201417c8ba4971f20d4381993313d9201617c8b8f174220145c94d1b9a9234d468d85651a79129601b831b0949382e27c84f3252136a623b8ec096a30a9c5a84487885a2bac2434da783860b1c0e24c1d868a3b62606d8c9302a3832601cc03181a30742b28c129a9b05ccbb64d3b80a2013c025913c9a4700ec01f8039219d295ebc7959114ad32360cc81950862089401b41f983f2323268ed29d09da4a62688c16702e6470a006d211243643ac8d89207241e05a400641f780a207da0eac1d522ca05a48bb4b9d973a5b246a6438b8bde177c1c540bf8ede2dbc05f925114cb2dbc5324cc98dea1dbc6d441f981e207e2646c1f901ea03b48724753817e1d4c46547158e2a49449138345231d016e8f5920723fe45ec1a2805a96a72d4ca088bb89917002c16a8e71200e40941558fb6845308a48f84beb8ec2164c6468d1d1a4630ec1a48cca8ec32fac68b8c8b199230e41a48d108ea71d643b087531c152b064058ac0920b203c4824ba981263c9256fc12315bd0cee37b833a973b1d5cb584b8b81e601340b397b52f450af616882bd04422b9c3d1401783ea24344769593002e04ca374d6512eae4c622c4d1f1234e47b477e91748a7b013429e446d88da49e4238924c8413082401b446ba3f2480c23592088b0b1f6c2c485850a2a139a119c0f303da243c48888cb0dd208ca1aac0f106a9193e3278354802f0d0c00b9716863f05b418f4b77894e002c16682d3057e1c64ba987a2964b060cbb0464f81ea193a006c00d164a004a5b7c26d04ca09ac46f92288e17023408b8b8b121a0be4b414013807e232c46b852b2eb2004ca384229a1c247d48d391ff23f608a4898803902d213e43854b2591ae577257ecaef24ce13b49364aef89f213cc9304a6591be1dda52bc6f91041237e12d96611d891dde133826f244d11b6236847724b11d5697985ed0bca09440e54749809e) (q (ReplayFast.packedGroup 6 0x1b745788355161a3b1401d80d080c31b1400b817d2916092c08d93210fb60184a27411b8d8a005c01382cf039e046c0fc81c4859f56d4167424b804e046c00b817d0d8a0c1caff81cf0056369cc13411b802e05f43628a5b0caa009c12585411206225c560811b0296073c22984571e550c1eada9763059f33d4c7d424b802e05f402a802701521b14a45887914b6163c07f86551682022496c93212ec61f6c9538807239a01844818433039e07c401980310056129c26482a1318a114c0ec825908060714008822b1352509c2c6840516ee14043a58ef90f5614c44ce899b13f64b541678803049662bc35587df141a0a3c6428bf4859f22bc4568c1b184e506c661424ba5aa1eaca138803315e372c119cbef0d062fda0fcc2c709020c5a0f8d5a7146a032a0eac1d50bca38320eace0d26ea1dbc2f3949a80c34c0c4818654802f009c362806103e2114c0ea98a1002d07c6bb1955703d107560c186c5314e0f741f180111afd005e362802703f20184a4587e90a42629c11081f1065a032434e86e30b3e15042a284e90466200c0ea8b87002e35fc61682570496464c3f291868497092c8e99283250e1adc945424b987e049c3f2824b24ae5c7492a401783aa1724a298eed24ba49f490591931da209ac00b41f1804e06cc0f842338022538c6bf8bbc8443114c24741f988ae088447441f180c21b1401381e32aae06fccbd4123958e2b3c568856515990456112871e80c31b14c53802700c2048c08a95572b4e06d49909763037e63146208d7f1a7a2054219853906de0cb461f81f1115220f208ac11502471b1401388790466048caab80952b4e4c84bb187db1022074c3718403038a15bc79c41238d8a009c0308233314e522c0f488e903c6114c0d98e8b0336383469e995132924c8438a8807102a310c1b7832d1dda30b461e919d24fe0d0c94540618d36018208ac6c5004e06d40f140618d8a009ca458879060e2b0411980612aae0254ad381d326421f6c0e28403100e20544098903057e15f409181150a910186362802704660c1c22b84530866629c054948b03c6025c0d98e8b002206541ee86e30b1e169499087db102a240c25393030b1a018408a87930a021454ba981f9174a3be43d58531133a27ec167832d88e63b92167ca711d0a2b44a0d8a9a846703fc3714221aec6555a013c22102fa195411086c5314e33d401386990385088601386c50442114cbb181e931c25c1c07d82318d321b8a110c6c5314e522c01387e90c76088417a83171a7a4b843df944d28821a64c1486e309d22ffc4f8858f0b4610cc22b831d00f609e40e181cb085e061c0cb8195080a0adc5f5820d06423bb411888ad115e300cbf18e1719865c6c711423197421a1c40142218d8a522c01387e90d3a0884ca898a71afe095c76282c502c639240e585190b46167cc70843309d2070c0cb80df03ee0f3c5ff858f080a06640c398530a4218ec1198eed059e2e8461f88031a3649d41968c2d085e08c469184d503da4edc48684b3275e442cbde915a8463129c2658703006a27b411892d5293e0dc2196c1f7064a0fc44b893eb14162dcc38187eb094e12ccb8284d4846706540cb87bb163a08cc2879326846706642188195032e08ca110c6c5004e1a740e1819729161fa40e585190b46167c06f83cf09d206540cc9853314e18ec3299441002210c41ee832d00f62fac1108958865b167c2c78b0b059e016a119cc8d12b200da0fcc813100e240ca6787550e3104aebf286e281a305b4119405b95ba22a456c40278d8a629c02d9707004e114cc8a98e102fa165a034c02b0779009e362948b314e016c6bf82571c1a5c1c69e8539025607040e58cf5032e1b740ea802703f22c340f6890b12224f0419d81d50d8a522c27480df01a25dcc03440d19d8a3354235832d18923c7406893488257016cb8386c52916383469e85190b4a1b740e187151a465d8c0e983cf0caa05f4c538d7f04ae14f42199321100e066c0cc8e4900361f6c2ab81630a723b1443c858903da242c486890f27824edc09585850fca13e487a4585a1fe343c889412baee6161419e812b1d7a30f488d412b91da4ebc095874f001e44b4bac91288e2b5fecbc485808b0b00e42188ef90b0a597c3a9915b0a56458a2c4c58908620cf45f68b488b130f3c150858518661f941144585899a5fec15d95e08a331b8c0138af103f22c340db816d171a0424b2a833d1a610ceebb181d30b09016e34d805b03950c1ec539763060d094636e858480b71a6c362805b2ec6115c229932110262054a4589032606070c2c08251264a4dd470e8c3a84a31b1402d9321100e522c4819303038616043c985152ea61404bb181d3314e33d40c3833b0b1e1f6c28c84a708ae114c2198557080a172438c825125c60f3c00883dd191a10c40ea887f054216240f6890b121a4f049d78ef90e2a266c96a83f129660c9454247158f5614c4bb980af001e5aac75e8e85223d16262c487e5236247bc8bd8efd240d12c617d88048677522cbb1858503a6070a02dc5c90d8a629c02d845d08a62e4c18386dd067633d4c7081e913e202140708e7515e22c34479979886771b14c5381e503ce05f40b0802b020a037c07080f915e25aac5864307860e33d4c708d2f03d10c1e19d81e680b71c540db80110d8a016c48188930f32) (ReplayFast.packedGroup 6 0x165e0a596108b1303947924585905e20b44188c588b0327bc717457d87aa0f4c044455599b2364c00c8c9a8a931bac43b832530124ad22a2cb9b177212d45cc453d90ee34a229ccbb108123392296c0e51751147e07f8c0a8a33309c2228d048a2b0064a8a451398564ecc68444d589aa0e12287c38519260edc62344e98896079226fc00b0a56149474344d5936e34b2267c4cf23f603b487444cf81e203ac87d44b1801613e42769098894b149c5444473889e0f4c247446b9a5a352c25a8d128847149c2114437886e6302218c2e71289107695d8c5687131f443dc828d2c1e0e249c587f92865100e680844518450fce00584a72d8e3ebc8518e972f623d220a6c4ef02990fc62778ea287c7320ca728edc879f263c26c43bd9216243447b93af2ad2053a1d4c10f2d350e8617d82ee866b0cd41d4438b81e622f21c0c47707010d262208348846705b411943718d8a333a1a1c5dd1a690d06139831c816f03b405b433b90ea62fa197c67f1cb1036607480d8863f05d41a0430984ce14b2183c25f06110bce12e955a859f09ac3bb42cb82da3c5215ec27d1d3d0ae612e912684b309ec6c242578d9a1a4a128c7b130d508b611695c0849705aca9d4237906222fa119c0eb0cc908ae3d08b02845323dc510420d88564c8a104c80731b907e639e87cc83ef237c53241f1907258020eac51f03aa341c2208cc483ab147c6144123863e048a0d4d7f303521a9c3528d9c8353368c3548dde823708ac5ca40d183ce0e840f140bf857e569a030c03b12d5005e02c959d09be0822006c00d083a005a006c00d002e17a436585ed0d8a4c8442c8811107e5d8c030948b10f2114c05f82f5264a0c5c48986e30ef65d5c2c78101063a09e40f880d1035a0b2c15c81d481a34adc22b84530aae071cc19818703a6160426780131dda034408d81ef0352242c889916327825dca08dc475023506a640182330f921fac50e8a1b13f64ae40d48a17192107c60d79729056e0756b9281e2817f1b14006976308ae114c00b85e90d9617b4219932110b2201c3ed948b017e1fa418693750ede519c12c8c430f4a07c40a18431065a1d844018b87059e496c8818b7c817f07e400686c5002e16842cf976308a64c8442c814307ba04e422b85e90d9617b42198811107e201c3ed80610302522c43c80bf03e206b40dc975703c60cb45ce8053019a15d410e8761057a0a1411c81f724ee478494f921b23aa075495141f790062e740fb823311060a3c6b08d57192e2acc6a741d581e2169a05fc14307ba17a42f68013017e10c41968803170e0b3c92d87e5251502fe0a183dd0bd217b4219855703020a84bab80bf1dda03440ea80cd03a608742b781c7080a0aec14282391e8a07dc8ea91132ba247820fbc80304661f2414782f3127e24f44fd92b90e5e31120eac0d11a220a840a183cf03c607b40d7890b121a244419682d527824ebc4a586e903aa5dcc19d916283ab431c878830921fd04ae20b8c34824736246c140d1a436484429590ea8027004c45688a91a29004e7808d16801b005c0c086550d8a005c03080d1002e1b14006801300c3629c73e40138bd217b4095864f112620540c086e302020d4c9588317063a1efc03d82790496083408981e2801b005c0c08655001a005c36298a72aae39f4030400d802e17a42f686c5314e39f4006845311321e3411b400d802e1b14c538e7d0bd217bc2f685c9291613a431d81230f1a1e4c44c944b08ae050c1ee80130a421fa4a2085550f7e02fc2c78431038e0cb40e98ccb173a0f3c5c3800d250e4a0c688898080271b14c53801702860f74091878d1132115c21985e90f26512c73e85ed0b92522c274863b04a206bc0e9832d03ee0f3c3b0832f19961b8c2d28085061a095c762830705421ef45ce82291a2207bc48693af0026075401c9112802708cc009833b218e0b94878433b8a5602bc046915a80272bf487f801324cd0c1e5c382cf168e1f2c5f842cf846612c4879852b24a9094636298a7002e39f40fc80a503c50756776921b24ee4a7c8ea929b1a2213b44a34123802e1b14c538e7d0bd217b40ea87990c9e512c0a1813907ba0b3c0cb8123046f07a412586e283ab1b1400b8893102207540a1838a841b154c3d0820d15c50756362889908ae094421988931022005c2f6948b0bde0964a2985e9314e39f45ff85c909d221e431d8143027202fc16781870ce2074c0cd832d079e2e7409185210aa6155400685011872163c0f78ccb1a3624345c386eb275e44141f994f082471b14a4580170bda17bc12c945308ae09441968b9d017e17a4c5384e90c7607540918ccb0dc616940428307046e2e1c916925d24fa12c49058b5122090c1e16d8c3909490b3e00b82510bd2071a12cd7ed0edd094600b85e90d8a17b409c81af1ce207e4125c0fb014a037c289855283f3005c36285e90dc507562c786b281a3555c030c1ad03c5009e0b3870a802f1b14a45801700c2009cbb181d904a1009e03086c5002e009c16780d108a61a6c69e40d18d8a009c0308017059e522c0be95ff005603443f481d481a31b140138017059e114cc5380610dba555c1aa81cf171a2bc458680d131d659520eac30d03aa032a068c6c5002e009caab948b09d205f416795ff0062629c12c8d3b01a1046e905847b24f9034603080332e9e))) (q (ReplayFast.packedGroup 6 0x12d4541412b817a1a6c34e812a85b3002c16b90a31e223a5c2528f7a85af1bcc37a8dbf17a104ae00584a70f3e1bcc3c786f5173a1dbc52b8a7f05b20e142358b53115611f480c8dd2817b1a6c34e86910cfa06fc0dd81b50de61be437286a102560b5c9ef80bd2b4e0c4444081dd0915104e2e78566862320741b986e50d420c44b6583558de61bd43b783548623120c0f040bd903a1bcc37c93df06e603f409586f5017a0c4456f876f00825b2c1aad6910be21b2a191c00b007e0054a5b42d7973a0b5cad3881d0dea1bcc3b78b9d16320dcc53f8385091a2ec437c844f30020c8c83a835485af1e7c3c780bd01860b5c56f827b008104ae4a48b371762207437986f908264f7c1b98539254a04ac9a89057177221ac8144539903a1bcc37c93df06e6002c37a82a1017a2b7cc5c96cb2d5a11d4b34853888272cdc00588110f2e1bcc37a8b9d0ede29fc235841304f62c6405e8adf2a522f6a209c413287d1f9e37987e715052f7e2a7800b094e1bcc37a94550fce417c0918d8088eb11bc23a8f8a8a733e3c00a853897b722544164bd18de61bd46e140a78f3a1e7c5a181db014d2e7637986f50ede29fc63147b788221eda20dc41b15d12b162e58ac48fcf002c7df870120bd1b4e369826f04c63f82369d04504c23ffa152c00b20a639e43698f6282172074379836d173a322c991810b054a1f9c1f9454580161bcc2a24bbf9ad22efc6c74bbda7da41fa155c2dd00161bcc1554a578016129c408881b102e1bcc405827b06be295a085c00b0de639e47df810b20bd2eee00a8f8701da39925c4d55321592c6600584a70f1e1be413d916a960f00547cf80f51f0d2ba600586f315d22c1c25a8b18970f2e1c00544018f3e2074200932302562e6c5d44417801600fc46394b7275e3e7c7a797871cc904ae09584172a7e2e225d4c00b094e3e3ca2a8e792f5e3d8a411c6bf1cf914e67df88231fc9104e40e83730f3e1bcc3c782d7082e04ac5c48539082611c45d44bb98016415c77a924b1ec52e765ce938304ca3eea5cdcf3f17352e865d0903b1f452ec600584f509ee426a4a4cf072dbd0d56005803f06aa2524b608f07276d2ea600584a72b490aae7bf8f8f1cca0aac7d74ba5990e25649e54ba182ee05d47c54b9da706400a5cdcfa302d63c625ccc04f009a3c8258dc2cd04b11cae3958b1a8ee701ec3b94b93814e2d0a49fc93f19c92e3e0b9816902ee46ba5c6c051009a468a5c3c4ed09ee42322aac5551b2d2dfe43583c8944f068451348479b1e25746c843e587c2113c1f24843908e210a5bec5412f112956bf18d6118960edc64b482d94aa2574416432386462f424a4cea71f0d0c1e12f82e5060e0904496894896ef22a4451858096a30e14a90895d0f492d362b1953496931cf49fc453b8a766072218c26b08612d1e24a84ed2e461362591cb03294d2416615890517cd210e4218cba8e2b05fc99a42cb85961c52586c2bf05a61e8a581c807101a18ca3afcc0f1a7e0bec6fc424b809a092a397c15f089e07a238ac75f0e5e05ac8b2430d8e2a1cf418648df854e0862430c27b07c119960ba8664887b237c670422f84fa08ba21cc43908791e964308dd28647308c5ed8c1716fe0c8c3d24afd89f61922578c0851bed010e3df80428c07180cc554aef842a1ecc1594ae1851a21dcc2f4acf8aca354a566cbbb27b91ce639c94d694cb1d2c5324a17864a285a563cac70d4e1a946cd4ac79b421aa46ee4ac1b29e31f2559ce5516452a264298bd8950b5d7c45488ad1a852996a2089808f9f363c4518d9289a7134c66f43ef87de0c62364c8a3198510ee21d87cf0d91296e4518e0293f71f144fd4a419a4e290469c4a1d914a34b239cc4330e71286e4578bca942f0a34b9b4a11915e31fa505d7070b491e4e3f8879293f7212c3528a1093df1bac6db483b9be220ec6da49b7aa1a16424d4c90b04a52606606981692f3228c28c496b9856308c4518c2692b34eb4289443f83d2287c0f3443d887e10f464144398872320a118c59f0461251e4558e048f271ffc3fc88010f2619aa4a2cc2f003231f249fcdd70032329a49ec7511ac1244e43b8325106e4b6a482cbdf0032309a479cc9f1b5d237e6d88d990156328246ac8af1a0922feccb8df0917b22bc661489991523252447c67d0dc121664518df0905b2c24416483d8e96532c709482d969a3572402c89f2a3d200e6d588a31b5d1fae4518d0481831efc06047e99b5a22a46d847df9c0222a470247a18f761e822d7c6ef0b5e4f123e8c5070f9b1e4c33647cb8a0e4ce49e847b9906225e23d0c4c50f411e961db8a9c8f4320e4bd947998eae41b23c9c87718cd1dee53c847905dd1c0e40887028eef112c195441d888a10745114761813a03e406f475586564d9c1f043ab81ce0eaa3a9c797062a1632250c4e72606128219ace6906691ad635a99468e5f0b2c3af91788e3f080c5304715ae2a39822a7c00b094e153a385cb9d1a9630041c247039016207440d8e108d9b5d9408d8ad28d67021c35946b781da09ac35b46cb98da319462d86af189d1ade15488d50c3d1ace56d959886530ca41b742c39d8e0b0c01691d08d57071473e84e88d274f0ca9a41158f7a0452332c16b0cc91a1e137975c8ccb05dc8d445e982ce07aa2f3c8130be90a663df8c3926d2154c14c82951d65) (q (ReplayFast.packedGroup 6 0xd0e427834286ab22a444f8e048687134c4eb43239152331218ad49d1c310c46652851519c50b761c283b90a1d0b5e2238c86855761241c242a99b2a164c6d842a59c5e608c6ed425587ce2562128c2830d6508d63669788844720d42a440498d3201220fbc8411085067e04d853a832320341a14135871a140a097c5372ff504ae41982508247143424f40bd8fb22cf2002c04f0009016601c89a480af097c67d40498f762cca00bc815002d0096133812e803720cc6e04015879e22ea005c8110f2e206c37a80150092002c36d866911263924111801b046a012400a800b0f2e01dc02c879d00a61b6c2c685a480371e5c02c879d00a6163440d88110cd21dcc02a8f491daa426457b90b68017048c40b801b0e061dcc02c805700aa002c25388110f2e04ac05e8d2b210e009416b8fd10b9654bc5a2402589620094005803f215a3d245629098824735643b9805900ae015400d86f521663fe484889ad0e55012600a801b0016129c2a58055004a1dcc02c8057009200fc18881350246137c29290871f3e3cec0b38e0a826b014c02c85870036002c253854b0ee6428c76a85251e6a2b92095c01b102e1c0c0c84015997a067c12a80150036002c253878f0dea1bdc09592a909ca04ac00584a700361e3c954879710221b6c44982230dea04d432681f7046b257453241f78f2e204444982230f3a206c00d8673155242da09ac7971022224c111801b0016129c40d88c50ba204d40c086550c724be45a141358de61bd40fb8f1082571e5c40886db1126088c3ce881b0036002c37986f7101604ac32694cf021614ac11a8b410ea604e409a42358de61bd40fb8e968257002c379812a833f1e5c12a801510221b6c44982350445005612a801b0016129c37a86f70a960c4465e801509ce4acc15584e50c9a067c1548fae833f006c00584a70a96155c154800b094e5b1c8518f490a4a61ea00accbd0622006c00584a70a9600547d78f9f0a4a048e37a86f3024636043828d86802b006c3718015197a0c4400d800b094e152c12a881b0de61bd437b880b062a172432694cf033e0b7426f85250372428c152905285bb002c25396c70036152c31d88110dea042c111942f001a359c16e8d791b0e15946b94315997a0954188801b0016129c2a5819f0552428c2928bbf0216088c35e800c85bb002c37986f50a4a0b746c08d87135e1c144c395c72131067e00d819e8623006c37182350d8a088a16ec5250b390b6e1de81ec8557006c3ce881b0dea1bdc9a292c109d50aa637986f513020b5c4a686850d0235da12ac01b04aa4b7c11142a59106260212ac6f50de61dbc40b801b0e06002c11a88c50b9607dc85642358dea1bcc3b7801b03ee42ca0c8c05500b21dcc6ac8ae918e21bcc0c880bc8037006c02c80551022206c34e869b046a19a4724841a846b1a6c34e801b0ee6016402a86f30dae356405e8ae918e206467e8894d166902f66ac877300b2015437986f5163e2cc459f870518e1029e0808afa8037095422e801b014e08d4a62879710221b6444982230dba1e743cf86f50df21a440dd81b1017a2e84b3486d3054a0aa418a819117265a52154cb87177a0c8a152c6f30dea07dc7d740bda98a1e5c4088893044605fc13f8e550179095600d879710221b64449882c846b006c053879710221b6444982230dba002c01f84a70f3e1bcc3c786f50ede06ec5dd81bd05b620b422e84912d86322c5a987e712ba3f644c090ad1d2e13dc0ba82a914d252da05ed7d91355029e00d86dd0f2e204436c88930446257437a86f30ede3a0400588c513022e2200dc0a7017a006a0fbc95d1301042e4ae87ce817b1e5c2a7881125a6088c00586f30d3604aa053c1bb003606fc408879725a6088c40e86f30df2029c9ef8373017a5b2c4ae8ac0817b006c78580a7803606fc408879725a61bcc37a876f14fe20b4246869b166e113c5a8401b8d361a745d8800b0de61bd405e801b037a06c408581f7197a0c440538f9f1cca0aac7a78faf0a4e3744047812305425422053ccbd014d07de085801b036206f405e869b1762002c65e81f7174208d415093ed0da609547cf8e651f0603bc293874884ab02f400d81bd0362042c65e81f7014f00540534235903a37441b68400814f2e845d886e5014e33fc5d4825508ea1b4c5cc841683ef5b0c0bf935105ba04dc9d48aec8217006c0de8b37036202f434d869d0de60d5422e8cbd08e2042c7328f8f1e9e33247c386b71f15042e5d0879f0f1e0b6c5838bb103ea24349d782a5021650dc7628417009e39b47ee861f1ead042e5d0878f0f3e0b6c5838bb10016129c37986f50df2202c991823503ee0fcc2358417130217c4085840f14b111c665e86f32d86322c7ec845d160e1b942468a7f08d60e4c411446b97621bcc5cd83f3082e25345974355803606f405e869b0d3a32f41aa96c317390d563c7879f05b6002c25386f30dea322c5a98bdf08e2151438582a91d2d0c4600588110f2e1bcc2418895044604ae4ae8a83118a12d43e7401b817a04ac00d81c082571a6c34e869110221e5c0958deb06221204215842d090a225437282230d4232f4b48835512ba2862188c6e505b31b14416412b836e02f434d869d0de61be4095842b085a08d400584a710221e5c37986f5173a1dbc23f8a7f16a6225416c88470446) (ReplayFast.packedGroup 6 0x3434ac1a70dc119a608385d10259157e0d386de8467157c119462580aa508230ad38b0f1515562aa869b067105260a486c50d2e35cc00682d68027004c96f41499a1a05246ba43e383361a521c3c3e319120e1a11fc2e5047e17e671493488be32174ace459d8f8e28322aad36d0842066435544e9901220642fc44e7884a25aa237d8cb0d9e139a212c95d084910e63cd87950d3a4aa4b2c86c3289d0e1e21c838707c5110629f853709a510d60b5810714421734ab843af8dae069a1c4c80f074d0e1e5f0843517d10dbea428cd7082a30da0d3c1851b8a004e36286910d3a0b5c00983871a8a37fc657948b0dca304c3128dfb034e0dbc677438780261a7416b869115090bee50787e50b39004e009869d05ae1b14a45869b0d3a0e1c181841705f6235445e8875015610d46c98c273036388c28287ab12ad0bee6538ce5086a0bea1c3c30312790dbe1d0835588de594a17dc8751ada329c6038ce51b9a14143d582fb12ad004e34e82d70d36004c1c283030c3d004e34e82d70d360c0c00986c505ae0dbc456850510ea30fc2d58387191e1f2441787a90fea0a3c44c832701560d546aa438787122f8a1b7c01306de522c1c3438997ae02ac5fa43878a0a22b441785ab0f5221d452087f511522fd464a8d550f920a3c193885320550d563768386860706641b842d78d8a114ccb786e5322a65dc18141858d220c8c0c28e071bfe1a4452d4185905a0b5c34d8323030a374c2d5869d1b1e14141aa8d011c5a19f4227838912da616c63c8403030e0e1441b83250cd62104c1d43898d360c8c0c28dd306aa340434e8d8f1c5a37b43528b7b109623045298c5718450b5e34d8323030a0d5420b4185905a061434e82d70d7e1cbc0af86310b061b9216bc3af06aa0c8c34d869d118a042c4bc89fb10b106862068388830b0d54191869d0aaa19f434e869b06460d541d78ba505ae24fc28287ab120a061436485ab0d7e2134c7288f30fd60a3c9e48945015620dc4248e2309c24d8ca8090db04ee055c559418586460ebc364867d0d3a1a6c1918355075e0b5c0c28ba5127e16ac35f884d31ca23cc0a586e503420f5c72a930f2c320a0413c95010e3a303454192750d950b5e2aa8441120a20ec16b89fa888335b46538c071b6a339442685ad0d4a50e49688c56875f0d54191869b0d3a342422084e9089e365c6ed86bf0e5e28a40af885f30b60274406881f0b7e18c41d781871c5e5e241868201300a6032274cc2b19663204192869b1bb620dc6fa828f0f921a746cb87ab0a0a16ac5ba8b7108ba1a44a118e2f054a2114b0e8fa103de242c48788f709d23dcc0c4818b324113a6422883706ee16ac33e8187036e06c40da97eb18a63c1474489c114620ec409496db01d6185443787632eb9110634d858086ab10f4416432386aa0c8c348895d1c010d56191869106a910f634d81c086471a4434d869d0cfa0c8c21e84e912ba508c4168d910f6a14146ea8d030be237bca7384408be3113c4b6985b183e31ea220c45d1b221ed46ea882f0b562d745b08d031966110463d863d108a0c942079851110a06240c58a4332424f12274c89f105a10f4191869128461a6c34e867d0f5222a46598d950883113c22085051bb216ac4178bd5003e53443508187148607940f386e530b631fc0d48d071be605542bd85831caa0c94c23847304e650a4712444198fe103c683443d86464db44164339833213a4210844b259e1ddcc5e4323905a1a6c19181c116a10c8e34d86910d3a19f419c94230db2227c53381c129ba10f4334910706461ea42c9828f105e0c9c05584410de660943db81870312062c5e585f10dca10acbf28b41261e472416a45f196da2d7c41785ab0d421afc50a93f1147637cc4ea8ca310a61f2c2d785f08db3070436186e50db2042ca6e46d9913e14143d491070cd21b6419186f38156362c63f46d98f5210ac0d083d709161244219832305ea10ac147882f064e02ac50787b71c4a2f2c3ec8aeb045a63ca334c66918510ce634d889f1709070643e819908424d8422592cf0916123440a881f0672220427581c08da722a46dd46b7915634b21b7c8ad174d068640a842b07ae583498786b706dd06760ce81a08b831f64a48963109c2528c2e08ae68d9b427c56646cb8a0a12d435786b317a510066cb84011b211ade09e82791ca90c0e229843f0c7219bc1818c40834f371436284570c6e0dc4bb181a70c7265dc0b088e886230c441c246b38d4265a2339c8af1ad519c650e83848cd330245f480ab17c118e604e866e8c4b304c6ff82fb1a89187e45584d48c2325743ef45f18de262b22cec6ed051e4b72005c00b16190e6e005839a8b2f002c765451f8016147a2c6c00b0b2d161e0058b6e8a9f002cafa42d180160b4215dc00b05750eb600583ac8a97002c7474549801637822a2c00b18150ad600582b48a77002cac143e980160fa229cc00b0c21145600586708a1f002c8db450d80165c92281c00b0c4913ae00596e289cb002cb2b44df801623ea269c00b0f450f66005882087af0f5c1ec8e5489630a3ca24401980320e12252c49509b1127e412882f1bb111d64568c4c88e361c42cd446b93d65f1a20dc17b15b5105e3d28384880322a46ca43f3ac9e289a1e7ccb91c0500667008cad003233b21c6ccb71c4d0db66a288af1c05)))) (q (q (ReplayFast.packedGroup 6 0x21d406b418581de00e44d888d90b3602bc2ae8559141a246414588b680a71bec6288c5f0a0a19fc63785ab06761a84029882701ba18eccb440d78aba06341468a0c80a7314419d86a118be16ac37d8c6f0f6219fc25a8505152a2a64375887503f626ec4eb85090ba61e94c058125021218ec27f818730f223ac47888f51246273c151852f133a27a49bf826918f6561432480d70c06125c0fe88b1042e022c0c2855f0542014a151c58f18be314425a86fb18de16ac33f81fb1376174c31d93bd067507ee62f87b10cfe12d428293eb133e4dfc297950b04d203bc3ef8091054655f40fd47df98be265463d47a58b5619fc25a850902e2174a19dc7b118be19fc25a8505152a2a6450a86af28da62ec4eb89d504d213fc4cf89b90a5e542c28480ef02e2231c03a891f141207ec4ca939f06762f743b541fb83f60a8c10b479d8cfe1b84371863b0b1e0ee23cbc5ab051a0c944fe83f512e225cc9f588c1256a1744335477b906220943cb80110709031606280768e5b04fc0e2470b8d7e1892124c2251ae249ac12497c28dcb16a4376884f14491b563ec97b68ce720cca2185d28c5f1aec317430b8dd612d46e3897c85af0c2c4e341498292342c3398d6882931b546b782d732de052216bcd690daa35bc300800d1b8a0b5a36acd69114635aa369d96f001a069a318c6c50c4913866de86d31b71115622a939482b3138435d869702b218c2355c6bf089e057c39786e301f6230a34bc6bb05b9054e0b38da502a50b7627082dc8d2b05f42c84299881a1072014c02905310ebe01483ae8abf00a42af462580521a520cec02903390c8e014832287af00a41eb4185805206120d3c029034d0fce01483f2814f00a405345fb805226da2e2c029325515f6014857c890f00a424340bd805202f21b2c02906c9170e0148e548b8300a458745bf80523fda060c029018116460148ab685d300a4174451b8052170a28bc02920950a76014829c809300a402444df80522cb226ac029164d10ee014851a881300a458e43db80522c2a1d0c02916090dce0148b00869300a457d432d8052171218ec0290b210c6e0149542863300a457c4221805216fa065c02915d502ae0148ae6811300a4571407b80520c6a03cc029260d00de014803680ef00a40444055971e1994902402980aa00a44438a6b16b501564ae802880a7032c0e1402988120c0c014887b00a6101402a8dc500f201dc0148053080a01546e2807910f601ec59f8a9f156a2a341d98a7914ed01ee014805300aa3714456807990f62b745688ad515562a6c543834914e10156202842f1b8a21ec03c805500ef2d2c5ad8aa5157a0e8453e405590f622b459f8a9f156a298c9ff8971128210ec53b40538052014c6e2807700aa01e656a8aab1536004456580ab15b101de0298dc516b62a9455e8011162202ac5b340559b8a21ec4568b3f153e29dc55a840b0ef5014e6e2802900f201ec1ed887b00ee014c02a807b0d8a078c18e8187065a21fc5688ad514e22a6c742991c80534fdc43d837300ee01ec3ba85a504420c64229869d00f200a403d80c9085a072c2458dc507c2532c1b1814309961cb2110c37300ee169436282210d3a1b8403d86972f3210ac229848c881329ac5b143b98f621e721b9c3b916b60dcc4ae8b62877329ac1b9c37307720e14204845315a910264558b5a87730ee422985fb15b10ee645788a908a62b72009c45900250dce9b980790d8a1b8c372869b0ca90dae4ae8802866f200c6d942ddaa024d8c13b885b0fb2624c3288ab282b354049b182770c4a056472a85c0819703fc065405b89fe48aa00bd3f7002e016c5b292a709aa005c02d8b65254e1aac20b40178daa522c5b2805b27ee005c66892a719262fcc6ae86d51aa650f41c28d37104a0b7419b870b06d62e8c208886914f10cde1938877066e64742d681870a2e350216ecc93188e0b743f5436b95aa2cb200bc05b27ee2d9436a85570d56308c68087df070a0ee41b58017178a2e0420482ef04590dae1dc87a514f208b6a458e1e802f016c1c28b651a02155c3ef832716b64a9c9ce8c230fb621e43fa8e1f10aa08b434d8143085e2cb40e2836b09be0dcc0cb95b1002e51e23faca3f107a531a355c6d100b7016c456943d001a016c36a88af16ce1a5202dd3f700b61aaa3f5c40f14f11f9e6808c79081a2f123efcdab254e32fa3e7c83731611e9663c84071ab90dbe640836f1a12101c6b247a38e1e0f623cfc79718f91e762d5850528f91e5e4a187970f3a65bc630479d8f2e180454886c50d2a00341c24299885a0324a49813f02720a623cbc95d18fd16d63188b030b6a6574a3b478f8f6a33321aec71106ba165c2878cf08f170d9cb2844eb822205848e684ea8bcf201c2f345238a4604b23b9c3632ca11d8e027945c8ea757cca9a4749ab920ea2395c7f70d611c761bf870582ce54e2381c17509fe4eda275c61909d51a4e07286930a391be62da94a8813b0274aca46f789325eaa37ac57128fd193e01a870c89831484bd7419d833a109c0cc95ee84571174a86419d884e032414b954b084e08ac9a180c90d3a193c0e384c103390a6634f8aeb05311bce443882c8dbf1a14a6846d9942a27544dc98bb068e14222c2c7b50b0a2212367c5cd0c891b2e02580eb00724eda364c46705ce2f02355d43d0d82) (q (ReplayFast.packedGroup 6 0x551422a8c9c821b1a046cb40918036336c03f80d700a620d404889b9148607fc0868d9683ff1ebc6cb4091906a365c3d780910e0e27a4521810d910a10546798d188123365c3d785ab106a17642e986eb068e0cfc4428a43021a2aba00dc0d700a620d432b801b0dfe07fc51e80911ade365c6be840f110902460ff8a3d136a266c06b801b0e02014c10986ff007a0c9403f82a1106a1bec28282171bb616ac33f950b0a121e942e9852f01de0d1c27f8b75118e4ebcb6780af012261420ffc0d700361c0402982110dfe00f403f82a10df627440ff8505048a2c5c1488ddb0d06103c10b87b9287229140c4818b0b620b5a148c245162e014c06b807f003607fc96a870104221bfc01e8325054220d437d86eb10ea0a8c148897f0b6216cc33086591bb61414192840f042e0fd4522829305af267c45a852f0a6a235c07780ae85232c5c28289d10ff6376c34182170cd629140c4818b133e14bc29a84fd01de0a44b6742a3848a2c5c02980d700fe006c0ff850513a21c0410886ff007a0c9415088350df61bac43a85ad1bb625fc34182170c1a19ac52289170312062c4cf88b50a5e14d446b80ef2d9d091602980d700fe006c0ff850513a21c0410886ff007a0c9415088350df61bac43a85ab0cfe2854c05897f0312062c122860d0c0e245c1dc85d3137626e44cf8a432a16085c07796cf16ea62b2122c05301ae01fc00d81ff13a2602c0c58189064a20d437588750b5625fc50a867f0a0a1c0410886ff007a0a8437d82450772174c27e89bb1372267c521950b042e03bcb678b750523235c4bd88b5122e156439384da848b014c06b832500361bfc38081ff13a2285441a86eb10ea16ac4bf867f0a0a1bec43182450a5e267c52282171c5d091631d86b283ff0c9441a86eb10ea35bc2d5897f0e021bfc32b8d971afa103c4428a431372174c086c8631b29006e00d828f17fa07fc4e8801b05220a4c3c4877d00a60c9403f82a101ae20d437d8245162e2c4c6ed8683081e085c5228a4327d625443838351069612ac0b7828b021a0424335428b916e5b52122c6eb10ea16ac25a867f14ea4dfc1b498bb12fe19cc4fa860710c626844de852f0f4a03bc16b8afc8037014c37d801b0b5605241228a3d0515091600d85ab02921ec42828b13162e16cc2d88053064a035c41a86eb10ea4b545068ddb0d06103c550888507ea290c0c5895115160d44137816f025a23ac49488b1119e1c941bc82ed0489006e0298325106a1bac43a81ff003625fa0ffc0530df627b451e81ff26fe0a2e6ed82178d06103c2c241ff9ade365c0fdc325081e505a00dc05301ae07ec41f80d70dd621d428287b1141a1c8c0ff8ddb096a19fc9bf83693176006c4fa84ff0c0e268429780ef0fba157423841ff8f6221d43758505141a1f0402989d1064a035c3a588350df61a0c20785850cd62aec5228a430312062c9f5895126fe1c1c1a8834b162e373c255816f025a1d0c475823903fe22c20fdc325106a195c6b78d970f5e35f420788851486254414540dd8546233a03fc0d700a620d437d86eb10ea037403f85ab03f62bd45798bad19b61ecc10a8325081a0a3410b8339284a0ab4159826d024e07f4058812911ae0d444fe892d12a6253c0c493eb25aa25fc383960f095a22d4467838305c60a8a19cc40d064a08542d58835126e254429e828b869621946ca4127851a103419282150f6616ac41a88cb1176235c4948223024e0a2c1598937126a27a44a8853d25aa0d2c1fa960f10ca062c1be806107d60a8c38388d1095a22c2151c72904890a2e0fe80b084470a342068325042a1ecc41a89fd16ae062c05842178eba36520fec40d011e142c3cb41fb8df6037403f85ab01ae014c41a84b50cfe07ec10a8bcf0d8e0da4c5d801b13ea00e405689bd0f4a29246848b75064a088c4f986071d5d07ee06b8bcb0eae2f1a06ec1fb01ba1084029883503fa2ecc5e682170db21a8419c42178cfe1ec4442878f148a290c0c3899f137204aa0fec1fb01ba1084029821703fa376a10bc2150cfe1b1c53a89f5030e26844de812a83fb014c0fd80d7179e37643ab8dd483f7035c6ca87571b21037602980dd176634cc6ed86832986291449c97471811037606b86fb1b1a035c02980dd14da29bc5e6818d8cfe12d43d88505106a1054442878f148a290c9f5899f13724dfc29a97e10f4a084c04784fd01de4f5206ec053179e1b1c4fb893b2e8e30aa06bc0dd01ae36544548d9681bb063433f8053106a141406e858f0b56209c31d93bd0d5d063606b8b851bb5035e6ea80d71b2106169d194c281af014c99989f5137a14240938a7b13da2744c05808f096a19fc2d588350f4a27a452186af104e141406e84fb01de00e43d886eb10ea06340fd94c316ea06149cf890901ad07ee99989f5137a29ec4f689d1301619fc2d588350f4a209c28280dd09f603bc01c96cf11ae2d84465418d80a64ccc4fa89bd0a12049c53d89ed13a2602c04784b50cfe16ac35788270a0a20d406e84fb01de00e43d886eb10ea017c0c2890903f65b3c46b88dd1366166c2ae8559031a283448c8291116907ee43a86eb0b56141425a87b114f61abc02988350cfe037499989ed13ea209c27d89bd13a2602c0478509024e017c0c2890913d2290c07794c301ae13ec717863d08e1035e4e8980b0a0a) (ReplayFast.packedGroup 6 0x98413782671fc641747de839d07461e8a095cf8d0b9205f409386ef0dd607ec81381fd04b601cc13584bb200a26142c8890d025507f630c81fb0bb616e4409881f101a3e342e481291de600ec0be81270dde1bac0fe84bb130a263447a97412b663d8400481cd118e039475c41fd86ee1bc427a84f909da414482e904d063a1284bd590050e7a3ae47f1873105ca2edc7b041fb83ee3e342e481291de605f41bb86f10dde1bb43758393072e411c7f181fb048624ac49688ed130a238cba095b309763d84007806d039a5ccc75c41fb824e1bbc375825b00e6097c13184bb200a41744c28591164a2434828845d29a507de2e481291de60ddc09386f10dde1bb4375833d06520e5c7f1813311d623c44948989048601cc25d419d86ee390c37886ed0bd6177429d902704de06561218fe3073a0e8c1ec418daaf23d820c2c6ef0dda1804310904d09e61362094c129030a3e32094c129204e05f4721825b04d609841378267200a3f8c82e8fbd0b220e741d1818d06ba165c828904900ee008c30c80fd1d721d1c73b842320990616094902706ee049c72186f10dde1bb43758185264617242f785df0bda0e6c824904708c606347f18243125624a44c2890b097601b40f5418d873a0e8c1f441858252409c1bb81270de21bb419e81851252090c7f1839f208e118c1e28963121e07ba0c2c12918ea0cf4813817d06ee049c4af890b078a11dc80282790b2204aea2b9050825305f4721838f0732057c1f481430ca9049e72186f10dda01bc7c6816d02ea05cc0b38ef320aa409c794812706ee0e3c1cb839907d23f8cab180ee824f3e340b38f2902da3bcc0888173204e05d482a807102c6390c37786ed0dd639f4275965d0c0217242f6904d2f2e4122086c5630ea503be37886eb067a0d8c10d8fbc81af0cf41e340918f8a1f1c6d94053b2de0034029407fa622515a03ed52b04350186065849080a71b1436986e080870ff41f9401b9612014c0219357003601fc4168061220e3422030c19d00c238bc5e58c290d021064a61972719d5018603e8c15050e1e54a378a970eae1e9c375879913da27dc030893b042a1e9c17c8aff055e106419b80a90d3a60a203fc05300864d5c2d5801b0df61bac43a8d031c5a0e146af8c25033a1ebc3408bc70512530c5228a4313f2268c6d68cc10872305203ec5ab0dd621d43ab807d0fde27b4454906d179901f65c88cc70d020612029c0530086070461b4043808603ba030c8750a0e1672021c07d00864d5c2d586fb18de1bac43a832500fe2f1c6ad8b610f6610341468e2d0d0222140c28b2b153a1edc0fd8a45148612cc137897f12722544432837d055a01841a8407f8086006c34e87a7064a0f9c37d935718de292403f8bcd0d02221451e89d125aa035c0c38091176a04341ef8b82821b0f9c219985b16f10246c5483cb175d01fe34e87a7064a0f9c2d585210dd621d4146809113a24b544bf960f07ea10cc0c3807f024e37d4086865f1b9630aa093d85b0b0104369e883cb1b6501fe3d38681110a01fc522893919d62a0206ec15f0bfd024614682150f4e0c944f68935129e505c5b9906d055a0d445ba87590eb604a4093407d80864d5c00d807d01220c0450d409180364d5c021807d1422006c9ab804300fa286c00d9357008601f4ba48465152501f637d8c6f0a4231ec5e38d5b16c22d743d9807d28160e1203ec07d07d60a3420383250b561bac43a82fd05fe02444f98ca9096612b44a9894f024e24e496a897f02522bbc9ff83f5044607f40c488d7125a037445a409185fe0bf403e87b308c20f04b07812712e212ccbe840438086006c9ab86fb18de02443d786810816221451e92d513a2290c4dc80c90f7e1a74b98810d024a070c0c380d7306a0c9462a410d8d0216ac2ea85d90c76129c37085530d42140495740919c5a1e9c64083e7008611741b7801b26ae1bac192845d0b565cc46d985070f8e30ac9e6828f086e18544894043812238b46b287a7085a30ac1478c81064a006c06493570b561bec37597313086524c6d98187032a4c8c2838667028a25c44eb808707ee19b402184330d4227c2048c09101df28e463d4091a6ae1ebc192840f0df631bc3408885147a4b5406b8187148a006c048842d3085035ec2c801e81231ebc3758bf90cce5cc4692407f8f4e22145218951148a24e49f58325042a0a340c28a9d0f6e1e6451b82ad06a21d643ad837d00c1014e63d84751901006e029801b19ce01fc6798ab880a7014c41a80910cfe16ac25a80d700fe043407785d310ce38bc0298835012219fc06b807f021a03bc5b582a116da06346798d6281df109c14b867f096a1ec428285ab05421d2c41a86eb10ea26ec4da93eb133e50d44e8937f2a1614bc3c6980b041e084c054808f01de061c16a80af28d257bc46b8321102a0cc44c9897f262e1d0c0fb812b0e9a2144660412b8f62141433f84b50a5e13f471399290ed50436048801b1a1204344dd93eb133e64a4681410d8122014c2d5867f00fe006c68481ff3016061c06b8abf05422b0c0c68cd7085a12d441a86fb0bb204ac4ce899f13d22914086937e825719fc09541ff896a20d437d89d713aa23049f589b9148e4dfc2ec810d868e1612048c01b00fe035c0298cdb021a024438086fd1b2e043441a8cf31a3210544428a4312a2))) (q (ReplayFast.packedGroup 6 0x7dc07c42118de21bbc0b08105041722c416f41f79f1a02e48139051004a049c37886ef02fa07dc82e828108da0c6c75c80fd009639dc01c808d0416058473e81051de60a2c2e4865484171bbc300861d0c42416c826820b2be25e0a0fbc17d01e6009409386f10dde09bc27e82111f7a09e403b802301fa3ae473b804b0072575c04681f7116204140b0421184de009401e81f719ea39f47b08ef3031b116c10a4129807a1bb4375818503ee19ec4cb40b984fe02e402040f983b6157a05cd051024e03e407e8f8d1d7239dc094905509f602e4365412982f6009472181291de617b427541298072023402581270de21bbc376838b20b607447b0810907e20a2c08ed04d0b92596a05cc07301fa39dc07c8eb9011a3e34070827f02f6414401280b91de608cc82d83e1067a0744b2a8f608173009472186ef0dda39f430080b502960d5c272904d09b257c4b0140b5a646172474d4025824e00947f180b502f60e4c823811d209202e412d825f200a0c6c07c80fd1f1a3ae473b82eb18d502e60c68ef3007602d40128fe3009e04a482a8377024e1bc43768243126202e413d8213200a088c82884fb04222322111c1010081084e05a80b904f60ddc37886ed004a3f8c121892912160634779803b0726411c027812920aa049c8e3905100823e3407f846713fe39da05cc3770de21bb40128fe3048624ac48f811d209202d40bd812920aa1bac7de82b90542084c27d84ff20a2417418e8283200a02e41538e76842f247c9d786eb16fa5e2473b85210ad1084e1bb86f10dda00947f182430dd602d40c68933141224c4779803b023a41240bd804f0252415409388c901c216fc82e88670ed1063608e9049016a0e641c780251fc60ddc72186f10dda1bac088850f264655b419e8fbd04ba559208ec0b50726411c0bd80251fc604a482a83770de21bbc37686eb09ee06347798111023a0974131825f1f7a4174802956d0b9212ec4c58931048e0bac2368eb8831b04a482a84f7016a0e4c82380251fc60ddc09386f10dda173c0ce898b131a24c447a824705d63ae40e6818c816b00947f1812920aa0ddc37886ed204e0984121892b130a084c77980b5209213dc0ce40b5a04e00947f1826106ee1bc437682431256247c1098ef3042a3ef4194812920aa24cc50481fb20ba23b49d781270fe61c4438682a1006a132cb9c85c90a4203240968e77001e02d210ac6f10dd60d1410d42138252415481383770de21bb40128fe304c2090c4998a0903f64174494890b1c8605e408e904903fa4c8c2f185f30736411c7c6812708c64f6c0fa900501c207fe140831a83fb31d41ae827d0e225e7208ec3770de21bb40128fe3048624ac4c28929009e04a482a81270dde1bac01f84f7117612ec2e590590376025e7c680eb1ced00960949055072e409c08e85c90dd61bbc1ce83a31c860094287904909ee12ec4c589e703f641744c2890d02f20e7c82381271f1a118c73080e103d5009608e839f208e0e5c81383a3073a04a482a83771de60ca401289611406025c82481fb20ba2d640ff8fbc83f71bb4375886d04de13fc3b440978252047425393f4804b3bcc2e4902720aa390c37786eb11da247c4c280251f7a080498c883907b201ec04b8d9f2091025e77990550bc2416430b8f61012e072a08ec39f208e0e5c813812920aa0ddc09386ed0dd6047482e886d04de13fc3b48a0912d207f41e4419d8dde1bac2e784ba823b0e7c8238397204e0e8c1ce83771c861bc4375819d023a401423081fb07b2163438793231f7a3bcc1848345072225820fdc3a3073a390c406821504260474802819d073e411c1cb9027025241541bb812700a213c410b905101ea07ec824849d2b3631d47de9323007a3bcc1a29664842f04a482a84f100a2049c7c680f103f64124a46849d2b3614842a08fbd2c5e39da10ac11d200a06741cf9047072e409c094905506ee049c37786ed0c02189c826805109e213644cb898f12ce28b419e93231de631cc7c6411d82be04720ffc30903fb118c7c6411d833a0e7c8238397204e0e8c1ce83771c861bc4375811d07b2163438793231f7a3bcc1a2821b123e25842328308823b0e8c1ce8e43101a04740ff81fd04271c6c826421181e63e320ffc0e102aa39820fec12920aa13c4028819d072e409c0938e430de21bac0fd90490a9631d47de9323007a3bcc4638345072107ee094905509e201441bb81270dde1bb4375803f2dfa01d44b28999131a136425d863d0b9e0f1c779833d2645067613b8397204e0e8c1ce8e4300d607f4133826b023a3ef480282010a961cdc824815f0e8e07ec8268a3302f206720fdc2b50876128a0cec6ef0dd60c74236807720a23ae407e855b1cee149c2cc412982be04a40ce41f78c4241340288127030a13ccbd4419d82fa19520cac0512cb64132095c0f301e2414480282730b2104a60948ef306ee390c37886ed0b923e3409585eb0bba14ec1cd90270652411c0fe84631db20d147de8195048606747f18b5920b9065649498d6825741240fd9049025607dc7c685c902523bcc1bb86f10dda409c0fe8195100e203c41c81ff1fc60e9c121892b11da5d040e78f6083ff0ddc1cf9319208e3ef42318c1c832b412409581fd0b9204a41bb8e430de21bb42fe81950dde1bac495898502061b7482841fd9c86) (q (ReplayFast.packedGroup 6 0x13409386ed0dd62b4c12d807501d203d475c900508da0d4c1a4827920ba3f8c813867b1f7900967f1902705e63ef2010c08f021e22c2000c02500fa3d840e781d1208e416c0008ef31cfa021430080212099000603e8f61039a3ae400090490062415427b8f8d024e06744c2890d0a3901f600090490062415427b8f8d00fa3bcc2e7819d2b7a5d0203ec001209200c482a84f7004a1bbc37686eb1cfa180403e8eb903b2411c042904d094a26444c280a58976172c1054085804a39f47c6808501e203cc80281f720a102160128e7d0c4e18b43008001209200c482a84f71f1a049c72186f10dd602d419e814b0b2e13947de8357204e118c133872103e501f60128e7d0c02021482d8001209200c482a84f71f1a00fc0938e430de21bbc375804b01ca02d419e814b021a4134316862709ca165c1ab8fbd204e099c03e40858002412401890551f1a00940ed8eb90826208c77940319f1a0004824803f004a049c0be8085143e3d84018905b03b63ae402580e501260842018c17d004a021450f8f611f1a39f47798161020a00c40198001209200fc09380a5209a1e042ab86931d720764bd580db208e0ff4237905100ee0e1c27a80f304b64edc02786b51fc5029609386ef0dda1bac27685230ba2416436e905128ae1564b6e890a810b3e3400090490dde1bb437586010c3a188482d904d09da12944c8897b130a238c4f284b90a4200847b080851d72076482380a511161ac2052d04d0aae15640529050810b03945a640218002412427686ed094a25ec4f28f8d024e07340e78eb9208e158c395400181724014000905101ea049c01081cd039e07447c68eb9208e416c173846716720362010c0b9200a000482880f5024e3d84010905b03b607747c68eb9208e119c59c8b54804300049de80b9200a000482880f5004a390c0be8f8d00423d840428ef3022239f42f693232cba473430c84eb0b2e41348138fbd00a213bc6d440218002414405c9005004a1bbc0e88119039e33d40e6905b2cba411c3008eb9209a0b9cbc195f10041021601d8f8d02fa02e4802800120a203d40938109010a001c049808f1d7239dc0ec83d1208e096c23394b72d5613bc08e408582123e3401d80b9200a000482880f5024e1bc437794572d56242c2e48195116100067c680b9200a03c4000905502fa00940938e430de21bac0428ef3022239f42f691cd0c3213ac9919027067a165c13581ed0e423ef2042c085209a014405c900501e2000482a817d004a049c01d81ed1216263c49481570b921b6c82d813302c2287c10880331ec232ac0478e76826705f437786ed0c02061426c84dd20ba01cc2b181331d723f8c13b821c82af049c0f6890d11da242c4c7817d004a1bbc37696ab2e8204147b0816103a20734300905b1d72158c26e408581724014078800120aa0094b2e862111de041408885c92d563bca000c08502ae000200ac6ef0dda13c400a4157807600e47798e7702f203fc03b40018002417427f80b9200a09b40428f8d01e2091482684990446055c03b80fb1d72012c3814223824e5eac9dc8eb880033e3405c9005004a390c11180011fc606348268233048a09ac13290271f7a05ec1008a61180a15242a742339c861bb401d803d167608cc7798fbd0e7600d41ae870c848b01440788025024e1bbc3769379117624444c784d90c02181473e905b1de60774823846713b108ce01e80391f7a0c1473b418d8932186caea818c8003097c0004223817240147c680f1004a049c721807309e2413424c861b2baa06347f1813312520b7a0c6d5870e7a081ca1584d282671bc4376818c810b02e48028f8d01e2049c37886ed010a021c12d813320ba0a0c73090271fc611dc0f9890b1252063612082e305ca411c0ec8eb88267096c078812709fe00047f18275204e11dc094c91503f5000607881270de21bb40008eb903b2411c17184670482034e49781f28003013c37886ed05ca0904494892d1176238c00080d281733e3405c8213204e00940948e7d1de604cc82a869519ea096c13c8f61031a3ef2099c0b9004a04a473e8ef3024e04cc82c85cd044614842a08e7701d61542111c0b90426409c01281291cfa3bcc09990590b9a088a115c267042a557c3f042238c76049c37786ed0dc221ac37a904d09e2192c4e2898f09ae155cbf241338c76069a094c0b90426409c094813320a904a6080817d0d2a0c741a9825b04f241747f181291f79084e13f8222826702e40fb8ef30c0204cc10984ff20ba055c18e42138c76049c367820a826718ec05c81f70c02049c4e689c5139224944f3898f121e07ec82e831d026601b411581f482673bcc05c86ef0dda04cc26c806b01d6413410a8e7709320c147de41f78c02040409381790b8a0c7403b8353204e417412d82791fc63ef4094905501f321b427f846b03f502ee0fd91c1017502e605c902703ee03e43008f8d20a2415427d80f3004a04cc411855e826741547c681271de604cc105c1a720b104ce01d85cd0d9e4bac4e389cb13920024476890f26f204cc1df81f481f33e3482880f3004a049c37886ef1cfa3bcc01d80f91d72012c109810502323d84049820a842703e475c804b004a39f4779803b1f1a41440fb905509f603cc05c9027024e4ed40938e43097a232c82e826704c23ef42a58fe281f3) (ReplayFast.packedGroup 6 0x19c0318ef31f7a39dc042905500f21724125860101ab1824305905b0dea413203cc023209201ac01d8ef3007a3ef401c8e77010a415407f85410dda2cec0008f2916fa215ca469541209a01e431a905d0c16409c4368b20810b03fc0c085ed10ae01da035c023209200047949051010a41547c680f300d600ec01c8ef31cee06042f681ad1ec2598c03fc6010ca901ae8288f8d01e6021482a80232092000479481270dde01fc82d80d51de6041cb5581ed0b92242c4868911131e23dc48f89b1072a5a6c826860100d5035603f80d503621b8a03fc07f1cee41447c680f300464124042905500023ca409386d720b214a4a2b83bd0396180420f407fa0a23e3406a8023209201fc0429055035a3bcc0008f29020e03cc09394572d56242c48689110b9223dc48f89b12d361804081904d00d71264a3f97890aae14849f498a300e64174acd978d00d501fe06a8eb900fe3bcc0008f29020e3e3475c905101e6008c824812728ae5aac48585c9131e23dcb4d860101b24134a3f86c325f9036627780d880ff3e348288127035a06c473b905900fe5f0206ad05100023ca47b0810f01d23ae404980d481d33e340008f291ec241440798023209204640478e7701d219f4b31860102064134b8086e2820741447c6812728ae242c4c786ef0dda13bc08184d681d30004794905100464124042905520b217942a381bb2f123bcc82680e90c1e1b5c82d411980023ca4087804d0de21bbc459890d1f1a41440939456821b0004ab98f288207155caab40e98dde1bb40a64085810a3e3206ac0e9004641240008f29009a049c37886ef1166029447c85570ab6053c826860128fd029637886ef0fd9021682884fb00023ca407980851de6029482d860901a90296011904900023ca40528e7701aa182c82681030b921734bc4854720b1040e00097691e5103560008f29020e4f84b888a210b92416405c8900814b000479481070076013409386f10dde07b448588f71162288404680a51d7102e6011904900023ca44cc803f209a1a74bc440a5804641240008f290c02182cb80904c810b414431d855f01e613ec011904900023ca405285c91d361804305904d2e0251fc75c8557010a4f04485868e810b54d4bb98084814b03cc27d802320920004794812703da242c4c7803f209a5e2429093e90aae51fc3009663077a02160428f60807f1bbc376860b09b1008e01f90550dd61bbc01184f7014900fe01f8f8c80d7409c10a8fbc807f00fc82880011e5201ac779810700461bbc37586dd20b21744170806d097500fe0358ef3007e409c7c680f30dde1bac01184f50972149c73b81030ba241640008f29036a3d84b2a970f076a2e2a01fcf8d0dde1bac01184f50972149c73b806b1de6040c2e89059007e03cc0c180011e52013409381b51ec202e44768e2b067a07b4485890f11ee232c382825b06ee0f8205cc04d121a23e446389d90e0a096c22e953080d7008c01f86ef0dd601ac82e84f909723e3405c902701aa0004794804d024e1bb437580a7200a09b4078807501ef282407ac7e50ecd02e67c686ef0dd6008c035905d09f212e40c0803f00023ca4376826f021a401405c9051020216441a982791fc63ef443482f30ed22824499406b830200fc03580f520a20c7480280f7204e3e34086c0011e520134093877081fb06c47b040f781ea414437786eb004601ac25c81810a361b7407f90590a5639da07ac6eb0dde008c03580b90971035682880b98a4e149473b81bb20b101ae039806d09ea13b4828904d1f1a00c60188eb91d2603ec813807d125226a2018c181063a40140008f290062145c730902707563f8a018c6f10dda03fc73b80311fc60b942fc8240806303fc73b808d0e7a02e42ab80d528ce4f044d490268047262c4c18985131a24c49e0890d11ea3e34011807300da13dc27a84f909da4154828905d209a00c4802806b1de601f407d80ff1d7239dc9a4977305ca155c7f180b99e5a00d45a4406b91ee01aa03ec0011e521bc437681810a2e398481385bd1fc501ae0008f292db61d3c4ec8377067a0eccac690268063008c27c905d09ea414427b9055131a23d40008f29024e0c740c08ef30cd21b7482c40239f1a260c47b80011e5201f482a806b1de6060401180f101e604ac05c900520a23f8c7b080a70e3a409a011c06b1de600fc4c68f8d00fa41544c2890d00023ca4026812700ea096c011900504d609948138fbd06c65a6422e85e880470004794804d024e263401f807504b601f482a806b1de606042c890510062008c75c403180fa41540358ef30302261c46b8983131e00fc06c904d006203f44bb8e7681b31bbc37680f480d73e3403e9055130a243403580d881eb156c26b406b9f1a263447a898b124a0004794812700d603c407580f3200a39dc82880a70e9e19a4813833d20b208542a182c31f790366000964b1e5101f67c6898d11ea0004794807d1de6041c2e795b2817303ac042c1ad1ced01f601f89831f1a02147b08f8d130e277c4c289c7121a049c03e81b1035a416473b852b01d607d434588ab27ad021647b80011e52013437886ef0752043c18f860b1162416c826808b0126023c75c8e770afe03dc06f407d930600fc0008f29009a1bc437785cb20b206c47b0810f1162023c0dd8e76806326344c580011e52))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc079828b020e04247898e371e9a3dcc750817d01ca177436d864d0422040e1cd81e681e701440258ec91c663afc26985732b4103be0b6816f1f11036601d86f10dde3d447548f7d02120356025816d051502e618280979ea23aa42b38f7c80d71504032802f0992131c04a808b01fe06cc01d86f10dde0a8416382cd172a01747a88ea90212012c035828a80bb018c49188f1123a00ec37886ef04560214084812d00ba22c2042cf731eba194c28d406581fe15040d9803b0a9a0a84217842d058e0b3403580651e9a3d447ac8f730456018c0788f5d123e060c56d851b1eaa3de411a92c709e63db2035c2a10de21bbc37686eb02c601bc038816d02de3df47c482190a36247411a898f09b23e62032c109054200ec09688eb11e223b447b8923121a018c7da8f7d1f9e03c41d48f1b02fa01dc12d8065046a3f5c7708fc880cb2c946188fb880c71bc4375822b04320ae41328fdb20022b5c80b40258de21bac0df907d03663e947ba816d0049008e00081710046011c0df907c808f1bc437581b3037e3dd47d2802582125d044788923004a153415082c7059a406c7e9803184ca0862012c03b0de21bbc04580950516012c76640238002008c7ca81b31ed20424b86806d2d55008e000867d0c761bb42a081b3004604bc5be948d029219e427086831b9a36d442d862f1681008e2a080010cfa18ec09295c309d2008c0128b410d7615dc2b886c10016153428f802f2baa1d043768de91bce22746f240258c76223a011c541093652a42db819f0ada1b82000c02320aa00047948065004a3bcc083804711ee242c4808127086a55cc7c690590b9207b403680b880470094779806b1f1a00c473b80eb004641340008f29024e1b6c0f6905b1216183c1144023812e008c8248499006239dc03184e30c0256842908084812f00c404b408580023ca409383bd0205018e0008f29004a3bcc083806300d601342ab85751d72038c04680a480fb1bbc37684f309ad00c603e8023209200c42e4806b0a82009477980011e521b6c7c6905b0c1e5da482680e52b4215d475c407d80621724012810d1de500c60128ef300023ca4018899912022884035802320922df4826800100fa3ca2018c023209201ac5be904d195600bc018905d09e6000479486ef0dda136403ec60f022500c603580232092153415080ff004a3bcc0008f292e863ef4018892311e21d3c1a290270306146a018c0251de61bc437582b92b563f8c56b9026804b008c824806b0de21bac06a81810bda03640128e770a8203fc0428cab099a01dc7de80332e5a488c15094cb0432558403e40258046412406a85ed030201ac0008f29024e1bac0798031200a029c080831d0b220d4c13c8025204e41747f18fbd125624c4279837f123e23fc826970b11de0cf43008145020a0542018c0f300da008c82480d50bda0004794803120ba13cc82697890a4203bc9d7890d02072a8c7c640ef80d602c4bde808f1d7202747b0403181b203540c086f10dd603bc473803100ee01f413e892b1f7a247c46f40ef81e601b406c8023209203542f6806300d60004794804d0de21bbc498892500fa03ec7c68eb9011a040c485803111c622d4082922301de409c23b85e880630354079806d01b200c4035410380d6008c82480d901aa24c403e80fb1d72023449285ed00c60004794804d1c861bc437793c111624d2408282e524463f8c07781fd19b903ce06c80d500c601ac0008f29009a049c07993c11252009480280ed1192279c081905d00fa00c607d8f8d1d7200c4bb9904d0ac6044e36d905a8207036407ec6ed0dd603d2012c0d5030201ac0008f290dda029c080859106a609e401240f381b2018c0008f29009a049c45d80eb1f190366011904901aa17b40c0806b04b61644802826b04da0994813905d1f7a1c4421440d580d6008c82480011e52415403280d51cee036482c96fb209a13c401f89991f1a24041d480fc81ab0354032806b004641240008f2916fa06b48268f8d1ec213c43a4803e81b319f406a80a901b23ef407980d50cfa02a406c8fbd0206008c82480011e52390c37886ed204e044c08c905d2b361c4401a849d09323474c988a61209a0f640fe84f1007e30144cb8fe3126216f208cc065024e03e2089c0d500c6008c82480011e52013437886ef00660414089959b1ec24174047997103f5040e01190491c8603cc813826f04d6098482e90051fc6566c019854a81e755b408981c681b301ac06c826504ce401481380e98202171206cc065024e036482e84ff01f2409c07489cb2f4d03a603180011e5201340939379193203842e2900481b303648138f8d00ca018c035802320920004794804d024e390c075801502a641341bb837f031a3f8a06cc0d500ca018c011904900d60004794804d024e05fc28b831d1f1a0384802801503da413410b890c81ab019403580232092000479481271c861bc437686eb0b92035473b8f8d01d601e474d815303da413403984ff06ee242c48683bd093241740c68929123e1484b9c8fe31f7a0bcc10d9027067a1c5206ac5c900ca000479481ad1ec203547c640658c02019206ad66300da0f0a03cc4f1236600fa033c0ff0a821264a3f97f50ae615ac168854480cb01ac011904900020354794406380d6008c82480011e5200ec01e803900ca) (q (ReplayFast.packedGroup 6 0x3fc2a081b31db638d40328e990126012c02f86f10dde1bac15082c7059a3bac771804704ca00f478282190bd6177448e88b1020a043c76b817d0c9a1b6c081816080cb03fc2a0805f012a143406f406381fe150416393710e6a627202fc79b057e151202ec1b90a8203fc16682bd1e1e578c12c80bb1ddd011e073804b01fe150471a86f10dd63b8c01e8265008e0864150854d26e2147c017989d0c363b7c77f817526f9011e2a080ff123a263c71a86ef0dda14e477f84f109ae00ee2ab85a4804b1724011c00b0a8204bc65581b3291a00bc2a682c7085a06e40df8eeb1dbe3c2433c8d0e801706e477d4009800200242e480230a8204bc6558b7d03665234017854d05420b1c166842d037e19e400580250b9a30f47d0847d202d009601d86f10dd6429480d8fd3211e3e940b884f101e2099402893a48017008c2a080ff03661724655802f0a9a0b1c21681bf291a04bc33c8047021200ec02f8fa51c9e05b4012800b00ba3b3202fc63b004615040d985c9195600bc2a682c7085a06fca46812f0cf2011c21782cd05422df437886ed0dd6017c7cc8f851efa117c132806504323eb449384f301ed017e01185c9195600bc2a68541291a03fc0d9812f037e19e42168c3d058e011c084803b02da009423e8e3f1d62002c02ec57b01bd011e2e48f591e9a343c7ba40258de21bbc012402380d6008c0d98f6880473e5401d86f10dde04240118ebb004b012c04998ff0a39008e37886eb1f2a008c15082c7059a40347e28a0704ca56ea011c1bf2a7a569c04a80ff2552037a004c00100461804004805d004a41e4035804703663da4084812d11ea278402f8ebb2b4e14841fc86db2101017e084803b0de21bbc04d405d8c0200ec37886ef02e2011c0d98f690212017402f907300c63fac027828b0116024caca8eba80c7017c8398171021204b447889eb1c8e180401d80ff0de21bbc982908509fe07ec8178275008218a4799873f009a18247ca828b2102018c04580930ae240341d6809f1d75018e13680f11629017e084817100761bc437780510c1618141458f332102024c0ed8eba80bb05c40d98f69021204b447889eb11d624a447b837700be3fac02e902f045607ec7e29085040208bc19e8735201a09acaf684771f29017e37886ed0486097c131900d0e6a421202ec377072e5b6c79940478de21bb437582a1058e0b348068fc504ca08ac10c902f123a248c49488f12b2604b4799810502f6087c0b0802dab123faa004c00100461804054858f0f0a1de42a081b300ba05c4023867d001204bc655948d029200bc33c85310a9a13844cd842f085a109c34192d500c630f2004c63b02e2011c33e8541024a13a40048095017e569c169850d0cdd00260b880ff03661bc437580090a9a0a8416382cd012e08ac016800f025a23c4491821904ca3d640498eb0805b017c01d86f10dde02641458105020e04247a68ea11e263d6476186c91ec9002631d8171008e19f409284e9005e00b4015808b02e203fc0d9803b0de21bbc04280b901b22c6c033809900120a2c028804b1d7d00260b8803b001204247a68ea11ef2039483d409980761bc4377805f1eba042414540858a8200ec07f86f10dde08ac2d2805f0516041c0848f5d1e263b0c9a3405f809e01340258e9d1d6a106c756405d81fe00042a081b30046180401d86f10dde01742a695a726364dc4017802d0056022c04c84c7021a20e404b822b022603542ee805f067a0214079828b02c605b40b280ef1e2e15f40b040f3809a012c74e8e331d6a05f429d816080bf00ec37886ef0dd604c447588f11162248c02f821a810b03fc2a093710a9a00bc263802d01164c6c04c95a7021a06cc36d86530b4a0214c4e878d146a522c4164085aec2021408e806480bb0004012867d0a8206cc054858f0f0a1de4217842d084e0174097948d029219e429884e1187a266c34192d500c7339462e966b180d0176000842d085e0b3416382a10cfa03fc2a081b300ba5d4c5ca80631f9e025c2ee86db0ade19d40cf40638456018c49188f100ca5d047b98b251eb901967d08b251f110176000842d059a0b1c0d9805d0932130c03280f31c7238dc71d8e511c7e392c078810904d201442798baa81e7150407f800100161bb437585a50fb21f6c7048d49114e383a032c05d098603fc2a0842d085e0b34032800b0b4a1f643b7405d81fe15040d9977d084e10b421782bf059a0b4c16382a10dda13245ca80650016169428687d9017233e4115805d010a024c0c5875f1d6101967268e3b164a08ac72040238002008c012806500d600ec37886ef1f2a06cc7b481092e8223ac47a88ed11ee278c4f0890d07523ccc079908103b63aec04dc04b013503ce32e81ef0d122284356409b81260a2a035c16d1f29019633e854103660194017802d0056022c04d8099012a131c264806b021a0364115811301e6035601d86f10dde3b2406a8fa081e700ac04d8099012a150401784c70992022c06c822b022620e4092803b01fe1bc437785dd023203cc14584d52e1203ba08cc541005e131c2ee84c9012a00ac09280ff0b4a1b6c26a864d111204647ae8f89023b159c75a411981a20942089c8390a8203fc08381091e2638dc7b980851eba1774c4e853b0f1a1694b2e8c76821b150441c81b300761bc437782590e26) (ReplayFast.packedGroup 6 0x13cc0288f89004709bcb4381fa8017398c0718fa109e61bbc3768f891d4a07ec500898f09b200fc3028f1703b63ea2003cefb1cae00e401280072f12131c77f803300163bbc0118f0f005e3bac05382131e0a3b7c76b82cb01d6003c1318269017100be01c80ed1dbe09b402886f1005e3c140ba800f002a3b5c300817b043e058477383772dfd00be27986ef0dda060c0178a01131e00ee03f84d8805f09b407e40239df6002c77797891dfe1bc437595411dc63b7c075802f1dd6008c1328219124a265c46d805d012d00be24285fa80175e2477f8051007200ec775802f1e0a13c40bb808b1e1e5504bf28ee30aae099c005898f010a22ea045c17709e2014401c826f03f6282403a808581d63b7a017c03b1dd65e2477f80391dbe03ac0b9847b005e3c3c033c26f00bd00be2638035006600bca468e35023e5f9436e92c11e124c9461e8319085a108414f405f80a21bb437584f3013100eebc48eff00a200e437786ed01da09ac01d8f051dbe05cc0238ee32a823c3c27980751332135c26c85570c02282a023c47702e609ac020c0ed0de21bac1538219123e5daa01dc26b01da5e2477f805100721bc437584f102ee231c03a891f141207ec7879541004608647714007804a395c0208eeb000e3b7a007c04d0c160052003c53f0a42001c9d7890d00763c3c5568eef0506003a01dc5210a7e001c9d7890d01da00ec777817320ed00ee290826d00763b8c13d800f95463b5c0bd83da800f03b401c8e3529e208f405b97bd01620a8476d8ee31d32001c00780471e1e017c777835f04f63aac286863880bf05cc23b8e5d03ea242c47b84f31dfe1264bd581cd0c025a6c76b404784fa1c44bf4959a8083395c0208eff1dbe017c78280a71dde03ac290859f008e4ebc031c90d04a5017e72b8edf01d61484278859f008e235c9d7897b121a019c1298eee808f08f4bde8edb0c723a62020c5210082029c7778edf01d605ccb53805e80833c140208eef0a42011c76f405faf7a02c474c808b2b29011e0bb80eb03da243448793af132653c40fd82a10e6a3c3a020cf050a42084c76f82cb1dae03ac0208f0d03da18241de404181d61bd430082da804b395c01c85c90d36009426280471dfe027c782805f014a010477582131dbe0b2c76b80bf01d6013437a86013082473c78740418d36017c9b58f05097e172401c8e3501da010478685710dea55d428186011dae01340b5806330823c3a031c5211c6a186c03184408083029434d805f26d61a8405f859f0a4238d4a3f931d2a0a576c77380d51d3203ec042804081ab148437886ed05ca0904249892a814b1a6c02f8f05097e131429085c91c6a3bbc0528eeb01763c3c30d84410b3e51fca5380638e3e018a05fcb230b3e51fa052ceef0b92473c05d8f0e80bf12fc26280a51dde09bc02f8f0e814b0294787826d04d2098c77580b99dc6613477340a58a6e38d430d8441014a3bac24282b72b9d029671a826504be3b8c773835f0576594204fc025008e3bfc2cf959e810b09ec031c03b1dc5011e01284c51cae00e437686eb00a23b7c075808500c63bbc0b980471e1e13cc137809980ea28244348768808f131404280631dde05cc07580510072026404f8f0509e2284c023409f8a42473c775826b00763b8c13e809b8ca601da04cc4c517f5018e075852100c656c478740978506146c02081831dae3c1404ac4f1007d0216290890b11a608f4bde8edb1d322a8c0e68ed680c713cc028898f1252019c775826d0de21bb401d8ee306be018c98c80fb1dce3a64035c2e50481019e05382131e0a00fc76b406386be09ecb1c80770542058c525403b8de21bac01d405f84d6011e8e78eea80770a9c10c892111ae02da012ce57004a3bacbf28e57004a3bac71a85571dbe00ec2b685790aee3a642c3808d062e11742428eef02e6162201dce570d3600947758edf01d600ec76f86ed0dc21934053882d1dde0034a45847b1aa500ee76f81010de21bb424284811dde1b8477b82530ca6242c1a9859112523b9c12d83790485009634d8e35004a3c3c01d805f008e3bfc24c80632fea155c2ba85730ad614e474c82bb040609647778edf00cb02340b984770b11011e13685a50aae1f94023405f8d36009401d8f0f04da03b401c80fb0b423b7c74c804b011a018c77f84f300be397446b88e31dde02bc1af82a12ca25cbc7734063893251fc32686f880bf25ec07d8e991dbe01f4bae856302ea3c3436d8f0480773c3c13680ed0de21bac77182a70432248446b803b00bb03ec02e403b8de21bac77182191242235c48e898f1e1e017c77f803b00f9017e2c1805d95923a62023c6ed0dd613cc03e932b0ecd00960118edf0de21bac32d8ee304ca086423e891f1dd1008e15082a7057a3b8a005c6ef0dda13c426b4009800200240128023001606e402381bf1e11011e07f8541036606e476d86f10dd619f4023879505a654f42a693711d322d04015808b0e121c4c02585571dbe3c3c77180e504d200f4a9a80a511c64f04087897b1242242c76b807d04361a3c0f78eff067a3c1422e933d2cb9011e0dc8541008e3bac03182c308564bca023c1b90a82019c76f80ff26e220e471a80651d3206cc76d80471e0a177426a935f2e123b9c77782e502e61582023c1b91c6a019474c80ff0a82017c02e804680cf))) (q (ReplayFast.packedGroup 6 0x19e2053cd7b0d02364a03fc63b0dda01fc31a80a70cfe1a0c4358dd6814f138434298311c0501fe03f84e10d0a37ea03fc67f0d06373203ec0eb02ee00e4053807f00fa013423b8f22814f03ac0bb803920463d1c85a802f0c122a8c84b983707790176075803b02ee172405d90231e8e11dc02e81f4812f025c858404188ee05cc020403b807606bc05885ed014d02c607590171e7a3dcc23b8021121617a2053c1af01d61bb43758253121e264c0538f791eb209bc43487e50ec9029e48580a700423d1a053c17301d600e4485890f00421a1c02f403b876200e40d78f4d26123eb47c28fa11e2e023c01080ed0bda01340b488d3117602c427985212f123e62005c00b007602960d781bd1e9a3e147d28fa10bda04bc36d93230cee3ea42178367085619747be8479013b0a9c5cf403b807605e401c8177035e3d347d68f8503f603b4501807f275e012cb678ea5054e03ec7be827100ed00be02884f11cb9002e01d81af001600bc23b817301d607d4486890f275e264c05281fb1ef233dc022809d1fad02967b98cf7008a3f3c04ec2a10f1500be1d89017204621b4137809c801703ac0bc81110bda4c8c19e814b06ce0d6c32382cf0322002c24c8077010a408c0179010810b05cc37886eb08ee0e040fa8377121a473448f83d9043638ea01dc03b1fb63ff40768f8102e611dc0d78f5500fa3fd42f6932306ce0114040c2a71f6101f60b9812880770ec47628039009e00ec1b39323035e17b403e8f8501da019a03ec04f00721bc437680eb02e6020403f807d202e11dc0ec906b06f2034c121408182e61bc4376902308ee07d44858929048609041bc82e520de0764769407d82e6013c1d88039010a01fc04790171d9211dc1728bc08077013c0bc83b100720a1403b80e101f6002c01d80679f5a3e840bb807e8077013c01c86f10dda05cc02a807f20463f5c01d8ed280ab1bc437690171f9e3b2401dc477054e0c1a005c0fb022217b40c881af0db64c8c2d1814b06b6133438c879101a20f62002c0070de21bac08080e9000a06042c8835304b609e40058fad1d2a42148218ffd1fae03ac01c85ed035e3de4047825300ce24347a3891f26460cf410d400b800e00140c0859104f204041a980e9001600e401d80551f323e247ca8f811efa17b40d7965b1e9a3c5c047806680ab002c00281810b2209e412d810106a603a437680eb00aa40bc8398fc51fd601f42ef85ef01023ccc179892912162a8a040c1731c8e1bc437681112cba0ddc1cd824320c224a4231979280fb04040c083531fd6164413c8fc5007206bc7b4808f00ce596c7994067809e1bc437786ed05e6043cc3740558bda064409781af0dba19e402a80671eda3d54477965b10d211ec30080811e25019e2f686db0dba060432a81730bda1bb43008dfd00be596c991908f212646ac215847b0cba34fa02fcf3709825e2202ad0331eba23bcb2d86011bfa3c9a01dc007001600140c0859104f204041a980e905ea00ec8178e411f1217b40c880eb035e1b6c7ae903f0b4e3c9c991814b06b60f643118654807713cc12d863b0efe1bc43f887ff0dda1e1c375802f1f2a3e042f68191025e06bc7a681bd1f4a19e436d8fa910d219743b484e11402175c4c78929137601f412182411282158c1bc82f0805f00e412d80eb02e6017a005c0050302164413c825b02020d4c07486ef0dda39cc73f8e6b1cce17b40d78e5f1cc605cc0058e8309e600ec01e804f0dda1bac4cb898f0cf622ea005c6ed11de596c3008e5b07526234179400581d2002c01780051ce63a2473f8e8302ee07ec43684ff13d6272c32586490b921804477400580ce01540de8004813b13fc37686eb0ed2264c504890f12d202740bb80f9017618042e48e7d26460ddc06b409d9f1203ac347400589fe219c370817902021bb44118377013a40cc7cc826f08f603ac1a980051fdd027608086ed0c560d4c03b86f504b640bc7ca8feb08f603ac002406780aa41e484584992df655d437040558072015484590331e6e3e6427f8665009a03ac01140558072019c78b8fa11f12015402681fb00fe280407180211d4a02747a6409f81d602340f6890b121a4f049d797730162155c29097e4813312642ba97ab0c02598c31c8f5c811740bc0458f32812f40f47a0808b809a01fa033c0eb004a07b4033890b121e00844c98f3d03f63c9a042cf5d1ee601fe27f802280cf00940f6890f132606bc7ae81fb1ee500be00580e91d2a42148559043212e05dc0338fad005e05e47a381ed00bb242c01081af1ef1008602680390de21bbc010402fa1563eb424c805d02ee040437886ed06a63ff40d78f7903da5ebc485852111ee24a438e82431e8e0ddc73e957532be5e22005c0e90202002c74a90ab208600e40bb805d005e019e0758fac80bb099c1308fd70ffa3ff2017c4f100a21bc437688c9002a003c49886011e8e05e473e835306ee090c7fe400b81d2040437886ef0dda13cc005802f1ce63a2413781fb1402263c49484d9007e180472d81791cfa0d4c1bb82431cd500be01284f300a2040401c80eb005e008c02e826304d23f7c3fe8fb880bb014427980230de2005400786011e4e05e473e835306ee5bfc7ef402f81d600e4017802582e605d481c400b8016398c01c80251f4205dc7c44025804a00be0339038804b) (q (ReplayFast.packedGroup 6 0x1b4174896308ba243c2f4403f828e0ec40398267007e38ec7a8809d1f9101c6075803902d2257c485806d04ce3f04231811680db05a4007802305d2117443583c906ee0dec722818d20c90146012800302d20ec47c0805b1efa099c038808303023e840368f8500ea3e441bd809512be247402840959c72051c4c780211e9a027404a8f98813b126430d818d2baa14546a8833480db016c7be86f10dd601b2038c05b1efa1bc4375831d1f0a01b61538219123a008404540039cc600947358277028e000c7448181043a06bc4484003804a39ac02d8e6704ce00f4718816900e239bc08080751cf6118c1bd800300da0394729858b05920adc01180a1123a3a0c4c7803e80eb12041a040719c6205a40788477001e000c74183770319016e1b38b58800718ec37786ed00b63a0c278800f0c16000cbd0405b9c62051c24c873d0c360634aea930328565a4c6a883fb09a618cc72f80a3040e0882012c169004a24a4485805b00e230c47314071804a24c403880750115025e46f8f50811706bc7a640758072013437886ef011e043c45c4071804a24a4485806788ee05a49ed405b80b60094494890b1cde3e14075825280bb06bc7ac405b804a24ac48f82610de21bac18e818100b63a247d0805d08ba0ba415082c104323f3a02ec0251252242c0b4811680b70094494895f1256247c1bf826102d20146011805b05d1008e08086f10dd60a8416482b7058208647338f7d1c7600e4075800f1f92126429c861b0881002e37886eb1cfe00e4005902f0046403418e8163030205e483c8f331f2a03ac0288feb04c20dfc012892b1252247c4af805b05d20a8416082191f89016e22e8b7e80a30c740bc8f33030241e40b1902f0ffa3f14133800f061a41ca012c26100a1008e7ca800b205e008c0128f3280a31bc437685bc804705e4028800b205e00cc485890d12524ebc011403382e630c2011c00b205e09ac07686f10dda33dcb678fc505420d9c13e965100ee3fac07d824105ca3aea005c1af06c205fc28b82831ed20c7407080fb1f2a403475d800b1e6646e401193c116aa4184016c47f06e9008e723890b11a61a3c67b96cf20f23f14150948107d1002e025808f00721bc437781670042043c48588d31166045cb6788e105ee29ca002c0010012001c002800b1cfe4034076802320f23e5401681af06c23da40198f3302ce00ea019ce4702224c8c52f85df0a76193473e402da10a40347ca902f00663ccc0168051835e3da2016c11102e609b407680390de21bb4556890b121a243c49493af2eba33dcb6790731f8a0a84b2e83672ca200b2019d00d1f2a40bc012c17308ee03b40d78f6900425e4a011cf95210a13fc1368e7f0dda1bac0ba8023205e06bc1b08f6901ea421413680ed007228045018a0900424ebc03a8f3319ee013c9918fc50dd23faa011c17509fe39fc0768039076207ec011808b1406013c0258179275e3fac75d80fb00ee07341388f6919ee3f12005c001001200140058e951cde00947378e9504da398c0ba80f110ce016a012c26d0002002400388010de21de43f887ff0dda1e1c3758e890bda06bc09786dd0db6397c33b8e631d1a3a44078847d0fca19740f784e1121a243c48885d7123e264c4a589bb137e1d94187893912aa21a4159834d0435002e0008009000a001c0058033022200940289001207217b40de81af244604bc36d903d1eba10bc1b3842b0cee3e2481f8fb90cba11f404e4051835e0d8499185f30bc617b47d08e4d2156405c7b9853b1cfa0174038805103de11741ee40518c02393437786ed121624344c793af09b25b4467b908b054201447e7405d84da03ac726803903da5aa448782a1054e5d747e7908b00a309ec1ac84e4804b05e401281af06c24c8c2f985e300a239448118fad1ef214ec076817503da24349d78cf710c23f5a028c3612646178c2f984ff00a238fc7c2853b01d639f430080b480a313fc1b093230bc617cc2e486ed0dd609b402881751c7214ec73e860110ce1da48e0864280a309b407684ff2646178c2f985c90072017471c853b1cfa18044668051009e3e647c0813509c9017613680ed09fe4c8c2e480392bb607b4487891113925d743b184690c8a3fbc75686010ded009680090431f1203b4012405b89fe1bb4375876913264ed2012c63b004a09b427f86ed0dd6219c23e89150ed100ce019803900ba06bc03f80ed00b63d1c78b8f1309fe09b40ba96a9276e0a84153804f1e361dcc78f405b81da00e4026816b00ce3d3402d8f7880cf05ac02680ed00721bc4377808f0042043c48588b30d1e019c7d6407f9f0a3d6479180eb0d1e01f6010890a80cf13fc13688c680bb00e480090431e4e19947c480ed04da13fcbd2403380ba19f403381af006640047938f891eba059c010890b01da07b2019c6db0bda06bc0c08361244600cc26384cb0a7e0f6cb8499510412565c0f14067a02e3cf47d080ed02ce06bc01d8f7280bb06f47d28f41099e06bc0b38f750077008416f400b800200240028007001600ec31d805d00723e140768f17009a019a02ec0010076017403e8001037a00e41d8817701d6025c03f852101d605dc01c8001035e029c30086f503da5ebc4878f79171a12f2053c17701f23d1c6fe8f7880ff04bcbc4948d10d6029c058807e814f052405380b1835e) (ReplayFast.packedGroup 6 0x861b08283005a4c8c2f185f3035e05e401383970041009e01c9667085a1fcc01e80271cd600547d8403d9ca6005475440398de20ddc29d8e331c6208fc71e403386c24c8c14191b902f204d41cb8e112cce11fc72240278de21bb417282411c525be2011c3612646178c2f98283237206bc71c850f0a76568c010ce7d0d7e079a007c6f10dde1bac011804d001e00947c481af0a2e3d3407d8e63011e00840878ea5007222d448e88e32da63e0402d8f7d04ca237a012cf8902fe0c747c2400f804600cc01d800f004a40040138fb8804b06bc1b0817f063a3d647da802505421fca01dce6f01d239ca007c03d009a1bc437780eb001e06bc1b0817f0a2e0c747ac808f0042043c45b890b11fa17a4382845d06ee2bc2007c0eb007a059c7209001063a060481c809f1d6a0264819800f0c16097403c8dfd1fbe17247ae858b023e18e415b850c80671bc437580f1006600f4132803b054e005410c892111ae00fc022c1af1eb900fe0d7851701f6011a01dc04d0de21bbc73981af06c205fc28b8e5f01f6043c72980931166238447c96d316aa1c147358e7b06ee11fcbbc4033806639cc73385170e222fea019c0f102ce06bc01982a100763d747a883610fe500ce0d780251eba3d4401983610a2e1c44386892b01f600d49d78ea10992148405940338de21bb47ae8f510a2e016c07d8f551d4200be12f806a804b008446996d080473c9c72d81af06c205fc28b8f13063a03ec78b8f231d3a005478d805b0fe63c7c1508ece802b1bc43758265054e560467b40038016000c00a8f1702f20c747c28179063a1bc4375826b1cc6008c19e80a5011605dc0128f7d054e0864abf8c18804b1bc4376827d0e221c3402d87f300ee00d47c082a101f6132402780591d4a1484abb40238dda1bac0118f7d06ce1c44386820504064c8c63480350be6178c71c84c907b21ccc220402381da09ac0bc86f10dd60a9c10d891d124224a446b80231f02398407d8ac91d49008e13586f10dda090c120837905ca3e440ec8ea4802b1bc43758173002a396c0bc831d1cde09ac0788477005e008c735805b1cc2399c07d803d1ca6012c01293c100662434487891f1196086c19e9323035e17b472f8e8916aa14b42788e7b0aae3a0c1cf81f8806705e418e80331cdd00be494802592164f6a011c26b0de21bb4121824106f20b9473d81d91ca500560b986f10dda1bac01c80eb004600940178179063a00fc7ed8261002a404424c81af1eb207b4b5497af1216243448782a10a4224a448f89c9057a131c1218fb50b920ddc10d8e7d076e1804321403f82e611dc9ed890b121a24a49d7891f007e06bc7aa804519ee08f41508fb10a420af201fc26b0de21bb4375824304820de4172805129e20864290803f2e720d9c327405185420a9c01f804186ce1fca01fcfc103b23aa200ac04f0de21bb427880151192180449895891cf900be01181731e3e098401f8f23005e06f47a0402f88ee098431d803902e61bc4376867d27b600bc4858f3712521264121824106f20b947988e9d0aea5eac0e981df0b6a017c789403f81d61bc43758735054200fc16082191e3500fe48f890d03ea11742fd4025804603ac01c817300b6009401f80411e46040403a8f3108c607d448784b7061a3cda020c05b1e36009437886eb054e086449088d72da206bc789403f81d600e40b986f10dd605e418e8e6101f600fc0d78041054e086449088d72da2011e5648ea080833ac4025868f276e242c27893c12022093c24c85571e5900fe0bc8e6101f60c7402d8fb51d52023471d80eb007205cc55686c9121e3f0425b839f031a3f22012c26700da3c6c0bc831c8047008c12d826704c200fc02d806d1e361a547e7402382e60104011805b008e17b4012404781d61bc43758f3d1f9e05e418e8e61202e03ec1538ec904320234abe40418de21bb401285ed1e7a05e418e901708ee06bc7b9808f0082011c13e87f306360a8407d83071d91011e80b80551f9e0764153805720d50106075833d06ce063c02a81d920d500960d7812f01d600947898f73022205e499186db037a0c7419e814b06ce0d6c33b80411eb100960b980251e7a05e4991831d06ce405c7e78477054e0112012c12f02e6060436e86db063a19dc0128f232f5e5aa429082a72a823c6a012c0eb02224c8c19e814b06ce0d6c0128fb50083021430c85c6804b03ac37886eb0436247c03140239e3e3fd408881790bda06bc911831d1eaa0d9c7ed80812d51000e0058025000601440758023035e3d5403e8252807f099c1358fb11fb6009e1b382c10fe5008e005800300a2008c0b4805b004e01b401f80eb03da243448f81af0de21bac04b8f58807f03ac01d4027820201d2011c05b000601440758023063a398403680fb007e11dc0208fc11d52009c21840418de21bac1538219123e2434033403fa012118c1bd8ce900b9008e02d80510006051c1d88023007e01b402384990e7a3cb47b5855700ca010471f809d00fd01967da80651d5101b6133826b1f69011e075803902d2003c80880411f9100fe0c09017008e3f3a011c18100b6000c028802320d6118c1bd8ce9035e3dca011c0eb007205a40a383b10046247448f898f0042243401f800f00da3914832809d1ec901b60b4979a804703ac01c816900e2263c010803f0046)))) (q (q (ReplayFast.packedGroup 6 0x127c3d488710dda1f0c0078d0717ca33146148851064e1652007c00d000638bc3d4887129ee0cacba89465198a30a4219931f0099002e00680030d3600242d58e2f093e1a7401d83230c7619f40c3832f0f1e602c70c89d51372174c253800f0f3e527402684110015003e00680030d3638bc207800b8382341a001c00d00d6018400186bf32be1c2c0e0865116ee113c397985b000a06dc3554005889e314c760848c800722a4035800d1146018404880451bea211400580110d36627c64094231c0e20ac28386a30b5a003c0128d09064a000c3718005007e2f341468034807f00a406585a5091a1244227994a806b32046848325179a29243d680012c3900165ba8b7108ba101421687cd179a062c0c487ad051a587437786f13285000e00688a3115201ac030800b008a627c7038507001e00946848df50b5a1a8c0088c811056508c2e4884501222dd45b880350c7618fc320803d000a101421687cd179a062c0c487ad051a018cb0e86ef0de222c414589830976000a002c00d1152228c035806100160114c4f8e070a0e003c0128d09006a18ec01e8df50c7e21ac433884528460044640869b01222dc4036805b089e075c0ef81dd09ce331c0e3828f01fe048401f849107ca1c5413d85a5000a47145e68a4900c6386a01fc43308ba0bd4241831d12b6470c01f92070476033cb89405b89161234b2385c4804b112c21081991652122c13f8024806b003445188a900d601840058045313e381c283800f1bea16b43518011190220aca11869b0b9221140488b7516e211741f3806f085a00a4028803b09ce1eac147961d0dd6386c41c87bd00e219b4c1d8433006a122c246805b07a60c4c02e40718f7a20e437886ef0d36061c0c58189038a071c45881390186242c01b81ef022a17b47d0406f87ce141c5ba8b71179a29243d6828d2c3a1bbc37887cd03160624458890b13ba07bc7d28fa10d161b6ccab400fb13e508c0088c810d360244329813f007a17dc9b5806d32ee4d84202842d098a34245e68e1b051a018a005c00d00d607045bb844f0016021c03a400b801a22a4451806b00de0ebc0e08b77001220a403080451bea34246598c81064a21dc15286a10dca389c35c800f108a1954703844f007a01c49d887bb07b60f4c239824d00165fda038d0a5159901be00688a3115201ac0e08d0916ee32cc6408325001237d44228061008a01bc162867d0d3a00e4348803b1c0e164c35186cc80df113c502815532061d840f24061801a01ac361806100de07045bb844f00e201cc03ac08332063adc9ad40738d86018403782c50caa069a038c0871afe069c162406f801a228c03588a900c20f8c7038df50b5a2114a1186c30462004434d8555007632041a786e11a121eac282882b064a1684329807700de113c2be8473090e0d4c39a8bcd09ce17c414687c92056389a037cd0919020c944158df5108a331c1db806f087e10cc48287c9051e603cb0e838d0dd6386c3b6811b179a292417c94150002256c107847f090208e4142406f998e34242ba857b04aa24143e4828f301e58741c686eb1c361db408d8745179a08e417c895a80c31b0ccaf800d0382228c035800d11520f8c70380090b5620a4a1186c31a122ddc4b6872f02b2011c64080db1c4e139c0c3832529e60a3c385896f07ea19442028a490afa0182036c5f70392072a035c0530019019e3b6807680c71bac3d6889b12361f944f4906c80bf1014489400d905a018c45488ad001a005c690400d801a20b431b800d00c61ea445688a910e220b469c86c504ae0dc4a45805f030e35542d686a30a0e0d0c336400d905a371403188ad1152334c416800d00c622b44548c950f5221c441683bb287a4dccc9e87c10fae34842198bf500be35542838065851e0bea031c82d00c60eec3eb86371b8a01940338d6132c21d42033c8af303623547118c2719860d541774065905a018c6e2863707761f5c35e8a5532be24f4457981b11aa388c61396531985018e416800d801a18c202fca8506d9017603d84d5027e04e401b405b852a016a01bc839006e130cb26807680b70ccc124405989da125434640579b9238b202ac3850c3e105a028c1973071013e70b94511b2501365e5889f1791012e206800109a1011e22780dc805f00bc6a389471c0d011619b804192ba1fa201fd14910d6458201ec1a70dcd00ee085840080731b740d34035974a144a019c8771b9500c633f83b8805f20141e740218666008200ad4bf002900b601a86d4804f1e143c9402588961d52011c8750f95008642e80bc802b548c14e400f9c36006c703400b900e0e22004c8c526ad001e34c84c526de1eecb2683da800b032406582d4800700240008007000a002c001800f02f20c7400a803b004a400471f81af06c2145c14191b91eb24c8c07d802d0a1e023c2f68eb1201204d41c790171fb6599c0ba82eb08ba2f0200ac00f004239cc7c4817900463ad407d831b04fa3ee400a80448047008c07686f10dda023405788d7124224b40138fb900b600bc7ef40278de21bac018402385420a9c0208fb8804306bc1b0851705064c8c07080fb0bda008c01680211eca397c7508f73011a05d4364402186c24c8c2f685e30be606f4010806f04ca097c013846703d6242c9e08b551d52016c756402786c20a0c01680331fcd) (q (ReplayFast.packedGroup 6 0x141c44f801b1a0a003c3e28a51149a274c336818717ca610c3cf804b009900b60018011001216ac00f804500161a9c283889f00363414007869d0f8a21cc4268327111a294452692f7030e1c5cc218f2f038a01343d6828d0096618ca3a879f1c462a0c09e813700ce102200dc00d038200460068003003e0114007800b113e00b4661884d00363414210832d1c060044cac8447184d00460068003003e0114005889f00363414210800f065a380c3538507005a330c4268029009a00443cf85c90a421f144398a51149e29349f589a713a600c45ec8de3256a41b42d68b472c6500c61968e030a422a0c02787a11be258fcaf7401b8016227c001802d1986110c00d402d801a000c00780290016227c0168d050062309a00dc00300221e7c006800f00520134206801f008a1484005889f292a006cb074031800600443cf800d001e00a4026840d003e0114290800b113e11145119495003725c46f889390036013a016c69d08423054224848b16520f4c1f7401fb24e003e00680030016227c007840500761eac210842b085a34143cf804d003e37c4425802d083a309a016c6a50d52380c1f18dae803f0a3419286bf0e1664f4caf8e03001214142d5883730a221240c38e2305ba011435381a10866110cc68400f801a000c01d800b113e654c701800f007a1894350801f0e161b0c6f8804532ee27ec01288c51a0a00443cf81a1007e013200fc00d000600ec005889f32a6380c0078625007a1b0ccbb802c801f000c006800f003e10cc9ad800b113e00b60128518803f003c282800d0006002c44f87c5003e37c4352884b13f622344628a51149a004434d89d30f3e58f40c39511038e3414025804d18a6030c2be401f801e003432886bf000a1cba007c5050f56002c44f80031986003c6f8864d001219fc00680030c9a00242d5800b109a227c0e08d05088663946d786971c46309c22187c510e60192007c00b113e0034001800f1a0a07043298024801f000c005889f0f8a330c2d686a5109a21cc1f38443064e1e0c4fd888d030e24fc5278a4d00221a6c32992b90f3e071c0e2960f151204e42f685ef009a2a0c02880c30f7a045401b400b80161ae4007401b851a2d3c39c400f801664f4005989f30aa1a4437186250caa0f8ccbb400b801a000c71788711c0a003c00480110f3e006c2c7801f005a00ec014859f009a01143e3850700161894caf863b0ca637cc2b283db1c4a0094683828d00c638643b6944080170034001801b0db61a84702802d0076167c0228507001e0024014804d003e00443cf86bf1be616b40058031030e06643368d07142e276a005c0031c0a003400d802d0076167c0228507001e0024014804d003e38bc0058871015215042fb81b900020ac4212403180063814006801b005a00ec2cf80450a0e1f1c00780090052013400f80110f3e002c7178871038e070c210813f1a0e012414680631c3100b600f80031c5e003c004877b1c0a00b435094cd0d7e37ca016c003001a003c00480110f3e38bc702800b003e006c2c787a90d0614143bd8885148a267c29980a9005a341c1928a3d13a21174312995f0ca637cca1d8cb50352061c2e181c70386096c614842d024a362c019804d046e3e940568d4c805b10840cc81c6803f000c006800f001200443cf8e2f0832103c0268cf31a0d006e001800d001e0024008879f1c5e1dec702800b007a1b8c32686530d4237cc00d803b0d0653342028419081e013468380cb2faa1244ac687e280370034001800f001200f43298e0500221e7c71788710052013420c801b008a1f1c28380251a0e0a340318e191072012426287bb2c9a031200dc0031c0a002c1a7400f80060034717882f0b92381400587a90382341c00780410d860d3c312858f0b3e18ec01d879d1c32006c208840f009a1e7ca5694cb06ca0f5cc168815261e00b4992401b8a0a1a042d5882f003e22140c38a451486267c4dc853329aa1752007c003001a17240e08d071c5e381434085ab105e002c3d485570f8e141c007801f110a198c0c38a45148628f435081a90d46267c4dc86250dc618ec2c785d50ba604940e281c3085610b405498d9003601349d5862109a22b8402c908e801f141c3e38003001a17240e08d071c5e1a042d587a9080a1044207804d0f3e2f9461481d5051e003c01d984306e6061c4f78e18801f0a3c28387c7000600347178681105e002c3d488710b26609418581871c3207140e394cb293a0d9409e8357018607fc987400b801a000c71787a916d22db422e867d06461a7401c869b0c7600ec004849f0b56002c02282a90f8e00c470c843d1a0e30a4147800f0822103c026879f293a129c67e88e4801f16ac282801f0dbe062c0c48a451486267c51789b90a661bbc3788f9d0baa63fc4ff400b801a1a6c0e08003001e1e7c0058557001a1a6c00485ab0d3a00ec2828e2f093e0c8c31d83af0cfa1ea44388b6916da341c207801f0dbe062c0c48a43147a26e44e192d51852174ca7c828f006612bc254843303aa5f5c37887f9116607940238991028e648c6f9400f801a000c34d80090b5638bc24f869d00760c8c31d83af007219f4438842b001e389416e87d91be65f142aa8be51a0e33140ea832710a61edc52e83150099003e006842b0016000c34d80090b561a7401d85051c5e) (ReplayFast.packedGroup 5 0x1eec00381f10bee16ec044936f0aa603fc04d4007a57a089c41c813b02820224003400580560014006896d105a37140154005805600146e2882c800b00b46ff800d008619346e985ab0ca20e1401581a31c5a210463c882b007e1afc0e0815f0e5e113c01e81e51a0200146d58187064a10143e840438e160032015c3850056015c00686bf0086189432681c0808720b4015c00d00560c0c20b403f805a37fc006803f1b561a9c716802b001e115c22c8416807f00fc00b882c807f1a840168dff007638b43538dab007b00ec716800d070a21040168dff0c4a193432886971ba6387c2d586ed038234046e4896d0e5e308c2018c7900be0012016d93d001b003465f802d1b8a38b2016c6f31bda010c716884b007a08e4611800d197e113c023936d1a02100c62b8907149a0bd495c803f030e12c40168c78807f37b40068cbf089e010c716884b008e308c01e823926da340451580cd120e0bd401f81e0808b1ae40224043801a010465f403d801a32fc01e8e2d00831144007403d9bda011c6f6884b1846003465f803d29ee0f349568d011ba6315c2d482ab149e270c3098147089e0e9201ecded1096308c0068cbf18f200f4006936d197d00f6680841d080a1f9c227803d07aa032c246403d889e0e940aa8486802b1bacc71400d808200341818e2c801b01040cc8ded009637fc35285ad10e6214c1bb8c230fa6111c4468a4f001a33cc225877708424d8414d83ff008631e440783210f2a2a9c7098015239600f470f400d801a3572025c87300820f9c6f68853034a170435c8511074235746118d8f084e06ac3e98975178a0c5c5c08dab14a20a2480f9820808f1a943548dff07c636aa020c377008200ec00b8dab1a0237b46ae86c51846122411640458336079a020c057070900fe1cb848e807b1f3c6e9403b88a6003a01bc82d003e070201ac69130aa613a019c0c5009100c6226800e805b0f34c67402b8d7a657a012c0c700ed003e9b999151b8a1b1444b8625001e1a6cb8398e119ea01a48e6400f8c4a1b8c012800f087d009631c866f03ca00ac8e6401f8d36108401281990e59006e00186111bfd004600183851a6e22ac45f400f82fa07a2006c8a50709002e02a8003801a014c001800b113e003c00898551c05004600680030016227c00d8d05003e0114007869d0f8a1a9c0088405085610b43cf804d0f5a00c42218cc30d5600b2018c28d0a0e21ccb0794c927162934a2f402d88561e7c6f8884b0532309a008c0030016227c00d8d05261a0034001801f008a002c44f800f0d3a00b46618011272e1aac6f84011801a000c00880090b56007c022800b0d4e))) (q (q (ReplayFast.packedGroup 4 0x34b2003c00b1baa36440038e14803300b40158377003600641c28005115600ec6a0401b805a001400d8031150900b6c4f8005070a00ac1bb800b005a0c44455803b1a5900b6016802f800a0e1400586b6805b002c0188008805700ac656802d0082006a016c02b195a3714017402bb13e00ac0058ca5005a002cbe58dd4805b002c338402b801600acc4f8ca48057627c0154021870a22ac002400b804220b41818dc50b92002a015c44f008a1ae40cd81e531fa066c216820d00690086015800512ba1724016803b2a420084681402d8d221ae41f1819330aa0b14cbb83ec804300ec6598c7b064a0014207844f070a20bc2e488711c0216ac016869d075e00e40d38d910f1e2f5436f81871486616c0f294f32e0e00340ad81552cb6388401080ab327500b6227838500761724002802d030e616c6f7884515621a84162862502fa0792016c03b000a1e3c6108d91079636b2015c5c9038100964ae8004800f0094003869f257a089406081f0800f00940039451257a510413e84c50d32240c2fb865326ea0f6c0914025a57a00ac112944104fa131441c8699018217d40c08025009100ae00394510d324af4a20827d098a1dd401585e7030200ca015c699257a510413e8123027e0f6a006cac72fde36b2003c69f257a089ca20827d098a) (ReplayFast.packedGroup 3 0xe1400c8005105a0044455948b159d001e003802500762f1c005803b1baa00640028cf3005210b46818d910f6a1a0c61287d5051e0004011800e8003002c6ea80050dd6000470a840f09be31ea003c007001a00143688bf2801f30446f7400d800e009401d8c24800f002c0028007005e00ec4ae8dd4800f006c00380251786006400786c52916004434d80130dc618ec2c785650042354a003c01b000a0e1441285570032195c01d800d004a37bc2d688450d36005400394cd0822007c681401585121f5400c8507000a21c40ae801513ae0c843369361030e340c9628b968037002c608801b001600ec004401b8042)) (q (ReplayFast.packedGroup 2 0x21c46c886830a0a003c63d92ad028610ac9628cc1030e0c9c65a89d530764f1421980010039003e34187b50b5a21c4192840f110a290c2d793c50de23e94c928026800f0034003836b1b5900360038005002e00ec3688d1e800f001c0058005001a2a3c696400d800e0b64608869b000e1894371863b0b1e) (ReplayFast.packedGroup 1 0xc000800d006d000600d800d105a001400694f5001a002c00480070d8600141c28825001a00946f78845046200642d6800d16c22d7434d845d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43007 : (runProg 6 (evenMask 217) (s43007,get4 s43007 0) p43007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h80 h87 h100 h112 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s43007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2927 57),Z6449,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z3793,(R Z7434 u80 80),(R u65 Z840 65)⟩,⟨Z1498,(R (R Z5264 u87 87) u120 120),Z1498,Z1498⟩,⟨Z2189,(R Z5834 u120 120),Z2189,Z2189⟩⟩,⟨⟨(R u68 Z166 68),(R u64 Z3171 64),Z6617,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z4251 u87 87),Z7737,(R u68 Z1015 68)⟩,⟨Z1634,(R Z5417 u126 126),Z1634,Z1634⟩,⟨Z2354,Z5998,Z2354,Z2354⟩⟩,⟨⟨(R u68 Z379 68),Z3430,Z6833,(R u68 Z379 68)⟩,⟨Z1197,(R Z4542 u124 124),Z1197,Z1197⟩,⟨Z1871,(R (R Z5582 u120 120) u126 126),Z1871,Z1871⟩,⟨Z2576,Z6142,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z587 68),Z3629,Z7095,(R u68 Z587 68)⟩,⟨Z1358,(R (R Z5071 u87 87) u126 126),Z1358,Z1358⟩,⟨Z2022,(R Z5694 u120 120),Z2022,Z2022⟩,⟨(R u53 Z2728 53),(R Z6297 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z2945 121),Z6482,(R u65 Z23 65)⟩,⟨Z891,Z3830,Z7501,Z891⟩,⟨(R u78 Z1529 78),(R (R (R Z5307 u87 87) u120 120) u124 124),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2224,(R Z5865 u120 120),Z2224,Z2224⟩⟩,⟨⟨(R u65 Z214 65),(R u64 Z3268 64),Z6662,(R u65 Z214 65)⟩,⟨Z1076,(R Z4358 u124 124),Z7838,Z1076⟩,⟨(R u65 Z1700 65),Z5463,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6037,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z431 65),Z3491,(R Z6902 u80 80),(R u65 Z431 65)⟩,⟨Z1235,(R Z4609 u124 124),Z1235,Z1235⟩,⟨Z1924,(R Z5605 u124 124),Z1924,Z1924⟩,⟨Z2613,Z6182,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z633 78),Z3677,Z7178,(R u78 Z633 78)⟩,⟨Z1386,Z5122,Z1386,Z1386⟩,⟨(R u112 Z2065 112),(R Z5728 u120 120),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2751 117),(R Z6329 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 Z3000 57),Z6522,(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,Z3875,Z7612,Z940⟩,⟨Z1564,Z5344,Z1564,Z1564⟩,⟨Z2252,Z5910,Z2252,Z2252⟩⟩,⟨⟨Z264,Z3337,Z6724,Z264⟩,⟨Z1113,Z4418,Z1113,Z1113⟩,⟨Z1744,(R Z5505 u120 120),Z1744,Z1744⟩,⟨(R u112 Z2435 112),Z6074,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z482,Z3540,Z6975,Z482⟩,⟨Z1299,(R Z4697 u124 124),Z1299,Z1299⟩,⟨Z1963,(R Z5628 u120 120),Z1963,Z1963⟩,⟨Z2660,Z6217,Z2660,Z2660⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3718,Z7238,(R (R u78 Z699 78) u80 80)⟩,⟨Z1406,Z5186,Z1406,Z1406⟩,⟨(R u121 Z2125 121),(R Z5775 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z6365,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u64 Z3057 64),Z6569,(R u4 Z147 4)⟩,⟨(R u4 Z978 4),(R Z4174 u120 120),Z7660,(R u4 Z978 4)⟩,⟨Z1611,(R Z5387 u124 124),Z1611,Z1611⟩,⟨Z2308,Z5966,Z2308,Z2308⟩⟩,⟨⟨Z334,Z3384,(R Z6781 u80 80),Z334⟩,⟨Z1131,Z4468,Z1131,Z1131⟩,⟨Z1808,Z5541,Z1808,Z1808⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6110 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨Z543,Z3582,Z7029,Z543⟩,⟨Z1326,(R Z4719 u120 120),Z1326,Z1326⟩,⟨Z1990,(R (R Z5650 u124 124) u126 126),Z1990,Z1990⟩,⟨Z2683,Z6253,Z2683,Z2683⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z3749,Z7393,(R (R u79 Z752 79) u80 80)⟩,⟨(R Z1444 u124 124),(R Z5221 u87 87),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2167,(R Z5794 u126 126),Z2167,Z2167⟩,⟨(R u64 Z2874 64),Z6406,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2931 121),Z6457,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z3799,(R Z7447 u80 80),(R u65 Z851 65)⟩,⟨Z1502,(R Z5276 u87 87),Z1502,Z1502⟩,⟨Z2196,(R Z5853 u120 120),Z2196,Z2196⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),(R u64 Z3217 64),Z6630,(R (R u68 Z174 68) u100 100)⟩,⟨(R u53 Z1027 53),Z4272,Z7757,(R u53 Z1027 53)⟩,⟨(R Z1654 u128 128),Z5430,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2371 u14 14) u48 48),Z6009,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z392 1),Z3446,Z6854,(R u1 Z392 1)⟩,⟨Z1203,Z4568,Z1203,Z1203⟩,⟨(R u53 Z1887 53),(R Z5586 u126 126),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2598,Z6153,Z2598,Z2598⟩⟩,⟨⟨Z618,Z3637,Z7111,Z618⟩,⟨Z1367,(R Z5086 u126 126),Z1367,Z1367⟩,⟨Z2027,(R Z5699 u124 124),Z2027,Z2027⟩,⟨(R u53 Z2735 53),(R Z6305 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z2949 57),Z6494,(R u65 Z27 65)⟩,⟨Z901,Z3839,Z7520,Z901⟩,⟨Z1537,(R (R Z5311 u87 87) u124 124),Z1537,Z1537⟩,⟨Z2232,(R (R (R Z5869 u120 120) u124 124) u126 126),Z2232,Z2232⟩⟩,⟨⟨Z228,(R u64 Z3275 64),Z6678,Z228⟩,⟨Z1090,Z4368,Z1090,Z1090⟩,⟨Z1717,Z5472,Z1717,Z1717⟩,⟨Z2418,Z6045,Z2418,Z2418⟩⟩,⟨⟨Z456,Z3498,Z6909,Z456⟩,⟨(R u121 Z1265 121),Z4674,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1939,Z5609,Z1939,Z1939⟩,⟨Z2622,Z6193,Z2622,Z2622⟩⟩,⟨⟨(R u79 Z639 79),Z3686,(R Z7191 u80 80),(R u79 Z639 79)⟩,⟨Z1390,Z5126,Z1390,Z1390⟩,⟨(R u57 Z2086 57),(R (R Z5747 u120 120) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2755 53),(R Z6337 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z3010 57),Z6537,Z88⟩,⟨Z945,Z3879,Z7621,Z945⟩,⟨Z1580,(R Z5349 u124 124),Z1580,Z1580⟩,⟨(R Z2267 u48 48),Z5923,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3352,Z6731,(R u78 Z274 78)⟩,⟨Z1117,Z4430,Z1117,Z1117⟩,⟨(R Z1761 u100 100),Z5509,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2439,Z6081,Z2439,Z2439⟩⟩,⟨⟨Z503,Z3547,Z6990,Z503⟩,⟨Z1308,(R Z4702 u126 126),Z1308,Z1308⟩,⟨Z1969,Z5638,Z1969,Z1969⟩,⟨Z2665,Z6226,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z703 78),Z3727,Z7250,(R u78 Z703 78)⟩,⟨Z1419,(R (R Z5190 u124 124) u126 126),Z1419,Z1419⟩,⟨Z2136,(R Z5779 u120 120),Z2136,Z2136⟩,⟨(R u53 Z2810 53),Z6373,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u64 Z3070 64),Z6578,(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R Z4183 u126 126),Z7667,(R u4 Z986 4)⟩,⟨(R u64 Z1615 64),Z5403,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2319,Z5974,Z2319,Z2319⟩⟩,⟨⟨(R u4 Z341 4),Z3390,(R Z6789 u80 80),(R u4 Z341 4)⟩,⟨Z1138,Z4480,Z1138,Z1138⟩,⟨(R Z1816 u100 100),(R Z5555 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2507,Z6118,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z554 4),Z3587,Z7042,(R u4 Z554 4)⟩,⟨Z1334,(R Z4725 u124 124),Z1334,Z1334⟩,⟨Z2003,(R Z5668 u120 120),Z2003,Z2003⟩,⟨Z2690,Z6261,Z2690,Z2690⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z3757,(R Z7406 u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1450,(R Z5234 u87 87),Z1450,Z1450⟩,⟨Z2175,Z5810,Z2175,Z2175⟩,⟨(R u64 Z2879 64),Z6414,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z2936 121),Z6465,(R u1 Z13 1)⟩,⟨Z873,Z3805,(R Z7466 u80 80),Z873⟩,⟨Z1509,(R (R Z5288 u87 87) u120 120),Z1509,Z1509⟩,⟨Z2210,(R (R Z5857 u120 120) u124 124),Z2210,Z2210⟩⟩,⟨⟨(R u1 Z181 1),Z3257,Z6638,(R u1 Z181 1)⟩,⟨(R u53 Z1041 53),(R Z4304 u124 124),Z7797,(R u53 Z1041 53)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5438,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6017,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3472,Z6876,(R u65 Z415 65)⟩,⟨Z1219,(R Z4584 u126 126),Z1219,Z1219⟩,⟨(R u117 Z1905 117),Z5593,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2602,Z6162,Z2602,Z2602⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3644,Z7126,(R (R Z622 u14 14) u15 15)⟩,⟨Z1372,Z5101,Z1372,Z1372⟩,⟨Z2031,(R Z5704 u120 120),Z2031,Z2031⟩,⟨(R u117 Z2739 117),(R Z6313 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2953 57),Z6502,(R u65 Z31 65)⟩,⟨Z913,Z3859,Z7550,Z913⟩,⟨(R Z1548 u126 126),Z5326,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨Z2237,Z5874,Z2237,Z2237⟩⟩,⟨⟨(R Z250 u14 14),Z3317,Z6693,(R Z250 u14 14)⟩,⟨Z1100,Z4402,Z1100,Z1100⟩,⟨Z1724,Z5494,Z1724,Z1724⟩,⟨(R (R Z2426 u15 15) u48 48),Z6053,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R Z465 u14 14),Z3505,(R Z6934 u80 80),(R Z465 u14 14)⟩,⟨(R u121 Z1274 121),(R Z4680 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1947,(R Z5615 u126 126),Z1947,Z1947⟩,⟨Z2639,Z6197,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z685 78),Z3692,(R Z7200 u80 80),(R u78 Z685 78)⟩,⟨Z1394,(R Z5155 u126 126),Z1394,Z1394⟩,⟨(R u57 Z2100 57),(R Z5751 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2759 53),Z6349,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 Z3014 57),Z6545,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z964 u87 87),Z3884,Z7641,(R Z964 u87 87)⟩,⟨Z1586,Z5362,Z1586,Z1586⟩,⟨(R u112 Z2275 112),Z5946,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z297,Z3359,Z6742,Z297⟩,⟨Z1121,Z4452,Z1121,Z1121⟩,⟨Z1770,(R Z5517 u120 120),Z1770,Z1770⟩,⟨(R u79 Z2445 79),Z6090,(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨Z517,Z3566,Z7001,Z517⟩,⟨Z1313,(R (R Z4710 u120 120) u124 124),Z1313,Z1313⟩,⟨Z1974,Z5642,Z1974,Z1974⟩,⟨Z2671,Z6237,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z744 79),Z3733,Z7254,(R u79 Z744 79)⟩,⟨Z1423,(R (R Z5204 u87 87) u120 120),Z1423,Z1423⟩,⟨Z2154,(R (R Z5783 u120 120) u124 124),Z2154,Z2154⟩,⟨(R u53 Z2820 53),Z6382,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 (R u53 Z3110 53) 57),Z6594,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z4204 u87 87),Z7675,(R u68 Z999 68)⟩,⟨Z1620,(R Z5408 u120 120),Z1620,Z1620⟩,⟨Z2336,Z5982,Z2336,Z2336⟩⟩,⟨⟨(R u4 Z351 4),Z3417,Z6816,(R u4 Z351 4)⟩,⟨Z1153,(R Z4506 u126 126),Z1153,Z1153⟩,⟨(R u4 Z1827 4),Z5572,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6126,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z3594,Z7066,(R u4 Z561 4)⟩,⟨Z1338,(R Z4729 u126 126),Z1338,Z1338⟩,⟨Z2008,Z5675,Z2008,Z2008⟩,⟨(R (R Z2715 u100 100) u120 120),Z6270,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z3778,(R Z7423 u80 80),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1470,(R Z5242 u87 87),Z1470,Z1470⟩,⟨Z2180,(R (R Z5814 u124 124) u126 126),Z2180,Z2180⟩,⟨(R u57 Z2916 57),Z6422,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2940 121),Z6474,(R u1 Z18 1)⟩,⟨Z887,Z3823,(R Z7481 u80 80),Z887⟩,⟨Z1518,(R Z5302 u87 87),Z1518,Z1518⟩,⟨Z2219,(R Z5861 u124 124),Z2219,Z2219⟩⟩,⟨⟨(R u65 Z207 65),(R Z3261 u128 128),Z6646,(R u65 Z207 65)⟩,⟨(R u117 Z1059 117),Z4311,Z7806,(R u117 Z1059 117)⟩,⟨(R u65 Z1689 65),Z5442,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2385 112),Z6029,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z424 65),Z3481,Z6896,(R u65 Z424 65)⟩,⟨(R (R Z1231 u87 87) u120 120),Z4600,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R u117 Z1913 117),Z5597,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2608,(R Z6174 u80 80),Z2608,Z2608⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3651,Z7161,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1377,Z5115,Z1377,Z1377⟩,⟨(R Z2052 u48 48),Z5716,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2744 117),(R Z6321 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 Z2980 121),Z6513,(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z3866,Z7576,Z917⟩,⟨Z1557,Z5340,Z1557,Z1557⟩,⟨Z2241,(R Z5894 u80 80),Z2241,Z2241⟩⟩,⟨⟨(R u78 Z256 78),Z3325,Z6713,(R u78 Z256 78)⟩,⟨Z1105,(R Z4412 u124 124),Z1105,Z1105⟩,⟨Z1735,(R Z5501 u126 126),Z1735,Z1735⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6061,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩⟩,⟨⟨(R u78 Z473 78),Z3531,Z6953,(R u78 Z473 78)⟩,⟨(R u121 Z1280 121),Z4690,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1954,(R Z5622 u124 124),Z1954,Z1954⟩,⟨Z2647,Z6206,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z695 78),Z3710,Z7228,(R u78 Z695 78)⟩,⟨Z1401,(R Z5179 u120 120),Z1401,Z1401⟩,⟨(R u121 Z2117 121),(R Z5764 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2763 53),Z6357,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u121 Z3038 121),Z6553,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z969 u87 87),Z4135,Z7646,(R Z969 u87 87)⟩,⟨(R u79 Z1598 79),Z5376,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2296,Z5958,Z2296,Z2296⟩⟩,⟨⟨(R Z306 u15 15),Z3376,Z6752,(R Z306 u15 15)⟩,⟨Z1125,(R Z4460 u124 124),Z1125,Z1125⟩,⟨Z1789,(R Z5530 u126 126),Z1789,Z1789⟩,⟨(R u112 Z2482 112),Z6102,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z529,Z3575,Z7013,Z529⟩,⟨Z1319,(R (R Z4715 u120 120) u126 126),Z1319,Z1319⟩,⟨Z1982,Z5646,Z1982,Z1982⟩,⟨Z2678,Z6245,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z748 79),Z3739,Z7337,(R u79 Z748 79)⟩,⟨Z1432,(R Z5217 u87 87),Z1432,Z1432⟩,⟨Z2161,(R Z5787 u124 124),Z2161,Z2161⟩,⟨(R u117 Z2844 117),Z6394,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 (R u117 Z3142 117) 121),Z6609,(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R (R Z4242 u87 87) u124 124),Z7691,(R u68 Z1008 68)⟩,⟨(R u64 Z1624 64),(R (R Z5413 u120 120) u126 126),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2346,Z5990,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z366 68),Z3424,Z6823,(R u68 Z366 68)⟩,⟨Z1186,Z4530,Z1186,Z1186⟩,⟨(R u4 Z1834 4),(R Z5577 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z3613,(R Z7077 u80 80),(R u68 Z574 68)⟩,⟨Z1346,(R Z5058 u87 87),Z1346,Z1346⟩,⟨Z2012,(R Z5683 u120 120),Z2012,Z2012⟩,⟨(R u53 Z2722 53),Z6285,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z814 1),Z3786,(R Z7428 u80 80),(R u1 Z814 1)⟩,⟨Z1476,(R Z5246 u87 87),Z1476,Z1476⟩,⟨Z2185,(R Z5828 u120 120),Z2185,Z2185⟩,⟨(R u57 Z2920 57),Z6434,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2928 57),Z6450,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z3794,(R Z7438 u80 80),(R u65 Z843 65)⟩,⟨Z1499,(R (R Z5266 u87 87) u126 126),Z1499,Z1499⟩,⟨Z2190,(R (R Z5835 u124 124) u126 126),Z2190,Z2190⟩⟩,⟨⟨(R u68 Z168 68),(R u64 Z3174 64),Z6618,(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R Z4252 u87 87),Z7746,(R u68 Z1016 68)⟩,⟨Z1637,Z5418,Z1637,Z1637⟩,⟨Z2356,Z6001,Z2356,Z2356⟩⟩,⟨⟨(R Z384 u80 80),Z3441,Z6844,(R Z384 u80 80)⟩,⟨Z1198,(R Z4546 u126 126),Z1198,Z1198⟩,⟨(R u53 Z1874 53),(R Z5583 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2581,Z6146,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z592 68),Z3632,Z7105,(R u68 Z592 68)⟩,⟨Z1359,(R Z5072 u87 87),Z1359,Z1359⟩,⟨Z2024,(R Z5695 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2729 53),(R Z6298 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2946,Z6485,(R u65 Z24 65)⟩,⟨Z895,Z3833,Z7502,Z895⟩,⟨Z1531,(R (R (R Z5308 u87 87) u120 120) u126 126),Z1531,Z1531⟩,⟨Z2225,(R (R Z5866 u124 124) u126 126),Z2225,Z2225⟩⟩,⟨⟨(R u65 Z218 65),(R u64 Z3269 64),Z6666,(R u65 Z218 65)⟩,⟨Z1082,(R Z4362 u126 126),Z7849,Z1082⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2412,Z6038,Z2412,Z2412⟩⟩,⟨⟨Z436,Z3493,Z6904,Z436⟩,⟨(R u57 Z1239 57),(R Z4614 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1933,(R Z5606 u126 126),Z1933,Z1933⟩,⟨Z2618,Z6185,Z2618,Z2618⟩⟩,⟨⟨(R u78 Z634 78),Z3682,Z7181,(R u78 Z634 78)⟩,⟨Z1387,(R Z5123 u120 120),Z1387,Z1387⟩,⟨(R u112 Z2071 112),(R Z5729 u124 124),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2752 117),(R Z6330 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z3001 57),Z6525,(R u68 (R u65 Z63 65) 68)⟩,⟨Z941,Z3876,Z7615,Z941⟩,⟨Z1566,Z5346,Z1566,Z1566⟩,⟨(R Z2263 u48 48),Z5914,(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3339,Z6725,(R u78 Z268 78)⟩,⟨Z1114,Z4419,Z1114,Z1114⟩,⟨Z1746,(R (R Z5506 u124 124) u126 126),Z1746,Z1746⟩,⟨(R u112 (R u79 Z2436 79) 112),Z6077,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩⟩,⟨⟨(R u78 Z485 78),Z3543,Z6976,(R u78 Z485 78)⟩,⟨Z1300,(R Z4698 u124 124),Z1300,Z1300⟩,⟨Z1965,(R Z5629 u124 124),Z1965,Z1965⟩,⟨Z2661,Z6218,Z2661,Z2661⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3719,Z7246,(R (R u78 Z700 78) u80 80)⟩,⟨Z1407,(R (R Z5187 u120 120) u124 124),Z1407,Z1407⟩,⟨(R u121 Z2126 121),(R Z5776 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),Z6366,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3060,Z6570,(R u4 Z148 4)⟩,⟨(R u4 Z980 4),(R Z4176 u120 120),Z7661,(R u4 Z980 4)⟩,⟨Z1612,Z5389,Z1612,Z1612⟩,⟨Z2310,(R Z5969 u80 80),Z2310,Z2310⟩⟩,⟨⟨(R u4 Z335 4),Z3385,(R Z6786 u80 80),(R u4 Z335 4)⟩,⟨Z1134,Z4470,Z1134,Z1134⟩,⟨(R Z1813 u100 100),(R Z5547 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6113,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨Z546,Z3583,Z7032,Z546⟩,⟨Z1328,(R Z4720 u120 120),Z1328,Z1328⟩,⟨Z1995,(R Z5651 u124 124),Z1995,Z1995⟩,⟨Z2684,Z6254,Z2684,Z2684⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z3750,(R Z7398 u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1445 u124 124),(R Z5222 u87 87),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨(R u64 Z2876 64),Z6409,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2932 121),Z6458,(R u1 Z10 1)⟩,⟨(R u65 Z854 65),Z3800,(R Z7451 u80 80),(R u65 Z854 65)⟩,⟨Z1504,(R (R Z5281 u87 87) u120 120),Z1504,Z1504⟩,⟨Z2198,(R Z5854 u124 124),Z2198,Z2198⟩⟩,⟨⟨Z175,(R u64 Z3221 64),Z6633,Z175⟩,⟨(R u53 Z1030 53),(R Z4298 u120 120),Z7764,(R u53 Z1030 53)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5431,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6010,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z395 1),Z3469,Z6861,(R u1 Z395 1)⟩,⟨Z1205,Z4570,Z1205,Z1205⟩,⟨(R u53 Z1891 53),Z5588,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2599,Z6154,Z2599,Z2599⟩⟩,⟨⟨Z619,Z3639,Z7112,Z619⟩,⟨Z1368,Z5087,Z1368,Z1368⟩,⟨Z2028,(R Z5700 u126 126),Z2028,Z2028⟩,⟨(R u53 Z2736 53),(R Z6306 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z2950 57),Z6497,(R u65 Z28 65)⟩,⟨Z903,Z3840,Z7527,Z903⟩,⟨(R u78 Z1538 78),(R (R Z5312 u87 87) u126 126),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2233,(R (R Z5870 u120 120) u124 124),Z2233,Z2233⟩⟩,⟨⟨Z238,(R u64 Z3277 64),Z6681,Z238⟩,⟨Z1093,Z4372,Z1093,Z1093⟩,⟨Z1718,(R Z5479 u126 126),Z1718,Z1718⟩,⟨(R (R Z2423 u15 15) u48 48),Z6046,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3500,Z6910,(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),Z4676,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1942,Z5612,Z1942,Z1942⟩,⟨Z2623,Z6194,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z641 79),Z3689,(R Z7192 u80 80),(R u79 Z641 79)⟩,⟨Z1391,(R Z5134 u120 120),Z1391,Z1391⟩,⟨(R u57 Z2089 57),(R (R Z5748 u120 120) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2756 53),(R Z6338 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 Z3011 57),Z6538,(R u4 (R u1 Z89 1) 4)⟩,⟨Z947,Z3881,Z7633,Z947⟩,⟨(R u79 Z1582 79),(R Z5350 u126 126),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2268 u48 48),Z5926,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨Z277,Z3353,(R Z6733 u80 80),Z277⟩,⟨Z1118,Z4432,Z1118,Z1118⟩,⟨(R Z1762 u100 100),Z5510,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2441,Z6082,Z2441,Z2441⟩⟩,⟨⟨Z509,Z3548,Z6995,Z509⟩,⟨Z1310,(R Z4704 u126 126),Z1310,Z1310⟩,⟨Z1971,(R Z5639 u120 120),Z1971,Z1971⟩,⟨Z2666,Z6227,Z2666,Z2666⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z3729,Z7251,(R (R u78 Z704 78) u80 80)⟩,⟨Z1420,(R Z5191 u124 124),Z1420,Z1420⟩,⟨Z2147,(R Z5780 u124 124),Z2147,Z2147⟩,⟨(R u53 Z2817 53),Z6374,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u64 Z3071 64),Z6581,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z4184 u126 126),Z7669,(R u4 Z987 4)⟩,⟨Z1617,(R Z5404 u120 120),Z1617,Z1617⟩,⟨Z2320,Z5977,Z2320,Z2320⟩⟩,⟨⟨(R u4 Z345 4),Z3412,(R Z6791 u80 80),(R u4 Z345 4)⟩,⟨Z1146,Z4494,Z1146,Z1146⟩,⟨Z1817,(R Z5557 u126 126),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6121,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z3589,Z7043,(R u4 Z555 4)⟩,⟨Z1335,(R Z4726 u124 124),Z1335,Z1335⟩,⟨Z2004,(R Z5669 u124 124),Z2004,Z2004⟩,⟨Z2691,Z6262,Z2691,Z2691⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z3763,(R Z7409 u80 80),(R (R Z779 u14 14) u15 15)⟩,⟨Z1453,(R Z5235 u87 87),Z1453,Z1453⟩,⟨Z2176,(R (R Z5811 u120 120) u124 124),Z2176,Z2176⟩,⟨Z2882,Z6417,Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z2937 121),Z6466,(R u1 Z14 1)⟩,⟨Z879,Z3806,(R Z7469 u80 80),Z879⟩,⟨Z1511,(R (R Z5290 u87 87) u126 126),Z1511,Z1511⟩,⟨Z2212,(R (R Z5858 u120 120) u126 126),Z2212,Z2212⟩⟩,⟨⟨(R u1 Z186 1),(R Z3258 u128 128),Z6641,(R u1 Z186 1)⟩,⟨(R u53 Z1043 53),(R Z4306 u126 126),Z7800,(R u53 Z1043 53)⟩,⟨Z1659,(R Z5439 u120 120),Z1659,Z1659⟩,⟨Z2379,Z6018,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z418 65),Z3473,Z6879,(R u65 Z418 65)⟩,⟨Z1222,Z4585,Z1222,Z1222⟩,⟨(R u117 Z1907 117),(R Z5594 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2605,Z6169,Z2605,Z2605⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3645,Z7135,(R (R Z623 u14 14) u15 15)⟩,⟨Z1373,Z5102,Z1373,Z1373⟩,⟨Z2033,(R (R Z5705 u124 124) u126 126),Z2033,Z2033⟩,⟨(R u117 Z2740 117),(R Z6314 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2954 57),Z6505,(R u65 Z32 65)⟩,⟨Z914,Z3860,Z7567,Z914⟩,⟨Z1553,Z5327,Z1553,Z1553⟩,⟨Z2238,Z5878,Z2238,Z2238⟩⟩,⟨⟨Z251,Z3319,Z6694,Z251⟩,⟨Z1101,(R Z4406 u120 120),Z1101,Z1101⟩,⟨Z1726,(R Z5495 u120 120),Z1726,Z1726⟩,⟨(R u112 Z2428 112),Z6054,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z466 u14 14),Z3506,(R Z6940 u80 80),(R Z466 u14 14)⟩,⟨(R u121 Z1276 121),(R Z4682 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1948,Z5616,Z1948,Z1948⟩,⟨Z2644,Z6201,Z2644,Z2644⟩⟩,⟨⟨(R u78 Z686 78),Z3696,Z7205,(R u78 Z686 78)⟩,⟨Z1395,Z5156,Z1395,Z1395⟩,⟨(R u57 Z2102 57),(R Z5752 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2760 53),Z6350,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 Z3015 57),Z6546,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z966 u87 87),Z3885,Z7643,(R Z966 u87 87)⟩,⟨(R u79 Z1589 79),Z5368,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u112 Z2281 112),Z5953,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R Z302 u15 15),Z3372,Z6743,(R Z302 u15 15)⟩,⟨Z1122,(R Z4454 u120 120),Z1122,Z1122⟩,⟨Z1782,(R Z5518 u124 124),Z1782,Z1782⟩,⟨(R u79 Z2446 79),Z6093,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R Z518 u15 15),Z3568,Z7007,(R Z518 u15 15)⟩,⟨Z1315,(R (R Z4712 u120 120) u124 124),Z1315,Z1315⟩,⟨Z1975,(R Z5643 u120 120),Z1975,Z1975⟩,⟨Z2672,Z6238,Z2672,Z2672⟩⟩,⟨⟨(R u79 Z745 79),Z3735,Z7255,(R u79 Z745 79)⟩,⟨Z1425,(R Z5207 u87 87),Z1425,Z1425⟩,⟨Z2157,(R (R Z5784 u120 120) u126 126),Z2157,Z2157⟩,⟨(R u53 Z2821 53),Z6385,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 (R u53 Z3116 53) 57),Z6601,(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R Z4236 u87 87),Z7676,(R u68 Z1002 68)⟩,⟨(R u64 Z1621 64),(R Z5409 u124 124),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2342,Z5985,Z2342,Z2342⟩⟩,⟨⟨(R u4 Z352 4),Z3418,Z6819,(R u4 Z352 4)⟩,⟨Z1155,Z4509,Z1155,Z1155⟩,⟨(R u4 Z1828 4),(R Z5573 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6129,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z3595,(R Z7068 u80 80),(R u4 Z563 4)⟩,⟨Z1339,(R Z4730 u126 126),Z1339,Z1339⟩,⟨Z2009,(R Z5676 u120 120),Z2009,Z2009⟩,⟨(R (R Z2716 u100 100) u124 124),Z6273,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z3780,(R Z7424 u80 80),(R (R Z783 u15 15) u48 48)⟩,⟨Z1471,(R (R Z5243 u87 87) u120 120),Z1471,Z1471⟩,⟨Z2182,(R Z5815 u124 124),Z2182,Z2182⟩,⟨(R u57 Z2917 57),Z6426,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2942 121),Z6477,(R u65 Z20 65)⟩,⟨Z888,Z3827,(R Z7484 u80 80),Z888⟩,⟨(R Z1523 u14 14),(R (R Z5304 u87 87) u124 124),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2220,(R Z5862 u126 126),Z2220,Z2220⟩⟩,⟨⟨(R u65 Z208 65),Z3263,Z6654,(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),Z4320,Z7813,(R u117 Z1067 117)⟩,⟨(R u65 Z1692 65),(R Z5452 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6030,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u65 Z427 65),Z3483,Z6897,(R u65 Z427 65)⟩,⟨(R (R Z1232 u87 87) u120 120),Z4604,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u117 Z1914 117),Z5602,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2609,Z6177,Z2609,Z2609⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3671,Z7165,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1379,Z5117,Z1379,Z1379⟩,⟨(R Z2055 u48 48),(R Z5721 u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2745 117),(R Z6322 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z2981 121),Z6514,(R u4 (R u1 Z37 1) 4)⟩,⟨Z922,Z3868,Z7586,Z922⟩,⟨Z1558,Z5341,Z1558,Z1558⟩,⟨Z2242,Z5898,Z2242,Z2242⟩⟩,⟨⟨Z258,Z3327,(R Z6716 u80 80),Z258⟩,⟨Z1107,(R Z4414 u126 126),Z1107,Z1107⟩,⟨Z1736,Z5502,Z1736,Z1736⟩,⟨(R u112 Z2432 112),Z6069,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z476,Z3534,Z6957,Z476⟩,⟨Z1282,(R Z4693 u120 120),Z1282,Z1282⟩,⟨Z1957,(R Z5623 u126 126),Z1957,Z1957⟩,⟨Z2648,Z6210,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z696 78),Z3712,Z7231,(R u78 Z696 78)⟩,⟨Z1403,(R Z5180 u124 124),Z1403,Z1403⟩,⟨(R u121 Z2119 121),(R Z5765 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2785 117),Z6358,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u121 Z3039 121),Z6557,(R u4 Z144 4)⟩,⟨Z970,Z4140,Z7648,Z970⟩,⟨(R Z1601 u87 87),(R Z5379 u124 124),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2297,Z5961,Z2297,Z2297⟩⟩,⟨⟨(R u79 Z316 79),Z3378,Z6754,(R u79 Z316 79)⟩,⟨Z1126,(R Z4462 u126 126),Z1126,Z1126⟩,⟨Z1790,Z5531,Z1790,Z1790⟩,⟨(R u112 Z2485 112),Z6105,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u79 Z531 79),Z3577,Z7014,(R u79 Z531 79)⟩,⟨Z1320,(R (R Z4716 u120 120) u126 126),Z1320,Z1320⟩,⟨Z1984,(R (R Z5647 u120 120) u124 124),Z1984,Z1984⟩,⟨Z2679,Z6246,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z749 79),Z3741,Z7339,(R u79 Z749 79)⟩,⟨Z1441,(R (R Z5218 u87 87) u120 120),Z1441,Z1441⟩,⟨Z2163,(R Z5788 u126 126),Z2163,Z2163⟩,⟨(R u117 Z2846 117),Z6401,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u121 (R u117 Z3148 117) 121),Z6610,(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R (R Z4246 u87 87) u126 126),Z7693,(R u68 Z1010 68)⟩,⟨(R u64 Z1625 64),(R Z5414 u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2347,Z5993,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z367 68),Z3425,Z6825,(R u68 Z367 68)⟩,⟨Z1191,Z4534,Z1191,Z1191⟩,⟨(R u4 Z1836 4),(R Z5578 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,Z6137,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z580 68),Z3620,(R Z7080 u80 80),(R u68 Z580 68)⟩,⟨Z1347,(R Z5059 u87 87),Z1347,Z1347⟩,⟨Z2013,(R Z5684 u124 124),Z2013,Z2013⟩,⟨(R u53 Z2724 53),Z6286,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z817 1),Z3787,(R Z7430 u80 80),(R u1 Z817 1)⟩,⟨Z1495,(R (R Z5256 u87 87) u126 126),Z1495,Z1495⟩,⟨Z2186,(R Z5830 u126 126),Z2186,Z2186⟩,⟨(R u57 Z2921 57),Z6438,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2929 57),Z6453,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z3795,(R Z7439 u80 80),(R u65 Z845 65)⟩,⟨Z1500,(R Z5267 u87 87),Z1500,Z1500⟩,⟨Z2194,(R Z5836 u124 124),Z2194,Z2194⟩⟩,⟨⟨(R u68 Z169 68),Z3183,Z6621,(R u68 Z169 68)⟩,⟨Z1018,Z4256,Z7750,Z1018⟩,⟨Z1643,(R Z5428 u124 124),Z1643,Z1643⟩,⟨Z2365,Z6002,Z2365,Z2365⟩⟩,⟨⟨Z387,Z3443,Z6846,Z387⟩,⟨Z1200,(R Z4548 u126 126),Z1200,Z1200⟩,⟨(R u53 Z1879 53),(R (R Z5584 u124 124) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2582,Z6149,Z2582,Z2582⟩⟩,⟨⟨(R Z595 u80 80),Z3633,Z7107,(R Z595 u80 80)⟩,⟨Z1363,Z5074,Z1363,Z1363⟩,⟨Z2025,(R Z5696 u126 126),Z2025,Z2025⟩,⟨(R u53 Z2731 53),(R Z6301 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z2947 57),Z6486,(R u65 Z25 65)⟩,⟨Z897,Z3835,Z7508,Z897⟩,⟨(R u78 Z1532 78),(R (R Z5309 u87 87) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2226,(R Z5867 u124 124),Z2226,Z2226⟩⟩,⟨⟨(R u65 Z219 65),(R u64 Z3271 64),Z6673,(R u65 Z219 65)⟩,⟨Z1087,(R Z4364 u126 126),Z1087,Z1087⟩,⟨Z1706,(R Z5469 u120 120),Z1706,Z1706⟩,⟨Z2413,(R Z6041 u80 80),Z2413,Z2413⟩⟩,⟨⟨Z440,Z3495,Z6905,Z440⟩,⟨(R u57 Z1242 57),(R Z4616 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1935,Z5607,Z1935,Z1935⟩,⟨Z2620,Z6186,Z2620,Z2620⟩⟩,⟨⟨(R u78 Z635 78),Z3683,(R Z7188 u80 80),(R u78 Z635 78)⟩,⟨Z1388,(R Z5124 u124 124),Z1388,Z1388⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5730 u126 126),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z2753,(R Z6333 u80 80),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z3002 57),Z6526,(R u68 (R u65 Z64 65) 68)⟩,⟨Z942,Z3877,Z7616,Z942⟩,⟨Z1568,Z5347,Z1568,Z1568⟩,⟨(R Z2264 u48 48),Z5918,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u78 Z269 78),Z3341,Z6728,(R u78 Z269 78)⟩,⟨Z1115,Z4420,Z1115,Z1115⟩,⟨Z1755,(R Z5507 u124 124),Z1755,Z1755⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6078,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩⟩,⟨⟨Z490,Z3545,Z6980,Z490⟩,⟨Z1302,(R Z4700 u124 124),Z1302,Z1302⟩,⟨Z1966,(R Z5630 u126 126),Z1966,Z1966⟩,⟨Z2662,Z6222,Z2662,Z2662⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z3725,Z7248,(R (R u78 Z701 78) u80 80)⟩,⟨Z1415,(R (R Z5188 u120 120) u126 126),Z1415,Z1415⟩,⟨(R u121 Z2128 121),(R Z5777 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),Z6369,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3061,Z6573,(R u4 Z150 4)⟩,⟨(R u4 Z982 4),(R Z4178 u124 124),Z7663,(R u4 Z982 4)⟩,⟨(R u64 Z1613 64),(R Z5394 u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2316,(R Z5970 u80 80),Z2316,Z2316⟩⟩,⟨⟨(R u4 Z339 4),Z3386,(R Z6787 u80 80),(R u4 Z339 4)⟩,⟨Z1135,Z4472,Z1135,Z1135⟩,⟨(R Z1814 u100 100),(R Z5549 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6114,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z3585,(R Z7038 u80 80),(R u4 Z548 4)⟩,⟨Z1330,(R (R Z4722 u124 124) u126 126),Z1330,Z1330⟩,⟨Z1998,(R Z5652 u126 126),Z1998,Z1998⟩,⟨Z2688,Z6257,Z2688,Z2688⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z3753,(R Z7399 u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R Z1446 u124 124),(R (R Z5232 u87 87) u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2173,(R Z5808 u124 124),Z2173,Z2173⟩,⟨(R u64 Z2877 64),Z6410,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2933 121),Z6461,(R u1 Z11 1)⟩,⟨Z859,Z3801,(R Z7459 u80 80),Z859⟩,⟨Z1505,(R (R Z5283 u87 87) u126 126),Z1505,Z1505⟩,⟨Z2206,(R Z5855 u126 126),Z2206,Z2206⟩⟩,⟨⟨(R u1 Z176 1),Z3237,Z6634,(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R Z4300 u120 120),Z7780,(R u53 Z1032 53)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5432,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u112 Z2375 112),Z6013,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3470,Z6867,(R u1 Z396 1)⟩,⟨Z1207,(R Z4574 u120 120),Z1207,Z1207⟩,⟨(R u117 Z1900 117),Z5589,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2600,Z6157,Z2600,Z2600⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3641,Z7114,(R (R Z620 u14 14) u15 15)⟩,⟨Z1369,Z5088,Z1369,Z1369⟩,⟨Z2029,(R (R Z5702 u120 120) u124 124),Z2029,Z2029⟩,⟨(R u117 Z2737 117),(R Z6309 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z2951 57),Z6498,(R u65 Z29 65)⟩,⟨Z908,Z3841,Z7529,Z908⟩,⟨(R u78 Z1540 78),Z5314,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2235,(R (R Z5871 u120 120) u126 126),Z2235,Z2235⟩⟩,⟨⟨Z244,(R u64 Z3279 64),Z6682,Z244⟩,⟨Z1098,Z4378,Z1098,Z1098⟩,⟨Z1720,(R Z5484 u120 120),Z1720,Z1720⟩,⟨(R (R Z2424 u15 15) u48 48),Z6049,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩⟩,⟨⟨(R Z462 u14 14),Z3501,Z6913,(R Z462 u14 14)⟩,⟨(R u121 Z1270 121),(R Z4678 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1943,(R Z5613 u120 120),Z1943,Z1943⟩,⟨Z2634,Z6195,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z683 78),Z3690,(R Z7195 u80 80),(R u78 Z683 78)⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨(R u57 Z2095 57),(R Z5749 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2757 53),(R Z6341 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 Z3012 57),Z6541,(R u4 (R u1 Z90 1) 4)⟩,⟨Z952,Z3882,Z7637,Z952⟩,⟨Z1583,Z5351,Z1583,Z1583⟩,⟨(R u112 Z2269 112),Z5934,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z281,Z3355,Z6736,Z281⟩,⟨Z1119,Z4436,Z1119,Z1119⟩,⟨(R Z1764 u100 100),Z5512,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u79 Z2443 79),Z6085,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R Z514 u15 15),Z3550,Z6997,(R Z514 u15 15)⟩,⟨Z1311,Z4706,Z1311,Z1311⟩,⟨Z1972,(R Z5640 u124 124),Z1972,Z1972⟩,⟨Z2667,(R Z6233 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z742 79),Z3730,Z7252,(R u79 Z742 79)⟩,⟨Z1421,(R Z5192 u126 126),Z1421,Z1421⟩,⟨Z2149,(R Z5781 u126 126),Z2149,Z2149⟩,⟨(R u53 Z2818 53),Z6378,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3072,Z6589,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z4185,Z7671,(R u4 Z989 4)⟩,⟨Z1618,(R Z5405 u124 124),Z1618,Z1618⟩,⟨Z2321,Z5978,Z2321,Z2321⟩⟩,⟨⟨(R u4 Z346 4),Z3413,Z6800,(R u4 Z346 4)⟩,⟨Z1147,(R Z4498 u120 120),Z1147,Z1147⟩,⟨(R u4 Z1822 4),(R Z5562 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6122,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z3591,Z7048,(R u4 Z557 4)⟩,⟨Z1336,(R Z4727 u124 124),Z1336,Z1336⟩,⟨Z2005,(R Z5670 u126 126),Z2005,Z2005⟩,⟨Z2696,Z6265,Z2696,Z2696⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z3775,(R Z7411 u80 80),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1455,(R Z5236 u87 87),Z1455,Z1455⟩,⟨Z2177,(R (R Z5812 u120 120) u126 126),Z2177,Z2177⟩,⟨(R u57 Z2914 57),Z6418,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2938 121),Z6470,(R u1 Z15 1)⟩,⟨Z882,Z3808,(R Z7472 u80 80),Z882⟩,⟨Z1513,(R Z5298 u87 87),Z1513,Z1513⟩,⟨Z2213,(R Z5859 u120 120),Z2213,Z2213⟩⟩,⟨⟨(R u65 Z202 65),(R Z3259 u128 128),Z6642,(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),Z4309,Z7801,(R u117 Z1056 117)⟩,⟨(R u1 Z1663 1),(R Z5440 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2381 78),Z6021,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u65 Z421 65),Z3475,Z6884,(R u65 Z421 65)⟩,⟨(R Z1229 u87 87),Z4586,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u117 Z1909 117),(R Z5595 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2606,Z6170,Z2606,Z2606⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3647,Z7143,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1374,(R Z5113 u126 126),Z1374,Z1374⟩,⟨Z2042,(R Z5706 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2741 117),(R Z6317 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2955 57),Z6506,(R u65 Z33 65)⟩,⟨Z915,Z3861,Z7571,Z915⟩,⟨Z1554,(R Z5338 u126 126),Z1554,Z1554⟩,⟨Z2239,Z5882,Z2239,Z2239⟩⟩,⟨⟨(R Z253 u14 14),Z3321,Z6701,(R Z253 u14 14)⟩,⟨Z1103,(R Z4408 u120 120),Z1103,Z1103⟩,⟨Z1729,(R Z5497 u126 126),Z1729,Z1729⟩,⟨(R u112 Z2429 112),Z6057,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u78 Z467 78),Z3527,(R Z6941 u80 80),(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),(R Z4684 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1949,Z5619,Z1949,Z1949⟩,⟨Z2645,Z6202,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z687 78),Z3707,Z7213,(R u78 Z687 78)⟩,⟨Z1396,Z5164,Z1396,Z1396⟩,⟨(R u121 Z2112 121),(R Z5759 u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2761 53),Z6353,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u121 Z3036 121),Z6549,(R u68 (R u65 Z116 65) 68)⟩,⟨Z967,Z3886,Z7644,Z967⟩,⟨(R u79 Z1591 79),Z5372,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5954,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R Z303 u15 15),Z3373,Z6746,(R Z303 u15 15)⟩,⟨Z1123,(R Z4456 u120 120),Z1123,Z1123⟩,⟨Z1787,(R Z5519 u126 126),Z1787,Z1787⟩,⟨(R u79 Z2447 79),Z6094,(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨(R u79 Z525 79),Z3570,Z7009,(R u79 Z525 79)⟩,⟨Z1316,(R (R Z4713 u120 120) u126 126),Z1316,Z1316⟩,⟨Z1976,(R Z5644 u124 124),Z1976,Z1976⟩,⟨Z2673,Z6241,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z746 79),Z3737,Z7288,(R u79 Z746 79)⟩,⟨Z1426,(R Z5208 u87 87),Z1426,Z1426⟩,⟨Z2159,(R Z5785 u120 120),Z2159,Z2159⟩,⟨(R u53 Z2822 53),Z6390,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u57 (R u53 Z3122 53) 57),Z6602,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R (R Z4238 u87 87) u120 120),Z7682,(R u68 Z1004 68)⟩,⟨(R u64 Z1622 64),Z5411,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2344,Z5986,Z2344,Z2344⟩⟩,⟨⟨(R u4 Z353 4),Z3420,Z6821,(R u4 Z353 4)⟩,⟨Z1182,Z4511,Z1182,Z1182⟩,⟨(R u4 Z1831 4),(R Z5575 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6130,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z3596,(R Z7070 u80 80),(R u4 Z564 4)⟩,⟨Z1340,(R Z4731 u126 126),Z1340,Z1340⟩,⟨Z2010,(R Z5677 u124 124),Z2010,Z2010⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z6277,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z3782,(R Z7426 u80 80),(R (R Z784 u14 14) u48 48)⟩,⟨Z1472,(R (R Z5244 u87 87) u124 124),Z1472,Z1472⟩,⟨Z2183,(R Z5816 u126 126),Z2183,Z2183⟩,⟨(R u57 Z2918 57),Z6429,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2943 121),Z6478,(R u65 Z21 65)⟩,⟨Z889,Z3828,(R Z7486 u80 80),Z889⟩,⟨Z1527,(R (R Z5305 u87 87) u126 126),Z1527,Z1527⟩,⟨Z2222,(R (R Z5863 u120 120) u124 124),Z2222,Z2222⟩⟩,⟨⟨(R u65 Z212 65),(R u64 Z3265 64),Z6658,(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R Z4354 u120 120),Z7821,(R u117 Z1069 117)⟩,⟨(R u65 Z1694 65),Z5453,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6033,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3488,Z6898,(R u65 Z428 65)⟩,⟨(R (R Z1233 u87 87) u120 120),(R Z4606 u120 120),(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨(R u117 Z1917 117),Z5603,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2610,Z6178,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z631 78),Z3674,Z7168,(R u78 Z631 78)⟩,⟨Z1381,Z5118,Z1381,Z1381⟩,⟨(R Z2056 u48 48),(R Z5722 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2747 117),(R Z6325 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z2982 121),Z6517,(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z3873,Z7593,Z935⟩,⟨Z1560,Z5342,Z1560,Z1560⟩,⟨Z2245,Z5902,Z2245,Z2245⟩⟩,⟨⟨(R u78 Z262 78),Z3331,Z6719,(R u78 Z262 78)⟩,⟨Z1108,(R Z4416 u126 126),Z1108,Z1108⟩,⟨Z1737,(R (R Z5503 u120 120) u124 124),Z1737,Z1737⟩,⟨(R u112 Z2433 112),Z6070,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u78 Z478 78),Z3538,Z6964,(R u78 Z478 78)⟩,⟨Z1288,(R Z4694 u120 120),Z1288,Z1288⟩,⟨Z1961,Z5626,Z1961,Z1961⟩,⟨Z2649,Z6213,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z697 78),Z3713,Z7234,(R u78 Z697 78)⟩,⟨Z1404,(R Z5181 u126 126),Z1404,Z1404⟩,⟨(R u121 Z2121 121),(R Z5766 u126 126),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2786 117),Z6361,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u121 Z3040 121),Z6561,(R u4 Z145 4)⟩,⟨(R u4 Z973 4),Z4142,Z7650,(R u4 Z973 4)⟩,⟨Z1606,(R Z5380 u126 126),Z1606,Z1606⟩,⟨Z2299,Z5962,Z2299,Z2299⟩⟩,⟨⟨(R u79 Z322 79),Z3380,Z6762,(R u79 Z322 79)⟩,⟨Z1127,(R Z4464 u126 126),Z1127,Z1127⟩,⟨Z1791,(R Z5538 u120 120),Z1791,Z1791⟩,⟨(R u112 Z2491 112),Z6106,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u79 Z532 79),Z3579,Z7020,(R u79 Z532 79)⟩,⟨Z1322,(R Z4717 u120 120),Z1322,Z1322⟩,⟨Z1985,(R (R Z5648 u120 120) u126 126),Z1985,Z1985⟩,⟨Z2680,Z6249,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z750 79),Z3742,Z7341,(R u79 Z750 79)⟩,⟨(R Z1442 u124 124),(R (R Z5219 u87 87) u124 124),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2164,(R Z5792 u120 120),Z2164,Z2164⟩,⟨Z2865,Z6402,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u121 (R u117 Z3149 117) 121),Z6613,(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R Z4248 u87 87) u126 126),Z7695,(R u68 Z1012 68)⟩,⟨(R u64 Z1626 64),(R (R Z5415 u124 124) u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2348,Z5994,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z372 68),Z3427,Z6826,(R u68 Z372 68)⟩,⟨Z1193,(R Z4538 u120 120),Z1193,Z1193⟩,⟨(R u4 Z1837 4),(R Z5579 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2572,Z6138,Z2572,Z2572⟩⟩,⟨⟨(R u68 Z581 68),Z3621,Z7083,(R u68 Z581 68)⟩,⟨Z1348,(R Z5060 u87 87),Z1348,Z1348⟩,⟨Z2016,Z5686,Z2016,Z2016⟩,⟨(R u53 Z2725 53),(R Z6293 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z819 1),Z3789,(R Z7431 u80 80),(R u1 Z819 1)⟩,⟨Z1496,(R Z5257 u87 87),Z1496,Z1496⟩,⟨Z2187,(R (R Z5832 u120 120) u124 124),Z2187,Z2187⟩,⟨(R u57 Z2922 57),Z6441,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2930 121),Z6454,(R u1 Z8 1)⟩,⟨(R u65 Z849 65),Z3797,(R Z7442 u80 80),(R u65 Z849 65)⟩,⟨Z1501,(R (R Z5275 u87 87) u126 126),Z1501,Z1501⟩,⟨Z2195,(R Z5837 u126 126),Z2195,Z2195⟩⟩,⟨⟨(R u68 Z171 68),Z3211,Z6622,(R u68 Z171 68)⟩,⟨Z1023,Z4264,Z7752,Z1023⟩,⟨(R Z1653 u80 80),(R Z5429 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6006,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z389 1),Z3445,Z6850,(R u1 Z389 1)⟩,⟨Z1202,Z4556,Z1202,Z1202⟩,⟨(R u53 Z1885 53),(R Z5585 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2585,Z6150,Z2585,Z2585⟩⟩,⟨⟨Z599,Z3635,Z7108,Z599⟩,⟨Z1364,Z5075,Z1364,Z1364⟩,⟨Z2026,(R Z5698 u120 120),Z2026,Z2026⟩,⟨(R u53 Z2732 53),(R Z6302 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2948 57),Z6493,(R u65 Z26 65)⟩,⟨Z899,Z3837,Z7510,Z899⟩,⟨(R u78 Z1534 78),(R (R (R Z5310 u87 87) u124 124) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2230,(R Z5868 u126 126),Z2230,Z2230⟩⟩,⟨⟨Z225,(R u64 Z3273 64),Z6674,Z225⟩,⟨Z1088,Z4366,Z1088,Z1088⟩,⟨Z1712,(R Z5471 u126 126),Z1712,Z1712⟩,⟨Z2415,(R Z6042 u80 80),Z2415,Z2415⟩⟩,⟨⟨Z450,Z3496,Z6907,Z450⟩,⟨(R u57 Z1248 57),(R Z4634 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1937,Z5608,Z1937,Z1937⟩,⟨Z2621,Z6189,Z2621,Z2621⟩⟩,⟨⟨(R u79 Z637 79),Z3684,(R Z7190 u80 80),(R u79 Z637 79)⟩,⟨Z1389,(R Z5125 u126 126),Z1389,Z1389⟩,⟨Z2083,(R Z5745 u126 126),Z2083,Z2083⟩,⟨(R u53 Z2754 53),(R Z6334 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z3003 57),Z6533,(R u68 (R u65 Z65 65) 68)⟩,⟨Z943,Z3878,Z7620,Z943⟩,⟨Z1571,(R Z5348 u120 120),Z1571,Z1571⟩,⟨(R Z2265 u48 48),Z5922,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨Z270,Z3351,Z6729,Z270⟩,⟨Z1116,Z4428,Z1116,Z1116⟩,⟨(R Z1760 u100 100),(R Z5508 u126 126),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2438,Z6079,Z2438,Z2438⟩⟩,⟨⟨Z493,Z3546,Z6986,Z493⟩,⟨Z1305,(R Z4701 u126 126),Z1305,Z1305⟩,⟨Z1968,Z5631,Z1968,Z1968⟩,⟨Z2663,Z6225,Z2663,Z2663⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z3726,Z7249,(R (R u78 Z702 78) u80 80)⟩,⟨Z1418,(R Z5189 u120 120),Z1418,Z1418⟩,⟨Z2131,Z5778,Z2131,Z2131⟩,⟨(R u53 Z2809 53),Z6370,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u64 Z3069 64),Z6574,(R u4 Z151 4)⟩,⟨(R u4 Z984 4),(R Z4182 u126 126),Z7665,(R u4 Z984 4)⟩,⟨Z1614,Z5396,Z1614,Z1614⟩,⟨Z2318,Z5973,Z2318,Z2318⟩⟩,⟨⟨(R u4 Z340 4),Z3388,(R Z6788 u80 80),(R u4 Z340 4)⟩,⟨Z1137,Z4478,Z1137,Z1137⟩,⟨(R Z1815 u100 100),Z5550,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6117,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z3586,Z7041,(R u4 Z551 4)⟩,⟨Z1331,(R (R Z4724 u124 124) u126 126),Z1331,Z1331⟩,⟨Z2001,(R Z5659 u120 120),Z2001,Z2001⟩,⟨Z2689,Z6258,Z2689,Z2689⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z3756,(R Z7400 u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1447,(R (R Z5233 u87 87) u126 126),Z1447,Z1447⟩,⟨Z2174,(R Z5809 u126 126),Z2174,Z2174⟩,⟨Z2878,Z6413,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2934 121),Z6462,(R u1 Z12 1)⟩,⟨Z864,Z3803,(R Z7461 u80 80),Z864⟩,⟨Z1507,(R Z5287 u87 87),Z1507,Z1507⟩,⟨Z2207,Z5856,Z2207,Z2207⟩⟩,⟨⟨(R u1 Z180 1),Z3255,Z6637,(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z4302 u124 124),Z7794,(R u53 Z1038 53)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5434,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u112 Z2376 112),Z6014,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3471,Z6872,(R u1 Z398 1)⟩,⟨Z1208,(R Z4582 u126 126),Z1208,Z1208⟩,⟨(R u117 Z1903 117),Z5590,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2601,Z6161,Z2601,Z2601⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3642,Z7116,(R (R Z621 u14 14) u15 15)⟩,⟨Z1370,Z5089,Z1370,Z1370⟩,⟨Z2030,(R (R Z5703 u120 120) u126 126),Z2030,Z2030⟩,⟨(R u117 Z2738 117),(R Z6310 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z2952 57),Z6501,(R u65 Z30 65)⟩,⟨Z911,Z3854,Z7533,Z911⟩,⟨(R u78 Z1543 78),(R Z5325 u126 126),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2236,(R (R Z5872 u124 124) u126 126),Z2236,Z2236⟩⟩,⟨⟨(R Z249 u14 14),(R u64 Z3282 64),Z6690,(R Z249 u14 14)⟩,⟨Z1099,Z4386,Z1099,Z1099⟩,⟨Z1723,(R Z5486 u126 126),Z1723,Z1723⟩,⟨(R (R Z2425 u15 15) u48 48),Z6050,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩⟩,⟨⟨Z464,Z3503,(R Z6932 u80 80),Z464⟩,⟨(R u121 Z1271 121),(R Z4679 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1945,(R Z5614 u124 124),Z1945,Z1945⟩,⟨Z2635,Z6196,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z684 78),Z3691,(R Z7197 u80 80),(R u78 Z684 78)⟩,⟨Z1393,Z5147,Z1393,Z1393⟩,⟨(R u57 Z2097 57),(R (R Z5750 u124 124) u126 126),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2758 53),(R Z6342 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u57 Z3013 57),Z6542,(R u4 (R u1 Z91 1) 4)⟩,⟨Z958,Z3883,Z7639,Z958⟩,⟨(R u79 Z1585 79),(R Z5360 u124 124),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2272,Z5938,Z2272,Z2272⟩⟩,⟨⟨Z291,Z3357,Z6740,Z291⟩,⟨Z1120,Z4440,Z1120,Z1120⟩,⟨Z1765,Z5513,Z1765,Z1765⟩,⟨Z2444,Z6086,Z2444,Z2444⟩⟩,⟨⟨(R Z515 u15 15),Z3563,Z6999,(R Z515 u15 15)⟩,⟨Z1312,Z4708,Z1312,Z1312⟩,⟨Z1973,(R Z5641 u126 126),Z1973,Z1973⟩,⟨Z2668,(R Z6234 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z743 79),Z3732,Z7253,(R u79 Z743 79)⟩,⟨Z1422,(R Z5202 u87 87),Z1422,Z1422⟩,⟨Z2151,Z5782,Z2151,Z2151⟩,⟨(R u53 Z2819 53),Z6381,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3076,Z6593,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),Z4187,Z7674,(R u4 Z990 4)⟩,⟨(R u64 Z1619 64),Z5407,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2330,Z5981,Z2330,Z2330⟩⟩,⟨⟨(R u4 Z347 4),Z3415,Z6812,(R u4 Z347 4)⟩,⟨Z1151,(R Z4502 u124 124),Z1151,Z1151⟩,⟨(R u4 Z1825 4),(R Z5564 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6125,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z3593,Z7051,(R u4 Z560 4)⟩,⟨Z1337,(R Z4728 u124 124),Z1337,Z1337⟩,⟨Z2007,Z5671,Z2007,Z2007⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6266,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),Z3776,(R Z7421 u80 80),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1469,(R Z5239 u87 87),Z1469,Z1469⟩,⟨Z2178,(R Z5813 u120 120),Z2178,Z2178⟩,⟨(R u57 Z2915 57),Z6421,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2939 121),Z6473,(R u1 Z16 1)⟩,⟨Z885,Z3809,(R Z7477 u80 80),Z885⟩,⟨Z1515,(R (R Z5299 u87 87) u120 120),Z1515,Z1515⟩,⟨Z2217,(R (R Z5860 u124 124) u126 126),Z2217,Z2217⟩⟩,⟨⟨(R u65 Z206 65),(R Z3260 u128 128),Z6645,(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),Z4310,Z7805,(R u117 Z1058 117)⟩,⟨Z1680,(R Z5441 u126 126),Z1680,Z1680⟩,⟨(R u78 Z2383 78),Z6022,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z422 65),Z3477,Z6895,(R u65 Z422 65)⟩,⟨(R (R Z1230 u87 87) u120 120),Z4587,(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨(R u117 Z1911 117),(R Z5596 u126 126),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2607,(R Z6173 u80 80),Z2607,Z2607⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3649,Z7156,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1375,Z5114,Z1375,Z1375⟩,⟨Z2046,(R Z5707 u126 126),Z2046,Z2046⟩,⟨(R u117 Z2742 117),(R Z6318 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z2956 57),Z6510,(R u65 Z34 65)⟩,⟨Z916,Z3862,Z7574,Z916⟩,⟨Z1555,Z5339,Z1555,Z1555⟩,⟨Z2240,Z5890,Z2240,Z2240⟩⟩,⟨⟨(R Z254 u14 14),Z3323,Z6702,(R Z254 u14 14)⟩,⟨Z1104,(R Z4410 u124 124),Z1104,Z1104⟩,⟨Z1734,Z5498,Z1734,Z1734⟩,⟨(R u112 Z2430 112),Z6058,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u78 Z472 78),Z3530,(R Z6944 u80 80),(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R Z4686 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1951,(R Z5621 u120 120),Z1951,Z1951⟩,⟨Z2646,Z6205,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z688 78),Z3708,Z7217,(R u78 Z688 78)⟩,⟨Z1398,(R Z5168 u120 120),Z1398,Z1398⟩,⟨(R u121 Z2115 121),Z5762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2762 53),Z6354,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u121 Z3037 121),Z6550,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z968 u87 87),(R Z4124 u87 87),Z7645,(R Z968 u87 87)⟩,⟨(R u79 Z1595 79),Z5374,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2295,Z5957,Z2295,Z2295⟩⟩,⟨⟨Z304,Z3375,(R Z6749 u80 80),Z304⟩,⟨Z1124,(R Z4458 u124 124),Z1124,Z1124⟩,⟨Z1788,Z5520,Z1788,Z1788⟩,⟨(R u112 Z2481 112),Z6101,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u79 Z526 79),Z3574,Z7010,(R u79 Z526 79)⟩,⟨Z1317,(R (R Z4714 u120 120) u126 126),Z1317,Z1317⟩,⟨Z1977,(R Z5645 u126 126),Z1977,Z1977⟩,⟨Z2677,Z6242,Z2677,Z2677⟩⟩,⟨⟨(R u79 Z747 79),Z3738,(R Z7305 u80 80),(R u79 Z747 79)⟩,⟨Z1431,(R Z5209 u87 87),Z1431,Z1431⟩,⟨Z2160,(R (R Z5786 u124 124) u126 126),Z2160,Z2160⟩,⟨(R u117 Z2843 117),Z6393,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u57 (R u53 Z3123 53) 57),Z6606,(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R (R Z4240 u87 87) u120 120),Z7683,(R u68 Z1006 68)⟩,⟨Z1623,(R (R Z5412 u120 120) u124 124),Z1623,Z1623⟩,⟨Z2345,Z5989,Z2345,Z2345⟩⟩,⟨⟨(R u68 Z361 68),Z3422,Z6822,(R u68 Z361 68)⟩,⟨Z1184,Z4520,Z1184,Z1184⟩,⟨(R u4 Z1833 4),Z5576,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6133,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z3599,(R Z7071 u80 80),(R u4 Z566 4)⟩,⟨Z1341,(R Z4732 u126 126),Z1341,Z1341⟩,⟨Z2011,Z5681,Z2011,Z2011⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z6282,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z811,Z3783,(R Z7427 u80 80),Z811⟩,⟨Z1473,(R (R Z5245 u87 87) u126 126),Z1473,Z1473⟩,⟨Z2184,Z5823,Z2184,Z2184⟩,⟨(R u57 Z2919 57),Z6430,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2944 121),Z6481,(R u65 Z22 65)⟩,⟨Z890,Z3829,Z7499,Z890⟩,⟨Z1528,(R Z5306 u87 87),Z1528,Z1528⟩,⟨Z2223,(R (R Z5864 u120 120) u126 126),Z2223,Z2223⟩⟩,⟨⟨(R u65 Z213 65),(R u64 Z3266 64),Z6661,(R u65 Z213 65)⟩,⟨(R Z1070 u87 87),(R Z4356 u120 120),Z7828,(R Z1070 u87 87)⟩,⟨(R u65 Z1698 65),(R Z5462 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2392 78),Z6034,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u65 Z430 65),Z3489,Z6899,(R u65 Z430 65)⟩,⟨(R Z1234 u120 120),(R Z4608 u120 120),(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z1919,(R Z5604 u120 120),Z1919,Z1919⟩,⟨Z2611,Z6181,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z632 78),Z3675,Z7170,(R u78 Z632 78)⟩,⟨Z1384,Z5119,Z1384,Z1384⟩,⟨(R u112 Z2058 112),(R Z5723 u126 126),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u117 Z2748 117),(R Z6326 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z2999,Z6521,(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,Z3874,Z7595,Z938⟩,⟨Z1562,Z5343,Z1562,Z1562⟩,⟨Z2250,Z5906,Z2250,Z2250⟩⟩,⟨⟨(R u78 Z263 78),Z3335,Z6722,(R u78 Z263 78)⟩,⟨Z1110,Z4417,Z1110,Z1110⟩,⟨Z1743,(R (R Z5504 u120 120) u126 126),Z1743,Z1743⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6073,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩⟩,⟨⟨(R u78 Z479 78),Z3539,Z6969,(R u78 Z479 78)⟩,⟨Z1296,(R Z4696 u120 120),Z1296,Z1296⟩,⟨Z1962,Z5627,Z1962,Z1962⟩,⟨Z2658,Z6214,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z698 78),Z3715,Z7236,(R u78 Z698 78)⟩,⟨Z1405,(R Z5183 u120 120),Z1405,Z1405⟩,⟨(R u121 Z2123 121),Z5774,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z6362,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u121 Z3041 121),Z6562,(R u4 Z146 4)⟩,⟨(R u4 Z976 4),Z4150,Z7653,(R u4 Z976 4)⟩,⟨Z1609,Z5381,Z1609,Z1609⟩,⟨Z2304,Z5965,Z2304,Z2304⟩⟩,⟨⟨(R Z330 u87 87),Z3382,Z6767,(R Z330 u87 87)⟩,⟨Z1128,Z4466,Z1128,Z1128⟩,⟨Z1803,(R Z5540 u126 126),Z1803,Z1803⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z6109 u80 80),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u79 Z538 79),Z3581,Z7025,(R u79 Z538 79)⟩,⟨Z1325,(R Z4718 u120 120),Z1325,Z1325⟩,⟨Z1986,(R Z5649 u120 120),Z1986,Z1986⟩,⟨Z2681,Z6250,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z751 79),Z3745,Z7386,(R u79 Z751 79)⟩,⟨(R Z1443 u124 124),(R (R Z5220 u87 87) u126 126),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2166,(R Z5793 u124 124),Z2166,Z2166⟩,⟨(R u64 Z2868 64),Z6405,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3170 64),Z6614,(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R Z4250 u87 87),Z7728,(R u68 Z1013 68)⟩,⟨Z1633,(R Z5416 u124 124),Z1633,Z1633⟩,⟨Z2353,Z5997,Z2353,Z2353⟩⟩,⟨⟨(R u68 Z373 68),Z3428,Z6827,(R u68 Z373 68)⟩,⟨Z1196,(R Z4540 u120 120),Z1196,Z1196⟩,⟨(R u4 Z1838 4),(R (R Z5581 u120 120) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2573,Z6141,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z586 68),Z3625,Z7093,(R u68 Z586 68)⟩,⟨Z1349,(R (R Z5069 u87 87) u120 120),Z1349,Z1349⟩,⟨Z2021,Z5693,Z2021,Z2021⟩,⟨(R u53 Z2726 53),(R Z6294 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z833,Z3792,(R Z7432 u80 80),Z833⟩,⟨Z1497,(R Z5263 u87 87),Z1497,Z1497⟩,⟨Z2188,(R (R Z5833 u120 120) u126 126),Z2188,Z2188⟩,⟨(R u57 Z2926 57),Z6442,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43007 ok43007)
