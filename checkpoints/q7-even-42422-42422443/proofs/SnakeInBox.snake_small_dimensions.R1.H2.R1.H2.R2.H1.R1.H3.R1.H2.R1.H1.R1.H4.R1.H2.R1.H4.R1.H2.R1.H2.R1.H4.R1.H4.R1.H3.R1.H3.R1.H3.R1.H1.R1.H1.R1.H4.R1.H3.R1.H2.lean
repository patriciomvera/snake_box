import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s22947 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119855827861582) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839167571) (lf 6936669403027247153164) (lf 5839167571) (lf 5839167571)) (lf 1139548160517701820)) (node (node (lf 80999653353768227677749252) (lf 15435874332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 1144052852273938516) (lf 34637770711055) (lf 34637770711055)) (node (lf 51133398294557) (lf 8117450176030667472910) (lf 51133398294557) (lf 51133398294557)) (lf 3211569)) (node (node (lf 3825410071) (lf 9371765739143089799212) (lf 3825410071) (lf 3825410071)) (node (lf 105015642841239) (lf 1022438071625023508) (lf 105015642841239) (lf 105015642841239)) (node (lf 16712016041) (lf 882787996645490710) (lf 16712016041) (lf 16712016041)) (lf 3309929)) (node (node (lf 34636831121435) (lf 9150611981338590085174) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911243935) (lf 1022435874480783408) (lf 105015911243935) (lf 105015911243935)) (node (lf 811091) (lf 8117450199120411656248) (lf 811091) (lf 811091)) (lf 94566926155820))) (node (node (node (lf 1335443) (lf 981902375571374166) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 5637783628) (lf 3825541157) (lf 3825541157)) (node (lf 102762974726248130400518164) (lf 7231871351402665394188) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3416479)) (node (node (lf 2214731789) (lf 117653516222492) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 9372063007504822370404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 69825364418639) (lf 8117261028144852451348) (lf 69825364418639) (lf 69825364418639)) (lf 3506491)) (node (node (lf 14563942553) (lf 1144008871808450604) (lf 14563942553) (lf 14563942553)) (node (lf 136901614297257) (lf 137998776385558) (lf 136901614297257) (lf 136901614297257)) (node (lf 1941707) (lf 8117306067439661121562) (lf 1941707) (lf 1941707)) (lf 3375485)) (node (node (lf 52231030431767) (lf 102260219150394) (lf 52231030431767) (lf 52231030431767)) (node (lf 13624729795) (lf 124807186989116) (lf 13624729795) (lf 13624729795)) (node (lf 8389599349) (lf 8117540277710028996676) (lf 8389599349) (lf 8389599349)) (lf 12483338298))) (node (node (node (lf 1171591) (lf 1144040758115811430) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 1135043453861691468) (lf 3959791659) (lf 3959791659)) (node (lf 118761685827734) (lf 990868890144440332) (lf 118761685827734) (lf 118761685827734)) (lf 3195157)) (node (node (lf 12013756563) (lf 95668115193886) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 1022435872064864268) (lf 1466515) (lf 1466515)) (node (lf 1859747) (lf 8117414150532183326740) (lf 1859747) (lf 1859747)) (lf 3490127)) (node (node (lf 120409073868947) (lf 126455514972206) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 1022420480244023328) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389500973) (lf 8117360113933724549152) (lf 8389500973) (lf 8389500973)) (lf 229381)) (node (node (lf 855771900802154638) (lf 9371972912422530613306) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 98531217785703672605851654) (lf 1044959921408114758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523800663) (lf 14362386518))) (node (node (node (lf 1138699) (lf 1026920777309929500) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 1144039658134208590) (lf 103915728511141) (lf 103915728511141)) (node (lf 104576584825608357357961242) (lf 8117261024846317568014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244321)) (node (node (lf 84023517546408279781031942) (lf 963857187447865374) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675520901268) (lf 1022421578547707918) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 131407143297191) (lf 6789122477532624715798) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 51131384569883) (lf 136351656640566) (lf 51131384569883) (lf 51131384569883)) (node (lf 138551150198956) (lf 1044959919126413348) (lf 138551150198956) (lf 138551150198956)) (node (lf 1958063) (lf 990879885260718112) (lf 1958063) (lf 1958063)) (lf 86870344761374)) (node (node (lf 8338730055520019054755) (lf 15435874382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 6493920523659648335884) (lf 6107553867) (lf 6107553867)) (lf 2056315) (lf 16912539772)))) (node (node (node (node (lf 286739) (lf 136348502523982) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134467) (lf 693631314737446924) (lf 14430134467) (lf 14430134467)) (lf 8523735103)) (node (node (lf 1171471) (lf 5235114012) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 9150611998930776129622) (lf 97318524510351) (lf 97318524510351)) (node (lf 68725718556749) (lf 990869989656068110) (lf 68725718556749) (lf 68725718556749)) (lf 3408183)) (node (node (lf 5972893717) (lf 11543347244) (lf 5972893717) (lf 5972893717)) (node (lf 828762948696850582) (lf 1022401787874983958) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1007725) (lf 990874387702579222) (lf 1007725) (lf 1007725)) (lf 3539307)) (node (node (lf 52229017165847) (lf 9372080996614564446262) (lf 52229017165847) (lf 52229017165847)) (node (lf 140200551833775) (lf 1022420481854636088) (lf 140200551833775) (lf 140200551833775)) (node (lf 2056437) (lf 7969849227131725791292) (lf 2056437) (lf 2056437)) (lf 1144008872278605868))) (node (node (node (lf 106501) (lf 1117010364392734806) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 136347495596108) (lf 11342766245) (lf 11342766245)) (node (lf 48934106488855) (lf 7010609501709550452748) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 1543675923) (lf 139646433132572) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 1022398488668962828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12913288357382577635358) (lf 6493974571253223391252) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3547567)) (node (node (lf 32437673631771) (lf 9150566939844758159404) (lf 32437673631771) (lf 32437673631771)) (node (lf 1116994424628641944) (lf 1022420479841370138) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1958091) (lf 7010609509406131847194) (lf 1958091) (lf 1958091)) (lf 3473789)) (node (node (lf 105014166282395) (lf 963872580610670650) (lf 105014166282395) (lf 105014166282395)) (node (lf 55530505183301) (lf 1022435875420307518) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389566549) (lf 990910671586295896) (lf 8389566549) (lf 8389566549)) (lf 963872583764852794))) (node (node (node (lf 139271) (lf 837756396002066460) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 125351037141070) (lf 12550774955) (lf 12550774955)) (node (lf 66526426865737) (lf 666610816484802574) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 46731190542357) (lf 102265185058846) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606373) (lf 1044959917515800588) (lf 12416606373) (lf 12416606373)) (node (lf 107598678076771388835266596) (lf 8117423157731438084116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473749)) (node (node (lf 981886983952621714) (lf 1116988373153202222) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029098) (lf 1022425977802244128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1941677) (lf 8117414157129253093408) (lf 1941677) (lf 1941677)) (lf 8926117916)) (node (node (lf 10625473221738958618640) (lf 688204) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 126457193447558) (lf 124809334472796) (lf 126457193447558) (lf 126457193447558)) (lf 7986667575) (lf 14630838362))) (node (node (node (lf 9597722763) (lf 12482723868) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 981902372551442516) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510733439179) (lf 6936696425724523053070) (lf 121510733439179) (lf 121510733439179)) (lf 3309861)) (node (node (lf 100615985488019) (lf 8412679154799943008286) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 1022435872199081998) (lf 1499191) (lf 1499191)) (node (lf 1071983720075411622) (lf 8117288050842128351254) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163)) (node (node (lf 33537319477261) (lf 981884780365316150) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705591) (lf 1130506871703568422) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958121) (lf 8117423166527531106340) (lf 1958121) (lf 1958121)) (lf 1026907585385365534)) (node (node (lf 11611185315) (lf 14362001492) (lf 11611185315) (lf 11611185315)) (node (lf 51132458639373) (lf 7969660049559096819724) (lf 51132458639373) (lf 51132458639373)) (lf 1007675) (lf 17046757502)))) (node (node (node (node (lf 1335429) (lf 117656670355540) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447494) (lf 138553766936676) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 981902380672499858) (lf 6789122472035066576908) (lf 981902380672499858) (lf 981902380672499858)) (lf 140204511707326)) (node (node (lf 81605370651179753903570950) (lf 126450682920988) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 9372081014206750490710) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 675621314274443284) (lf 16980353243) (lf 16980353243)) (lf 3211577)) (node (node (lf 10268893333) (lf 119858310889516) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423445192728) (lf 1130500273559961622) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 909355) (lf 6493974574551758274586) (lf 909355) (lf 909355)) (lf 3391859)) (node (node (lf 17044242358287) (lf 117660227125306) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019321196298414) (lf 1022438074040942648) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 2056419) (lf 7305793463174249873470) (lf 2056419) (lf 2056419)) (lf 11678048302))) (node (node (node (lf 1155205) (lf 1026940570734198874) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 1117010363385823308) (lf 11879653541) (lf 11879653541)) (node (lf 103367511405016791359471638) (lf 8117423153333391573004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449)) (node (node (lf 1812127763) (lf 1144031961552699420) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 1022407284762116108) (lf 11879702697) (lf 11879702697)) (node (lf 1777825) (lf 7969714097152671875092) (lf 1777825) (lf 1777825)) (lf 3293511)) (node (node (lf 50031738724379) (lf 102266258800686) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665770) (lf 1130524463084568602) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056363) (lf 8117450182627737239578) (lf 2056363) (lf 2056363)) (lf 3408255)) (node (node (lf 87421577519247) (lf 963872580610719802) (lf 87421577519247) (lf 87421577519247)) (node (lf 13222035588) (lf 1022425980218163268) (lf 13222035588) (lf 13222035588)) (lf 2040053) (lf 622597))) (node (node (node (lf 79791760605869320014184452) (lf 1026907583170199580) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 1035945568885194830) (lf 12550758563) (lf 12550758563)) (node (lf 16711885015) (lf 6936651389728249266190) (lf 16711885015) (lf 16711885015)) (lf 3293463)) (node (node (lf 10182981046451145187332) (lf 10603888670) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685090965) (lf 1022401787338113038) (lf 12685090965) (lf 12685090965)) (node (lf 9003056068993060733092) (lf 891794096388620308) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424599)) (node (node (lf 18143888236557) (lf 9372062977818008420398) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 1130524463487221792) (lf 1548349) (lf 1548349)) (node (lf 8523735143) (lf 7305793446681575456800) (lf 8523735143) (lf 8523735143)) (lf 125353386082332)) (node (node (lf 1297054836638023696) (lf 15435874380) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5973286983) (lf 5460875833932270125068) (lf 5973286983) (lf 5973286983)) (lf 8120901689) (lf 15436128358))) (node (node (node (lf 10403045515) (lf 1116994970222805020) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 1135026961187029076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1126020867820241098) (lf 720654012013346830) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260711)) (node (node (lf 6715326495144419672198) (lf 8486529181489698734110) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 1044959917650018318) (lf 30239992635415) (lf 30239992635415)) (node (lf 66527500738633) (lf 747680007824130070) (lf 66527500738633) (lf 66527500738633)) (lf 3391845)) (node (node (lf 51129237020685) (lf 1026920777310126134) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638307647519) (lf 1022425978204897318) (lf 34638307647519) (lf 34638307647519)) (node (lf 1908913) (lf 8117360117232259432486) (lf 1908913) (lf 1908913)) (lf 1116979578067157022)) (node (node (lf 8412490009117514285188) (lf 16643981396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939107644646129676) (lf 5903633720499123699724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056379) (lf 119855693643852)))) (node (node (node (node (lf 1597575) (lf 138547391594580) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 139653412798566) (lf 3288670247) (lf 3288670247)) (node (lf 51132995510293) (lf 8117288045344570212364) (lf 51132995510293) (lf 51132995510293)) (lf 8523849849)) (node (node (lf 95668115988614) (lf 117653516173340) (lf 95668115988614) (lf 95668115988614)) (node (lf 131404458745999) (lf 9150621013826612281444) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232909938719) (lf 6789095454835348815892) (lf 52232909938719) (lf 52232909938719)) (lf 3359035)) (node (node (lf 10805780629) (lf 138550008840236) (lf 10805780629) (lf 10805780629)) (node (lf 1405189058262794264) (lf 1130512368188047382) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 109412288176133264657432618) (lf 7969714100451206758426) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3252619)) (node (node (lf 52228882915343) (lf 136351925076026) (lf 52228882915343) (lf 52228882915343)) (node (lf 4765294659) (lf 1022424880169648188) (lf 4765294659) (lf 4765294659)) (node (lf 1859763) (lf 8117540274411494113342) (lf 1859763) (lf 1859763)) (lf 12214919222))) (node (node (node (lf 122887) (lf 1035953267681312868) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 1135026961187029068) (lf 15637815465) (lf 15637815465)) (node (lf 119311441649815) (lf 8117459182130410602508) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 14161191059) (lf 1144040757645852700) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 1022420478901846028) (lf 3959840803) (lf 3959840803)) (node (lf 843875) (lf 8117315071340380995604) (lf 843875) (lf 843875)) (lf 3457357)) (node (node (lf 120407194820755) (lf 11677581358) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124557991190806554) (lf 1022407286104293408) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389501029) (lf 990876586725834778) (lf 8389501029) (lf 8389501029)) (lf 3539327)) (node (node (lf 7010483411371519295630) (lf 9371909862027747311674) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 56630687899719) (lf 1044959921273897028) (lf 56630687899719) (lf 56630687899719)) (lf 8523817079) (lf 1105998))) (node (node (node (lf 1253509) (lf 12214255644) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 1135026961187029070) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 675618015739559950) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 84022336846697872777953286) (lf 126454441230366) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16443187349) (lf 1130494775464869902) (lf 16443187349) (lf 16443187349)) (node (lf 108203214782563847118798918) (lf 5903651740395191353366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145)) (node (node (lf 33537051025429) (lf 12214501430) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 1022408385884373028) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523735087) (lf 891800693458386976) (lf 8523735087) (lf 8523735087)) (lf 10604306462)) (node (node (lf 2617548835) (lf 688206) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 639588119208902668) (lf 7047159881) (lf 7047159881)) (lf 136905574121656) (lf 16643981319))) (node (node (node (lf 13624369291) (lf 688156) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 1135033558256894036) (lf 34637904994319) (lf 34637904994319)) (node (lf 1126020317460381850) (lf 828740403070435342) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3522861)) (node (node (lf 7896026205551422750854) (lf 95669054717996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091763) (lf 1022420479438716948) (lf 105015777091763) (lf 105015777091763)) (node (lf 16712016103) (lf 846759199626461206) (lf 16712016103) (lf 16712016103)) (lf 3359079)) (node (node (lf 85837127663780156267462668) (lf 8043744286519220420662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11732696719070832541726) (lf 137999850127398) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 958515) (lf 8117423173124600873008) (lf 958515) (lf 958515)) (lf 11543085061)) (node (node (lf 88859811084653856798556166) (lf 125358687682646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339946054) (lf 5903651734897633214476) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 139104127525053) (lf 139647037456460))))) (node (node (node (node (node (lf 155655) (lf 125353251864654) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 125358956118106) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (lf 9335178535360133824700)) (node (node (lf 94567463469188) (lf 16643981340) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122169894) (lf 9150566962934502342742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725718605901) (lf 882783598598979598) (lf 68725718605901) (lf 68725718605901)) (lf 3244337)) (node (node (lf 5972893719) (lf 102266124582956) (lf 5972893719) (lf 5972893719)) (node (lf 105015642742935) (lf 1130524462681915412) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117020816129425576) (lf 891795195900248086) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359083)) (node (node (lf 52229017165851) (lf 9371972910223507357750) (lf 52229017165851) (lf 52229017165851)) (node (lf 140200551866543) (lf 1022438073504071728) (lf 140200551866543) (lf 140200551866543)) (node (lf 811059) (lf 972878680890736696) (lf 811059) (lf 811059)) (lf 963864887183458348))) (node (node (node (lf 1597587) (lf 1026938371710943318) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 139646433083468) (lf 7046766629) (lf 7046766629)) (node (lf 1761367) (lf 8117315066942334484492) (lf 1761367) (lf 1761367)) (lf 3482023)) (node (node (lf 3288473613) (lf 119852807913500) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 9372081032898448162936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641437727) (lf 693635712783958036) (lf 52232641437727) (lf 52232641437727)) (lf 3522875)) (node (node (lf 14564139161) (lf 981879282807242796) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 1044959918186889238) (lf 136901614297241) (lf 136901614297241)) (node (lf 1941675) (lf 8117315074638915878938) (lf 1941675) (lf 1941675)) (lf 3391869)) (node (node (lf 52231030431759) (lf 963872580610654266) (lf 52231030431759) (lf 52231030431759)) (node (lf 14161600707) (lf 138001326522428) (lf 14161600707) (lf 14161600707)) (node (lf 8121131109) (lf 8560262135479863541828) (lf 8121131109) (lf 8121131109)) (lf 12483354682))) (node (node (node (lf 1237127) (lf 1144040758250029158) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 1144052852273938508) (lf 3959808043) (lf 3959808043)) (node (lf 118211594469526) (lf 5534689832924518449166) (lf 118211594469526) (lf 118211594469526)) (lf 3227925)) (node (node (lf 14161240211) (lf 100066161770526) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1022438071088152588) (lf 12550856883) (lf 12550856883)) (node (lf 57731139018789) (lf 846758100114833428) (lf 57731139018789) (lf 57731139018789)) (lf 3375445)) (node (node (lf 120409073868939) (lf 136351119769646) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399583387) (lf 1130506871300915232) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315497005) (lf 8117396142730743578656) (lf 7315497005) (lf 7315497005)) (lf 1089564)) (node (node (lf 855771350710796430) (lf 9372062984415078187066) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 1022438076188426328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523800631) (lf 14362402902))) (node (node (node (lf 1006739467) (lf 1035927976698888220) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 1135043453861691470) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825608357357895706) (lf 693632414249074702) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277089)) (node (node (lf 100615985504407) (lf 1134993975838097438) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476094877844) (lf 1022424877082640398) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1071984270166999238) (lf 6936696430122569564182) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473755)) (node (node (lf 18143888187405) (lf 138550679928886) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1022413883576811558) (lf 1564735) (lf 1564735)) (node (lf 17114718439) (lf 1044923081460269088) (lf 17114718439) (lf 17114718439)) (lf 963857190602063902)) (node (node (lf 1351717) (lf 16643981390) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 6789068428839538032652) (lf 14698504387) (lf 14698504387)) (lf 1024123) (lf 17046683653)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547391594574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 139652607492186) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430134419) (lf 8559982881516640485388) (lf 14430134419) (lf 14430134419)) (lf 8523604031)) (node (node (lf 43433863553039) (lf 5637767196) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155303) (lf 9298185951520720978006) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132995575837) (lf 1044913185855619086) (lf 51132995575837) (lf 51132995575837)) (lf 3424567)) (node (node (lf 3825475609) (lf 11543363628) (lf 3825475609) (lf 3825475609)) (node (lf 855785096552431766) (lf 1022405086409916438) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 893003) (lf 8560280124589605617686) (lf 893003) (lf 893003)) (lf 3285391)) (node (node (lf 34636831121423) (lf 12482871354) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551833759) (lf 1022424879901212728) (lf 140200551833759) (lf 140200551833759)) (node (lf 2007267) (lf 8117423179721670639676) (lf 2007267) (lf 2007267)) (lf 819750798753185838))) (node (node (node (lf 172037) (lf 1135024762902249558) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 138546787287116) (lf 11879653543) (lf 11879653543)) (node (lf 52232641372183) (lf 7231970430594467725324) (lf 52232641372183) (lf 52232641372183)) (lf 3211529)) (node (node (lf 1812111379) (lf 981902372551442460) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842846736) (lf 1022399588180606988) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1810649) (lf 6789122476433113088020) (lf 1810649) (lf 1810649)) (lf 3260741)) (node (node (lf 50029859676187) (lf 9298194935630231552044) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 1130506870898262042) (lf 1531963) (lf 1531963)) (node (lf 1958059) (lf 8117414153830718210074) (lf 1958059) (lf 1958059)) (lf 3506557)) (node (node (lf 88521357582479) (lf 1026922976333381690) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042054213) (lf 1022438074443595838) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564565) (lf 1044953867785846872) (lf 7852564565) (lf 7852564565)) (lf 963872583899070522))) (node (node (node (lf 204817) (lf 10603446300) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 126450682986574) (lf 11745452195) (lf 11745452195)) (node (lf 66526426865689) (lf 5682272792713718054926) (lf 66526426865689) (lf 66526426865689)) (lf 3211543)) (node (node (lf 10182728842672787832836) (lf 8412553054010376405022) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685041829) (lf 1022398488803180558) (lf 12685041829) (lf 12685041829)) (node (lf 128108474179749) (lf 855765299369590804) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)) (node (node (lf 981886983952621706) (lf 1135002771931119662) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150620029082) (lf 972865487086747680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980484325) (lf 846764697184600096) (lf 16980484325) (lf 16980484325)) (lf 9060384796)) (node (node (lf 10625473221738958618640) (lf 14362001484) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035945575395639430) (lf 138003474006108) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2039929) (lf 15301640197))) (node (node (node (lf 10403029131) (lf 102259682131996) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 1117010363385823316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510733439131) (lf 7010483402019495477262) (lf 121510733439131) (lf 121510733439131)) (lf 3162407)) (node (node (lf 118208171532435) (lf 9298122870339612098590) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 1022438071222370318) (lf 34638441930791) (lf 34638441930791)) (node (lf 1908841) (lf 720658410059857942) (lf 1908841) (lf 1908841)) (lf 3342687)) (node (node (lf 51129505521677) (lf 1144014369366573110) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638576082975) (lf 1022421580158320678) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958065) (lf 855774095462613028) (lf 1958065) (lf 1958065)) (lf 1035914784640122910)) (node (node (lf 15369281699) (lf 14630469716) (lf 15369281699) (lf 15369281699)) (node (lf 12249124504285601153092) (lf 8117234002149041668108) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2072827) (lf 8926117964)))) (node (node (node (node (lf 1597573) (lf 117656804573268) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 139653278580836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133264076869) (lf 6936696424625011425292) (lf 51133264076869) (lf 51133264076869)) (lf 17114808510)) (node (node (lf 783713206178758790) (lf 136347495530524) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105904783) (lf 9298276025712291807322) (lf 105015105904783) (lf 105015105904783)) (node (lf 16913244378) (lf 5903651739295679725588) (lf 16913244378) (lf 16913244378)) (lf 3227961)) (node (node (lf 10805780631) (lf 125355869110316) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262908952) (lf 1022420479572934678) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 811083) (lf 6789122479731647971354) (lf 811083) (lf 811083)) (lf 3424627)) (node (node (lf 34636696870935) (lf 119859250413626) (lf 34636696870935) (lf 34636696870935)) (node (lf 1144019321196298398) (lf 138001058086968) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056403) (lf 7969876249829001691198) (lf 2056403) (lf 2056403)) (lf 95666571952174))) (node (node (node (lf 1220741) (lf 1135026961791287386) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 1135024762163740748) (lf 12416524453) (lf 12416524453)) (node (lf 103367511432038389123694614) (lf 855760901323079692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195149)) (node (node (lf 10134659219) (lf 1135026961187029020) (lf 10134659219) (lf 10134659219)) (node (lf 11879686313) (lf 1022408384273760268) (lf 11879686313) (lf 11879686313)) (node (lf 14765719712) (lf 8117288049742616723476) (lf 14765719712) (lf 14765719712)) (lf 3342663)) (node (node (lf 50031738740763) (lf 837765193437495342) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 124804905287706) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663147) (lf 8117459189826991996954) (lf 1663147) (lf 1663147)) (lf 3441023)) (node (node (lf 105014032031895) (lf 1135009369000935482) (lf 105014032031895) (lf 105014032031895)) (node (lf 125357547602052) (lf 1022435875822960708) (lf 125357547602052) (lf 125357547602052)) (lf 16980549861) (lf 1089612))) (node (node (node (lf 1106053) (lf 11543085084) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 1117010363385823310) (lf 12550758539) (lf 12550758539)) (node (lf 14564384921) (lf 7010438366023221690382) (lf 14564384921) (lf 14564384921)) (lf 3326231)) (node (node (lf 83572884127876) (lf 117658348077086) (lf 83572884127876) (lf 83572884127876)) (node (lf 16443220153) (lf 1022405085873045518) (lf 16443220153) (lf 16443220153)) (node (lf 9003074083391570215076) (lf 8117540251321749930004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473751)) (node (node (lf 33537319477275) (lf 102266795671606) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 87967574769696) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927759) (lf 7969876233336327274528) (lf 7449927759) (lf 7449927759)) (lf 139646903238684)) (node (node (lf 1297054836503805968) (lf 16643981388) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047028807) (lf 5903597691702104670220) (lf 7047028807) (lf 7047028807)) (lf 66527500640313) (lf 15436144742))) (node (node (node (lf 11476787339) (lf 1144016568389681180) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 1144034160575987796) (lf 1433647) (lf 1433647)) (node (lf 1126020867820241050) (lf 8560009904213916385294) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3309863)) (node (node (lf 7895918115861830975622) (lf 9150611968144450551838) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 1022401787740766228) (lf 34638307581975) (lf 34638307581975)) (node (lf 13282196222757367775272) (lf 792716004097916950) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424613)) (node (node (lf 51131384569877) (lf 1144014369366589494) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216672815) (lf 1130512369261789222) (lf 69823216672815) (lf 69823216672815)) (node (lf 130857723297968) (lf 7231979452087373643814) (lf 130857723297968) (lf 130857723297968)) (lf 1134993976442454046)) (node (node (lf 1368103) (lf 16912449620) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601103884) (lf 7010438364923710062604) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2072701) (lf 126452763508812)))) (node (node (node (node (lf 1204363) (lf 139646903238740) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 138555109113976) (lf 3825541159) (lf 3825541159)) (node (lf 102762974726248130400632900) (lf 720652912501719052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139)) (node (node (lf 1140973581) (lf 126450682937372) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 9298194966416557129828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 69825364451407) (lf 6936669407425293664276) (lf 69825364451407) (lf 69825364451407)) (lf 3391803)) (node (node (lf 12416393365) (lf 139649520484396) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 1022435872735952918) (lf 12416639145) (lf 12416639145)) (node (lf 1958125) (lf 8117288053041151606810) (lf 1958125) (lf 1958125)) (lf 3449251)) (node (node (lf 52231030431771) (lf 138550948364346) (lf 52231030431771) (lf 52231030431771)) (node (lf 13356277955) (lf 1130512370738184252) (lf 13356277955) (lf 13356277955)) (node (lf 1728691) (lf 990896377935134782) (lf 1728691) (lf 1728691)) (lf 1035927978913873974))) (node (node (node (lf 188423) (lf 1144039658604183652) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 1144034160575987788) (lf 15637881001) (lf 15637881001)) (node (lf 118761685926086) (lf 891789698342109196) (lf 118761685926086) (lf 118761685926086)) (lf 3260687)) (node (node (lf 10403111059) (lf 1144050653250650140) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 1022421578413490188) (lf 1499315) (lf 1499315)) (node (lf 1876195) (lf 8117360107336654782484) (lf 1876195) (lf 1876195)) (lf 3490125)) (node (node (lf 102815008776331) (lf 11677630510) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559979) (lf 1022408385615937568) (lf 105016045559979) (lf 105016045559979)) (node (lf 7315693645) (lf 8560280126788628873242) (lf 7315693645) (lf 7315693645)) (lf 1105925)) (node (node (lf 720663361889681550) (lf 9298140900131284402234) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 47834057990211) (lf 1022435875957178438) (lf 47834057990211) (lf 47834057990211)) (lf 8121147479) (lf 688133))) (node (node (node (lf 1384581) (lf 100060658843676) (lf 1384581) (lf 1384581)) (node (lf 33538124849165) (lf 1144034160575987790) (lf 33538124849165) (lf 33538124849165)) (node (lf 52233044189211) (lf 8559964868217642598414) (lf 52233044189211) (lf 52233044189211)) (lf 3522845)) (node (node (lf 84023517438318590189256710) (lf 136350046027806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684927125) (lf 1022413881966198798) (lf 12684927125) (lf 12684927125)) (node (lf 108203214782563847118798886) (lf 7010456384819777716246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681)) (node (node (lf 51129237069845) (lf 117659958689846) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107373) (lf 1022424878559035428) (lf 12685107373) (lf 12685107373)) (node (lf 7449731119) (lf 8560181050895361425440) (lf 7449731119) (lf 7449731119)) (lf 86870344695838)) (node (node (lf 11208532131) (lf 14362001486) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 136905573990584) (lf 16644104312))) (node (node (node (lf 7453250302387237781643) (lf 14362001436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770743847) (lf 1144040757645852756) (lf 34637770743847) (lf 34637770743847)) (node (lf 1810525) (lf 846754801579950094) (lf 1810525) (lf 1810525)) (lf 3408175)) (node (node (lf 1253401) (lf 100067101294636) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 1022421578950361108) (lf 105015777091751) (lf 105015777091751)) (node (lf 15638257833) (lf 8117423158830949711894) (lf 15638257833) (lf 15638257833)) (lf 3408231)) (node (node (lf 1302559) (lf 8486466144289054965814) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 1044959919260631078) (lf 105015911309487) (lf 105015911309487)) (node (lf 974947) (lf 990888681353740336) (lf 974947) (lf 974947)) (lf 11543814188)) (node (node (lf 88859811120682653817520134) (lf 126458199326806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 6125012663782550487052) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1139548161054703836) (lf 8926167118))))) (node (node (node (node (node (lf 155659) (lf 126452763508814) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 126458467762266) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107619411) (lf 7969687071156861091852) (lf 6107619411) (lf 6107619411)) (lf 2089087)) (node (node (lf 9463480452) (lf 16912449564) (lf 9463480452) (lf 9463480452)) (node (lf 91277957943849737030778894) (lf 9298140915524447191126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398229021) (lf 891790797853736974) (lf 51133398229021) (lf 51133398229021)) (lf 3260721)) (node (node (lf 2214797333) (lf 9150422824656682041388) (lf 2214797333) (lf 2214797333)) (node (lf 855785096552530086) (lf 124804502634516) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 909421) (lf 8117540252421261557782) (lf 909421) (lf 909421)) (lf 3457387)) (node (node (lf 18144022421519) (lf 9150620988537844842550) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866527) (lf 138000521216048) (lf 140200551866527) (lf 140200551866527)) (node (lf 679987) (lf 990893079400251448) (lf 679987) (lf 679987)) (lf 1026915279751708679))) (node (node (node (lf 1597603) (lf 1035945570965700694) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 117653516222540) (lf 3825606697) (lf 3825606697)) (node (lf 52232775721031) (lf 8117360102938608271372) (lf 52232775721031) (lf 52232775721031)) (lf 3514795)) (node (node (lf 3288604689) (lf 136347495596060) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 124807724097604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 69825364418591) (lf 8559982885914686996500) (lf 69825364418591) (lf 69825364418591)) (lf 3309887)) (node (node (lf 7969822190145161576596) (lf 1135001672419541036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622825) (lf 1022405086678351898) (lf 16711622825) (lf 16711622825)) (node (lf 1958115) (lf 8117360110635189665818) (lf 1958115) (lf 1958115)) (lf 3416479)) (node (node (lf 88521357615255) (lf 1116994970222952506) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161633475) (lf 1130531062436134972) (lf 14161633475) (lf 14161633475)) (node (lf 8121131093) (lf 990899676470018116) (lf 8121131093) (lf 8121131093)) (lf 102263507484730))) (node (node (node (lf 1368199) (lf 1144050653720461432) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 117653516222542) (lf 11745468587) (lf 11745468587)) (node (lf 1777753) (lf 5903624714399380570126) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 7896026205547059920926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1130524462145044492) (lf 12550824099) (lf 12550824099)) (node (lf 107598678076773038304280644) (lf 7231979442191768993812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391829)) (node (node (lf 837756402512576650) (lf 138550143057966) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 1022421579755667488) (lf 105015911276715) (lf 105015911276715)) (node (lf 1941733) (lf 828750298675085344) (lf 1941733) (lf 1941733)) (lf 1105948)) (node (node (lf 1318945) (lf 9372080998813587701818) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 124809066037336) (lf 127008023044291) (lf 127008023044291)) (lf 7986798679) (lf 14630469637))) (node (node (node (lf 1812045835) (lf 1116992771199516700) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 1144050653250650190) (lf 103915728511117) (lf 103915728511117)) (node (lf 104576584816600607743361050) (lf 6493974567954688507918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195173)) (node (node (lf 118208171548823) (lf 963857187447930910) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098981675118133396) (lf 1022425976594284558) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1071984270166999206) (lf 7010483406417541988374) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490139)) (node (node (lf 33537319477269) (lf 139650191573046) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576148527) (lf 1022418281623388198) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911023) (lf 7010510435711887654948) (lf 16040911023) (lf 16040911023)) (lf 963857190736281630)) (node (node (lf 10773096719422698307588) (lf 16912449614) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698504331) (lf 6936642381429482881036) (lf 14698504331) (lf 14698504331)) (lf 1040507) (lf 17046741118)))) (node (node (node (node (lf 1138821) (lf 139646903238734) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569923) (lf 6125039685380314759180) (lf 14698569923) (lf 14698569923)) (lf 115457101795695841518534718)) (node (node (lf 43433863667727) (lf 117653516156956) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 9298276023513268551766) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725718556701) (lf 5903633724897170210836) (lf 68725718556701) (lf 68725718556701)) (lf 3473719)) (node (node (lf 5972959257) (lf 11543412780) (lf 5972959257) (lf 5972959257)) (node (lf 855784546461073558) (lf 1022408384944848918) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 892971) (lf 1044917583902130198) (lf 892971) (lf 892971)) (lf 3482023)) (node (node (lf 52229017165839) (lf 12482887738) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551768223) (lf 1130512370469748792) (lf 140200551768223) (lf 140200551768223)) (node (lf 2007251) (lf 8117450201319434911804) (lf 2007251) (lf 2007251)) (lf 11677319173))) (node (node (node (lf 303109) (lf 1144031962022789206) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 139646433132620) (lf 12416524455) (lf 12416524455)) (node (lf 103367511432038939215151174) (lf 8117414146134136815628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913)) (node (node (lf 3422724115) (lf 1117010363385823260) (lf 3422724115) (lf 3422724115)) (node (lf 1369121227708629008) (lf 1022401787203895308) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832836769) (lf 6936696429023057936404) (lf 14832836769) (lf 14832836769)) (lf 3162439)) (node (node (lf 32437539397651) (lf 9298276000423524368428) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638710399003) (lf 1022424877887946778) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859787) (lf 8117423161029972967450) (lf 1859787) (lf 1859787)) (lf 3359103)) (node (node (lf 105014166282391) (lf 1116994970222968890) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042086981) (lf 1130524465500487742) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980582645) (lf 1044956066809102428) (lf 16980582645) (lf 16980582645)) (lf 1135009369605242938))) (node (node (node (lf 335889) (lf 963857187447488540) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 139646433132622) (lf 12550791339) (lf 12550791339)) (node (lf 12691760790363645214744) (lf 5903633721598635327502) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227927)) (node (node (lf 83418980732527781374738436) (lf 10603823134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685041813) (lf 1022399588314824718) (lf 12685041813) (lf 12685041813)) (node (lf 9003074085041039229124) (lf 8117450179329202356244) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359063)) (node (node (lf 981886983751221386) (lf 9298140893534214635566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 1022435873407041568) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15906676909) (lf 8117423164328507850784) (lf 15906676909) (lf 15906676909)) (lf 117653515763717)) (node (node (lf 1297054836638056472) (lf 14630469708) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 126458200121478) (lf 1044959922884509788) (lf 126458200121478) (lf 126458200121478)) (lf 8121032793) (lf 15301910628))) (node (node (node (lf 11476770955) (lf 102259816349724) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1135024762163740756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510733373595) (lf 7969714093854136991758) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 118209782145171) (lf 9150566932148176764958) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930775) (lf 124804099981326) (lf 34638441930775) (lf 34638441930775)) (node (lf 66527500755045) (lf 8560009908611962896406) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 51131384602653) (lf 100061195911222) (lf 51131384602653) (lf 51131384602653)) (node (lf 69823216705583) (lf 1130507971215212582) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941737) (lf 990882084283973668) (lf 1941737) (lf 1941737)) (lf 1035914784774340638)) (node (node (lf 11611218085) (lf 15301640276) (lf 11611218085) (lf 11611218085)) (node (lf 12249052438445024641036) (lf 666609716973174796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2089211) (lf 8926167116)))) (node (node (node (node (lf 1138823) (lf 119855693643860) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (node (lf 51133264076821) (lf 7010483400919983849484) (lf 51133264076821) (lf 51133264076821)) (lf 140204511707326)) (node (node (lf 86871016292486) (lf 138546787221532) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015105872015) (lf 9372063002007264231514) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232909938767) (lf 6125012668180596998164) (lf 52232909938767) (lf 52232909938767)) (lf 3277113)) (node (node (lf 12416393367) (lf 126455380754476) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289750265880) (lf 1022424877619511318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 811051) (lf 6936696432321592819738) (lf 811051) (lf 811051)) (lf 3473779)) (node (node (lf 52228882915351) (lf 125356808634426) (lf 52228882915351) (lf 52228882915351)) (node (lf 1144019321196232862) (lf 1044959920468590648) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2056371) (lf 8117450202418946539582) (lf 2056371) (lf 2056371)) (lf 1144009971924451374))) (node (node (node (lf 1351813) (lf 1144034161046044762) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 1035947767908483148) (lf 15637749925) (lf 15637749925)) (node (lf 119311441748167) (lf 7305793435686459179020) (lf 119311441748167) (lf 119311441748167)) (lf 3162383)) (node (node (lf 10403094675) (lf 1144034160575987740) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409704) (lf 1022413881831981068) (lf 97318457409704) (lf 97318457409704)) (node (lf 1859683) (lf 720657310548230164) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 85232590831888008332066826) (lf 9371783754641110941742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550600218) (lf 137999044821018) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224444023323630321834) (lf 8117540254620284813338) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473791)) (node (node (lf 105014032031887) (lf 1144016568389894202) (lf 105014032031887) (lf 105014032031887)) (node (lf 15302434948) (lf 1022438074846249028) (lf 15302434948) (lf 15302434948)) (lf 2072821) (lf 638981))) (node (node (node (lf 1253511) (lf 1144008871808172060) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 1135024762163740750) (lf 1417261) (lf 1417261)) (node (lf 16711884953) (lf 7969669057857863204878) (lf 16711884953) (lf 16711884953)) (lf 3277083)) (node (node (lf 1237015) (lf 119857371365406) (lf 1237015) (lf 1237015)) (node (lf 12416491669) (lf 1022407284896333838) (lf 12416491669) (lf 12416491669)) (node (lf 1892455) (lf 972858889681436692) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 51129505521691) (lf 12214435894) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860077) (lf 124805307940896) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927727) (lf 8560172043696106668064) (lf 7449927727) (lf 7449927727)) (lf 10603446277)) (node (node (lf 10805829785) (lf 16912449612) (lf 10805829785) (lf 10805829785)) (node (lf 5973286981) (lf 6493893502061884063756) (lf 5973286981) (lf 5973286981)) (lf 136904835801273) (lf 16643981317))) (node (node (node (lf 13624270987) (lf 622620) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 1135032458745249876) (lf 34637904994343) (lf 34637904994343)) (node (lf 1126020867820175514) (lf 8117315068041846112270) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3375405)) (node (node (lf 7896026202252887867526) (lf 9298185920734395400222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 1022405086275698708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15638257893) (lf 8117396137233185439766) (lf 15638257893) (lf 15638257893)) (lf 3457381)) (node (node (lf 51131384569869) (lf 1135007169977679926) (lf 51131384569869) (lf 51131384569869)) (node (lf 69823216672799) (lf 1022435873809694758) (lf 69823216672799) (lf 69823216672799)) (node (lf 958563) (lf 8117423167627042734118) (lf 958563) (lf 958563)) (lf 1144001175697211422)) (node (node (lf 56628540203047) (lf 17046683732) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435743043599) (lf 8117243009348296425484) (lf 43435743043599) (lf 43435743043599)) (lf 8389500989) (lf 138547391594572)))) (node (node (node (node (lf 1335435) (lf 139647037456468) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 139654620758136) (lf 7046766631) (lf 7046766631)) (node (lf 102762974726248130400632852) (lf 8560009903114404757516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260675)) (node (node (lf 2214731791) (lf 136347495546908) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 9371981942711529554020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909873183) (lf 7010456383720266088468) (lf 52232909873183) (lf 52232909873183)) (lf 3440955)) (node (node (lf 14563877013) (lf 94563637755948) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 1022438071759241238) (lf 12416639129) (lf 12416639129)) (node (lf 1941731) (lf 720660609083113498) (lf 1941731) (lf 1941731)) (lf 3187075)) (node (node (lf 34636696838159) (lf 139650460008506) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624713411) (lf 1130524465366270012) (lf 13624713411) (lf 13624713411)) (node (lf 1126034062429536434) (lf 1044939574134685758) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 1144014369970962486))) (node (node (node (lf 319495) (lf 1144039658738401380) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1144039658134208588) (lf 1400875) (lf 1400875)) (node (lf 118761685926038) (lf 8117540246923703418892) (lf 118761685926038) (lf 118761685926038)) (lf 3293455)) (node (node (lf 12013723795) (lf 1144052852273938460) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 1022424876948422668) (lf 1532083) (lf 1532083)) (node (lf 1892579) (lf 8117396136133673811988) (lf 1892579) (lf 1892579)) (lf 3539277)) (node (node (lf 120407194820747) (lf 117659421818926) (lf 120407194820747) (lf 120407194820747)) (node (lf 105016045559963) (lf 1022413883174158368) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315693613) (lf 8117306070738196004896) (lf 7315693613) (lf 7315693613)) (lf 86870478536732)) (node (node (lf 855771900802187414) (lf 9371927876426256826426) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 56630687948871) (lf 1022438074980466758) (lf 56630687948871) (lf 56630687948871)) (lf 8121147447) (lf 1089620))) (node (node (node (lf 1384601) (lf 100060793061404) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1035953265466703950) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232909905995) (lf 5903651735997144842254) (lf 52232909905995) (lf 52232909905995)) (lf 3178785)) (node (node (lf 84023517546404981246148614) (lf 138549069316126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846777896962130068) (lf 1022418280012775438) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 108203214782563297027211302) (lf 8117261029244364079126) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359067)) (node (node (lf 33537051025421) (lf 119858981978166) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 1022425978070679588) (lf 16980091067) (lf 16980091067)) (node (lf 1958119) (lf 8117540257918819696672) (lf 1958119) (lf 1958119)) (lf 86870344712222)) (node (node (lf 11476983971) (lf 14630469710) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 5903624713299868942348) (lf 5302231115) (lf 5302231115)) (lf 1121530463204868280) (lf 16912449541))) (node (node (node (lf 1155085) (lf 14630469660) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 1135043453861691476) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398294605) (lf 8117423154432903200782) (lf 51133398294605) (lf 51133398294605)) (lf 3457327)) (node (node (lf 1677910037) (lf 819749695416352812) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 1022424877485293588) (lf 105015777091735) (lf 105015777091735)) (node (lf 16712016101) (lf 855766398881218582) (lf 16712016101) (lf 16712016101)) (lf 3424615)) (node (node (lf 18144022454295) (lf 9298140897932261146678) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911309471) (lf 1022424879364341808) (lf 105015911309471) (lf 105015911309471)) (node (lf 974931) (lf 8117423177522647384120) (lf 974931) (lf 974931)) (lf 11543830572)) (node (node (lf 88859811120685952419553286) (lf 136353804124246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100949364644899552838074382) (lf 6493947545257412608012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1139548161054703804) (lf 117656670355534))))) (node (node (node (node (node (lf 286731) (lf 136348368306254) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698602707) (lf 8117261023746805940236) (lf 14698602707) (lf 14698602707)) (lf 8523735135)) (node (node (lf 11543879812) (lf 17046683676) (lf 11543879812) (lf 11543879812)) (node (lf 97318524510375) (lf 8486529212276024311894) (lf 97318524510375) (lf 97318524510375)) (node (lf 68725718605853) (lf 972855591146553358) (lf 68725718605853) (lf 68725718605853)) (lf 3309873)) (node (node (lf 3825410069) (lf 9371783753541599313964) (lf 3825410069) (lf 3825410069)) (node (lf 855785096552530070) (lf 1044959918052671508) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 893027) (lf 972859989193064470) (lf 893027) (lf 893027)) (lf 3506539)) (node (node (lf 34636831121431) (lf 9371981917422762115126) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015642808479) (lf 1044959919931719728) (lf 105015642808479) (lf 105015642808479)) (node (lf 111830139851395718072385586) (lf 1044936275599802424) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1135001673023848492))) (node (node (node (lf 7158066364012550996100) (lf 1117010364258517078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 119852807913548) (lf 7046897705) (lf 7046897705)) (node (lf 52232775720983) (lf 8117396131735627300876) (lf 52232775720983) (lf 52232775720983)) (lf 3383707)) (node (node (lf 1204243) (lf 138546787287068) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1022395190134030348) (lf 1450033) (lf 1450033)) (node (lf 69825364353055) (lf 6125039689778361270292) (lf 69825364353055) (lf 69825364353055)) (lf 3350935)) (node (node (lf 1269787) (lf 1144008871808499756) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1130491477735243802) (lf 16711622809) (lf 16711622809)) (node (lf 2056431) (lf 8117396139432208695322) (lf 2056431) (lf 2056431)) (lf 3441021)) (node (node (lf 88521357615247) (lf 1144016568389828666) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 1022424880303865918) (lf 1613893) (lf 1613893)) (node (lf 8389566565) (lf 8560280149878373056580) (lf 8389566565) (lf 8389566565)) (lf 102263507550266))) (node (node (node (lf 1630343) (lf 1144052852743716988) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 119852807913550) (lf 11611234467) (lf 11611234467)) (node (lf 66526426882133) (lf 8117234003248553295886) (lf 66526426882133) (lf 66526426882133)) (lf 3293461)) (node (node (lf 1220629) (lf 8412535039611866890270) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 124803965763596) (lf 12550824083) (lf 12550824083)) (node (lf 107598678076773038304280612) (lf 7969849205141493235732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597)) (node (node (lf 981871590588432522) (lf 139649654702126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911211163) (lf 1022424878290599968) (lf 105015911211163) (lf 105015911211163)) (node (lf 2072813) (lf 7010609512704666730528) (lf 2072813) (lf 2072813)) (lf 9060319260)) (node (node (lf 18144022470673) (lf 639052) (lf 18144022470673) (lf 18144022470673)) (node (lf 117661100425350) (lf 1044959922616074328) (lf 117661100425350) (lf 117661100425350)) (lf 7986798647) (lf 14630821978))) (node (node (node (lf 1812062219) (lf 1144014369366392860) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 1144052852273938510) (lf 103915460010125) (lf 103915460010125)) (node (lf 104576584825607806998102042) (lf 6789122473134578204686) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227941)) (node (node (lf 118209782161559) (lf 981871586225848350) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098981675520786580) (lf 1130512367651176462) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1044962122311188646) (lf 7969714098252183502870) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3539291)) (node (node (lf 51129505521685) (lf 100060793241654) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576148511) (lf 1022420480646676518) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114718383) (lf 7231871364596804927524) (lf 17114718383) (lf 17114718383)) (lf 981871589245796382)) (node (node (lf 10773348921001831055364) (lf 17046683726) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119860392116362) (lf 7010429357724455305228) (lf 119860392116362) (lf 119860392116362)) (lf 1007707) (lf 17046683655)))) (node (node (node (node (lf 1204357) (lf 139647037456462) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 136354743648356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698569875) (lf 6493974566855176880140) (lf 14698569875) (lf 14698569875)) (lf 17114808558)) (node (node (lf 81604190059559036492267526) (lf 119852807847964) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 9372062999808240975958) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725718491165) (lf 8117243013746342936596) (lf 68725718491165) (lf 68725718491165)) (lf 3178809)) (node (node (lf 5973155865) (lf 117659287601196) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 1130494776001740822) (lf 1515577) (lf 1515577)) (node (lf 909387) (lf 6125039693076896153626) (lf 909387) (lf 909387)) (lf 3359091)) (node (node (lf 52231030448159) (lf 12482936890) (lf 52231030448159) (lf 52231030448159)) (node (lf 860289795624386718) (lf 1022435875017654328) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2007219) (lf 990895278423507004) (lf 2007219) (lf 2007219)) (lf 11678031918))) (node (node (node (lf 565253) (lf 1144031962157006934) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 1035945568885194828) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038939215151126) (lf 846753702068322316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 5570207763) (lf 1135024762163740700) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 1022405085738827788) (lf 11879702701) (lf 11879702701)) (node (lf 1810593) (lf 7010483405318030360596) (lf 1810593) (lf 1810593)) (lf 3260743)) (node (node (lf 32437539397643) (lf 100067235512366) (lf 32437539397643) (lf 32437539397643)) (node (lf 34638576115755) (lf 1022438072027676698) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859755) (lf 855768597904474138) (lf 1859755) (lf 1859755)) (lf 3383707)) (node (node (lf 105014166282383) (lf 1144016568389845050) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 104460249186366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16712114405) (lf 1144016568860000314))) (node (node (node (lf 598033) (lf 981871586225405980) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 1026938369496236110) (lf 11745452171) (lf 11745452171)) (node (lf 12691900403601495359512) (lf 6789077437138304417806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3277079)) (node (node (lf 10182981044251920580612) (lf 10603839518) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685090981) (lf 1130485979371716622) (lf 12685090981) (lf 12685090981)) (node (lf 9003074085041039229092) (lf 8117459186528457113620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408215)) (node (node (lf 18143888236565) (lf 9371927869829187059758) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 1022438072430329888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980484269) (lf 855771896439357472) (lf 16980484269) (lf 16980484269)) (lf 119855693643804)) (node (node (lf 1297054836638056464) (lf 15301640268) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4899528773) (lf 127558583386206) (lf 4899528773) (lf 4899528773)) (lf 8121032761) (lf 15301927012))) (node (node (node (lf 13624254603) (lf 963872580610506780) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1144031961552699476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410684874907) (lf 8117288046444081840142) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 118209782210711) (lf 9298140884738121613342) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 137998239514638) (lf 31339772698647) (lf 31339772698647)) (node (lf 57731273498697) (lf 738672808569372694) (lf 57731273498697) (lf 57731273498697)) (lf 3375461)) (node (node (lf 33537050976269) (lf 963870381587415094) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705567) (lf 1022424878693253158) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941681) (lf 7231916401692590342182) (lf 1941681) (lf 1941681)) (lf 1116979577932939294)) (node (node (lf 15369347237) (lf 15435874388) (lf 15369347237) (lf 15369347237)) (node (lf 12249124504285601153036) (lf 8559955859918876213260) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2056411) (lf 117656670355532)))) (node (node (node (node (lf 1204359) (lf 126452763508820) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 138553901154406) (lf 2751782949) (lf 2751782949)) (node (lf 48933972254741) (lf 7969714092754625363980) (lf 48933972254741) (lf 48933972254741)) (lf 140204511707326)) (node (node (lf 95667109314694) (lf 139646433067036) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384938639) (lf 9372081016405773746266) (lf 131403384938639) (lf 131403384938639)) (node (lf 69825364451415) (lf 6493947549655459119124) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 14563877015) (lf 136350985551916) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 1022425977131155478) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 614443) (lf 7010483408616565243930) (lf 614443) (lf 614443)) (lf 3506547)) (node (node (lf 34636696870927) (lf 126456320278586) (lf 34636696870927) (lf 34636696870927)) (node (lf 1144019320927797406) (lf 1022421581634715708) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859795) (lf 882809986878046270) (lf 1859795) (lf 1859795)) (lf 12214902838))) (node (node (node (lf 1613957) (lf 1035953267547095140) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 1117012562409111628) (lf 12416589993) (lf 12416589993)) (node (lf 119311441748119) (lf 8117450174931155845132) (lf 119311441748119) (lf 119311441748119)) (lf 3211535)) (node (node (lf 12013707411) (lf 1144039658134208540) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1022418279878557708) (lf 3959873587) (lf 3959873587)) (node (lf 827491) (lf 8560009907512451268628) (lf 827491) (lf 827491)) (lf 3440973)) (node (node (lf 102815008776339) (lf 11677564974) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178115550791936065562) (lf 1044959918455324698) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1941613) (lf 972862188216320026) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 105014031999119) (lf 8412679170193105797178) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 124807723860036) (lf 1630279) (lf 1630279)) (lf 2007269) (lf 1089614))) (node (node (node (lf 1384583) (lf 11677319196) (lf 1384583) (lf 1384583)) (node (lf 24741897609229) (lf 1117012562409111630) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354006220952) (lf 8117243010447808053262) (lf 136354006220952) (lf 136354006220952)) (lf 3375389)) (node (node (lf 47832447049751) (lf 125354929586206) (lf 47832447049751) (lf 47832447049751)) (node (lf 16443187365) (lf 1022408384407977998) (lf 16443187365) (lf 16443187365)) (node (lf 57731273252903) (lf 990873288190951444) (lf 57731273252903) (lf 57731273252903)) (lf 3227993)) (node (node (lf 15944730714125) (lf 12214452278) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 1044959918857977888) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523735119) (lf 8117459193125526880288) (lf 8523735119) (lf 8523735119)) (lf 10604290078)) (node (node (lf 10805821592) (lf 17046683724) (lf 10805821592) (lf 10805821592)) (node (lf 7047028805) (lf 8117206980551277395980) (lf 7047028805) (lf 7047028805)) (lf 136905574121688) (lf 16644087928))) (node (node (node (lf 11476885643) (lf 639004) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 1144039658134208596) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224362949183415074970) (lf 8117360104038119899150) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457325)) (node (node (lf 7896026205551489900678) (lf 9372080983420424912926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730988573316399126) (lf 1022408384810631188) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904835916005) (lf 828744801116946454) (lf 136904835916005) (lf 136904835916005)) (lf 3506533)) (node (node (lf 85837127663781805736280084) (lf 1144014369366638646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 69823216607263) (lf 1022438072832983078) (lf 69823216607263) (lf 69823216607263)) (node (lf 958547) (lf 990883183795601446) (lf 958547) (lf 958547)) (lf 1144001175831429150)) (node (node (lf 88858040197222780681601030) (lf 119861129461846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232104501263) (lf 675616916227932172) (lf 52232104501263) (lf 52232104501263)) (lf 114852565098911132447113276) (lf 139646903238732)))) (node (node (node (node (lf 1597579) (lf 981902375437156438) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 139654889193596) (lf 3288670245) (lf 3288670245)) (node (lf 102762974726246480931749908) (lf 8117306059743079727116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326211)) (node (node (lf 3288473615) (lf 139646433083420) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 9298276031209849946212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 69825364451359) (lf 7969687075554907602964) (lf 69825364451359) (lf 69825364451359)) (lf 3473723)) (node (node (lf 12416458905) (lf 94563637772332) (lf 12416458905) (lf 12416458905)) (node (lf 16711622839) (lf 124804636852246) (lf 16711622839) (lf 16711622839)) (node (lf 2056429) (lf 8560009910810986151962) (lf 2056429) (lf 2056429)) (lf 3219847)) (node (node (lf 52228882882575) (lf 102259816497210) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161584323) (lf 103360737558588) (lf 14161584323) (lf 14161584323)) (node (lf 2007157) (lf 891820484667686980) (lf 2007157) (lf 2007157)) (lf 12482723845))) (node (node (node (lf 581639) (lf 1135033558861054054) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 1144040757645852748) (lf 3154485291) (lf 3154485291)) (node (lf 972895731106496662) (lf 972854491634925580) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178773)) (node (node (lf 14161207443) (lf 94568603549726) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 1022425976460066828) (lf 1466531) (lf 1466531)) (node (lf 1859779) (lf 7010609506107596963860) (lf 1859779) (lf 1859779)) (lf 3457359)) (node (node (lf 120409073901723) (lf 119858445107246) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648939) (lf 1022418281220735008) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389501005) (lf 8117315077937450762272) (lf 8389501005) (lf 8389501005)) (lf 102263507337244)) (node (node (lf 855771900802187406) (lf 9150611983537613340730) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98530627489893313900199942) (lf 124807858077766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523800679) (lf 1106004))) (node (node (node (lf 92369178378372) (lf 963870381587218460) (lf 92369178378372) (lf 92369178378372)) (node (lf 90673421238057828838834188) (lf 1117018059967332430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 104576584825608357357961290) (lf 7010456380421731205134) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211553)) (node (node (lf 84023517546408279848181766) (lf 139648580960286) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098981675520901284) (lf 1022420479036063758) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 128108608413863) (lf 693636812295585814) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 51129237069837) (lf 125356540198966) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091053) (lf 1022438072698765348) (lf 16980091053) (lf 16980091053)) (node (lf 2089199) (lf 972865486751203360) (lf 2089199) (lf 2089199)) (lf 86870478929950)) (node (node (lf 12013887651) (lf 15301640270) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 6124985642184786214924) (lf 6107537483) (lf 6107537483)) (lf 136904768684216) (lf 16912523388))) (node (node (node (lf 42334217805837) (lf 15301640220) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770743823) (lf 1144050653250650196) (lf 34637770743823) (lf 34637770743823)) (node (lf 68725718605909) (lf 855762000834707470) (lf 68725718605909) (lf 68725718605909)) (lf 3178801)) (node (node (lf 2214797335) (lf 8043600165833586163756) (lf 2214797335) (lf 2214797335)) (node (lf 101717107859607) (lf 1022435872601735188) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638241449) (lf 8117450180428713984022) (lf 15638241449) (lf 15638241449)) (lf 3457383)) (node (node (lf 18144022454287) (lf 8486529194683838267446) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551866551) (lf 1130512369932877872) (lf 140200551866551) (lf 140200551866551)) (node (lf 974899) (lf 7969876246530466807864) (lf 974899) (lf 974899)) (lf 94566926090284)) (node (node (lf 100617059377319) (lf 138552827412566) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 6789095450437302304780) (lf 1728595) (lf 1728595)) (lf 1139548161054572732) (lf 117656804573262))))))
set_option maxRecDepth 524288 in
private def p22947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x205c40a8355048215441ef84831c5d16562d38539006600d425b85e10b2a16241d68489098a1bcc38d87270bee0d4417244d98aa21362316c7190c5a0142588c8c106da2322587c6f30e361c9a577c11500bd2b9e145820c95b31b54324c71d0c912b3e1de89d0904319840e84791823e017a388c7250e22161a3c5c45d0b121e2c2ed857109f214043c888208c831c7c32047918a62149c0208045053e1e443e94821864e017a3c9c6330c551e2e2ea85710a0214c4293845508a22e8c6f880430082011414f8ad90f162c445908acf163209dc1fb87928f1701043c58ae710422bba3c5cad90086165402283090a4e14c4020829f161e20845c9878b170920862158820961f010c2ca80450612149c2988041053e2dfc3c58b8c904317bc2f687ff105e126c4104ad9808a01040218ad9161e2dcc5bc8e6388560fdc3ff478b85de09dc3c54e1d8152036a5d2c11701e12e8e22a805e8d171c6c34547138e361c4c2c346d78e321b5a31ac71d0c692e6e5cd8e6315092e6e24b84a114b12db64cd836912c52da62e2842d1c3a1362319c71f0c651f26077830888bb1b9429385890ae61764738823708ba1f7c3f0805e88bb16242eb85ef0bda117401b87e50f8e12ac3d987b70f7a0eb4241849b1b491ebe3c483550f5d11762d385390b12176473884b70a4e16446fc84e5046e017c2f785ed0bc217c43f487a30f921f4c2a885bf0f220abc733877d06c609041aa831f0f320adc22e8e168f230c7c3c8445d8d3e1a74351870d0e361aa438287130e7214642c3845d0c191e462f687e90be21e8c3c8836d07221e640fa8b6c8dcb164429385f10b121b947378ba309fa15cc26685d9099e08dc01b805f1bf2011c27287e10f461f4c5b4835503de1df25b4cba516d2135c5cd4ba38a4e2e8c73482370a0215ca734ce6f1cd12e8e73986e50b12176c2f785ed1426280c22889f9092e2e8a739ce730be22652739ca1106ae21fa738c5890bae048c2ec4e6f864e1624736c4550bb53986361841c8dcb162437285d90a02176c73084551cd11b9619386e504763984734c7cd1cd139ae6e086889cd31f3c02f46e59cc2149c37285729ccf14c42938df900be399602082a48ccf1c64333483d907620f402f46e58f9a1f3c11b85890ae2175c091805e8297170424b840508c21b9437686a10e6e0cd4288860c8293052c00d81489cc7126c52a4e618b2216c427e85d9059e133a72fc2af1cbb15841504e5b866a395c2334e59843e079272bc6a30d521b9a308c5ed0ac61842368c71b0da11b0637686c09cab048c11b805e9bc717a409884851bc5394e35486a29ca31c3437f4e178bd20da470b4e4f9baa1c82726ce250a69387e25c8e1e9c9714b42cb84769c930ef426c4db58a8e17f26d9c07f075a0fc234bc5f10d2e0d346da82c5058e38aa331c66305cf0b9c02846978be214cc12882531b651a4e38c86928ceb1ba434b46278c4e19d2723c7050a31389e2af860e8e4717c42cd82c5058e389c23c46218c421c8a722c2c30cf5390e12685349c6f38dc36843838be20e0c2b386169c831cbc36e4e3f8be2094c0a1834c8c2b157c30a4e3d817603e270cc5f1058638621c2c5f1070a184a71dc5f1027e36f271cc0ef0619380e0a78e029c6f1c6c3994e35897213721c4c3890c2138ce25e84c104191c0e36e870308be160428c4e318c4e1c0c28c4e2f8bee1464390872f0e05189631286e49c5b1c9436f4e2b87ca389a714c0790282389e1f180269ba7374c36f43a580f20e9406180268dfb1bf43994e25897e13040134e238e521ae638686b89c4301fc1f74e09880611f422f467b81de0c1a311ce090e590fd625c869b0d3e1884311867b0df61c1414284dd07ea146237ec71b0df9387e1de84dc9c3b1bfc38686d29c371464371870d0e0938661be83489b9f373c3064e17856e0cc270ac243056e0ce2709c4010859384620380ef0885383622f83ef1c1a1b72707c72d1c1b1cbc35a4e0b8dba382639787209c0f1c3433e4e05808a082c2b28dea8c5f0c5c028869505cf1c2c31742dd85ba163c1734e03820a02ac06581cd0c821c7c32f40b9880e11ca05bc0b9016e1672700c2bd069137fe15d83069bfb00cc08d805e9beb137c6fa44e1897a138429a4d5b83b607c26aac2350a0535466a88d5b079e35526a8c3d307ae35426fdc5f1049214d26fac0451be937e6022822d00bd37de11283109beb083c01283ca9be7047c0eb4df1808e017a6f7c267010537b619e8144810700c404146658e3e19926f4c0451bd137ae114804503b6083a6f4c20f0022017a356c71d0d59379e31387210bed37962f186990d42189c31287210dca118423185770a1617da6f1c3370b0a11926f0c5eb0a9616cc2fe4ddf8bca170c1ba860c9bbb141c2fb87210c4e1a6438783310a2a161a283c5070a1a161c19887130e361a726edcdbf0a2e0fc26ecc6bb0a3218943834dd7827204f40134dd58e5e1a626e9c6210e6137461ee83ee9b6336c423c4dbf8a8636fa6e7cdc306693736077843c9b970af41724dc9837a0a3c0dd4dc7897613326e2c5e506de04a41a982410669370e3988dc18e4a1a6a6dfc07f04bd36f620384789b770adc19b4db98bce100c23f845e9b6f1cbc3964db588ee166c1a64db388ee36c6206840f004d36be25e8565041213a21fcc3bd07f1) (q (ReplayFast.packedGroup 6 0x1c6432646438e32190a33cc6a90cf1196e354865a8d971bb436546bb8dda1aea32cc6ed0cb11bce3868e468d8f1c6c36346eb8e361bca353c6a70dd51b6e35386da8d671a9c35946e98dd21c02352c6e90d491a1e37486868ce71ba433946698dd219a230dc71f0c3519ae38e866a8b0f1c5c2c347078e2a161a318c70f0b0d146638485188c571c1c28c40518c620142314c62b00a1187e31480508017187c005461d8c3a002a30dc61b001537d61d6853b0b560fc403e827103c613226e7c36d0ab2179409882431b9d1a8e35186a90e72183236fc49f06de04cc19985850bca0cd428b857f0a22183439887250dbe119a198c5e906610ce62f48338866717a419943378bd20cda2fbc5e30bed18362f2860c88c7179c23144678bce119a22fc5e708bd11862f3846088cb179c23244c7896e131a264c4b709912d8e0238b62974b010c5d245e1897a178222ec5eb08b937be1228e5e9b6b17ac6da4de98bda389a6f3c2291c0936f60218e3c9b7317bc6de40b98bde02e26cfc5f11c01356e1148d5a9ae708bc6fa4d6580d637ba105c04504150836022820c841f01141074213808a084a1e5c04707950f2602383c8878f011c1e343cd808e0f32309c5ed0c25183e2f6860e8c2f17b430b4211808a08420f8c03503e111d62f7847488e717bc239434f8be20d3a23cc5ef08f111c62f7847088ef17bc23b45ff8bd617fa042c0310109078626081e081a700cc06940978082025a274c4bd09d103ce02180f281eb010c07a40f9808603e207bc04301ed0266020809881270104049409580820252043c031010d03c602180f0899f12ec26744d189761342273c4bd09cd139625e84e489c712f427143b1806e0ec21d9c03707650ed601b83b4869317c41a4434b8be20d2a1a6c5f10699134e25d84d28c0717ac30146018bd618022fec5eb0bf917ee2f585fa968b01045a248a78bc6229a266c54509991e2e2a4878a9a6317bc7254d0f808a38ca666c0750a69329e1e584bf07461672606c59d018a2de25c9c52f04a609442ce8b8d8812102c0134b798a5e14b403d8e2496c70e841e44b4580ea025258cc041008a0a7a538c4bd04122d1252aca550942129c4754a5591c628e62528a54945716bc27e85d691670b0c1be8e38914f179c2f28a96906720cc44ac04708810c861918320908f16342ed4833888210f41d183c8903330c466481631a9919f633e88951456120451c47ed829e058c60347c1822e04542ed43218642017a3d3ca17077a27fa396c72d02ce05ac5f6472d99ae058c62046ff8a020c842ec46dd982a32bc0b88d4c8d37010c022830c8d33122c1d686268cfb19f4245848514e119f6453847d1165189e6668d3102ae30da30ac32301c60c1a26dc4b90aaa171c0fa84da88df189c34c4285897a2d12029c7df0bc600dc266845d050a1e2c3e6877b0a72169c3c0879700a61e84120835508de18543f28b191c2d11be15b878b0ef60d541208037099a1f342d385390bc60d8c58c833080a71e043cb85b1006e13343e685a70a7215842f1805900a6004c02d824d07060af45c287e506a21d0c40c85f70e421cbc36e872d0cfa0d3c093869b06ea1d5c09f87c7102e1f0423784bd0b2e37a415281b10792110a34dc24d057a0d3c3a185b10f021bfc237c535024e167434d846f0f8d1bfe02c805b097a1fb46f487a68cfb0e0c3f283810eae20cc6ef85510fa212f433e469b8a6a16741ed83ff08c919de38686768cfb158427c84e5051620fa142c7df0bc600dc2668033006a0a142c584bd0b3219f43e6878f0f421f4442385390b4e1e0417282e30f2e0d441878365056e07d42e385f705ea1a2c393468d87c236e233ec05300b60a1471984bd006200d43c787d10f022e141ad8797056a1dec0fa8b63156609645ac44dd82ae2c92142c7df006e13340198053002200d402d845d16f2181414287cd0f1e1e8425b855904860db43c0820b0f2e0e445a285c3056e1f440fa8d731aca130c26d86fb0dfe1c94386869b0d1a385c17a8351061e0b72142cb790bc600dc26680530022016c3e6878f096e14e42d385590f022e14105879706a20d6c5a285c306e61dec3a187d1047e20640fa85f70e521c84386872f0cfa1bfc396828509ba18341fb87b6970b00cc01a85b11b952dfe6888ca902ae303a5bcce270fc92dce6878c0d02ae329a5a2c4f90bc12c6634c872f0e4217dc423c8190e850a0e41f81f3054e0a0a41fc4f90aba15ca1bfc37f0c2920ce25387b69033123c3d94817880a125c23046bf8e1a1afa3fac7f31826055c68a47f3829e058c6004435886a16723f6c03300621eb657d8abb02c62d123d3c033006a093415e82a505c60d3c3d2c1a71be51e062d887808f2717a4121836506611e2e0188035055e09141364787877a367a3c0c033006a0aec18f82e28eff085c5bd47058f260142381c289051e0d3a372c05b056917862ae84e48b2b11442eb44cd897616bc27e84cc88bb1e2c018803508ba1b94298857104da13e425b85ef0bda17842f887030a76165441988470f5a20fc3c383df0482154428c87050e1a1b8c4058819093638222cac53b09d612dc2f785ed0bc217c42d385950f011bd638686f48e0712dc3fb87f30f4a1fd43bf87f10aa2090429c85a706aa1fac3c0849b07c211fc6f387028f031e9c3c087ed1036) (ReplayFast.packedGroup 6 0x2127c7c4c3168d3e3607f80da8d571aac3274ddd814a37727c5c59708793e267c485cd0b9e2e3a7c4cb950ba22f1a7c3c51708c9389e29d83ad1c4d3e16280805e8dd312ec25f83b280a31ba40284f8385de2c2a7bcc0331ef13e062cc84bd09820c1c184838704193dfe3988dc106653df67be8ac302c62c027bec16702d62aa209ec62d104104e609e81391c492efe5df8bc508522c7a7bdc2af0ae53de605a806b1c493dde2c585fa9eeb14943074f738b66180a755c5b71d550a8628d852305413dc608b843908ad3dbe1cd83b29edb197c32080ca9ed708b41074e8189d23a042714f6989a608d46e34f6798e233ac0ce8d4e9ecb15bc2b585348387010c02081c29ec304fc3918f609ec73d7c1a64f61827e3d7c1a747238b361c8a7afc53304a2094c2844f5d89ea371a7adc5471eb30d747674eb19c2a120c758471d89721c726dac5ad1b6903de08a80f68e4711e41f287229eaf101c21d4f5583d23cfa7a9ce3b027e14cc1a74f5184620ad27a7c6f30e0d3d3637a86e29e973d1c1f84f49898a0fac7a3c6bb0ded3d162f68f43857616727a0c1db04153cfe15e8dcb05be046c0694f3d863e37fa755c54d1d553afe2f88ebe9e771404029805e817f02dc79740bd817e02f42ce4f3980d2021279bc56505393cd60d381d69e67105c067c0a9019d3cc606583110cea191a797c11901a53cb62b685690a693cae2ea850309a617542a285029e5316dc2694f278d66194a681c03f0076340a792c0d9001207da1c6c567071a185a791c2bb060913962b2820909c93c86290853304d53c7e2a786009e3b0424054842901b93c6e025804d0ba60c5240ac7fb0936205278cc01f01093c5e72887068c87190c31c40c181821672100c20109c903360668eef0e2d3c56065800501013c4e05a80d29e2301ac0424f0f81963bbc06d4f0d80d20252785c59906113c2611981f09e0f00dc02f4f05880e10f2781c4971b9d3c0615b872e9dff019c0484efd97762dd426b8bc69df710540664ef985fa04541944ef7971a10f277ac59b08793bce0ec81e484c7098c0f84ea3851e0ad2145c2fb05163a8a76ac5f11da93b7e1618ede9de3032c777c6410c953bb61bb8eeb8ab21832774c19118d53b9e2da835d057a17f4291834c9dcb088c1734eb98b523ae2771c3591cb13ade2008eb69cb316a472c4ee18a763b0a76fc37b049a0d3a76ec3df07e1195e72086569db716b42eb4ed984120c3276bc0bb01e5392e18f8e4a9dab0b0c2ce4ecd8b623b32769c1e3074e134a768c517067115fe2bf860c9c970aec7254ecf8b6a17f21c4c56707113b3618f85da9d9709141374ec9848a0a82763c5b70b393b1620184609d870eb42644ec183de0b9275fc2bd1726367a72fc3e10ab60ff2367c5b71cbd1b1636286ce9d7b01a4013414b8262052a75dc5571bbd3ae629f85f69d6f035c75ac447085d3ace223841a9d6314fc72d4eaf822203c2756c2bd06993aae0f784ce86970af41a548178ab6205a331c66303913aa631686389cf3145473c4ea7856e0cca752cde506653a8e11682109c9b050c0a083471c993a8608f83289d3f0af41704e9d9a0e06146434e9b822603c273ec4011cf93a660f7854d09a53a5e12083349d2b100420d4e93867a0e4a748c2bd0b393a3e1248d9e9d1b01b40414e8b83d209aa744c39f0761158e2b1860e9d0f1bd426246af8b56100420d86c90d861bd435784c5085a13ac742c3b709c53a0e1cd83c68b47168c20284471ced3a06117820a9cff0d442fe4e7d888e10b273dc54b0b6617ea73cc6250b0d38f62a58e3c9cef0eb46f14e0987ba382273ac0bb022a03c2739c0510ce607da125c2a10546092c1074e71885a1b443704349849a0d22737c36f0d461b7a734c0710125399e0288687055536c62768dab8a7636c26c3c5d10b9a361a6c1cdab1b05378e23e8de30e01397e0f782de9cb7382c2fb4e598a8217da725c5b105c1392606e8e478c92187a71ec5b31b8d38ce03880949c5f159c30744d98b8a1cd43998e510da2136421684eb088a177a713c4c508361b2c37b4e1d8d7e1b8a6d5c5cf1b553856202848307be117a706c5290c1d38262f1824306ae38ba702c5ad0bb138062018ded87c2117a6f1c41b0d8e1b826eec051055b1a1c1564dbb880e11c26d8c3ad09892da629c85f695cf090c19c4817847e1bca380c3df0e010fd62ad83f48fe717a472d47ed8bce3832397c5e31bb91c9625c8b688e3f0f7c6f1414b8bd2052a284c5ef1b61141e28485068e3b1714724437f8bda0dfa1c4c5ed07111c6e0b387ec8e0717c4381471982ca1fca38bc03b1c39136625c84d88e2b0114573470f846e1e42386c5e5102d1c2e0168e588e130d9470a47018bce382237cc06b1bd90cd62f48334898b12dc26240cb8056032a0f3c02d03cd079601681e4875f00bc1d740818052020206ec03b01b9036e01d80da81c300ec07040df8076037a06cc03b01b1033e01580ce811f00e40474091807202420fcc03d03f107ee01e81fa83ef00f40fb40d1805603420fec03d03f9033601580cc8de317a46dd43c1807e0f021e1c03f07850efe01f83be8d8b1c9436246ed8e4a1bc2318c72f0c611b3639786f88d5f1cbc366461d8e161872355c70b0d5519c638586708d0b1c2c342463b8e1618ea354c70b0d5d19be38c866e8c9b))) (q (ReplayFast.packedGroup 6 0x114c092506381de06f2830c4011d65417e1048304a0bb04c481e505b8352075a805c0c10299195e81e865702f13b26805903c8a271a7423285130e25379e1228ec9152a379c13550598b8a1c4a20ec4470839415e2f486e10dce1c4c7298515067140f623e903c9ac7100c2408cf987c21192676c47d07be33e2639cd6318e6067c676439f873e414282ac245207312ec2a68e9920724142794c3b11e51414e00f802302893ad62dd8eb4a0a30ec474c4ec18b6e3b0212ec07f0a860972827c05d056935161ee83f099f3386c81e4cf7998230b40b18d4899cf150c3794ce3846e0ad2636cce7033e31b2670cc6919c6067c6a54c7b81763fa263cc16f02e235221cec39d07cd319e6378ce9033e3582628cc6719f206346284c678312061463d4c4f989e3514670819f18cd313e63c8cf7031a313a826cc8d196a067c622504b98362f4c0cf8bf0a093046c789504784920af41ad834c9d1f0d6c747504587c2119a391cf5f0e460d32663c419198d410e2958616a08332ec692815718493d362d583ad1e9a40f6201903ca07f349c6a18151184d37d637a86b91be940f61ef8464a07701b404242719f7e01ac1384f4d9e9a132281cc39d0a69409e11b83288c07180c1a641eb83d6009a1a4c37b069120661c090268dbb206436e816702d62f9a81bccbd1a4e055c61343c5808e0f140135035845a083279bc2091e6d28ee245848114753b261378f3905352a561378f391d912a3e02180410381299654a8a65092a2a3a3f6c07f0fd940ce19482e2a063017411680d305c540be7af8723069d40b67288e34a0570b0c1be834ea05316e42e08a6a9d170af438f813b026e38941c088b30cf608141698b8d1d211c7e1268381069d14661ef85190de6394c371871e9b970af474580b51b963c241704e8b857a3cfc0f8805d0466034c1704247848e3a2a079c11501e5409e1268d9e9ec704fc7b150259cd2024c039834ca04702cc0794e2b8ac20abc2a4857304d613ac0f184c78a72169c26342c18b360b047158478a04311cc23a840f203f0f94013501d881a0f8c238501b89da136a141c2830509406612285490a69405e1e38dae9fff00741238fbe9c9b17c47264fd384423f4a798c1071e612e4e2f88b92994f011c65347ed87be1fb27e8c3d91ffd3a562d48e949e5703fc7e843af87a20eba513c067144d3ade11d8f2a9cef172475b4e6f893e39ba6f1c4031bc5361e2d58e769b07361c6c14e038056380a807c2b7201d40160819004a02b041c0684e6b808639aa1e0c3d707813b1e25d8ec69faf040c7eb4f3382063cca3bbc1110eed3bce10b8ef29e470c7c791471d8aa61c72771c48d1dc5098e11882629d77129c75d471781fa1c5a38ac22b0e291c262f487089f27027c1558f930cfd404e03480829e8308a47a0501182323c4a74cc5b71d31117628f845c9bcf076c6f34d5b806a356a807c24106d20cc263cc185031231e27fbc2c11fed3b2e1578ecaa01b126c231500b9cae0cda804cdd30c19401e08d82d9016d401621480b101b9400e2d784ce8513025c1448ccca003093c14b8ccc9df702ac084815b1df53ffe113810f0c593ff628d852b04d53fee1ce83b09ff308e402f407780f201dc29a4ff7857e009a7fac5090282009a7f9c53f07be120c1f54e6b8226017a17bc2b705ee39ac1984e918be23a4274ac4891d293fc61ee83ea9fdf12fc25e8597079210ea151c11903ad0a6e151852b05353dce2a58f728c07148c301434985860d227f6c06b01053fae2c685d68e4b0ef427687249fd3045417e80f08db30b9c36c844e9fcf116c45540c39fbe0362060c0c301813f9602e81d69edb07640fb400f802e003c08e805e8d573c9c1e143af882e0e6478e86ab075d072e7b681ca9fc7048c1944ec785763b1a1cdc39b07613f8611d805e9fbf19d43284ed7834a3b5a048c09b01213f7627e85450ae53f6e05e80f286030c042ce4777816606dc07942f985f216723bac7770eea017a7ecc0b51f990b5e007801700bd0036006801500bd02de05b80d285930b5c164859c9e2b18cc78a4f1f8476140a037c1891f1901b6036806f0a69289e0c88277011d0f061cc84d7078106d60da8e689147045c76b488f8062017a445c35f1e3d19f633e888b11461234244888e9147222c451848f144d222e243847f0906222a7ebc42901b52d8610d8b609fab137c5b14fd38cea0c42772c02d020600ec1ec8ee49fa3088417683109f9f007c04b4fcd823a034a7e5c01d01253f2610b81d903cd033607e80a9032a056c066413d814a04f2144c0730512025a7e3c02f07aa0b9a7e2c067011d1c6638c8bdb02a62f927e1c54f0b163f061af85fc9f7f02141384fbd80e238927ddc043008a3c2a7dccaf502122d327d5c0fd015203625b0c2eb06211dfe7d5877f16c13ede00481e495ff04340828afe9f6b01a40494fb3806a00c41384fb185ce174c34a83189f5f01940404fad822202cc0694fab844608745ac4fa9805e00b45ad4f158c823c527d0c02b005e2bf257ccfa11572058c57c4fa182ca3e827d3c01501093e967c880d29f4701a404b4fa182d22aa27cfcb47029e2cb2582c41716093e760898f9b835a075a57dcafb082e2e9a0bbc33302ee196632c86a09f33036c56c844c9f2f12bc2fd4f9590ea21e41d6887e9f2718d40474f918036) (q (ReplayFast.packedGroup 6 0x40c7cc44679da2119a289c53f2101143625b853b0a0f17a42ac82430de5134e0f48ffe85eb3b4c6df428982620a2212ececf0c32097450483690b7a0adc44286ed13e60a262f485a50806144a12ec289095e0da412e86191d9e17bc44284d305ea27cc2d2850d024e15243f0847508e614cc1f2840f1f7e07a485d42898c323b3c302832b05d20a241c988dd1d9e1864442812904ba0ba426985491bce251417a870885130da412e86191d9e17bc44284d313e6169417a850d0b7a0adc17489e50a0e2794093888513aa122c2a485ef0fc218142f4832b02b2054c30089ff1b723c5c294852d055e0a241c881be8c0312845a98e608a1b27544f9848b0a920adc19c8709047a14344a28561055e40e41378a1100fa3b0a17ac6191d9e27544f9848b0b4a09741b485bd056e1a7c34e86f51ca21a2c3008a110a7636ac6d890b509d60bd2269c6191d9e2754442891913e609041a990db0d3e19dc6df81e30d72150c03f86191d9e122c82b8a110a8a16dc26983a71a8a2792828d0e7093642b271bc04301ca017a0e7c1cf1c6e3aea767c25d1d9d3d262528a849d0f09142b082af053939ee72987390d42189420284970c1a143c23346ed941204c444245f980fe150c1f743338ac20a7a12ec33304ba18644f943338bf2167c85c8491066517e62fc833384ba0d441b485bd056e21e44f581310666394c39c90e713b117e62a786ed07fe1bec29085f908e11bee24885b50bf51bb612e83510b7a0adc2f4890d201e124434e8e7b0e2612dc4f6468984da12f481d425d84ba0d442d2861906d216f415b86891412100c388873121ce2792344c25d06a21864195888506c22794283c5a50c320da428383ff13aa122c34485490bde0da46e086ed1d4e385c093824308f2251429482af20aa15cc8428a108d1327542d285bd056e1a2437d860114220eb474384eb0b9e13b417ac2f5213a285a743c53b07ba3d22283c5a50c320da42de82b70bd2141c38886890df627542458601142212dc2c383ad0e0f1c1c2e68e868c0317bc25d8eab20a213d41f18a172032435c4a2425d86be16d41a885470b4a16f42fd84910a8e43b4875900f0d3e1a8431290ef0aae18044e690d104ba415c25c82a71406430c50250ef938e41744ee50ed90fa180443b50eb9222180448550e9894227da83cc48120f1439e2ab849b0c1943962ab84a10c190976120825d21b5252e2ac894aa1c7091414f4fc18a4214a42b9446f9e720a7a12ec46f04b93c5e6dc85210a663c8413781e91e723f024a5c5571295136e25c8f1709b5380e2ab90d09697380c5a54587896e0eb42c350d384920ad20f5c5450b6e07aa82bc48b21b6432434f4ecf8a8e3b3a289c48120ae144c86950cd897a41a27bfc2b71efd3e1e15b85e7026643342898f86a1c315242b94e4f9c9e0cc2761c549075a3b0c37b86bb07e5393e72785f6a187157486144e789d6139a274c3c509d110762d2841ca1bf08dc6fe4f3f857a0b9405a8f3ea1bb150c67650db86a6403a73bc021028918061b482b7093618020e7c4a51ced07360e6804b039d43660f1825ea05b40b436950d78b7a07d426d85cf05e90a6e246835720f5092e14d822f0495430e2a290c2a1ab090c71850d382623e1e7c38338a1a317a41208ce787ba339a300c4030aae18343988e2d0e2242bc1a8847b0c0136c62d28db0a19f0d4476750cd86ce0adc09990569d7f16d41ae8ebea19701dc0a64f7f8aae04a41b784a71efe1832864c07f075a14f435c83f28cb304a46e2865902f13ff603b81449cc3169420084470c623982761c53b1d8636ac0f184eb1ffa15ca863c0890549431670d8cf8a18713d42b94e318ab60f74718507d87c241f2860c5451b8d3e8e7d181bea03f407480f8470a0cf12e483350bf84860cda85ec4071b993f0685d80eb0375379e1578de69c570914715454f8b6a153c7e050bb8a660f8c1f28fb3004d42e62a385fa83d742840f550b7806a00cc17250b5861e0eb42d286eb0d8e3b0c6d581e30ba60b740638420a047044481150b3892e168a54ac2450a920abc54a50b1827e1c7a857c49b1c011c462f48dc10e2142b66e98dec9c8715847214e8b9d16206280cc561203142ae11582b4a15304c43f9438b8716184a853c3430a691c4684787109d670e9c75950a598fa33ec0c28d4c9de302a407e8ef0a01701dc80550a382de2fe2740c3c51d0110be06a842e9fe337647f850a1806e00d426941eb83d63ca26c3c4031b0d1076200841c8397053c0e54eb588023ad284fc489091a225a84ec1f30bc1426e27a84e4a13315841cb466385860df4815813b0d3604dc712444b80da020a224c4490896198a84bc52d0b3941ee15b85a920f542561ec86d885830afc16050939fee1672848c5a90bc6100482c508f8a2a160c198507b880241ea846c4511e09422e15e834ea11311fc762508782ae3062842c4eb1b55420e1d68ff0975304fc8154afb95f62ea2840c3dd0de541fe0c88c889c1314fc2ad8e08a0fb156c379507b8b921cba83cc13119f141de022804709d141d60fb86718ce2193a780c5bd1e0133e62018cf89de33bc406c41cb815604140e55073805600bc20f505989724162838c3871db119ee1c3867aa0df1874327458788361b2c2c3506d8972154c379506b9cae0cd2834c4070b39419e2a98e30a0cb) (ReplayFast.packedGroup 6 0x155c1958d890bca275437a86bb1e9a12dc2da853b1b62161c33184eb03c609c435f83dd011a205c1fe8e8512550f6e29e88168657320c2da88dc85b3155c2ac893284df1aec30c86bb04ba16d44b186bb1b1216d43608605065609bc1ca82d90dd63d3427284eb0b0e275216cc5b50d76362436086eb05b23d32137c5b50d76362436086eb04de1aec7a685b505b3285c6d889d484df1aec2dc85b507b63c846c4826f0d821bac16c83db0c1a1cc46e088dd128a090c19a812911090b667a685b505b2082429e8e8712313c862da86bb1b1209bc36086eb07b614142a885590b6a285c16c89448d830f6c2dc87330c1a155c4f2458987ba1432137c6bb0c3209ba1edc36f11b909be2da826f12320d4c442426f8b6a320c46e83511b123d3476889d504de251412186c113c909be1d6853b0a92162c2c49019055e09141ed8f2104de078c03e8f4b0cc53a162ae8e849c1316d44f94d898b6a27cc641c6190d7528a67a39082914b122477190c90e511aee2d88de9143a16c44f888a50dc61ca42d88f871e9a14e42cf89d3091217dc1a886bb1dc6220a35dcf870b62274c2448f4d0a72245c6418e2b0dee1aec5144c838b62250c7a689d3075a3e1c2448de90b6e163c4f190af140e362446d8377094e02341da8d97190640941ca4d899f0e3d3425b85b10b3e163c4418e091b1122964528f4d0d723e1c29c85b11451095e35c83dd04ae1a2a6c4c7db0fae266448b835b1ec522967c385b1114928a64e9908313c522967b988a5091e28a2138c24904e10b667a685b10b3e163c27284eb098a3d6476c82d305b2362420b8cbe9f7f0eb476742718a92411c1ad82709f33090c83e468d8d1a11fc72d46c18a7615642f284b7011a0f74253862b0d820fea2bfc58d08850cc62f2855707ba1bcc34f87350afe0cc206ac0d503e640b42194f878b6216d450d4f7b891e38227b9c489091a224a7b8c6b91fe52c3e2448587161e17da7a6c5b10b6e3d345074f5d86f60d241698f598b1e417a76cced91ee236ba7a6cf4d0b6e37a430c8a1283ff3a1c2a482af03fe140c2b94f4f892e40243864f4d8b6a16dc5084f29890e27aa279c5af09e53c966db868884af095c1f844f38abe3c5a028c05109e53c5e27e8fdd14563b8672a85d88fdb12142a187ec9c53121c76e4dd1803a00840a6428784560774143820a9b9719343378f24986f018c047446b8b3a0304235814c911702f407846c38a8e1a5e2d685fa8a2f09947f6441f982205c465543e7883e0f9c50f8ed3133a374424889f5110e16d44eb848b0fd21f947b986971116284c7f68dcb12360eb4012807f076630da20fca0b110e27d42408dd107ce287c769899d057a16d44eb841f018e0b940f18ee71bc23d640938a130a6e3d3220fc403083e3904714441f8b4a1b0c28b841e9c5340f40938ee68a2f275c1d685169ba30f9c50f8ed306ba26726e3c4f51c791b360fa8a188a2f378450943e7910e1684769899d13ae14fc24786cd14320f9c48d83590bee1ca437a86b90cee145c2678a130b0e27d2267c07f0a8a16dc27a84ce8a2f01fc2758517142615142db84cf9b8e133c1d381e31bb5145e03f851709860fca28bc07f1b7e145c1f743e78aba12f44eb848f0a7e1fa43f2835b208e15241248dfb024e09c40f181ef03d2284c7148a0b1e9a27d21d0c3a107cd1b36769899d05d213546e8891b06b6411c2a4824904e2078c0f78deb142611bc27684c7128e1bbc366901a9ba3279c4eb848f06b201fc2d0853f0bee1ca435c8dd09dbb101424a8dec9da70a2412e89f49d63121476e446f8ac20914157846f04dd390e24a8eb09b570f7c3794c798be2390a513c16318f11bc604f8a268d13170487246638b563b822fac52f0cc5161e2d58daa851337a473c85a504ba0adc84f82890b0e17d429f888706ae17dc39386c70a8a280422390911d2a16dc50c83a71eb9161e1448e7904ba427c2de82b70bd2275c500858714250a2673c8ed306ae097484f82890b4a275c29f85f70e521c8437a86771baa1e4c4a38689123609046df86f12192078c0938a131b7215141f18f288b0f10042c34f018a76420a396c72d1ac232d40b88c1a9cf337a412e82890df6287a730c56120a91bee2a386fa9bcf0d4c50f87078a9e246a2fac25d13ad0a26144825d1bd2282a144c5bd0b4a39846f382b70512212c73c88cc85130adc2de825d0b4a3c5c20185e90ac60e3430983631e020a242fa88751102215c1ef87069e2f221c4eb8e7986ae39e2730cde91cc1245650b854f122939e620185e90262417473c8ec89cc33c5c12e82b71416287c4eb854f110e04c4730891a9e2f09742de82b70bd20d445058a1f13ae100c23e8de10b0e284a787c48920f53c062d2840308fe3c02383c4b90aaa090c7a745878b4a12dc2c383ad0a761c1a6f3c40308fe379a769c25d110d1c4e1b186128a2b1b8437387131ca6145419b48af915e1234244888c915f22bc2458a32886300fc01d84309da33b44246848910e93b464ea848b1109152e2a590a08d1315844eb85ef0b4a152415782452072284c7708db103c61a2450c4ecf87ba3fc2761c713096e284a730c2411d91379e1b38f868f270adc3c94ce781523c3a5a9c243066121562a788548e130abc1c844679b8238b423346ed89d61a762a485611ef51a2e2ab8ce68c03)))) (q (q (ReplayFast.packedGroup 6 0x3a1473e8f9d061139f628e85250ae612ec25e858b1cfa08bc09085db0a053a167dd8599060e0c140898e7d8a4a12ec28e84bd0ae608bc79d850296bf2e0c5af825915851bfe7dd85990b1639f417086ff1cf6044474246ff8dfe3a5c11a892a9cfb149425d851d0982377c73e87af0ae539f66ef86ff0a4a14742b981ed12551bfe37f858b0bb51bfe01a8fbb0b161bfc5d14aa18b1613ac73e85d915413a1601a823100bd10e625e84bf08720f2a028c4d700a12d665ac84c316dd2a8625d8aa1097a3a12757c11303ad3a5e292851d0ae5211642084ed10893a2e20b89f49cfb39f425e8e851cfa12ec550c4bd11ce2a82742ca1909da287273ec51d0fd2014c1904e7b8b3212f426083070e2a3c2a73ccf8f1671271629785990a3a09b472282af05660c241ca89c501d206dc5bc4e458a5e147413682af0566343a70fc72f0925387625e84bf079138265378a4d092a29ca4e2c599097a13041068305138a0e526fdc0b316f1377e25d84c104c2376611881f09baf075c18281ad0611363605d8fbc9727162c2ec48e7943213b450948b388a23b6a34dc5230a5615ca103cd8d071a0df430982530bea22cc161869b1ea602347458ebf1d1e2e4c76a88a720562e3409382070cfa239c50d8917142a281c4f88943047e15042a689e291cf229c47386191416286448d89f5128e12e411f85410aaa33b44eb48e7914e27cc5048919142e287c4a2823f0972154486e89d484a7094c09d902a8c230f7c1f089c68a9b12e42a988e6871b0df40778f3d0c2215341c687e51b4318643eb46118a9a0d241ae87de8a9b0df400888b31c8a08b410686110586363404690b706ba1f5c3f286190fbd13de2a684f7200536361be80ef1e793626481807f10d1361e80e8dd72041360627c84e29aff37bc04483fa8f7f010c0238442881b38942f7808d0b3a10347aa80268f7b1ef43df805e80db0214043854900d9354e0598eae99070d4c74b4c2b83e6431a573c54106b217da514c36920f5271618281b3061126ee1f08edd1c3a0ff2288c1631851119e0bf8c7e8673125c2028e7b08ce0ce439885110c192626202904492fb1704252860c8d9317143644933811a17bc29683e521251cbe2f7909708f116fe28687348a1716fc30643f38b0215d42bd85830e5d0fb61f9850b07d924ae25e84bb0a0515e61aa854104821a843958487026217dc2bc83368c5712dc29d83dd0c551ebe11a81f08d9f023417282e104663a82364c5531c3d1aee2ba85f68d470f84806460786b6411c15e8ec120921b3a035c06b004d16de2f790688b6316142be836d0d462b9a2cfc1bd00e207022c7c08d006a00cc17143e787ce2592278c08d00b600d40198059206513162b188d88757266c144896284e30eac27884c4811b37a4495808d0b62122413886070b1d023604689d687b712dc1ed44218a923b2a20dc5e921a90cae4ce82d386ae221a138c5b1011a1aec7a6859f04e20b4c19589f5075a100c24185cd08363dc436442d389da2862138cf4d0d7613b40468a19125609c40468a0a84e309c42d8832b09123d341d685b70aba13ac2718f6f20ee178404686bb0b1a173c2e6858f084211c46c08da10a4214cc169822d0246363402f8fb30f5d163e04689e684e315742c6827108f216dc27584e31ede163c299897d069909c619585b70aba13ac2718f6f028209c47f6897d0b623d341d6893288431aec2e685b1095610824bec5b1065612247a683ad0d760b4c2e785cd1afe12ac6c04933811a221c48d807f06b230aa138c55d20ee162c2a48dfb06b609c485d492b811a27d2473c3e121891ade2dd8e7c8d5f271473c89888b6b0a3485545b18b6a023450f44219e9a11ec1d6853b011a167c25790830d6e1ae43638729084217dc2d88d5302ca221a331c1a71c65181e7a6853b1452161a2d8c5b707690cae046856313ad023635d8619011a0cac25385b513c909c60f4827086570cac6c486bb1e9a16d476885b10c32285c4f289d51b6214ec51445b1811a1aec2da85b10c32279425089fe8b6316d404686631b123b442f286bb1e9a12dc2c786190c0e22144ea89e50a760f742d8899b027e42c48238945123208fc6ec8db28b6336247a683ad0a7616d433185e50d7612dc2d8858f04ba258c85e86af128a090c767472586da0dcc4a946eb8c322372360c9bb04ba25f2357c3871db1198e35d8619011a16d4504849b13c909be13788e7092e2392137c49f094a29a2046c08d0d763d342da858d04de320c4ea89f312c6198c5048d87216611146e689fe8cc716d464189f31e9a27541d6853b04de023435d85b90b6e27942ab866313fe111c2008725142e157476886ae8cc727cc4ea83ad12c642f47088f6f1da212ac6d2426f8d76186470486bb1e9a16d4641826f13aa095c504426f99061aec12e85b51336320c04686bb0b723d3425b85b50b1e42c409f90471296198c30687350bca27544a2891904de2792331c373128909be11f868a811b320c13785b5011a266a12bc7011b0e1b8c2e686f50b0d023619586bb190636242dc8f4d0b6a27942ab808d0e6a18346ef8eed06c6258c4a28e8f1eba24644428ed1142e275429e807f075a36c41ee8f4a811b320c2da89e51b1217947a684b70dea02344a289d50a760eb42c3866309d61a7448c8ed104ad023664185b513ca) (q (ReplayFast.packedGroup 6 0x1a5457b8318887302740508ae3157a06dc1478fb487af0f5c1e9843917612d761878b5916520bac5d382ef1f3a2c525acc5990b16377c1704b2995fa041c10d8b5b03b207dc335868f06212bde57b85cb0fcd1e6e25e80471f761e6c3f38bb109ae2ee258ccf9b174d2c4e17482ef05d62c545d38113035a03c257bc5cf17712b6e3f382ab16f919be0c48bb68c7b0b5457e81630773041406541fb95c6026c03e803902f612f42608009138a2b6c0d981a9162a2edc5a380a901fe2bf404886390cde07ec5b7821304e618f2048c063097a12fc048825b87ee2c1a0fdc0290cce07ec12d8b8a83f719342cc8591097a162c10d82ef03f618b406f842307722b7e6538bb095b7029c59680ab01622bf458a803300862de212dc2d117320b545ad825b1de51a1e10d82ef03ed18f60bd8ae3013630dc31e8687097a13041078deb161a08545ad8b7d04b20aa24e2cba70f3b1494366cbb70c2e182c007458f897a1304139828104262dba210c09d014a2b6a1b8c22f12550ca657b817d02fe2b32182c5250a5e010402282a4801f27140078363065214bc2cc858f060a0d941b888df133a1fa43ce834e860b251c0078363060a149429784bd084237ac14e82af154110860078363060a14942978421055e2b7c14e4421860a1b342108b0d1d2d1b3619485990b160b8c16f86cd001e0d8c292852f053a0a94020894f06551c0e2c585d90bb604747c2432b8e060d82007c30512ca0c141f3800f0d9a0cac3f4851d0b160ca42ec85db1bbe166479d811d05c52c3625e84c10456083a421c843008a2c323cac795167d2c36292852f07023994421400f801e1664194858f0a5e149458c830507ce0ca42c58e970bb614045d148438b32210a57bcb0b03222b4a56fc4211d2d253e01984c1097e01c405a802691cf0adc3d7c2411c9d003e00789468d9b3f0c1948599097613042c586cd0bb2176c28087af05c6047416b8fcc8d9b0c141f34421897a1304117820e8657003c1958b9711ce0c1419485990a5e0d345c48421097a162c2c782df05c21e746f586cc91cf0ca45c48421060a14942cb852f0b3212f42c588e71626163c16f82e11bd6354c059817b036606b40db8e2516521cbc5a08adf15ee0184085809d053e023c49a894f0c6a04c432e81c895ef166425d84c10b16163c16f82e104c637ea473c32917120c142cc84bd0b160bbc5b38deb05bd1086021804511cd0cae00783290b3212ec260858b05be0b844a38af70f5e3f0c50f832b08412bde18283e706522e4a3cacf8316751b366a988e6801f0c1425e84c104e6084c00783910f2a2daa007c30504e61b3400783290b161fa43f283e7208e413c7c285d88d9b12f4260830504e6084c3f487e50d9a1e741cb8b6a801f09cc18284bd0f2a1f943f484bd09820c14139821316d60e5c57b833d065214942cc84bb0a3a12fc2c583e7001e009c82385730bb61ebc28082e3023a0032007c4bd060a1304139821316d60e5c57b833d060a0f9c25d84c1065216642c585d90bb6411c3d78501001e0b8a57bc52f0b32130425f834d027604dc3f487e5004d239e58982ef16cd1abe3578a8086531ba4194483d96922cec26b8b5687af0f5c1ec8bb2876712f42608f6a8653239c19483b3060a149425d851d097a13042b982371bbe083c5868123107a2d6450c84d715ee1f946f84b0d860a0ecc2c585d707cd2c1e1e48bb095ef2ec42618b5c94ff2af456084171551239e53f8329076612ec25e858b0bae239c50e4a7f82460ecc18285250a3a130425f858b0ae617f411b902705ae003402987e9004d210e3ce871e8f1325dc7698a7e86530ca43f4878886530ecc28e85250ae608dc1828bb9097a12fc2c585d7178e0ca408d811507922c1c5918f8b1782105c2148a6e8f130ecc28e85250ae608dc0918788905f39e45ab479d826e04ec71243e787ce28723cac6cd128d0b4e4ce82d3143d1bfe2d586fe876715c41d946cd8d9a25921d9c7e30baa12f418284c10476083c25d84bf076638745c387951bfa1e74417884303ea2592421c4bd143120be5c389468f3b2dd45b78e8b15ed1e5618284bd00861e7442187951f1607d44178b75161a10a45b84b878a4a08ec2978b190f120c9c3f14b37822a0b5c7f44b0f933a0d944b249c592ca0c164e2831f0a3a0c142c589c50bf612ac2ed44dd89ba2bce0b1815115e52a8625d84c11bb127161828fc3097613044e28e970f5e1664495823b045e3afc18449c5860a14742c589c5095617ea4e2c7e7143a1f943f48f89046e0c7402f47e7847224aa3f1c23b12550c1618287e906360c743c4432b8fd214bc2cc8f79069a0caa3c4c7e500bd1bfe29c8b0e87531e2c3c443058dfe1f8c3f387e50976284c1828ecb1d0a2a8425f8ec11e16271446f85f51f020d8410a822f04aa2e545ab8b8702160ec46ee8bb90752275a4e2cec11e16166418388870dfe162c17187e5060a3a147dd8aa102f62cdc1b0899d072a271409482951ef22c265848ad1030a2c92106c22f04192cde2cc84bd09820c1c785833d06f608341178b57164605f459b44dd89ba2bd2765ce7b1d831bfc75fc5990b163eb41714e7d8456343a182c4bd098239f473d8113060a08ac10682af1d7e0d8476f81a503ad3afe37f8e858b32162c16f43059cfa39ec08985991f360c1273ecfbb0b32) (ReplayFast.packedGroup 6 0x63458a8ae300863632001c00300f62af40538f111f3d029e00189c5014e06a41e98b2c814f12bc4e280030a5a165c5da817302b62e64596833d08e2052203dc00302e22ed40b1806b895e2d1a034c4c1097e00c4035406584560a34687400380d22e2c08380c70056166425e858b015e000c59680ab05c6032c5ac863f0c8a191c5be86350d0a19d40328ae30072027c1738f3106320ba42e58deb16de1bc413b8b1515b60f5c5dc406580062cb405580691716041c06586470cea031c2cc858b05c602bc25e8f3105d237ac5b78b6105de2e9c58a81b700ca3abc5a3406580062cb405580691716031c2cc858b05c6041c06586410cbe2d645be80a50392060c5db400980ca028c040400380d2031c2cc858b05c6000c5a380f1157a01ec0348b8b020e16640538ae3001206a40d28307174e163c0fb4009814e2b8c0348599018e162c1708b5900062d1c5c58eaf162a0a9c77882ed00122e9a053c0690b32031c2c582e116b200d40018b471716041c0208071034e36347128bb7162a029c32180cb19ce18fc0d08649174e002406e40f180d2031c2cc858b05c63594170407b80d22e2c08380a301362df4571807b034e2dbc1468e68800701a45c581070006028404e8abd15c600c40208d8d176e2c54321818919cd02be11382251301000e0348b8b020e000c0e940ad8b32162c1714009867a00d4292852f097a0ba46f58b6f05de2c540218d8d053e0e3a001c0691716041c0638aa5096a12ec25e86610d26000c5ad8b5916fa089418c85cb0b9e35545dc40038cc21a4c32f86650c82041c0158221202a032c18c83110006002405780ad0b7a169431681e503ce18c429e86ef04e102ce238867c80d302cc5be8105168e029407883b900d21904319852f0a3a3c4455e81f10102001431e826d10a504161dc811f0a4a0412059c3b90a4a02cc0788b47023e041682d86cc81e30ee40b18f11157902ce1dc80c70b3212ec260858b01662af4131851705c902ce2b88bb9046e0ee403486330b1611240598ae300c6020412a82b501e22d1c08f8df3096206a45d985d7060a017c2e687d681e31124034863301662b8c031808104aa08dc5508b5b056a09cc2b88bb9044607ec320802b0a4a14bc08280cb01522c541eb862d05ce18e43278c37051606d415240b3889215c45dc83b900d2190402081b300e22d6c11187a5168e041478a80cb04aa029c0548e25162a016437281b107ae03c42da827305d202cc5b744498772028404d8b470cc62b8a21cc4490db10ee659680ab00d2190421c8b471f3e0ee20fdc03d03f60ecc5b7443980d2190425884af17663bec5da43d382b612bc5da42fb823e416a0f8c4bb0982095412c8f0916b506d60bd81b502fe2c5463d8b2c8367010411b80690c6612ec260803503e2098c1678255157a2e640b78f151f5e03f45968d8d162901a6325806907660bfc17d82e9162a06cc5d3406996de01a458a80fd130a00ac01e864b07a618a405485990b2212f42c5843917663e2c6538bb11e3a3f5c179817b174e06d45be80a509dd10e65b78069162a03f44c2802b007a192c1e986290d2a02a407e871701ba0bcc5d381b516fa02942588b4687a712f425f82ab062a2ee41e98b06862b08ec2ea892a855716642c884bd0b162ecc1e88f8b15bd0a9e0cf8bb683673eac0d08bb680d318dc3ce8ba7036601a45be8237022a010c59b805f02f606b40db8031168e2b8c55e8439186d01a63cd81150f3a2e9c2978525054e01a414f81b701e2072e00d809480d31e745d381cb0146029404f8abd168e2b8c03481ad0125072e5b7821903661a0415541b38f3a2e9c08a879b16de09cc0d98b7d04ee2b8c0db80f10036024a0d9c79d174e1e6c7ba8273072e05ec18a81b3168e2cb421c81ca8f3b0d8c3ce479b8a4a1e6c17e86cd8d9a2e9a4c2c219043a26065b38b7c8f370ba43258b1501fa02a406e8695976e190e21184bd097e10ac1e58bb0836b05ec3218ae3051e06d4596817d09dd190e0bd818509df37cc5a3428b846e12f4260820f0516343c17f828d05d22e9c58a8ae3033a3eaa0fdc03d00762dbc17f8b1483ef2b8c0bd81fb186e190c065407b80f607dc17482ef162a044c18a81d683ef2bdc0fb4315835a06ac5d3858f15c507de18781f30b32162c0fb8571062a17646eb8960862b0c3c2cc858b02320b8a0fbc21b061e07cc01e84bb098200d4118826316b22af408c802903ee0c543178b5d00be3c2c3cc431581362b8c0208ff883ef0c3c2c585d90f36017a03dc21b007a12ec2608b29006613bc03d8af7130226145a38119062a1a3c34a866b03ee00040ec82e716b608c41318abd01362b8c020805e930b01ec4c08af709de086c01e84bb09820c5c34786950cd607dc00081d905ce2d6c05082631579260607d810b02022d1c58a8525176e183c007860b163102ce01e8b5b1f520764739407b89de2ca4019821b007a14b429784bb09820ba417782eb162a2e9c02180b31aa63894589817b036e06cc03d8b4715c62cb4131810b08723f147d48ea889df2ca418781f3097612f42c58af716ba2c5478582ef0ae22ee42ec898109de26125aec033008604441eb8ff917712ca61878b5916520bbc58a8b5d07ae2d9e2b88bb896bb0c3c5ac8b2905de2c541758ba716ba2d1c21c8afd020e3e8410d803d05ce))) (q (ReplayFast.packedGroup 6 0x3e44025404f8062130425f81c8809701a4051809b00c2000c25e804b009e12c407884ab16162b4c59e8b49169e2d542b8806508560fa441e8a2e809f165c70e84428097165c21e80690146026c030800301e2013c0258b0b095e01ec0578b1c809f000c25e8b4d15d22e04257857100ca01ec5e18efd07d228ba025c0a301360184025804f000612ec25e80a715a62cf45a4857100ca0e64214883d078628bc54386ad075a1b5422640a7800614942968597095e01ec3078471001e02bc5e4860b17562bac0d7800304de029c20b81071601029e00180a704de104c59740af87d2104c512406980c22abc0348abf012712c404940a7884e000c25d80b1032a180447483ad11c1024e7c580f080d32aac2cb83b700d22b1c221842b155202a40018399076e018455783a7012605ec0fd80af154e12c425781a714fe2b0c0668aac81272aa40308aaf000614942968597012612b430784711586003c20c826e812710ac00183a714fe23940ca819f155a38cc55340699556029c0348aa7013e2ad4563857115922a9c01983b70006165c25d84bd07ee110c52787ff14a2130c27681f114a60c3c381406980c22abc1db85970b32162c0838aad158e110c39784af00062b0c258845b1582104c5344061809e000c050809d03ca01a4553857100ca2b245598e1d157e0e6426b80611556024c55680b102fa03a41e18f271f1903a670e8abf014f10ac56340938006387455f8399020e2aa4563818908561aac38b4061814201a40f285711592027455380651566387455f84d7012601046c680608127000c25d84bd006a029c41b406180d202840f2809d154e019455985711592387455f84d70082000c2978599097612f45568061006604440498ab9069a265c1968abb036e2b1c02f8183046223c4053c4c31561024e03480a103ca02745538065156615c45648e1d157e135c00184bb097a377c55884c3141901860508069155a079404e8aa700ca2acc2b88ac91c3a2afc26b8041000614942978599097612f40538ddf1562130c03088370126389455d834f0302265c47880e90c2e04144bf406180d202840f2809d154e01945598ab103b2000c2b88ac9155202ac0a78e1d157e135c1cc8049009e00bc00d806104e22aec0c0800b0c3a1acc32a83c1078604d424a8ac684e316642c581b71fd20b8a053caad1552053c0328ab30ae22b2429785990b162ae41a680a7003609c455d81b71fd22d6416f4271897a0cb44cb84d71c3a2afa053c065156615c45648041097a024c55d832d03021cfc4cb88491c4a135c07580f1157d01a626081e50976098c04e8003097a162c2b88f3915e22b542618e1d15ca09c457482a7008a2c3438a82e915c20aac03480a715a2177456e828b0302174c52f88f3077a03bc54442ab95c22ba457281c50006165c25d8acd087e10a41d78187159623a47bc81b8854f027479c827115d23874572800303ca15c457884c10976098c56a84c3097a162c56b84d7054e175c54c42a78ae21734578428b95d22bc425d84bd0b16177456e85d3153109c604e8f391c3a2b9400181e50ae22bc426084bb04c62b542618031097a0a2c566827115ae135c41c8e551cf62b74177897e8517000c04e8f391c3a2b941cc81e50ae22bc426084bb04c62b542618031009e12f4021811700be08ac56b84d714ba0a2c6f486b115da003c25083c2851719a47e44271808a2c3472a8e7a83f7012c02781fa84b7170c15b8338812706dc147809283f707ec06d4223a0ea03620fdc64f0d520efa0f2c4211e7207920fbc23b1e0d07c655882d5156d079e597814f1601079605280a11569074e01f803d16e107360858b8e836b217c12e886e820b0da400740cb80c63e4a057cabf07ee2b1a053c2ff076502461aa85f680071ba4001407b977e01ec2128427162d01ee5dd842b163501be0898ed680d3010c05d806880d72bd45a78171155d000e03d806b165a000c7ec8afc80d701ac0378ae3176a12f425f8bb7014e2d1c0aa825b013a066477f86350121029e258807a80df01ac2cb852d0082000c57e894f08ee2cb403d8bb50a4a14742c584b1168e183c2fd8bb7001e116c0c1860b174e01bc58a81b70eee23bc228861911d901be03d84b1168e01040018afd129e2cb45db818300d62ed40aa80b10c8601bc32480918cba073203dc06b0b16165c5da800315fa14b428e807b016a2cb423b809102aa2d1c7cb867c81232ecc035859700062bf47d68b15012214b403d80b508ee2cb45da8bb7087a3f9a048c4230852041203dc06b0b2e000c57e8fad05562c545d98bb50a5a3cbc5a3866f1f1603c45d8842900f62cb423b80b102aa22ac300847d111901ee5d9806b00062bf47d68b1501a63e2c0788bb10852046c5c580af1e5e2d1c33782ab020600ec5da8107036a2b8c450874d013a10e2035c06b00062bf40658b2d1fb2041c57180a71e222edc55e807b012218e436b8fad03a5032e0018afd1f5a2edc2558183014e2c5406586530db6074e5db8b150c862ecc25d84bd0556113c2e585d10b9a2e2c78f8bb8814f000c0538afc8393010475e41b580062bf40b6816b17322af41688f791716010c0228fbb162a2dbc1778798836714747bb41078082253a082cbb101e312f425f83ca819702c432180da814f03fc7d68b1480f7000c57e80330312) (q (ReplayFast.packedGroup 6 0x110a1a4c18b030e31621a0c0110ac237ac27c869d1ab6023478b433986c20d04171c08d05c50cb60088fe0863305f406d430f81523f5a186c0290136187a185cb631ec90c1e2a18131048233b2182c0110bae211c11d879085ff042c0e8404f823a013a161c31f011a0b0c72582e306b6356a06fcfdf01bd0b5613c82771ae90aae63b8c7504ea31f2011c01f00460532153c2fd011a222a14bc10301b50a460088ff91dc107ee2a284fd200506e6008804315dd016e0b1814f17f900466f480110fc901660fa86c88027179c28c401180221f7c3d981b90f9a153c3bd853d00261e3c11f84b70a8e179402c805b0f7a1edc1d683dd1c621ad404685fb08f60faa088c36d048642a2029c481215d00de236814c8023004408840358aba3602018c5a909361a32008c0110f2e1e046d0401180b6004c00882e9041617cc0188035006e18640fd87d7099a0a1402987b30f9a1f442a483ad03ea1b943bd8d67184209646b741fb80261e3a0f5c47f0b5214fc72d87008027004c3c5877a80271ecc00981eb03f61e5a009c01306a21d0c1a98b850f4107ee3c0801283d707ac3d08241052206e43e684b703f61794807869f0d161eda0f5c29103d6004a148c111002600dc3ef878b099a1dec3e687b3114a1d0a137c36906aa239a09ac5431b65004e0fd8da10f661f7c3eb8111002609bc09a87968027044402d805900261bec3eb81b90f9a095c3e3428b811a42e2138c03b1c9109be15e84f084d732c460b81571a3109960cc819119d5098e63881951899082668b8ee919c907ee71787e483f332cc8438d1a83d70d745c241e597ca32b40a88c9a826b0a243d0411180b2016c3de40e9877a384a019c5410f5d004e01980e900be04d440a80e900be004c08881e51c220f2425e81c883cb04d401980e900be1fec2508810826b00cc074805f0712206a019c11101d2017c00682d7026a0e1c01982bb1c7100ce0f2845100260e1c07781eb088a00d401b838904120f24221857f1c220ffc75b84d100661fdc41d8845106a11f40f8c5ab1c4d00ce01a803701de004c10483c90afe07941c381eb1d6e13447088033006207c40de84ad03f2126c3f888310d321d3a0fcc033006200dc3f587490d32200a0f8c01304120f24708838d029907ae183830b0b3608241e4844283cb03bc21e88330b3641c209ac0e900be0e2409a87ef0fee12843f5413581d2017c00682d7026a004c0f5413583f20e24074805f026a07940f8881f09361ff20fcc38901d2017c088813503ca17940f887fd104620941ee853b0f161e0c0fc90670dde36c43c0882683f308f41208ba90f5107c61c480e900be044409a81e5070e128440183ad100a004c1e5803703e210943c08457100e140c2768da283e30eb401b860b1b21079600983cb006200dc416884110760eb440683bd186a0ea403f8752826b004c80b411181d2017c1c4800d05ae04440f287750eba1d8409a877309421d8c203849103e211c209ac13509421d8c3ad84070bde122429f81f91dbe0d241a083510bee1ca437a808d0f023b1c866876f0ed236c43b541f989421d8c0a2840703f1079608880e900be0e2400682d70f7a02540fd81e50fd6129c3fb41fb83f6129c251882c83f7203425287fc83cb101c0f2814503f311e40f8c52d039107960f284a703e2202c29f85a90e92122c20385ef1dbe0d241a083510bee1ca437a808d0f023b1c8668807100636c440241f183ca129c3a4848b006e12440dc80b9100605141d6837b1902068c6ca41e58712003c0e4c08d057616da0dcc5b30a9504d62d287810edd0446074805f07121f1c3ab849f0fc903a61c487e901d21ee425087c2820f151c2488696820b03c43b284a10ebd03c625284a70ffd03a602380450086110c2cd8407061a0e1c074849f094e2002074c75f09361d9a049c03d19e203c404985451ab633bc0748bf71a0615bc2b68f6f19e63434680825909861e12078c549012503a601c8f3918b1024e01c8c59007a33c46818b210126033604b801f00e601d427083c8812700e462c803d19e2340c5908b1f05220a3414b85351faa15ca045cfcf079101a64a3806786de24c2027c08d016d012e2e384da801701840058b0b009614742c58f96809701840058b0b0a5a165c25784710cfa2c72005c04b0a5a165c28e858b0016013c0498f97095e12c4238807b00d215c479c867d00cd01a6001858b0b2e176c21f84bb1f1229ac54483ad1461013e005811f00963e94005804b009e12c4049807b023e01a4132808b014f1f8c74b408b823e00c41928fa700bd01a60188599097613042c5806904c60b92034c597087e14bc28e826b04661f0c02f40679706027c575404f810e012a026c5250c1e003c00183a715f6182c5828bc48017018405380cd164a02c40348061164a012c0188003074e12ec260804f15a60ca404f8067167a098c2b88b39105e0134005804701e23e2c0dd8e551cf61e54463404d898212ec1318003074e15c44178b25009e0ca425e8b0d1cfa1c5476f81b9119621441ab8b4100930994043400b800601845a4839916ae0124026802f167620f40ec800b0c361acc33683c1011607e2066cf110095029e0258f110096018400183a709761304034804f15a6027c59e82630ae220bc05380af9f86021a053cb25065212ec0dd88f480d3) (ReplayFast.packedGroup 6 0x404002416982d21d4c61681511a551dae0b0817517f105a60a9816d02d11d765a284788e771cec3b5816b02ce2f823aac7550ede329202dc75d00b605445f0476f82c6302a39fc73f188d1dae612816319751da619e83608ecf0a046b843ab875627ca3b1c1591a35001617780048ec3062464546d5857e0b8a366c71b194205445f541e58daa079436690a319251d7602d8c968eb72ffc0b18c988eaf23241ab88dc8eab053c0a88bee89bb13745578af31552053c556475382d60554600416982d2301a3a7cc1902ba346a3a6cbf502c6323a3a4cce91a9a064c68d42d585aa0aaa39dcd410e7632a23a1c74d0e861d245ee817519651d363a6816902ca05b45f5474d99ee059c0b58be48e9305cc5138c188e87304c5138cac8e8332dc60e81571a3d1cfe0b1816717ad1cee0b88c0e8e4712dc25c8a9c8e33245c47d8ed312050b763d389e484130b7410446bd831a312a104c2090d7a31740ce8cd88dd305f40c381891a5d1b2e022822b00bd1a1e11386e883b3076434342dd8d7a1b2c0c58187189508c6118823705b9027604e8c650136303a387c231046e0b8a04ec0a1013a2f52385c997131a1c744c84705849e333414f4703813e028c5e946fd8152037237bc18d030a3432378c18d030a3242377c18517ed1ba61ec8fb08dcb088c4a346d98b26044c090843c854f06b415385f10bda0e4a348c28d0456082a332c22105da3cac34786910c9219947db80d88daf3f7c18846d583ca05a438c46cd82b205745ee41e58fea0792365ccdb1a2e061462f46bd8d7a065c0c0819318991af6104817f02fa314a002c27700090996131826502fa060c62c46b590d2212c099887c84c71ad413282628d6b317466c819f1a391ace13c82f300091ac62028e711db917562d785d48d5b023425e8f428d5712cc196c11f065911fe23f90891c163962079c0bb01e509960bf82648d5341bc06c469982620cdc72b870c8d2b327468b816318051a360aa814f19ad1a2e1b2836d12d51a1625c89868d07055c0a88cae8d031a046208bed02b63022340c6811a7205c4651468182ae057c66b422f808a08bc02f413d821604f233fc16f02d232d2322c49709362262288c511182a351c0b78cae8a2314440b286448cf30dcc42b466f985e330c0b18d4a8cdb1894762401386a6004a334cfcb04150b5e09886a2801b003416b814c8cbf337c0c28c628987365c6ce84c31ad5196e2ab860d0d12142c2e1897a802709042a180128cb30a4c5a285348c07023415e835d0c05195e30085de8a23144465f46479e46356c32341df83be14d232ac08d063e176219ac24306da0cd22fdc3e30bf5191e15d831f05c51916657816917cd190e009842b8b063b2217bc2f7085638d231fc23504760b8a31ac4f52181001e04f86830cfe199c31a870b000e023a230c03b200a0f4472342978206113c56c829684471c9449783691261086624f8460800b08646e58639011e0014003822288670bcc219463d86da3baa30ec3df090a117a30dc23105bd0a462d684f9107e41dc70285d702460a422f0c131190510b601a84f9076e175c222842c8a17154428544c9a0d633e21c5c38b098a12742b189e08407080c27d85e085eb01fc35c867705ea0fb21f8c5430cee1ae403f8dda82f3179c6d541418c7a05e40a0425f88a228aa0bcc029005a00ac3a0848709921f2c30d87b10a7e0fc435e865b0cf205e4093812b02621d543cf82bd208e1c7c3bc878d047e097a1f8c53f07e1186e3a0835706b21e7c30387788993169c26486f70d9618743dd44c9805a00bc29c84c8881b13f475541418c7a186c3a0835106ae0d6439d87c50f3e1de415e90471c7e0504206461b8c7a1eec3a085a9091a1ec43da853f0c36388c2fb463d8fba1f54014802b0d8636d424883510f761ec43a087c5075e04c41ae879e8c6f150c758448383aa017a178c6d1080242441788432887f0dcc21f43f1805200bc1ef848307e1187623f840320e5186e014802f1a8913262d384c8854f04540d682a68013028c10c87050011084e10980250791004600888428c0300447c2440d802210322fdc011126517d6008902e8bbb00446c344f3802213ca2eac0111e2d171e0088e368b7b004474044e9802213a22d8c0110e4516ae008901e8b1f00442fa43c580220f122bfc0111ec10b0600882c08adf00447b1454b802239aa29ec0111fed14660088ff48a2f004472a451380223d7a09cc011027114260088ef68a0700445c644f180223932277c01118190e9600883a48643004419044e180221c3a26dc0111745135e008850889a300446fc44b5802237c2013c011004d017e008805e88fb17c42f7814888df1564210445b811a06a46f98e6d03ad10fe0fa843e889b157c84c44498b4e2da221fc6c90dfa1a2221cc0e5038110a608080d886830d047a0426f8a8209ba212c495137510862e08f4e8833179c7cc43f786ae379a1f5c54908dd08a6046822887d3164c027406786ee019a048c54101210f5e2ac85b087a716948304217842e3db21e5c09b186d0f0e0468e9e8783023474843bf811a3d1216fc08d05bd0b9604682e485c3023417040938076024a1dcc11b023a177a1d9c3530cb10ebe2428656845308a481843a98bc6144a1ccc08d1e7d04f6112813c871b23744648355117d0d3e0238043080e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c821b2c36d0c3227c42d4868313a509461b6825085ef279c142c61913c507d635c86c71baa10741f790be808b0114142835705ee0e440fa855b04860d5c1b684a10d122ebc39a881507521234514895485ef0bdc4eb89f50b523dec25c8a1885ef156c121835706da128434487350e6237045a9908f0b0a0ea44e8831f050f0ef426c4285850a279c1ab836d10220bda142c35713b2271c32a84eb09fa1bfc4ef40458aba00d414284f920ee3a0c2ea82870caa0e4402284c3104e16a41fa86831ef60d9425b895e8987156c121836d09421a242618baf0e6a0ea44e742878aba41dc2ea803509f20a1425e85ef0caa209487082871eca0f8c1e341f583ea16a41fa86831ef60d9434243f58d160a6c4b541f58486178c4bb8a7b145a17241b2879303ea14fc1fa42f786da15642e08243149625b40fa8e170d3e394c728873905ee18f2413c977145a29dc1b285a70d0520961ab882512e6288c52683651e1d20961ab8825091a28a44b38971114a23f2412ca2112da247c524848f0b4e09ba411c9470c32250a341c357091e1a0a1d5c3ab1435207e4f489cb127a16a47bd481b92ba0a6c4f54815927625644e482430f260ea434f48118536255a406c24312a110ce21986c8901716a42bb89ef100f0ef406a48059ba6200a27bc9e5100628220f7c1ef09ed200e24a875a81ab171479180d51e79200620285bb092a0ef46f686b10dc639442e6871c87df055c1f747ff87c2386c76e457f8702070e09f81c30afd1f163e28dbe8a2b17a428a475b826226223a4c387055e1d2234ac1f30d910b163ad82c48d070fcc7bd467f849a434a0f3c1e7169d094612886888cdf1a543418c15029e2f9a15fcd5919a2058c61d41e986c20afc0f482e28273165c09c42c5995630440ab8d1282cb059433742519b860cd20b2c67f183605945f641e184a20b140f041398b3204e43974005813e00123fecd29197e055c61447d78bde1484294903a82fb1f5c0be8d4e8ff71f9468b81a119b11fde3fb87f10326316227fc4ff00bd1fde0cb87f08feb00fc01c8c848faf05f43eb47f198fe34bc0c88cfc8f3334e468481930f311fbe033822311bd1fae15d82e085fb01ec17e8b1e88cf025400f83c683031fac0c084668fd734bc0c58c6282fb05f43748cdf031e336a3f2c195033633920bec18102fa33f23d2c2ed08511bc63788c488ddf306c3778bd8830b31fc67e81851a9d1d4e3d2875321491f8e2ed85af07691f7e609815f1a291f766638d928faf34740c98cea836b06d445647d1811a3d0a343c10f0d0d077611681dc8f3b0c9c3ce47cd8f9a1dd4481835913351f36434885306aa22123e5c501064a177a3e3c0b51ff91f160f181fa84b72db412d89628f7b170c4ad47bba1b207ea3dbcc71033a33aa3d4c7a911751ed65a8815115891d363a68ce88e7f1cfc63747b387ce264c4ae825d140d1ec66648d2d02ae30c23d7c7af196a306c0ab8d1c8f5f1ebc651815117d91ebe0b1814f18111ea645488730512219a3c5cd0920fe34e2125c561049615ca3a4c2450d3a15843c5473d8e7a1d223d2c7a5030e061463e47a599f6062c62b473d8e7a061c0be8d2c8e7b33740c08cfa814b02946a080a31831029605280a118491b0654986c1152d1abe3578aa28653005c00a80410086051c26e83290e7905fe644817f1a71132609884c88f430ac402f479f86c20ace159805e8383070419e81ba8f3b0c9402f40cb84f2032a3cac48d1dc6112448946e5803a39da35ec7350c1915962b2900a8cbf319c3ca8d09030a32221a0c19918d50c6644f889d10da097442e426584462c3c372426384ca098c32f81890d790bf60588318826b122c09a42a798a23382132c12704c901e617e82a6806f01e401b42918a8e0a42022c04506810c6607f8318861b00e418640cf81fa033a37ec0fd0df91e6e2288f56899f150c26741ff8ac207fa2a6c5e70a991e6667d8d2d032a366a3cbcbcb16a2060c598476196061d845a847958312063462b479182aa0544561436b83060634630406980be14f431f406780d2019c1b5899c8f1f3eb40dd478d999e34cc0ab8c388f1708bc14e421389be084a3c2cbf102e232323c1cbd302e231123c0cb4508e91dee13683608ecf0aa445888b5092a227a3b1ca650ec6126c24b8a528ec7295c2508a828ec3059c0a78b308553191443e415385521d8c3b08cb302a632823b0c76102c2324a3b1c2a90ece05943b142a9855232b43b08cc085531d9c6a4814f1a55001e00382a88d1b1dec3468d1d02b632d2346c68d02ce328a3bdcd3919ae053c6b0471b8e36054c0b68b308e372e740aa8b2a83f307e438d877b17f205c4649477b82be056c5ee4779988e2f5c0ab8c608e9f056c3a7476f8ef21dbc0c1818919b91de668d8ce9032a3582381cf911e5d1bde37b8c72813b1c0c04e47578eae212a3bbc72d0eee319c0c4874c8eef1ddc0c6818902ce310a3bbd04b02e241323adc75b02a2053c5f1477586a60d5c48c476782e61d840ad8d1483bb0774105405b80b62dfa194c32916111c6e38d81f902aa05ac5ed4703814a1c0a3a7c17102e63002147c28f01311b360b4874f1a910b5604381e483f31b340fc42ab85aa0aac3b38d788ee7422c1b0476f9a7205f4684476182ce05b40aa8c9a8ea733a40ce8c6e8def1bdc3b08c5a800b) (q (ReplayFast.packedGroup 6 0x26bc4e182d30503168472189a684fb1b241408e5e848f091c13e828314010b662c0857b0b0614542324283890e0d5c20289e71dba1b8431286c70e5615e42248a1d0b42246c5098e991d6627d213ec24704f70064505424786ae091c243813104f6126c30c8de5066a250a13dc36506ae170424b86191b9e2522123c019024b186450340e3803204940718935137a26e44d7855b090e12541f08e290dc6189435f872b05a611244e084cd1d0600d4111c3f9132d038e0928991024a0b6400c88a70b8226344c98405090e0f8471490510dc6394449887a3044607c44ca84b70a721bcc13d86c901c6265a0f8c4fd0ca9049600c81251402279c1ab8a0b090e200c312872b0af2112448d840d1425049600c81f1024a276c4fb849b0f7a0d5c6e7893c824b049413e8247127d09f61ab84870446052a123c4a10b820d5c6e7863d0e6237043c9895c83eb126c15b83691d4907c61ab801903e2276c088c9f7127a27a41f0849b080604420f8c1250cfa12842e0835703e214fc32a84f903ea090c1b683f3066107c64e68dcf126d04961ab80d58b8227747818938803300644cd8019143e00644ff8019024a03540f883aa83ff29f412e897483e303542b085ef070e27544f284a103e20d843e6891900fe2e840368c2e83e309141578f3703fd035606a89ff16da27544f286890e6a1cc437a8dc10ac2258c4f990db12320abc34e8fdd09d6161c50840d58ac217bc1c380d5105628cc53685d5115e2a2c1d680030caa3b343e884eb088a0ffc0f840d594e227942ab84a113e60b7406a8a16824b00644cd81250722006450f83ab13fe2db44a2894b048627544f2868909420f7439a8baf1c0e141c29b8283041f258c21f8a16824b00644cd8019143e27fc09289d513ca252c4a284a10b820f7431e87350e661434363820f06a627cc7688246841f12842e0863d0e62370439986c707ba1cd42868e5106da423c868820f0916091e48c8a1b1422161474c420f94ea249475584eb09ea1c7453c412593ca27544ff83dd1296170425089450c7a049439a87750a1a10345084125894217041ee824306da18f439a87311c0e39442868dc1211e0cc429b82830caa13ac38e84fd1535038e10184f900be136c19180e303aa0ee40924019803209f44ce80450bde0cbc4c8820f131613944c6420f86a21f342a482af0d3a091c1f5883f0a02083a272c3dd0942155c247853f0ac2263c2d485f70e521c8435c86bf1b6e1a241b18d7f120636241b08135185e2e844ca854508950cbe2b0838714e2265c2a884e513521eac4d889a30baa123419789b689cb263425083bd09c915462b08351152a1f32272c551131e035620080d484fb09f400c84e5133916161d383d289cb2644022898d131e24c420084a10b821c9434489530e6610fc368899709b3023421644c39e4a1c82197c5a90a7e17dc39486b91e0109f600c8991133a01142f7898b04fa0d443d1808d05763b34725813907d2167213ec48f131a0f74250853f05b20cbc4cb83bd0bc624c44c785a90bee1ca435f8e5120da0ff413e86c8865f13e432a41f3933a011630c89988033011400c8a01065e07cc19783570bde272c29f848f13d216a42fb87290dea27a44ed89fd0aae130c4fd84b91b6243444fc8e61121d130e272909b09850cbe1ab832f1396123c4f485a90ac2256c137890f055e1a747ee84c389d61bfc4fc432f86ae29c44e5853f091e27a42d485f70e5215844ed87c313f6155c2ea84b913f2434437f86ed121d07ce4ad825d13f90066022832f00320f9c022832f00320d5c4fa85a9091a275c29f85f70e521c9c36381f307e907fe73081fe87eb1bd450e89e714320f4c25c85531b620e9c8688a131d32246a0f9c4e5213613ac37f8a1280330d5c2f1801913ae14fc24789f50b5210042fb87290e4e279c0f983f5056e416450c43f59ca2261c25c85530e3a4344275869d120107ce29f848f06ae16a42fb8727080215842f184f920ee1a742ea81f30b920adc76141f3920222944c140198ac20d5c538838707ea14fc24784d90b5217dc3948585098607cc26685d500320ec20f9ce510e462a742a986c921a207cc74389128b0b203c2ea84c314c113662b08a4d103a29ec2ea84b90aa629dc22487291ca2434438e86ed124d0fd61ab8a23145a1fe451f848d0baa28f422487291ca20fd438e432f808a0cbc1ab82850aae12841f7853f091e0f7430c89f10b5228a42fb89610e520e1c35f8d7f06c2245c5cf8e0287df18644e9432f8b820d5c2f185ef07de14fc24784d90aae12841ee85850b5210042fb87290e421afc6db868906c635fc1b08b9f07520cbc31845858aae12842c2895906d21a241f987350e624344310890d089239844f6458587ba14fc5388387101627bc2fb84b90e52434435f8d7f12191366247835713b228a42b087b912ae17544ef84c38dfe0fd6275865487df0d5c4e38557094227242468401145225545388387100e27421b2c61914a50116022893d008a28044ed836d06ae272c24783f3103d01160228823008a251c022893906ca24dc0fac55706ae14fc247893b128216a425c85f70e521c9c39081f507510d961ab84f9126e123c49d8a290caa24ba0fad0911b6e0cbc3444045808a0bdc1b2835713ae14fc24783dd143a16844fa8f7b0bee160c394872703ea) (ReplayFast.packedGroup 6 0x4944fb89cd094217042ab848f0a7e0f744f585a903e23b8c2fb891106460d441248e8f0a9237d41b186bc83e3100425085c1011a1ca439387211ca21b446db842d0d1228141b183bd0d92096c178895c82970ef435f8e5107fa30ac364412f857a178c09f81c32162411c1b1812d025e155c0a58689121e272c4f4893d0a8208fc24783dd1dc6229439489f90d7219dc83684cf13f5052e398862102963b442d48ee30bee14fc484414b8e62188439a890d139224ec2a0823f091e1aec1d4412f850a27644e3893912163b8c29f807f047e1ca445286770f76277a096c35106b21df42b74089892a179c2a980888223276c2378938820f133c50840c98f2a27b2029c55d0a6a0e84271401387be004c1a98282803337a4064801900a626bc4dc89b50df626f41f084950902380437186e10d8e1b4408389c307a61adc1d383bd132e023431a89a70b462702083c6b91b6a269c1a88107138213340fd83a703c60fc42a78906820f04d41af890680a703244c880190192041c088898f025a014c37086d10d8e1b8c35c848107c2125c0a585b3025e26620a5c4810a9e052c1e9898b075a26520a5c9a5137e04d4482412f87a61adc1d383bd0c6a265a096c9ad088e169424b8403133e42cc30e8de313561b8c1d385b30c6a38f472884eb0e15044637d8992820f041c4c881110b5a170424b8405131a155c4c780530dc61b8435f86d1085a088a083c107132504461f083df133d03266f480190bd6032437d812d025e153c4f3814b1476282c83c86e30dc21b1c50083e713ae04441fa414b8bd238245398a6f0f12249c516875b07c2044412085430dc641b453d412f825a1bec064854f07ee04bc4fa8a3b141604c448d89d70ac20a4412085430a9a2862097ca5b149a288c4908131048e09044b982b71d9104b637d80c9025a04bc4f489db0aae153c4fb813109020f8448789fd054a272a097c0c90df604b404685f30bd617040978557094207c4200854f04a2120483c90510dc20da436882870a8e17f41a8814b0e32245c08886b7077a2452152c5a506a60b64009428793a6255435b8111159d09462a784a10bd617a450389cd0f6624441ee81110482150c50283bd20da1b4c35b41f18aae153c4f589c9121a12141a9814b8482004c2c18698825f04b404689d90a8e42e42fe854f08f60d442f4890b13ba278c4e386110262052c2d282d90c120c1a096c54f025e07c409689f720f21b9c729890f048e436c4ad412d8aae153c2e084a1080204b4098848120f2108437186e106c60da4368825104b623ec1a982410856434212dcecd1e7a11142174251848e2552096c4a10a9e27340968911048e150c25c835304820b7419841f183e227a4344880513d507c61b4824712b104be3618db5048e11ec1a889db025e052c4ee412f86d2255a096ca050ac20a42088cdaf202e0e8c35640c98df603244a3893b127e02342a38e7f1272014c3738e530aae04c42f4854f126e23e412083070b060cda064c6fb0192090c4f3855b07ee275c15285430e0d035624084c88193032423d828a81931bec0bd80c906a20d4c6f080d5022204b42a7890e825b0db42e084010d12414439a89cd0b12280a088cdb5025903562a7890a819304bc06a8111019215641b6824308021a240a587350e62370470b908f03e228dc2a790d1125107c61b686890e6a15642d682510b1243442a788ff03e2244a128c7330da212842e08969085a0c7c1438a34825f0db4121825b025e289453483dd0262126c1eb87f2825f0db40a589ea825b0db4814825b05ae04c4828849b07ad03262d285b904ba0db420082510942111c344812f025a1ccc39886c70da21c4420e90730d6e3ad421882b901920eec354425b86da291c12d8a4485af153c49142a5941627d4098864281ab03544ed42838aea0b62140c65d05fd09ee15d82e281c70234071425b826211ba11ec9c9051225520fac48d091e2722071c79d0bb500666f4801901c607d450f825b133502261de84b9080a37b421287ff0dc6022411e8e510d2a0a9212dca0904f627fc098825a84f728241c389ff02622e6c4f2855707c21d6c37186e70d7e394c6bf89190eea090419b8583002627520fac01903ea09ec4de89b9135e121c71486e30c4a1ae439582d308920a044e089c3099a0e9c7f989a684f7264c4c884870b82101424b898d0aae0f8471490510dc618941b186bf0e5635fc4818ee3131d07d60fa827b050628041f3848706ae279c71486250e5615e4224891b065e284a141c27b03ea28041c3848706ae279c1f08e29092a1b8c31286bf0e5615e41238a1d123616846bf85050bed09ee13d81f586ae0a0c243813105ae0cd44ed81f512b50cd61ab84870262125c0a5870d06c60da437186250d7e15e44ab88fb0aae0f846bf42d7890e0e1c19a89db0aae0f8424d82d70dc6189435f85791afe243a19ac131090e0d5c2b084970c321c3437186250d7e1cac2bc8449066a155c1f08d7f122e244c3be85d4866b278c48589df065f13f434e428380320a0c4fb82dd10350c8e488840d14050b761b4895c85070064092824785760e1c79e86550c2a3eb427e87490c8d038e071899b01c6006450f8247173627fc2e089e51006189439b863d1289091e5cd8a85129a170431e87311c5a13da071c01901c6091c02289bd1372))) (q (ReplayFast.packedGroup 6 0x13ba183c619001d0bf61ab899885f714bc28e849302860b6c3bd421d8c32220a019c3550065086e5c18b7704ee2baa0e6c1cd044e08745b241cd972a086c5bd410f800612ec0e6406b80d6079a032c10f00ca074a11dc061167a028c55741e7800612ec7ca41cd8ea21d2c1d6874682bf0c1c00140d18c82000c1d38f1514fe0342086c10d039a2d32087c03f00722b92057caff1f7101ae08784b100d6043c7ec80af0956057a087c06b0b16175c2ed823b0236017c7f78e1d037201ec3e1410d821e043459f416b96aa0bf4599406b815e05ac03584b1015e05ac035852d0a3a165c23885250b163e5c30785db0cfa0ea40078bc905f6182c5d5416b895605aa0a1c52d098212fc0a1851882d712bc05784dd0662162c2eb85db0ae208ec7f78e1d037201ec0b5849103ce3d6c00c41e78b16176c194879c82d7162c2ed852f0a3a0b3c3ce826d10261da402640af815e11547d2816b07723c440f343b9896202ba0f3c1e70a5a165c238851d0d2e19f20b5c4ab015f3c442cb858b0bae176c11d816b023e02bc25a843b002237ca0b5c58b0b32165c397816b015e124a0b5c51d0d2e34c42c585d70bb608ec7d3867d1bfa079a0afc16b155e2d3c0af8b24875314b42cb84790cfa2cbc561815716010e8e2b0901908950e8600b805501a50e7638d8b51164e05845a143998f9e1f6c27687d2870331140b78bd28543015c495416b8f222cbc0b58aac84173d0436a820a84970a8412543738042034a1b2c12b0252264a067ceef019d07fe0ff89b286bf14ac29885230f8d0cde0a88c2281bf037c6fb41c3987a070c69a433599ca2fcc0a88cda86632be45578b4102de2bd2035cf7d00d5062e0b386dd031606743c28752865f09e40b3c73f02ce1e0a191c13111a90a461488d5c860f0f3c1ea8bba860b1d3c5f2815f19350bc62208247087a011c18242879996058c6a740778b9a01da04fc09f0d6500de14383e6804700dc01142dd87020b661268e5c85af174422742c7997e34a40ad8d8a85730924746426b8a02171a0a7c14f04d501de3aa8740806f151c2f5855d00ee00da011c02307910a966b48d7904b230c2148c1511879083626f820c81970894065416782d6059c5e842238446349a12dc4bd0aba096a143c5b90b86258213fc2650ff909f62f890a684b7081c80542538a5a1f5a0efc1df16e5031620582c70189094622080470a11091e2c6843c83e330b40f88d2a844733746308d25000a348a0b8d03702e2057c0ad8be282e32ffc0b88c9882d31b340b4876b0fbd030654780ef0181083e2e99094829f053c5f48151193d053e0b1814f1809077e0ef8bdf02a232520efc163029e2fea060c59f018105364c689e31da6255a060cdd10a1203ac0a64077897a159201bc4bd00ee030423585bd006e077a0f8c1571981070e0ab8cd281d3171407441798aba0a420aac4ff0ae5052e1be81c2820f041c24d849713b504be097814b02d605545fe414b9a4a0544612412f9a2235040af8c0e822340fc088816b02aa2ffa088c1111a2504b60968cbd1a86058c613412d883e059c0b58be28223057c6084107a1d2277202cc1f9067a1b72029c4b90aaa05e2008c019070a004450f801113fe014c00c810700220e047478459173610144ea87ed1231014e0088a1f002227fc008810700a612144ea40538b82041c202801108b22e6c00c805313ca3b7482886e3128a394435f83e10bce1f8448c805902220f6c1018a112186413c02f405393ca251476e86e31ca21afc2e0840520a218941f085490492252c22c8b9b0bce17c402c858f04a604444ea805309ea2844315827f07f5044650b87a704f901664a2837312c50046083801900b2004450089e7092a206415e871f024e0e047478351123611fc4fa401180320af438f812710320d441c08e8f0022276c24d890f08fe27a2008c019057a1c7c09d812710320d441c08e8f049a004424384590be210142e084970c321c3437186e10c4a1ae433b86d10e56112408883e10aae15840a5812d122e283c50a84cf13a504b6046842d141a1514266839d18f104464f189df0ac21514266839d0a690166083801902220164500894713ce38a4312872b092a04b448d40598032279c747835b0c0e411c1be81371402251c71486e31ca21bd400784591426259402c8a1907820e6420881e31e820e8c27384c68223121c08889db093604bc49e890f03e204b61f084870bce1504573812d0aee1b8c6f641f189360f842f387290e42390422f8581041e243a097c2491d1e0d6c8238e1906c6049c35186250e6e1ef48734111890e179c20285c1092e186408883e11c52414437186e10c4a0d8c368872b1d1e04bc4a181f1122d04be72883630b82023412d8223125e10b4097894084470dcc0f888fa8223125c202848712720a14088890b04463b8c4ec42238ab2170439387210da236dc306836306e6096c4ab41119d1e411c1b181270221083e2a0881683e31504096c12d15cd04be1de8432825b15d440b4107803204b45048a1f027e070c1be838106c6179482389ff13ca1f844f989d5128a246434485b11da20f74107873506a21ae433b83db020d04b600c812f1416279c09f9047057a42c42f189d713ea251c48d812d091e14fc1ee823f1dc61ca435c867707b641b450984cf143104be00c812f13ba) (q (ReplayFast.packedGroup 6 0x98c234808d0601017607181cf07b611b4788804d0bde038c23d80f300ba412430c80ad13a627c44f181650a7e16a42ab83dd06a217dc0cb872906ca1ae4710891680bb1864719846d1e2217bc23d80ad00ba414c1e387f5019205941a8836106ca06e202ec0ad1c6611b478885ef08f602bc02e816506a20cf41a181b9066a397202ece3305d217bc7d68f13022a313c04986f700ba03ec11383d90282035c04e862e81e738cc07c80f3022a06cc50e40f99c6617bc50e83e101ee02ec2b68569015e0ee207bc0ff1b05035e33f8334815f11b4788856d0ad213c40578fad1bfd032671985ef1f5a0d7c08a8c4f06520cd40a083ea809b0f6c071847b07d2013407b80d7039a17bc07c82630c320d8c2268393072e0ddc2d890470a8a032206bc0f71e2241240e6861912c2278c4fe80d7094e05ac5fb8163192101360e381cd0c3225844f189fd01ae129c02641c78bde11b40e68e331b7a18644b087d513e2278c4fe87d906ea129c14d816b030a01140e381cb068e0ca2056c4a501590fae37b809d0d0d0fa607183e687c304542e88c4e87b7038c1eb8125141509f625284a713b502be2368e3304fa13c4057429981320a641bb410f88f22d1413140ff9402128c4f3404d809a043c81180fe87af116424943cf86d241421e0c49f0747126c471400380060e8a1afc00306bd09f6001827c877f000c21a430180060c021ddc0030fa10ee60018ffc8753000c7ed4399800640ea03cc00300f10e06001870486ef000c32c43718006432a185c00306150dbe00183e88393000c0e4404f8006013a036c00300d90d9e00185b686cb000c80c4355800640021a0c003078102de00180b68593000c16442f980060be219ac0031ec902f600180bc817f000c05f433180060efa194c0031e590c8e0018534862b000c2ce43078406017a17dcd7f10a5094633c885881db03b412842a18c0e074a060c3870182418a10cc12b04310a6e1b3829a84bb216c12e8892850f16e42e1886484770d8416a41cb8dee04543438c4e81f301340408103039603e2009c1310025061e03f8636804b007c01283e309ad02be057851081930d44064413d827a061a10dc365064623220a7c14f109a125c4274215910a082610e888683cf196c285889a83a722fc1ac88dc839f237c0e6c6eb11b506e64f18557032f250c4fe89d313e20ddc0cb897c826b27944ff89f3039e258a064c0c9125a29045468a6314fa04d454f40c993c627f426180c8836b274c48b89f1114a283a0d9c9f5088e28020cbc6231d71061e5488499152d060e475849711dd06061ca80670412408c33741358d120f7439a86b90269032622480c882d70ba406b8dbd19d5057e378904c829f127c25288aa8287166c1c98395052a0c2209ec49f1e9104e6438836910c9045608a8c6d031a062462a41159d3a357a03bc077029d02be0578164821f01343d7410d86ea258a083c4a7147100fe0be803f0ff61ba466d410382fa1fec374818f066903fe66f8bf702a233aa068c003200d02be0c781a3015d02ce2dc85c1115902be1c08c68815b129c52940a7831e1fea040c081014e066c0c781a318b9029e04081811a3a065c63840818102029c1a08d16814f060c0c68c5e810306046a7404d9e720134131407b90960dbc434406b90960dd442c4065894e129444c4061850e30ca028c36f131d01367c880f88093049c3fb402f81fe00ba01fc1830fc900260148008805f061c332400f82061182005c4950d61000e007800b0366002c001852d0b2e02ca001c00b005e2f34001800b178601ac29685971bd211c45e48fef009100be01780038962000a017c06b0006002c2968597065a37a42388bc91fde1d8c0058bc30ba22e42001c003001f01ac00784bb097a0e62007c0470082165c3df806b0542010c5918af11782398c5e74003801606cc001852d0b2e002c05940038a4a0134307800f0016000c017851d097a13045a78bc900c2182c5d58e1d177a00fc1e78065179a15cc28b871517222ddc0e6810b0b9e0142032c003001638745de83cf007e2d3c030806b005e1f9c18a892b06e22e0c5c88215046a042c09e8ddd1cce05ec5af8f0d04350136259800b895e002c02a801500ae01347e184910742020c087833109ba0d74006404d80d6002c02380430a4a165c3df84ab00f6183c41483071055002e05385710956002c86f8f891fde38740358fad00f627f2024c5cd0ec5002e00584af00920cc40f340498a3a162c00585fd0b2e16647888e1e8017029c6ef80ad095e12ac0538e1d0a4a012400584911f863fbc307800f00d608dc02f81b900f601341ae831d029200640da404d89ba0ca402688a08017029c6ef85710a4a012470e80650956057c25780af0c1e000c017852d0b2e16642c58493027211e4719814306c21e7c12a8e450d3a0b8c08a831d0efe0e543f7800b0f5a020431440a78a4a01ac2cc851d0ae6029c495823505be12ac28e80d11c3a057c03585250ae624ac10a8003005e0dc40e984af014e04341aa823b0c3e192402e8fef0c1e003c17d84911f5a3c4c083816a85f703441aa85970b32162c17d8e1e86ab034428e806b0a4a15cc495805d1f49034603585250b3214742b9863f1255020606880811552018c56540818c6603440408aa8865308dc03585970b3216442c58ef91d46) (ReplayFast.packedGroup 6 0x5c0a380a70be6010402181c1010a124c07f40478e8a011c0218fa7020a03c422083a109561cb2078c1051f4e03c408380a70be61d14008875f0eca03e43a28047006a1db41de83a1057d041608380a70be61d141a78011020903c608380ad014e011c00a80850742043c25380f10f360432087c745002e00540bd81450082010c377815f02ca058c19e8f66821b186440441079bd21fa2081c18918d502b60208043037602b2079cde901e6029a07fc3a10e85029e3f080171eb60054053814501fd029e37d808d2172015402b8f5b001a010402181bb0e8a011c02180a681ff01540eb80ad8082010c05640f98c321dc207bcd070322321a079c7e90c321f6a073c3ef13ad013602689f481af129c24e8a96819f220c17e8a1a81930e7c74c40c3811a14f418a40c19c1a11d204fc19d013d02f605d8e9a81670b3418a40af89123ae203bc077011a165203bc0770a02114405782470a96024a057c07708a2176c196807708a2024a03bc45100ed02b61318758814f12b422080191dce004204ec0bd1749024e00584b281031f041d4407f819e1c5a03bc04311290186030801080d30404061831280c3180c00c405182ea05b4825404d8c3227c2022c70f056900fe255800a806f05f4053803e804b09f407f4023893212744b7401386ca2d146f7400b9bd2000e0058003092221f401b80030a8e002c24885eb011a3d6c00c80450f660aec07780c1088220cc12d82030376017c066831d0f91002e6f48013006e000c24885eb08f601842a3800b0046373407780c10b1a0132011c47b0006124401b801300c201fc0288879001621a420185470bd60a1c03b83190936414409c836906da095c42b88610ac201a42d98022801701fc0288879080619140598869004a02044498889111a111c4009051001622441b683b71b5e215a040c0b30c8a151c0bd83df0e021b8c37086250d7e1b1c39b863d10ae0e1c43b85571afe433c429888310f64344223841d16960a0a012c0b3080601dc01283190e024144370813906d21b1c859880107a6218443183a71b8d014603f88791d9a100c028407f8bce21cc44b88a9113e01fc3d488bb0102373407780c10b1a102422088571d120f24121855b0c6a22dc25b853b1f7d02062d2889f11621d9c2dd85a3088e22dc6f1800b0b660e9c1de8635117101fe44f8179008a22e445884b90aa63b7437190d110a901de12e886a80a321a442c88770b860f3a022c179116609ac41940139bd200dc03080190026023400184910bd6151c071804501de0304026c8330aba096c0dd804d012d0116022898a802700dc0468003092217ac03080190026151c2a7805101de0304419855d04b6080c0dd82b5012e01d42b9807306510146071854f08060142034c56100d203943d0815480d315840de844103763724149857321862d8c19440518e320f9c0a6849b0fd9004e030800308f6153c00940238a8e17ac1b8802301d61102026c07500e60c8a009c98f13ea24344ec85570025011611e89d2806f37a4001849100c200dc43e800300c200dc23d8547219e212c4348133110e1b7c24f86a10cda21e201bc037008a124446a40458a9e124401b8a0b08f627ac4c98911139a04a40a48dc500fe1a7c1d980690d72105c1f6403788f6011446f854f119a234446488bf20ba1b9c7298036808b153c23d812b008a127c248814900a23b143738e530dc61ae42a390cf0dbe240c4c5812b00fe01340c34069810e3012028c47b0a9e127c0958051134224746e283530d42189410c84630afa143c7374051893e04ac1ef84630dce394c028898f19062432022c54f13ae27d4095903d0dc61ae41ef847b008901867ad8002809b021c6028417075d01162fc891a806f004c30485e0804b22b442f88a1051221ba001cde9006e22140018011006e124c022804d004a36e41608f0507ca3eb407285c700d21c3c7e0404d892642f409f83aa808b0234846826b0b29000e01b8885008a038c0e6800307ae00dc02280e31412101c03081c90099018623c810f04a63eb403087ae809b04347888e3300ee2794253804c80ef3eb482483e11435000e0718045006e124c0e68107143627fc4f98135088e000c6af8f111c6630fc08a81631f5a3352030c4a713c9017604683270bb501360308e9302c9011650f8037806e221c071821c806f00dc026847b01c6020424985ef217a017430c804513e2274c4f1896106ae0da42d48eb904de1a0c394871912861ae47308f01141d0176071808d1c7604fc2908ffb1e0a411c2e386191ed206d201bc037110e087402680370926221c12f908d00ee11ec43a8859109621e443b887f1d76383c7804037809a0f5c040809301c6049402e8619039a01144f1803712c20d5c7bf4093809a124c203834080bb017482980248103013424980e303920f9a03bc32101ce195a02ec4071eae10f41e480e7060d0136071804d00220822026c0e304120f6c071804d00ba073c03b80030c3202b2001c5ef00061ebc0688092800717bc79c8253010e15240018081208e0e52049c7af1f5a043c131810301320dec0a140778bde287404980f700ee3ce404282630102006c7f4407781a201da049c5ef0ae215b42b4806d0126027404c809506aa0e0204ec263010206047d6830321c608ea049c5ef1dbe144c2fa80990652)))) (q (q (ReplayFast.packedGroup 6 0x140b482db00fa088400381b700f20404058803b059a02340bd87b500c2108c06d86510c9e19cc05180970152007c00e8023066a029401683bf041a0a447728fc70762369a039c08f02221ed40b48007000a026c0bd81b705b601e403e803b01620404030842301b6194433980a3012e007c03a80730152008c0668335014a00b6110802d0c9e192432e82e706520ec417f8d508153040417780d91fa61942051c273052a0764011409b800e023c3da8298811f001c0028119035e075a031c5930879001e0038005186205446a68fad19f602c408c815d1b160b6c1688d7d00c60ba41778d7503ae00147d68cfb020204640bd8d9b0136036c04783730d21023e6b48221186235e4152808e81372eb4213804f1b31023e05182ad0ca1018e003800518623eb467d815d1b160b446be810105b635a411080b100c605ec36b842880c70014618815105463532011c3371a7d001e0038169000a0b6c168811100c601f411080231f5a01e203ecd3d02a2307a03ccbf502a233a2031cfad0e79001e002800702f606ac04680610c26018c305806907ce081c6ff82d101a217fc1698b9c80d311441784063988234240ae8d8f05b60b446b68d850442008a015c5ef017d008e05882ed02021b5c3d240078546001600281f90072001c011802b035e1ec417682f302e2047c26880579846055c65c402b8d0207e40eb8121038637cc0b880fb000a00e401180b1032a109c06d86530db60b5c1e883d50f1a0e6c3134023991e055c5fa400783f2001c3d88f9d000a008c0ab8bf5035e37cc0b881d70242070c2e880fb051e410411283170d1e192437e84270d01008e0fc80070f6206bc0eb80fb1f3a001464780b1004603640ca8cd6804707e400387b1035e37cc0b881d70242070c2e880fb0ca219d41479041044a0c5a003c00503f2008c01581d702f606ac0308681191e108c30580b1000e0382015c1f90226047c0908c8f02e2070c058802a804700140fc80ab02ae008c089811f02422fd40b881c30057064c2e88068804700140ab81f903ae05ec0d580610d022fd4211860b1f56001e32886530d4a1a9c254813106f100160fc8c07194200140eb81ab19ba001c0ba400583f232840898cdd015200ec09081c3023e05c407d8c0702de07c40028029011a008c690802b2082028c1128681084e09c410783d107aa34ec3c6862709963dba011c1f903aa044c66e81210386047c6508c07000a078c171859b057634e42138781087a2314011897880570984165904f21720caa003c0c700fa07e40bd8681084e0754063807d000a3eac32586411e66189c32886750c9e02a401d810902de07c40ab802b00ae05c4003831b0081015e6fb8d2500ae34ec1138f1b041d001e16781051a4234ec77283d901460a5c69285cb204d0016063807d03f2055c00280070f62018c66e82ed05e605c4691811f09a1018e063807d000a07e401cc1ab1d5d001e0fc81af02f10016063807d03f205d40ab80c700fa07e4002800700f2337401c8157018e01f40fc8005000e01e466e816f03e20b3c6908779013605ac38b864f1dca04ac69d403982ae05b2002c0c700fa07e4003816b02ae3e7466e8039000a18e4326871708460182002c0c700fa001c0fc815702e23e7466e82ef1a461de4031809b02d60ba40478273041600141158d248073055c03e80c702e207e40038f9d19ba0bbc691877900c6026c0b582e91fca075c09081c3007218e404782730422158c1cb403982ae0bbc691809b007205ac174807d018e00ac3268fd10e2e0c3c07e8d3a8197137c69d4007818e01f43bc80cb00fa031c3d8816b05d205bc0f881f902ae047c0eb82cf1a42001c692902700ee0182003c09b04f2087c12c8006819701f406387b10ef2031c03e81f902ae05c41768cdd02260bac691816b01961b2c692416b82d605ec063807d02ae05e60fc82e91fca075c6f9811302e2337417782ed1a461ec414a866882eb12c40e1416b818e01f40ab877902f605d40b58cdc82eb031c03e8eaf03f103f63c684231ae50016063807d03f2055c25881c302d6055c0028d2300c6026c03e80fd018e05d432786490c76023c1398f411a42087c772830d1a760f44109878c82eb055c38b816d884e34e2002c0c700fa05bc0f8815704ee00140b8816d079618e433382cf1a420964779416d82ae05aa002c00502d7067c69c403d8ad601b2004c03d04b200220b3cf1907610596257800a80af08e402b40bd834a02f20b1cccb1946064c648415f8fe205560aa8199032a314a0aacc5f033e336a0a6c4a7094622c2013c40f004d000e2578002828b1cb4788868c828712bc01f40f9880e03e46dd414180b204e60b381a30e59019e0338b1111bd04d64ac898f1da627c2099c12b0d35030e2ae84fb0401003600680c2812700340494003801a000a005c00d001500fe006803e81c70034071412b801a0cb2094c00d09050456006879c821f00343d0410d801a0aca083c00d0d55041600681f681ff003430040f9801a17ea079c00d0bb903c600684f2815b00342d540a7801a145a02fc00d111d015e0068f0680ab00342814047801a0e92021c00d09c1009e00680268083003402f401783f21d0c19e818a801b00343a28055014e17cc07980770022075a00ac19d19bd003602a8057015a1d14023800d002a) (q (ReplayFast.packedGroup 6 0x2dc6748027025e37a40ea8441048e010406c806d073633fc1d68a0f0a8a3da2097c0b719d234142e885cd19ea04ac68540b7838a12ca013c069096500362f780270019021605b8084816702dc05940ad816e02b2037c0b700dd01b605b806c825302dc52a40a1816e0282067c0b7019d049605b813c824702dc10a411b816e1b0208ac0b703d1044605b87cc821702dc3b94109816e1da2083c0b70671041605b82d2820302dc1b040ff816e275207ec0b712c503ee05b894481f302dc44240f1816e2a02076c0b7133503ae05b89fe81d302dc52140e7816e2822070c0e101ce365420a8cc481cf105c2098cc881c31f746cc406580ca053444f40df816e124a026c0b701320132003c47d000d018605b806081bb02dc33e40db86b6014a06cc0b70099035e69b8cd502ae30fa068c117075103360758f2e80ab043c02a40cb9bd2221a063c0c70081032609480c784520242061c4a5093e27da026c04d13e502ce05980d714b20f0453340b391de0e8c47b40b1828603e2024c6630eb90056024815f002a318a057c1950332315a054c2bd0d9d026e21b83ba80cf0234059405d85da040406f40558186092a00cc0550875004600c8f5b0021014e029806702c9014e0548067057a02bc029834d035212ca029c0af1eb637a402e8067057a0924029869b068e021c058813305be026c11a8040816305a410a40af8152019c15e8d9f00a612cc34d813305be08d409440a98152019c04940a99be60a8c1e14053857a014c33f409b868e0f0c08c82b9042a002c0b4405d80ce017403387cb0081019e15e802900cd0246021830880cf0b84172812304660102029c2370c35012e17082e5046604547f14043863600d618e8040806709444434031816e00d4467807711a637a446f84a1119a234401888d7075a02dc04d8033001202c43f184f9079a1e1c46c403381160ed46d24031808600c42b0811501523f72018c0331192010c46880b711ba16a404d88c1006222fc04880f100ee1c8446f806711a63c944674031808600c446a85ef11a202dc46e85a90bc607bc74c8eab019223641cd84eb07761e6c46188d3056e10040254043816e00d66f481ce8067023446880b711ba16a404d88cd0c0e212c45f81d315ce1ca401988c1047e151417a4033811a181c15e8033016e0e0c0e740339096234405b809b11ba16a445f8ae70e5219dc0e9803111aa23341b380350066230201ac23f0f8900ce1c188d3016e237c01a84a1119d00c60298043006600c430380c906620e3c30b40538abe00c2021c033006217b42b39054806700c445f8033048208fc4648383118100ce0188713006200cc1c18031117e02dc46e88c100860d644254043919a02dc46e853f11a202bc3948053098900ce45f8459119a02dc46e853f11a216a404d88c9071a024401980430e520adc46183890716014c460403191be02dc42580c70542234446680b700622372063c0b70eae234405b88dd11be2334018c53f0062233a05bc28b02ca022c145403591ba073c21184fd099a02c41d38e83119a233c222803511a2236474a86c501d102c600485de815b279c14289e480c3018450540ab82aa06840d1819b189502960d181a118ad028e630819f19b9027e6cd819f18f9023e7ec809280a3197c02882a6810b07fc357406f827a060c47b406d81ce2752021c8d511ba07ac4664009812612bc004403d80ee00440478db4803b015c69140098d86024c08f845d00ee03fc0eb8feb002237a4037800900da021429485610aba007423b8857206a1d9c79c809908ba35dc644803d04ee35ea004c06f0126047c0eb8de90d8601dc00880ff1fd6029404c80a308e201043b3804309a208cc66b8da91af636b46208d391aee35b408483d9001101be049811f03ae37a43618077002203fc7f580a5013206a40378663014611c43b3804309a2335c6848da91912366c6bd8d770212027a052c11b064a010204cc47b0d86026405289f2815315c408784550bbd029604c81f510f1028e259810700863f02050d09f1179026e46e84891199026623d86c31da1025608690e0811f0d7400c408b895a00fa00dc01b004203b2041c083004501f605a836f015901e6766804f0c8d01ce02c832f0e7501860928a0880b301643a1403b80021de2017c21b0d6900b62c680b680530dbc1a040038956000a011c30503e1001e0028b3080033ce400040058be217bc10d4001805a001c0308001000a2cc47d68cdd0076008c68d816905a2349c08582db1a42088460380a102f600a40e886610d2618b418882ef1a460a540278d3508820f64065808a805b00040118d1b000a001c0b482d11a4e042c16d8d210442301c050817b1a5a00b41888693104100b61768fad19b9008e00280011662003e08c808d016d001e00282a3000200147d68cdd180e346c0b482db05a234846938007001e04bc12c802f1a5a007e14a8098801f0a3404c4007800200140b482d11a4e0b6c6908c071f5a348c68d80a119ba0bbc68d809904e6085c3b7866b05010006002808f02d20b44047811100e600b40478007051e04bc11280a5000a3eb403c81010162026404a8273052a007c01182ef01360a44000807d08ce0f2421184d501ba19c40fe4001801e401400090748137001404a801b1f9901f66ab8151187100b62908523011e) (ReplayFast.packedGroup 6 0x14423e837b0101005600d803500a2010c01880551fda005202acfad003600d4028804300623fb4027402180360084002401581ca0052027c1410e8500860108103003600841bf8031009e015402f8663006d017e00d8eae80ab006c02180311fda38cc09c8fad0029013e010837f0005010e00d80db00a100d600d80048043014400dc01101de0aec00d83bb0816008406480928043004400d83bb081603bc15d8453018d006e00d8011015e040401080ef0576147c29385930886010c171867b0f9209842b981150419008607782bb011a0b4402a867b0f9200d42938063023a034c010820d012900d602780bf0125006e15d801b05ca0b8411980348037004402f801b1e5e024a02fc04f1fb212c4255839c80ab11041b7844280a300bc002404d822201261b2839080671cb40c781a102b100a607c80cb0c0a048c006887d009201ec01980cb001a053c02685c1080a21d470a86e10c4a1b4439b808d005210b403581e6809b012443d403380f600cc06d88528067013403d803304aa17c442c810506fa01e2019c00d01960ba42e1804d013201442a080490196181443d887d10ea21dc2028e1520a21b841b180330da2158404484d91101014602482a901950136441861901950126065860500ee048a014c0770051011e02082b105b900be0a4800d828637a4017800d02560094239858d00aa048a006c02f006200147f286632022152c6f9800d0132116c04f400d800a00c46f4803702060e4c1ca87eb001a040201bc09f024601b424580d8805f02c401780370022009403d857f028601d423a4037805e38cc002402f805e011c01880370029011e0178025037500de0a184b3005e050c32f82631e2237a401b8051009900de131817b1bd217bc084833d0dca0e5401b836504ce011c052403784c605ec372807b00fa1dda017c02f028603cc2598021022e03d40a58150805f00144518092804b04ac09f807a8027004c06d8392803f0f9c4b0861901f90056055809c800f04bc08d84810109001600f8015006e00c40038005032a06640a181d7022604640518c4302b6022a00fc02f00090056018800500ee37a40124005806e3abc0248031000a184c00a804d0f310056024800500620054309801e809300c40038005002a3ce4024803702ae0a8c0b1404997ee064c6194005800a01246f481430062028c026c099024501260028037000e00c4151804902b601a2024cc4903223242002c0371e720a8c00281430d01001601b80051be637a414c80e90245007e00f8445006e37cc09188470092037a00fc0370962007c0a180991b51007e00380371bd2013400f82a301ae048a026c4b1006d007e7f2803100be3ce408980f6800f001c6f48037028612c41518d391a6e328c20a804c800f37a401b8031000e007c03240698286028a032c0690049007e7578036800f001c018801f01d602c405b402f828601946f4802e80cb00dc3c081d7024200e40188de905e202da017c781006201940378000800f00dc7f2854b000d007e01884a30159001e0a1802f000e007c048406f806201bc0618487141500be01880a3005e00c46f4806503920372017c0dd03ea030405980a0800f00dc6f98dfe800b001459a802f0bde17b401b803103ae1b6409280c31416050c0034005800a00be2f885ef0bda00c443e8887005e127c59a4037806200dc2f780dd01be1e5a01bc093006200dc0a180e3013602e406e409b806200dc131814301c6045c04c8456806f00dc0278092806f03340a1809b006e0a6428d860f1e7207e425984510245026e066809b012503360a184b302861e04046803101a203743b740ab82aa0334629818d19c900560558014813b02740c2407580ea025a05ac13300c1029637c8e93016a023417c827a813b0d243db409b811a026c04e4037806e06f4018409f813e0294644819d1a1105663c2874c827304e436e4155819a063c0d18c4c81d312c42b685de814302840fa80e882a304ac03d414d82a607e41348398800f121c00340eb93fa0f9c30c80ea827b215c01e80fb81f60e1441140918576024202ac4b100a903360d080cc80ff05ec03f402d8b2600b2040c08d1e7a3b3404d808081e30b1c66481591a5900666f581db078a0062074c0e9091603c2076c1f301d904ce242806c825307b413640b3825202c4059409f813e33ea097c48d1e5104ae0588010815f081c00840a38f1602bc05140e381c6346c63781991ac1038e1b5817e80530af42f8808d1d9a195418f802901a213f4161830880f701ec045cde9024501ee07c887710ea01ec04580e2820b16bc095407b8a7e01dc43d809910d20234095887f096e169c097835102221524269807b10fa3b7437186f5083238ac42b407b90d204441ee8de901e60414425807b001a155c4be85bf10ad04be1ee853f0bee1ca43908de90d7e36dc20d88870d12215c2ab84a106c6434417d412b88ba13340fd84fd0bb23a2416440a1814222a2081c33d00a50396131833d00a100362f7856106ca0914157801307c60f945a2829f0726081400640e18a3e14c41368100819b067c08140b780c205ec059849d05ed01562ed812b0bad009e03b802701de039425981a5035a06ac30985c700aa02dc7d681230f6203640b380e0816f06b430981a501de099406682bd211618fc387869a804f))) (q (q (ReplayFast.packedGroup 5 0x78422084e90615006e00880970ac20a7426884530125003e00880db000200547f68743021210e481380470045002e00280db057a00041e181070212002c007805900360094008801d0872011c7a8802380e604f200ec011084605ec00081b120ca007439d870f0081007602e80dd0e99006e002800f00b20004018801b00e200cc00080bb001a051a00dc04f0061003e00280db1fda0002005c0011fda04b2002c0510002009401e8011006a00140a280931e22114c3a1802306a2091400e4005800204047f687428003006c01680011bd2003c00285610286053403685ef0ec212140304005803600048238de9002a01241c88fa3000900066f48003000a0754006802d0036411c6f4800b002a001c000803907221c24199822f0d3900e600780151bd2006c823802d001a001c0008def04ca010c1a88d9b003a00d2011c54900820434094401d802a099400f80ed015a018414480d50936203200dc005007a021c00d810100460af4005810b0072003c002800d02f6004438f81ad035e031409e8045000603740079041007609dc01f8229003900fe00780151d42082c02b82228073003c043803e80470e14002401b801e0b540438005007a005400786cf03aa002c7568111002237a400d8023095a3bd40d680391cba08c4020403f807e07e2024c00f002a0e44132866e8017002c016c03d0009006e00780150722044413f400b8a6614c400a800b005a006c06d83652086099200dc00f0036040419f824d008a012400281d5008218fc34d401b9d1a002c007801b0286008a024c00b001e012402581e5202606fc002404b8092002c016800f002a040419f824d00960b8c7a08087001e005416281df05d600141c2801e80970124080824d001600b429585310a46003c00a8ce303ba0e640ef805b04ea03ec0024049801600b42998531002a036c1b2861304c9002e00780151bd20154024804d068a02a40a9804b001501366f480550a6614c40078015072201341278143010501262998531002a036c0244055802a0cec1c88245020100b600781431bd214ac2988523001a0e6405a87b0801f050c007402b802a03b400f8061056e04c476980cf02ed003e007870300560012007c005001e00ae02a878e801f00ac016800f173a2cc40ae8ac4805b04640318065005a0d02032c10d0201018e16d8119005a019c2f880e080570234015805f825e039c24280fe80ab000400680dc80870b1c078816102e6327201ac01502690086019805880370d2c0884015806a005480880350086006c010847d00aa042404040559c96008200ac03f006a006c02a8e690029015600d8021006a) (ReplayFast.packedGroup 3 0x27a004c4b1002a3f940048ea0801f014c003400ba0220002003c007000200f401740079bd200142588001000a404400a8001000a02f40e28127001a014400881a9034e3bd43678351020237bc13280ed003e3a9c3508625000e00ac0058003004d001e00a800680170034030801108460004093807f1ac602b2002cde9000600040478001002a00142f8800b007a026403b80311b7a003c00b87531fda004c1cb400f800200f400a80771b7a00c479c802080170014000801501b6002c7f68059001e00c473a8032801f001406d800b00023fb43a182cf068604242f88011026e04ec00781b10036338c2da80a70ac2)) (q (ReplayFast.packedGroup 2 0x1c005811f00123cd40208047027e0e140018237045a005c09e400b800e12c400685710bbe036c000800b002a02f46f480030cc6003c01b8030801f001c0ea82bd021e0112006c4b10016005400080bd000e37a4001800d0cc60b6406d8013027604dc0078011027a041c00c801781ba0aaa009c03100be) (ReplayFast.packedGroup 0 0xa400280070002000c0d4833d001240441e140038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22947 : (runProg 6 (evenMask 217) (s22947,get4 s22947 0) p22947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h112 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22947 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4524 u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,(R (R Z5624 u32 32) u96 96),Z950,Z950⟩,⟨(R u57 Z2086 57),Z6769,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3208 u128 128)⟩,⟨⟨Z249,(R (R (R Z4833 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨Z1146,(R Z5788 u106 106),Z1146,Z1146⟩,⟨Z2355,Z7012,Z2355,Z2355⟩,Z3546⟩,⟨⟨(R u4 Z554 4),Z5101,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1379,Z6154,Z1379,Z1379⟩,⟨(R u120 Z2710 120),(R Z7269 u111 111),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3799⟩,⟨⟨Z708,Z5496,Z708,Z708⟩,⟨Z1593,Z6474,Z1593,Z1593⟩,⟨(R u57 Z2926 57),Z7708,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4592,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5653 u102 102) u103 103) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2162,Z6810,Z2162,Z2162⟩,Z3331⟩,⟨⟨(R u4 Z345 4),(R (R Z4859 u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1179,Z5861,Z1179,Z1179⟩,⟨Z2418,Z7064,Z2418,Z2418⟩,Z3595⟩,⟨⟨(R u68 Z590 68),(R Z5147 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1429,(R Z6224 u111 111),Z1429,Z1429⟩,⟨(R u117 Z2740 117),Z7316,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩,⟨⟨Z724,(R (R Z5522 u102 102) u106 106),Z724,Z724⟩,⟨(R u65 Z1698 65),(R Z6558 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),Z7808,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4706,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5705 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6878 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3413⟩,⟨⟨(R u65 Z430 65),(R (R Z4924 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6010,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7133,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3686⟩,⟨⟨Z644,(R (R Z5242 u32 32) u96 96),Z644,Z644⟩,⟨Z1479,Z6310,Z1479,Z1479⟩,⟨(R u53 Z2762 53),Z7430,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z756 u111 111),Z5576,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1788,Z6646,Z1788,Z1788⟩,(R u57 Z3011 57),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z4807 u78 78),Z175,Z175⟩,⟨Z1113,(R Z5742 u103 103),Z1113,Z1113⟩,⟨Z2318,Z6928,Z2318,Z2318⟩,Z3471⟩,⟨⟨Z519,(R Z4993 u102 102),Z519,Z519⟩,⟨(R u90 Z1337 90),Z6066,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2658,Z7191,Z2658,Z2658⟩,Z3737⟩,⟨⟨Z662,(R (R Z5440 u32 32) u96 96),Z662,Z662⟩,⟨(R (R Z1550 u78 78) u96 96),Z6394,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7483 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R Z4082 u106 106)⟩,⟨⟨Z859,(R (R (R Z5603 u32 32) u96 96) u103 103),Z859,Z859⟩,⟨(R u53 Z1885 53),Z6736,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3105,(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4544 u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5630 u32 32) u96 96),Z961,Z961⟩,⟨(R u121 Z2123 121),(R Z6776 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3220 64)⟩,⟨⟨Z281,(R (R (R Z4838 u78 78) u102 102) u103 103),Z281,Z281⟩,⟨Z1158,Z5804,Z1158,Z1158⟩,⟨Z2365,(R Z7031 u111 111),Z2365,Z2365⟩,Z3574⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1391 u123 123),Z6170,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u53 Z2723 53),(R Z7287 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3809⟩,⟨⟨Z712,Z5508,Z712,Z712⟩,⟨Z1597,Z6494,Z1597,Z1597⟩,⟨(R u121 Z2931 121),Z7736,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4186⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4612,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5669 u102 102) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,Z3351⟩,⟨⟨(R u1 Z389 1),(R (R Z4867 u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),Z5958,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2424 u48 48),Z7070,(R Z2424 u48 48),(R Z2424 u48 48)⟩,Z3620⟩,⟨⟨Z602,Z5169,Z602,Z602⟩,⟨(R Z1445 u96 96),Z6254,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u117 Z2744 117),Z7353,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3877⟩,⟨⟨Z734,(R Z5533 u103 103),Z734,Z734⟩,⟨Z1724,Z6582,Z1724,Z1724⟩,⟨(R u57 Z2952 57),(R Z7843 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4386⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4737 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R (R Z5711 u103 103) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2256,(R Z6898 u111 111),Z2256,Z2256⟩,Z3422⟩,⟨⟨Z453,(R (R Z4966 u32 32) u96 96),Z453,Z453⟩,⟨(R u90 Z1316 90),Z6022,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2585,Z7141,Z2585,Z2585⟩,Z3712⟩,⟨⟨(R Z648 u78 78),(R Z5265 u103 103),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1495,Z6322,Z1495,Z1495⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7449,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,(R (R Z4006 u78 78) u103 103)⟩,⟨⟨(R Z779 u32 32),(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6690 u111 111),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z3015 57),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1122,(R Z5753 u106 106),Z1122,Z1122⟩,⟨Z2326,Z6936,Z2326,Z2326⟩,Z3495⟩,⟨⟨Z531,Z5023,Z531,Z531⟩,⟨Z1341,Z6082,Z1341,Z1341⟩,⟨(R Z2665 u123 123),Z7198,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3756⟩,⟨⟨Z666,(R Z5446 u102 102),Z666,Z666⟩,⟨Z1566,Z6412,Z1566,Z1566⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7535,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z4098⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1942,Z6743,Z1942,Z1942⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4468 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4554 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,(R (R Z5641 u32 32) u96 96),Z968,Z968⟩,⟨(R Z2131 u106 106),Z6782,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z303,(R (R Z4844 u78 78) u102 102),Z303,Z303⟩,⟨Z1167,Z5816,Z1167,Z1167⟩,⟨(R u112 Z2377 112),(R Z7050 u111 111),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3582⟩,⟨⟨(R u68 Z574 68),(R (R Z5119 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6188,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u53 Z2729 53),Z7295,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩,⟨⟨Z716,(R (R Z5512 u32 32) u96 96),Z716,Z716⟩,⟨(R Z1601 u96 96),Z6518,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2939 121),Z7769,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4626,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5677 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2213,Z6852,Z2213,Z2213⟩,Z3357⟩,⟨⟨(R u1 Z398 1),(R Z4875 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),Z5974,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7077,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3649⟩,⟨⟨Z609,(R (R Z5222 u32 32) u96 96),Z609,Z609⟩,⟨Z1469,Z6280,Z1469,Z1469⟩,⟨(R u117 Z2750 117),Z7373,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3882⟩,⟨⟨Z742,(R Z5542 u106 106),Z742,Z742⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6602,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u121 (R u90 Z2976 90) 121),(R (R (R Z4421 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4745 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z5720 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2274 112),Z6907,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3428⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u90 Z1326 90),Z6038,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2610,(R Z7155 u111 111),Z2610,Z2610⟩,Z3719⟩,⟨⟨Z654,Z5311,Z654,Z654⟩,⟨Z1500,Z6336,Z1500,Z1500⟩,⟨(R u53 Z2817 53),Z7461,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4028 u78 78)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z5593 u32 32) u96 96) u102 102),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u4 Z1827 4),Z6713,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u64 Z3071 64),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4823 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1127,(R Z5766 u106 106),Z1127,Z1127⟩,⟨(R Z2342 u111 111),(R Z6943 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3503⟩,⟨⟨Z540,Z5042,Z540,Z540⟩,⟨Z1355,Z6094,Z1355,Z1355⟩,⟨Z2680,(R Z7224 u111 111),Z2680,Z2680⟩,Z3776⟩,⟨⟨Z670,(R Z5458 u103 103),Z670,Z670⟩,⟨Z1570,Z6422,Z1570,Z1570⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7574,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,Z4112⟩,⟨⟨Z913,(R (R (R Z5614 u32 32) u96 96) u106 106),Z913,Z913⟩,⟨Z1949,Z6749,Z1949,Z1949⟩,(R u121 (R u117 Z3149 117) 121),(R Z4482 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4582 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z5646 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2154,Z6789,Z2154,Z2154⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R Z332 u72 72) u103 103),(R (R Z4850 u78 78) u103 103),(R (R Z332 u72 72) u103 103),(R (R Z332 u72 72) u103 103)⟩,⟨Z1175,Z5854,Z1175,Z1175⟩,⟨Z2414,Z7057,Z2414,Z2414⟩,Z3589⟩,⟨⟨(R u68 Z583 68),(R (R Z5125 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z6208,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u53 Z2736 53),Z7302,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3854⟩,⟨⟨Z720,(R (R Z5518 u32 32) u96 96),Z720,Z720⟩,⟨(R u1 Z1663 1),Z6538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2943 121),Z7787,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4676,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5685 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2224,Z6865,Z2224,Z2224⟩,Z3385⟩,⟨⟨(R u65 Z422 65),(R Z4897 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),Z5990,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7103,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3675⟩,⟨⟨Z638,(R (R (R Z5236 u32 32) u96 96) u103 103),Z638,Z638⟩,⟨Z1473,Z6294,Z1473,Z1473⟩,⟨(R u53 Z2758 53),(R Z7392 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3886⟩,⟨⟨Z752,Z5558,Z752,Z752⟩,⟨Z1773,Z6622,Z1773,Z1773⟩,(R u57 Z3000 57),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R Z5730 u103 103),Z1088,Z1088⟩,⟨Z2295,(R Z6914 u111 111),Z2295,Z2295⟩,Z3456⟩,⟨⟨Z514,(R (R Z4986 u32 32) u96 96),Z514,Z514⟩,⟨(R u90 Z1330 90),Z6052,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2634,Z7173,Z2634,Z2634⟩,Z3729⟩,⟨⟨Z658,(R (R (R Z5433 u32 32) u96 96) u106 106),Z658,Z658⟩,⟨Z1520,Z6350,Z1520,Z1520⟩,⟨(R u53 Z2821 53),(R Z7471 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z6728 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R Z3100 u123 123) u128 128),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,(R Z5781 u106 106),Z1137,Z1137⟩,⟨(R Z2347 u111 111),(R Z6989 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3534⟩,⟨⟨Z545,(R (R Z5060 u32 32) u96 96),Z545,Z545⟩,⟨Z1368,Z6130,Z1368,Z1368⟩,⟨(R u120 Z2697 120),(R Z7254 u111 111),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3784⟩,⟨⟨Z677,Z5473,Z677,Z677⟩,⟨(R Z1576 u32 32),(R Z6440 u111 111),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 Z2918 57),Z7656,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4137 u32 32) u96 96)⟩,⟨⟨Z940,(R (R Z5619 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1998 u40 40),Z6764,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3204,(R Z4512 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4530 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R (R Z5626 u32 32) u96 96),Z952,Z952⟩,⟨(R u57 Z2089 57),Z6770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3209⟩,⟨⟨(R (R Z275 u72 72) u78 78),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1151,Z5793,Z1151,Z1151⟩,⟨Z2356,(R Z7013 u111 111),Z2356,Z2356⟩,Z3547⟩,⟨⟨(R u4 Z555 4),(R (R Z5102 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1384,Z6156,Z1384,Z1384⟩,⟨(R Z2716 u100 100),(R Z7275 u111 111),(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z3801⟩,⟨⟨Z709,Z5498,Z709,Z709⟩,⟨Z1594,Z6478,Z1594,Z1594⟩,⟨(R u57 Z2927 57),(R Z7724 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4598,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z5662 u102 102) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2189,Z6814,Z2189,Z2189⟩,Z3335⟩,⟨⟨(R u4 Z346 4),(R (R Z4860 u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1180,Z5872,Z1180,Z1180⟩,⟨Z2419,(R Z7065 u111 111),Z2419,Z2419⟩,Z3596⟩,⟨⟨(R u68 Z592 68),(R Z5149 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1430,Z6226,Z1430,Z1430⟩,⟨(R u117 Z2741 117),Z7328,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩,⟨⟨Z725,(R Z5523 u102 102),Z725,Z725⟩,⟨(R u65 Z1700 65),(R Z6560 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2948 57),Z7810,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4708,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5707 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6884,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3415⟩,⟨⟨(R u65 Z431 65),(R (R Z4953 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z6014,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2576,(R Z7134 u111 111),Z2576,Z2576⟩,Z3707⟩,⟨⟨Z645,(R (R Z5244 u32 32) u96 96),Z645,Z645⟩,⟨Z1481,Z6312,Z1481,Z1481⟩,⟨(R u53 Z2763 53),Z7440,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z757 u111 111),Z5585,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1789,Z6674,Z1789,Z1789⟩,(R u57 Z3012 57),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4808 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R Z5750 u103 103),Z1114,Z1114⟩,⟨Z2319,(R Z6929 u111 111),Z2319,Z2319⟩,Z3472⟩,⟨⟨Z525,(R Z5010 u103 103),Z525,Z525⟩,⟨(R u90 Z1338 90),Z6070,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2660 u123 123),Z7192,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3738⟩,⟨⟨Z663,(R (R Z5441 u32 32) u96 96),Z663,Z663⟩,⟨Z1553,Z6402,Z1553,Z1553⟩,⟨(R u117 Z2843 117),(R Z7486 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4086⟩,⟨⟨Z864,(R (R (R Z5605 u32 32) u96 96) u103 103),Z864,Z864⟩,⟨(R u117 Z1914 117),Z6737,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4465 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4546 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R (R Z5631 u32 32) u96 96),Z964,Z964⟩,⟨(R u121 Z2125 121),Z6777,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3221 64)⟩,⟨⟨Z291,(R (R (R Z4839 u78 78) u102 102) u106 106),Z291,Z291⟩,⟨Z1160,Z5805,Z1160,Z1160⟩,⟨Z2366,(R Z7034 u111 111),Z2366,Z2366⟩,Z3575⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1392 u123 123),Z6174,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u53 Z2724 53),Z7288,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3823⟩,⟨⟨Z713,(R (R (R Z5509 u32 32) u96 96) u102 102),Z713,Z713⟩,⟨Z1598,Z6502,Z1598,Z1598⟩,⟨(R u121 Z2932 121),Z7737,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4616,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5670 u102 102) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2207,Z6840,Z2207,Z2207⟩,Z3352⟩,⟨⟨(R u1 Z392 1),(R Z4868 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5962,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7071,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3637⟩,⟨⟨Z603,Z5185,Z603,Z603⟩,⟨Z1447,Z6256,Z1447,Z1447⟩,⟨(R u117 Z2745 117),Z7358,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3878⟩,⟨⟨Z736,(R Z5536 u103 103),Z736,Z736⟩,⟨Z1726,Z6586,Z1726,Z1726⟩,⟨(R u57 Z2954 57),(R Z7846 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4388⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R Z5712 u103 103) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2258,Z6901,Z2258,Z2258⟩,Z3424⟩,⟨⟨(R Z461 u26 26),Z4973,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1319 90),Z6030,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2602,(R Z7142 u111 111),Z2602,Z2602⟩,Z3713⟩,⟨⟨(R Z649 u78 78),(R Z5266 u103 103),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1496,Z6329,Z1496,Z1496⟩,⟨(R u117 Z2784 117),(R Z7450 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R Z780 u48 48),(R (R (R Z5589 u32 32) u96 96) u102 102),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1815 u100 100),(R Z6692 u111 111),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3052,(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4814 u78 78) u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1124,(R Z5758 u106 106),Z1124,Z1124⟩,⟨Z2328,Z6937,Z2328,Z2328⟩,Z3498⟩,⟨⟨Z532,Z5027,Z532,Z532⟩,⟨Z1346,Z6086,Z1346,Z1346⟩,⟨Z2666,(R Z7199 u111 111),Z2666,Z2666⟩,Z3757⟩,⟨⟨Z667,(R Z5453 u102 102),Z667,Z667⟩,⟨Z1567,Z6414,Z1567,Z1567⟩,⟨(R u120 (R u104 Z2895 104) 120),(R Z7536 u111 111),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,Z4102⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1945 u40 40),Z6744,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4470 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4556 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5642 u32 32) u96 96),Z969,Z969⟩,⟨Z2147,Z6783,Z2147,Z2147⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z328 u72 72),(R (R Z4846 u78 78) u102 102),(R Z328 u72 72),(R Z328 u72 72)⟩,⟨Z1169,Z5835,Z1169,Z1169⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z7053,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,Z3583⟩,⟨⟨(R u68 Z577 68),(R (R Z5121 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1417 u26 26) u32 32),Z6194,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R u53 Z2731 53),Z7296,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩,⟨⟨Z717,(R (R Z5513 u32 32) u96 96),Z717,Z717⟩,⟨(R Z1602 u96 96),(R Z6524 u111 111),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2940 121),Z7771,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4642,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5678 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2215,(R Z6853 u111 111),Z2215,Z2215⟩,Z3373⟩,⟨⟨(R u65 Z415 65),(R Z4881 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1221 120),Z5978,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7078,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3651⟩,⟨⟨Z615,(R Z5224 u103 103),Z615,Z615⟩,⟨Z1470,(R Z6282 u111 111),Z1470,Z1470⟩,⟨(R u117 Z2751 117),Z7379,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3883⟩,⟨⟨Z743,(R Z5549 u106 106),Z743,Z743⟩,⟨(R (R Z1762 u100 100) u106 106),Z6610,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u121 Z2977 121),(R (R (R Z4422 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R Z5722 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u112 Z2275 112),Z6908,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3430⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4982 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u90 Z1327 90),Z6042,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2611,Z7163,Z2611,Z2611⟩,Z3721⟩,⟨⟨Z655,(R (R Z5418 u32 32) u96 96),Z655,Z655⟩,⟨Z1508,(R Z6337 u111 111),Z1508,Z1508⟩,⟨(R u53 Z2818 53),Z7463,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4046 u78 78)⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R (R Z5595 u32 32) u96 96) u102 102),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1828 4),Z6716,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3072,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4825 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,(R Z5767 u106 106),Z1129,Z1129⟩,⟨(R Z2344 u111 111),Z6944,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3505⟩,⟨⟨Z541,Z5044,Z541,Z541⟩,⟨Z1358,Z6106,Z1358,Z1358⟩,⟨(R Z2691 u56 56),(R Z7235 u111 111),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3778⟩,⟨⟨Z671,(R Z5463 u103 103),Z671,Z671⟩,⟨Z1571,Z6424,Z1571,Z1571⟩,⟨(R (R u120 Z2907 120) u128 128),Z7597,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩,Z4114⟩,⟨⟨Z917,(R (R (R Z5615 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨(R Z1950 u40 40),Z6755,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3158,(R Z4494 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4586 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z5650 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2157,(R Z6790 u111 111),Z2157,Z2157⟩,Z3319⟩,⟨⟨(R u4 Z335 4),(R (R Z4854 u78 78) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,Z5855,Z1176,Z1176⟩,⟨Z2415,Z7058,Z2415,Z2415⟩,Z3591⟩,⟨⟨(R u68 Z586 68),(R (R Z5126 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u90 Z1422 90),Z6214,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u117 Z2737 117),Z7303,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3861⟩,⟨⟨Z721,(R (R Z5519 u32 32) u96 96),Z721,Z721⟩,⟨(R u65 Z1689 65),Z6544,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2944 121),(R Z7791 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4352⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4690,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5686 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6866 u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3386⟩,⟨⟨(R u65 Z424 65),(R Z4902 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5994,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7114,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3677⟩,⟨⟨Z639,(R (R (R Z5237 u32 32) u96 96) u106 106),Z639,Z639⟩,⟨Z1475,Z6298,Z1475,Z1475⟩,⟨(R u53 Z2759 53),Z7393,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z3922 u32 32) u96 96)⟩,⟨⟨(R Z753 u111 111),Z5564,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1776,Z6634,Z1776,Z1776⟩,(R u57 Z3002 57),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4801 u78 78) u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1093,(R Z5731 u103 103),Z1093,Z1093⟩,⟨Z2299,Z6915,Z2299,Z2299⟩,Z3458⟩,⟨⟨Z515,(R (R Z4988 u32 32) u96 96),Z515,Z515⟩,⟨(R u90 Z1331 90),Z6054,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2635,Z7179,Z2635,Z2635⟩,Z3732⟩,⟨⟨Z659,(R (R Z5434 u32 32) u96 96),Z659,Z659⟩,⟨(R u90 Z1531 90),Z6370,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u53 Z2822 53),Z7472,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4074 u102 102)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6732,Z1871,Z1871⟩,(R (R Z3101 u123 123) u128 128),(R (R Z4460 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R (R Z4829 u32 32) u78 78) u96 96),Z225,Z225⟩,⟨Z1140,(R Z5782 u106 106),Z1140,Z1140⟩,⟨Z2348,(R Z6998 u111 111),Z2348,Z2348⟩,Z3538⟩,⟨⟨Z546,(R (R Z5089 u32 32) u96 96),Z546,Z546⟩,⟨Z1372,Z6134,Z1372,Z1372⟩,⟨(R u120 Z2699 120),Z7261,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3786⟩,⟨⟨Z705,Z5476,Z705,Z705⟩,⟨Z1590,Z6442,Z1590,Z1590⟩,⟨(R u57 Z2920 57),(R Z7682 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z941,(R (R Z5620 u32 32) u96 96),Z941,Z941⟩,⟨(R Z2001 u40 40),Z6766,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3205 u128 128),(R (R Z4514 u103 103) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4534 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R Z5627 u32 32) u96 96),Z954,Z954⟩,⟨(R u57 Z2095 57),Z6774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211⟩,⟨⟨(R (R (R Z276 u72 72) u78 78) u102 102),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R (R Z276 u72 72) u78 78) u102 102),(R (R (R Z276 u72 72) u78 78) u102 102)⟩,⟨Z1155,Z5794,Z1155,Z1155⟩,⟨Z2357,(R Z7019 u111 111),Z2357,Z2357⟩,Z3548⟩,⟨⟨(R u4 Z557 4),Z5112,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1389 u123 123),(R Z6158 u111 111),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u53 Z2721 53),Z7283,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3806⟩,⟨⟨Z710,Z5500,Z710,Z710⟩,⟨Z1595,(R Z6484 u111 111),Z1595,Z1595⟩,⟨(R u57 Z2928 57),(R Z7727 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z5663 u102 102) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2194,Z6825,Z2194,Z2194⟩,Z3337⟩,⟨⟨(R u4 Z351 4),(R (R Z4865 u78 78) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1181,Z5923,Z1181,Z1181⟩,⟨Z2420,Z7066,Z2420,Z2420⟩,Z3611⟩,⟨⟨Z595,(R Z5155 u106 106),Z595,Z595⟩,⟨(R u90 Z1435 90),Z6234,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u117 Z2742 117),Z7339,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩,⟨⟨Z732,(R Z5529 u102 102),Z732,Z732⟩,⟨(R u65 Z1703 65),Z6564,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2949 57),(R Z7812 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4374 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4726,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5708 u103 103) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,Z3417⟩,⟨⟨Z436,Z4957,Z436,Z436⟩,⟨(R u121 Z1279 121),Z6016,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2581,Z7137,Z2581,Z2581⟩,Z3708⟩,⟨⟨(R Z646 u78 78),(R (R Z5245 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1484,Z6314,Z1484,Z1484⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7441 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨Z758,Z5586,Z758,Z758⟩,⟨Z1805,(R Z6678 u111 111),Z1805,Z1805⟩,(R u57 Z3013 57),(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4810 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R Z5751 u103 103),Z1116,Z1116⟩,⟨Z2320,Z6934,Z2320,Z2320⟩,Z3489⟩,⟨⟨Z526,(R Z5012 u106 106),Z526,Z526⟩,⟨(R u90 Z1339 90),Z6074,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2661 u123 123),Z7193,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3739⟩,⟨⟨Z664,(R (R Z5442 u32 32) u96 96),Z664,Z664⟩,⟨Z1564,Z6406,Z1564,Z1564⟩,⟨(R u117 Z2845 117),Z7492,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4088⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5606 u32 32) u96 96) u103 103),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1917 117),Z6738,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4466 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4550 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z5638 u32 32) u96 96),Z966,Z966⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3237⟩,⟨⟨Z301,(R (R Z4840 u78 78) u102 102),Z301,Z301⟩,⟨Z1161,Z5814,Z1161,Z1161⟩,⟨Z2367,Z7038,Z2367,Z2367⟩,Z3577⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1393 u123 123),Z6182,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u53 Z2725 53),(R Z7290 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3830⟩,⟨⟨Z714,(R (R (R Z5510 u32 32) u96 96) u103 103),Z714,Z714⟩,⟨Z1599,Z6508,Z1599,Z1599⟩,⟨(R u121 Z2933 121),Z7744,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4618,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5671 u102 102) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2210,Z6844,Z2210,Z2210⟩,Z3353⟩,⟨⟨(R u1 Z395 1),(R Z4873 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5966,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u112 Z2493 112),Z7072,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3642⟩,⟨⟨Z605,Z5190,Z605,Z605⟩,⟨Z1450,Z6262,Z1450,Z1450⟩,⟨(R u117 Z2747 117),Z7366,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3880⟩,⟨⟨Z737,(R Z5539 u103 103),Z737,Z737⟩,⟨Z1729,Z6588,Z1729,Z1729⟩,⟨(R u121 Z2973 121),(R Z7849 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4414⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4742 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z5716 u103 103) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2264 u48 48),Z6902,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3425⟩,⟨⟨Z462,(R (R (R Z4979 u32 32) u96 96) u102 102),Z462,Z462⟩,⟨(R u90 Z1320 90),Z6034,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2607,Z7148,Z2607,Z2607⟩,Z3716⟩,⟨⟨(R Z650 u78 78),Z5290,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1498,Z6330,Z1498,Z1498⟩,⟨(R u117 Z2786 117),Z7457,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4013 u78 78)⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R (R Z5590 u32 32) u96 96) u102 102),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6694,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u64 Z3069 64),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4815 u78 78) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R Z5759 u106 106),Z1125,Z1125⟩,⟨Z2330,Z6941,Z2330,Z2330⟩,Z3500⟩,⟨⟨Z535,Z5033,Z535,Z535⟩,⟨Z1347,(R Z6090 u111 111),Z1347,Z1347⟩,⟨Z2668,Z7200,Z2668,Z2668⟩,Z3763⟩,⟨⟨Z668,(R (R Z5454 u103 103) u106 106),Z668,Z668⟩,⟨Z1568,Z6416,Z1568,Z1568⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z7561 u111 111),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,Z4104⟩,⟨⟨(R u90 Z901 90),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1946 u40 40),(R Z6745 u111 111),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4474 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4558 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5644 u32 32) u96 96),Z970,Z970⟩,⟨Z2149,Z6784,Z2149,Z2149⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R Z329 u72 72) u103 103),(R (R Z4847 u78 78) u102 102),(R (R Z329 u72 72) u103 103),(R (R Z329 u72 72) u103 103)⟩,⟨Z1172,Z5836,Z1172,Z1172⟩,⟨Z2412,Z7055,Z2412,Z2412⟩,Z3585⟩,⟨⟨(R u68 Z580 68),(R (R Z5122 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u26 26),Z6202,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u53 Z2732 53),Z7297,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3839⟩,⟨⟨Z718,(R (R Z5515 u32 32) u96 96),Z718,Z718⟩,⟨(R Z1603 u96 96),Z6526,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2941 121),Z7772,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4646,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5682 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2217,Z6856,Z2217,Z2217⟩,Z3382⟩,⟨⟨(R u65 Z418 65),(R Z4882 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1229 u72 72) u96 96),Z5982,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z2507,(R Z7079 u111 111),Z2507,Z2507⟩,Z3671⟩,⟨⟨Z621,Z5234,Z621,Z621⟩,⟨Z1471,(R Z6284 u111 111),Z1471,Z1471⟩,⟨(R u117 Z2752 117),Z7388,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3884⟩,⟨⟨Z745,(R Z5550 u106 106),Z745,Z745⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z6614,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,(R u121 (R u90 Z2979 90) 121),(R (R (R Z4425 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4767 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,(R Z5723 u103 103),Z1076,Z1076⟩,⟨(R u112 Z2287 112),Z6912,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3446⟩,⟨⟨Z493,(R (R Z4983 u32 32) u96 96),Z493,Z493⟩,⟨(R u90 Z1328 90),Z6046,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2613,(R Z7164 u111 111),Z2613,Z2613⟩,Z3725⟩,⟨⟨Z656,(R (R (R Z5431 u32 32) u96 96) u102 102),Z656,Z656⟩,⟨Z1509,(R Z6338 u111 111),Z1509,Z1509⟩,⟨(R u53 Z2819 53),Z7466,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4069 u32 32) u96 96)⟩,⟨⟨(R u112 Z791 112),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1833 4),Z6719,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3098,(R (R Z4457 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R Z5777 u106 106),Z1134,Z1134⟩,⟨(R Z2345 u111 111),Z6967,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3527⟩,⟨⟨Z543,Z5045,Z543,Z543⟩,⟨Z1363,Z6110,Z1363,Z1363⟩,⟨(R u120 Z2693 120),Z7244,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3780⟩,⟨⟨Z672,(R Z5471 u106 106),Z672,Z672⟩,⟨Z1572,Z6430,Z1572,Z1572⟩,⟨(R u57 Z2916 57),Z7601,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4118⟩,⟨⟨Z935,(R (R (R Z5616 u32 32) u96 96) u106 106),Z935,Z935⟩,⟨Z1990,Z6760,Z1990,Z1990⟩,(R u64 Z3173 64),(R Z4506 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4588 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R Z5651 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2159,Z6791,Z2159,Z2159⟩,Z3323⟩,⟨⟨(R u4 Z339 4),(R (R Z4856 u78 78) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,Z5856,Z1177,Z1177⟩,⟨Z2416,Z7059,Z2416,Z2416⟩,Z3593⟩,⟨⟨(R u68 Z587 68),(R (R Z5128 u102 102) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u90 Z1423 90),Z6218,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u117 Z2738 117),(R Z7304 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩,⟨⟨Z722,(R (R Z5520 u32 32) u96 96),Z722,Z722⟩,⟨(R u65 Z1692 65),Z6556,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7794 u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,Z4368⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4692,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5697 u102 102),Z1023,Z1023⟩,⟨(R (R Z2238 u111 111) u123 123),Z6874,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3388⟩,⟨⟨(R u65 Z427 65),(R Z4903 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5998,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7124,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3679⟩,⟨⟨Z640,(R (R Z5238 u32 32) u96 96),Z640,Z640⟩,⟨Z1476,Z6302,Z1476,Z1476⟩,⟨(R u53 Z2760 53),Z7407,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3976 u78 78)⟩,⟨⟨(R Z754 u111 111),Z5565,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1782,Z6638,Z1782,Z1782⟩,(R u57 Z3003 57),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4802 u78 78) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,(R Z5738 u103 103),Z1100,Z1100⟩,⟨Z2306,Z6917,Z2306,Z2306⟩,Z3469⟩,⟨⟨Z517,(R (R Z4989 u32 32) u96 96),Z517,Z517⟩,⟨(R u90 Z1335 90),Z6058,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2639,Z7184,Z2639,Z2639⟩,Z3733⟩,⟨⟨Z660,(R (R Z5435 u32 32) u96 96),Z660,Z660⟩,⟨(R u90 Z1533 90),Z6374,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7479,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z4078 u103 103)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),Z6733,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z3102 u123 123),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R (R Z4830 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨Z1141,(R Z5786 u106 106),Z1141,Z1141⟩,⟨Z2353,Z7005,Z2353,Z2353⟩,Z3540⟩,⟨⟨(R u4 Z548 4),(R Z5091 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1373,Z6138,Z1373,Z1373⟩,⟨(R u120 Z2703 120),(R Z7262 u111 111),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3787⟩,⟨⟨Z706,Z5486,Z706,Z706⟩,⟨Z1591,Z6462,Z1591,Z1591⟩,⟨(R u57 Z2921 57),Z7701,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z942,(R (R Z5622 u32 32) u96 96),Z942,Z942⟩,⟨Z2003,Z6767,Z2003,Z2003⟩,(R Z3206 u128 128),(R Z4518 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4542 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R Z5629 u32 32) u96 96),Z958,Z958⟩,⟨(R u121 Z2121 121),Z6775,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3219 64)⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u102 102),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R (R Z280 u72 72) u78 78) u102 102),(R (R (R Z280 u72 72) u78 78) u102 102)⟩,⟨Z1156,Z5802,Z1156,Z1156⟩,⟨Z2358,(R Z7028 u111 111),Z2358,Z2358⟩,Z3550⟩,⟨⟨(R u4 Z560 4),Z5114,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1390 u123 123),Z6162,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u53 Z2722 53),(R Z7284 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3808⟩,⟨⟨Z711,Z5502,Z711,Z711⟩,⟨Z1596,Z6486,Z1596,Z1596⟩,⟨(R u57 Z2929 57),(R Z7730 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4610,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R (R Z5664 u102 102) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2196,Z6835,Z2196,Z2196⟩,Z3341⟩,⟨⟨Z387,(R (R Z4866 u78 78) u106 106),Z387,Z387⟩,⟨Z1182,Z5954,Z1182,Z1182⟩,⟨Z2421,Z7069,Z2421,Z2421⟩,Z3613⟩,⟨⟨Z599,(R Z5156 u106 106),Z599,Z599⟩,⟨(R u90 Z1436 90),Z6236,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u117 Z2743 117),Z7349,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3876⟩,⟨⟨Z733,(R Z5531 u102 102),Z733,Z733⟩,⟨Z1712,Z6570,Z1712,Z1712⟩,⟨(R u57 Z2951 57),Z7813,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4730,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5709 u103 103) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2245,Z6897,Z2245,Z2245⟩,Z3418⟩,⟨⟨Z440,Z4960,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z6018 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2582,Z7140,Z2582,Z2582⟩,Z3710⟩,⟨⟨(R Z647 u78 78),(R (R Z5246 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1487,Z6318,Z1487,Z1487⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7444,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,(R (R Z4004 u78 78) u102 102)⟩,⟨⟨Z760,(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),Z760,Z760⟩,⟨(R (R Z1813 u100 100) u103 103),Z6682,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z3014 57),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4812 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,(R Z5752 u103 103),Z1119,Z1119⟩,⟨Z2321,Z6935,Z2321,Z2321⟩,Z3491⟩,⟨⟨Z529,(R Z5013 u106 106),Z529,Z529⟩,⟨(R u90 Z1340 90),Z6076,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2663 u123 123),Z7197,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3741⟩,⟨⟨Z665,(R (R Z5443 u102 102) u103 103),Z665,Z665⟩,⟨Z1565,Z6410,Z1565,Z1565⟩,⟨(R u117 Z2847 117),Z7493,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4092⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5607 u32 32) u96 96) u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6739,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4467 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4552 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R (R Z5640 u32 32) u96 96),Z967,Z967⟩,⟨(R u121 Z2128 121),Z6781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z302,(R (R Z4841 u78 78) u102 102),Z302,Z302⟩,⟨Z1163,Z5815,Z1163,Z1163⟩,⟨Z2368,Z7049,Z2368,Z2368⟩,Z3581⟩,⟨⟨(R u4 Z566 4),(R (R Z5118 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z6184,Z1394,Z1394⟩,⟨(R u53 Z2728 53),Z7294,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3833⟩,⟨⟨Z715,(R (R (R Z5511 u32 32) u96 96) u106 106),Z715,Z715⟩,⟨(R Z1600 u96 96),Z6514,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2934 121),(R Z7763 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5675 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2212,(R Z6845 u111 111),Z2212,Z2212⟩,Z3355⟩,⟨⟨(R u1 Z396 1),(R Z4874 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1212 120),Z5970,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7073,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3647⟩,⟨⟨Z607,(R (R Z5209 u32 32) u96 96),Z607,Z607⟩,⟨Z1458,Z6278,Z1458,Z1458⟩,⟨(R u117 Z2748 117),(R Z7367 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3881⟩,⟨⟨Z739,(R Z5541 u103 103),Z739,Z739⟩,⟨Z1736,(R Z6589 u111 111),Z1736,Z1736⟩,(R u121 Z2974 121),Z4418⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4743 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z5719 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2267 u48 48),Z6906,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3427⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4980 u32 32) u96 96) u103 103),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1325 90),Z6036,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2608,Z7154,Z2608,Z2608⟩,Z3718⟩,⟨⟨Z653,Z5291,Z653,Z653⟩,⟨Z1499,Z6334,Z1499,Z1499⟩,⟨(R u117 Z2788 117),(R Z7458 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4018 u78 78)⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z5592 u32 32) u96 96) u102 102),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u4 Z1822 4),(R Z6702 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u64 Z3070 64),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4817 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R Z5760 u106 106),Z1126,Z1126⟩,⟨Z2339,Z6942,Z2339,Z2339⟩,Z3501⟩,⟨⟨Z538,Z5034,Z538,Z538⟩,⟨Z1349,(R Z6092 u111 111),Z1349,Z1349⟩,⟨Z2669,(R Z7212 u111 111),Z2669,Z2669⟩,Z3775⟩,⟨⟨Z669,(R Z5455 u103 103),Z669,Z669⟩,⟨Z1569,Z6418,Z1569,Z1569⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7570,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,Z4110⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1948 u40 40),Z6746,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4478 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4570 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z5645 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2151,Z6788,Z2151,Z2151⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R (R Z330 u72 72) u103 103),(R (R Z4848 u78 78) u102 102),(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨Z1174,Z5837,Z1174,Z1174⟩,⟨Z2413,Z7056,Z2413,Z2413⟩,Z3586⟩,⟨⟨(R u68 Z581 68),(R (R Z5124 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),Z6206,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u53 Z2735 53),Z7298,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3840⟩,⟨⟨Z719,(R (R Z5516 u32 32) u96 96),Z719,Z719⟩,⟨(R Z1604 u96 96),Z6534,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2942 121),(R Z7773 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4674,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5684 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2219,Z6859,Z2219,Z2219⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R Z4893 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5986,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7080,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3674⟩,⟨⟨Z637,(R (R (R Z5235 u32 32) u96 96) u102 102),Z637,Z637⟩,⟨Z1472,Z6286,Z1472,Z1472⟩,⟨Z2753,(R Z7389 u111 111),Z2753,Z2753⟩,Z3885⟩,⟨⟨Z748,Z5553,Z748,Z748⟩,⟨Z1765,(R Z6618 u111 111),Z1765,Z1765⟩,(R u121 (R u90 Z2981 90) 121),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1082,(R Z5729 u103 103),Z1082,Z1082⟩,⟨(R (R Z2292 u100 100) u106 106),Z6913,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3451⟩,⟨⟨Z512,(R (R Z4985 u32 32) u96 96),Z512,Z512⟩,⟨(R u90 Z1329 90),Z6050,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2623,(R Z7167 u111 111),Z2623,Z2623⟩,Z3727⟩,⟨⟨Z657,(R (R (R Z5432 u32 32) u96 96) u103 103),Z657,Z657⟩,⟨Z1510,Z6342,Z1510,Z1510⟩,⟨(R u53 Z2820 53),Z7470,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z5597 u32 32) u96 96) u102 102),(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R u4 Z1834 4),Z6727,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R Z3099 u123 123) u128 128),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,(R Z5778 u106 106),Z1135,Z1135⟩,⟨Z2346,Z6978,Z2346,Z2346⟩,Z3531⟩,⟨⟨Z544,Z5056,Z544,Z544⟩,⟨Z1367,Z6118,Z1367,Z1367⟩,⟨Z2694,(R Z7245 u111 111),Z2694,Z2694⟩,Z3782⟩,⟨⟨Z675,(R Z5472 u106 106),Z675,Z675⟩,⟨Z1573,Z6434,Z1573,Z1573⟩,⟨(R u57 Z2917 57),(R Z7627 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4120⟩,⟨⟨Z938,(R (R Z5617 u32 32) u96 96),Z938,Z938⟩,⟨Z1995,(R Z6761 u111 111),Z1995,Z1995⟩,Z3183,(R Z4510 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4590,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R Z5652 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2161,Z6802,Z2161,Z2161⟩,Z3327⟩,⟨⟨(R u4 Z340 4),(R (R Z4858 u78 78) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,Z5860,Z1178,Z1178⟩,⟨Z2417,Z7063,Z2417,Z2417⟩,Z3594⟩,⟨⟨(R u68 Z589 68),(R (R Z5138 u103 103) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u90 Z1424 90),(R Z6222 u111 111),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u117 Z2739 117),Z7305,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3868⟩,⟨⟨Z723,(R (R Z5521 u102 102) u103 103),Z723,Z723⟩,⟨(R u65 Z1694 65),(R Z6557 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2946,(R Z7800 u111 111),Z2946,Z2946⟩,(R (R Z4369 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4702,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5701 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2239 u123 123),(R Z6875 u111 111),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3412⟩,⟨⟨(R u65 Z428 65),(R (R Z4908 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6002,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7128,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3684⟩,⟨⟨Z641,(R (R Z5239 u32 32) u96 96),Z641,Z641⟩,⟨Z1478,Z6306,Z1478,Z1478⟩,⟨(R u53 Z2761 53),Z7419,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3994 u78 78)⟩,⟨⟨(R Z755 u111 111),Z5574,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1787,(R Z6642 u111 111),Z1787,Z1787⟩,(R u57 Z3010 57),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R Z4804 u78 78),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1101,(R Z5740 u103 103),Z1101,Z1101⟩,⟨Z2316,Z6923,Z2316,Z2316⟩,Z3470⟩,⟨⟨Z518,(R (R Z4990 u32 32) u96 96),Z518,Z518⟩,⟨(R u90 Z1336 90),Z6062,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2649,(R Z7185 u111 111),Z2649,Z2649⟩,Z3735⟩,⟨⟨Z661,(R (R Z5437 u32 32) u96 96),Z661,Z661⟩,⟨(R u90 Z1544 90),Z6386,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7480 u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4080 u103 103)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),Z6735,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z3103 u123 123) u128 128),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨Z248,(R (R (R Z4832 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1143,(R Z5787 u106 106),Z1143,Z1143⟩,⟨Z2354,(R Z7006 u111 111),Z2354,Z2354⟩,Z3545⟩,⟨⟨(R u4 Z551 4),Z5094,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1375,Z6150,Z1375,Z1375⟩,⟨(R u120 Z2705 120),Z7268,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3789⟩,⟨⟨Z707,Z5494,Z707,Z707⟩,⟨Z1592,Z6468,Z1592,Z1592⟩,⟨(R u57 Z2922 57),Z7707,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4142 u102 102)⟩,⟨⟨Z948,(R (R Z5623 u32 32) u96 96),Z948,Z948⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,(R Z3207 u128 128),(R Z4520 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22947 ok22947)
