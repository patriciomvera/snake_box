import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7674692308155511570480) (lf 90117)) (node (lf 127005875298467) (lf 1144052852877934716) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980235) (lf 1144026463994675276) (lf 13758980235) (lf 13758980235)) (node (lf 1859747) (lf 1022435876628267088) (lf 1859747) (lf 1859747))) (node (node (lf 1812045835) (lf 3490135) (lf 8560289163674697580624) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 123159127523406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556881) (lf 9371981937213971415130) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389500973) (lf 8117306060842591354894) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 8265105209906579554348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584074776) (lf 124804502372372) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 6493974572352735019030) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 102263507681338) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 9298140897932261146678) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932669026390) (lf 1022438072698765348) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8523604031) (lf 8117504229121800667168) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1335431) (lf 3424567) (lf 8117504237917893689392) (lf 1335431)) (node (lf 7046832169) (lf 102266258800686) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 9298167932724164952142) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870067985174806694) (lf 6936615359831718608908) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3342687) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 14362116182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 981902380672499858) (lf 9372063008604333998182) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114718439) (lf 990869989521604622) (lf 17114718439) (lf 17114718439))) (node (node (lf 10000416900) (lf 13691314252) (lf 10000416900) (lf 10000416900)) (node (lf 136901614297257) (lf 8264979110216524578862) (lf 136901614297257) (lf 136901614297257)) (node (lf 52233044189211) (lf 1022420479572934678) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781943) (lf 8117396137233185439766) (lf 16577781943) (lf 16577781943))) (node (node (lf 122056529363094) (lf 981897977390645326) (lf 122056529363094) (lf 122056529363094)) (node (lf 112163609419908) (lf 7896125300132025040954) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967070927) (lf 1022420481317765168) (lf 14967070927) (lf 14967070927)) (node (lf 1024097) (lf 8560081973902582349860) (lf 1024097) (lf 1024097)))) (node (node (node (lf 122887) (lf 3350935) (lf 999902477678002236) (lf 122887)) (node (lf 11745468587) (lf 117659958689846) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784527) (lf 1135026961187029076) (lf 52232238784527) (lf 52232238784527)) (node (lf 136355079848104) (lf 8560009903114404757516) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 13892722831) (lf 3391851) (lf 13892722831) (lf 13892722831)) (node (lf 483379) (lf 15435874404) (lf 483379) (lf 483379)) (node (lf 52232775721031) (lf 1022431474018287628) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 738671706910261268) (lf 974899) (lf 974899))) (node (node (lf 7896026202252887867526) (lf 15436144742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224218816401005428890) (lf 9371927869829187059758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555817045) (lf 124804905025562) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775325369) (lf 8191147086930162090010) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2617548835) (lf 1008923973201428566) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 9371909862027747311674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332555800657) (lf 1022438074040942648) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 7969876235535350530084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253511) (lf 3375437) (lf 972891874627551294) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 136351925076026) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8191291231262545068174) (lf 9371954913417183887446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958091) (lf 1044912086343729164) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 4093943829) (lf 7527109346167288709164) (lf 4093943829) (lf 4093943829)) (node (lf 122609976533143) (lf 1022431474152505358) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 8560117993903508357140) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 1008901982968873006) (lf 12416393365) (lf 12416393365)) (node (lf 1432179320012849198) (lf 9371783759039157452854) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 138553499295962) (lf 1022431475360464928) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056411) (lf 8117360113933724549152) (lf 2056411) (lf 2056411))) (node (node (lf 92370051022980) (lf 126452763508836) (lf 92370051022980) (lf 92370051022980)) (node (lf 14564270279) (lf 1008918473160163404) (lf 14564270279) (lf 14564270279)) (node (lf 123709890961617) (lf 124809334456382) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 8560136018197622521894) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3440941) (lf 882802288551772208) (lf 286731)) (node (lf 8486322021408760414342) (lf 112161729380396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504387) (lf 9298276018015710412876) (lf 14698504387) (lf 14698504387)) (node (lf 107598678076773038304280612) (lf 1044959922079203408) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 138552290541646) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229322190992) (lf 1144037459110953056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 15906480301) (lf 8560036925811680657422) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 11543830572) (lf 10403111059) (lf 10403111059)) (node (lf 828762948696850582) (lf 1144008871808630828) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709622509721) (lf 1022435872601735188) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 8560027923010472411158) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797015) (lf 927853682350473292) (lf 10805797015) (lf 10805797015)) (node (lf 1613893) (lf 9298167919530025418806) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 792724802137096230) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204511772910) (lf 8191327234213792120864) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1335443) (lf 3211577) (lf 8560280138883256778800) (lf 1335443)) (node (lf 12416524455) (lf 117659421818926) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 9371981930616901648462) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032807) (lf 6493920523659648335884) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 1022398488668962828) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718383) (lf 8560181040999756775438) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256632912558071889926) (lf 1106004) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1116994424628641944) (lf 7896125293534955274286) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 104576584825608357357895706) (lf 1022431474689376278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295513) (lf 990874387568115734) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1318945) (lf 1117005966212005966) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 9371864826031473524794) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114587351) (lf 1022425978875985968) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 8560118002699601379364) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1171591) (lf 3178821) (lf 8191246184813662093372) (lf 1171591)) (node (lf 12550791339) (lf 126456051843126) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465358) (lf 126450683117652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909387) (lf 6936768482219049484300) (lf 909387) (lf 909387))) (node (node (lf 13892968591) (lf 3285391) (lf 13892968591) (lf 13892968591)) (node (lf 12282388643) (lf 136354877866086) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1044959917515800588) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 8560036929110215540756) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 16912539772) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 1035923578652753966) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605909) (lf 1022435873004388378) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933528) (lf 8560181047596826542106) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013838499) (lf 1135024762768031830) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 8486511182484352008250) (lf 4899528773) (lf 4899528773)) (node (lf 53332555735073) (lf 1022424880169648188) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 8191291207615796346916) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253509) (lf 3440975) (lf 1044953867785797694) (lf 1253509)) (node (lf 103915460059301) (lf 13690896460) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 9150621006130030886998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056395) (lf 8560226075896518934540) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 3391869) (lf 14026940559) (lf 14026940559)) (node (lf 11363716799950563344404) (lf 8264979109117012951084) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 9076770979996205891734) (lf 1022439170734014478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131093) (lf 882786895388983316) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 927841587722567734) (lf 14564139161) (lf 14564139161)) (node (lf 12685025441) (lf 9371864823832450269238) (lf 12685025441) (lf 12685025441)) (node (lf 1826911) (lf 1044959918857977888) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 8560118000500578123808) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 139646903238756) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012101) (lf 8265105227498765598796) (lf 15638012101) (lf 15638012101)) (node (lf 1013431976714764496) (lf 1022425980218163268) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326231) (lf 8560172046994641551398) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3457327) (lf 7305793455477668479024) (lf 548899)) (node (lf 2751782949) (lf 119858310889516) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 8265105228598277226574) (lf 51132727140421) (lf 51132727140421)) (node (lf 65427989127207) (lf 1044959922616074328) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 15033172052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 909391) (lf 7305703364793423233038) (lf 909391) (lf 909391))) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (node (lf 1107986125593821334) (lf 7527091332868290822190) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930329) (lf 1130531059751780372) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114800375) (lf 6936768487716607623190) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966595735) (lf 1008918475643289676) (lf 14966595735) (lf 14966595735)) (node (lf 97926090784102505085681668) (lf 1144014369366769718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 1022424878693253158) (lf 15101321431) (lf 15101321431)) (node (lf 8523849849) (lf 8191102056431446442020) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 106501) (lf 3391803) (lf 882806686598283320) (lf 106501)) (node (lf 15637749925) (lf 126455514972206) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 117654455763028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751456828358694338600) (lf 8559955859918876213260) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 136354072559706) (lf 11879702701) (lf 11879702701)) (node (lf 102762089264516544363790356) (lf 1022407284762116108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449944113) (lf 8559964871516177481748) (lf 7449944113) (lf 7449944113))) (node (node (lf 118207768879251) (lf 15033475168) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 9371864819434403758126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 1044959918186889238) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121131097) (lf 6493974574551758274586) (lf 8121131097) (lf 8121131097))) (node (node (lf 158336117121040) (lf 119855693643860) (lf 158336117121040) (lf 158336117121040)) (node (lf 98531217821735768226848774) (lf 963872580610719802) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338141) (lf 1022439173015715888) (lf 6510338141) (lf 6510338141)) (node (lf 3416479) (lf 8117414159328276348964) (lf 3416479) (lf 3416479)))) (node (node (node (lf 139271) (lf 3293509) (lf 8117540273311982485564) (lf 139271)) (node (lf 1417261) (lf 112162668904506) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 1144040757645852756) (lf 131405666967751) (lf 131405666967751)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443))) (node (node (lf 2214731791) (lf 3391859) (lf 2214731791) (lf 2214731791)) (node (lf 837769598262853778) (lf 139654620758136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610110882003) (lf 1022407284896333838) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 7231916391796985692180) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 981879282806915079) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 9371981913024715604014) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 1022408385615937568) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531562716496056) (lf 6493992592248802672672) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8338730055520019054755) (lf 1135026961791287386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1144016568390025274) (lf 5436416069) (lf 5436416069)) (node (lf 6510288929) (lf 1022438074309378108) (lf 6510288929) (lf 6510288929)) (node (lf 3260687) (lf 7674638259462424887334) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384593) (lf 3342673) (lf 8560262135479863541828) (lf 1384593)) (node (lf 103915728511117) (lf 13691027532) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223439) (lf 9372081014206750490710) (lf 6510223439) (lf 6510223439)) (node (lf 893029) (lf 8559955861018387841038) (lf 893029) (lf 893029))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 7896125292435443646508) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 1022405086275698708) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024117) (lf 8560172037099036901396) (lf 1024117) (lf 1024117))) (node (node (lf 50031738707979) (lf 1035927978779656246) (lf 50031738707979) (lf 50031738707979)) (node (lf 12617973920) (lf 100062269702198) (lf 12617973920) (lf 12617973920)) (node (lf 53332690001999) (lf 1022420480512458788) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139548161054703804) (lf 936836688792502304) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88858040197222780681601030) (lf 1135033558995271782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 981896875664425036) (lf 1663051) (lf 1663051)) (node (lf 1013431976446263456) (lf 1022439174357893188) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178785) (lf 8117504232420335550502) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 7674737344151785357360) (lf 1335429)) (node (lf 3288670245) (lf 136350985551916) (lf 3288670245) (lf 3288670245)) (node (lf 59928551661581) (lf 9371909873022863589454) (lf 59928551661581) (lf 59928551661581)) (node (lf 108203214782563297027211302) (lf 1044959923018727518) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 16912449620) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 1135043453861691492) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 7674674275065304383502) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704458261) (lf 12483354682) (lf 5704458261) (lf 5704458261)) (node (lf 11511308765289750265880) (lf 9150404811357684154414) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117012018962432152) (lf 1022408384944848918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783975) (lf 8117360108436166410262) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966546575) (lf 1117004866700378188) (lf 14966546575) (lf 14966546575)) (node (lf 112713432342723) (lf 9298276005921082507318) (lf 112713432342723) (lf 112713432342723)) (node (lf 122610245099727) (lf 1022438072832983078) (lf 122610245099727) (lf 122610245099727)) (node (lf 8523817057) (lf 7231916400593078714404) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1155205) (lf 3522875) (lf 8117504242315940200504) (lf 1155205)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1144031961552699476) (lf 1695823) (lf 1695823)) (node (lf 136355080093864) (lf 6493947545257412608012) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 9961593089371192508422) (lf 3506535) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686289) (lf 126458870415456) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 1022420478901846028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 663601) (lf 7674566191972782178324) (lf 663601) (lf 663601))) (node (node (lf 12282159251) (lf 819207) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 8265105211006091182126) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 1022408385213284378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 7674584209669826576410) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319057) (lf 126452763508820) (lf 1319057) (lf 1319057)) (node (lf 127008023044291) (lf 1144016568389894202) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018337) (lf 1022424879901212728) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 990882084149510180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598041) (lf 3227975) (lf 936857579513495614) (lf 598041)) (node (lf 33538393350157) (lf 119859250413626) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 9298140915524447191126) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941707) (lf 7674692288364302270476) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 3539315) (lf 3288473613) (lf 3288473613)) (node (lf 3422855189) (lf 9371729710346070769708) (lf 3422855189) (lf 3422855189)) (node (lf 135804653084887) (lf 1022420479036063758) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 8191147083631627206676) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 1144008871808172037) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148527) (lf 837769591886659638) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103053766861) (lf 1022420480244023328) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007707) (lf 747685503234785312) (lf 1007707) (lf 1007707))) (node (node (lf 6778363941) (lf 1035951068523839584) (lf 6778363941) (lf 6778363941)) (node (lf 7047094345) (lf 927853680135880780) (lf 7047094345) (lf 7047094345)) (node (lf 123710025212065) (lf 124807857881150) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227925) (lf 7674674288259443916838) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646761) (lf 3490133) (lf 8117540284307098763344) (lf 1646761)) (node (lf 8707709976289488486564) (lf 139651667968076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858316945) (lf 9371954915616207143002) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389501029) (lf 7674566188674247294990) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 9371864818334892130348) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1130500273425743892) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980582645) (lf 8560226080294565445652) (lf 16980582645) (lf 16980582645))) (node (node (lf 1270064576834265098) (lf 1144014369970962486) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 1022425978070679588) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 7674728328156437577760) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 1135043454599921784) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107521035) (lf 8486511192379956658252) (lf 6107521035) (lf 6107521035)) (node (lf 811075) (lf 1022435875957178438) (lf 811075) (lf 811075)) (node (lf 3359011) (lf 8117396151526836600880) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7969840213335401267248) (lf 155653)) (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198019) (lf 9150621000632472748108) (lf 13893198019) (lf 13893198019)) (node (lf 59930430971941) (lf 990906273875329104) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2885787659) (lf 3178841) (lf 8191345279398627213400) (lf 2885787659)) (node (lf 1433647) (lf 13825245262) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 9372063002007264231514) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7315497005) (lf 8191093037137563779086) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 3244417) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 9371909854331165917228) (lf 101717107957911) (lf 101717107957911)) (node (lf 103972048137830297449857048) (lf 1022424877485293588) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147447) (lf 8560009908611962896406) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 102263641899066) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 9371927874227233570870) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932668993614) (lf 1022439172210409508) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 69826975227999) (lf 8191291205416773091360) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1204363) (lf 3473719) (lf 8191291214212866113584) (lf 1204363)) (node (lf 7046897705) (lf 112161863598126) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 9371954909019137376334) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 7674485122781442850828) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082866318) (lf 126458199326806) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48933972369429) (lf 9372081023002843512934) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911055) (lf 1044913185855356942) (lf 16040911055) (lf 16040911055))) (node (node (lf 10201768068) (lf 13825531982) (lf 10201768068) (lf 10201768068)) (node (lf 136901614297241) (lf 9150422825756193669166) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 124804636590102) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577650871) (lf 846759197478977558) (lf 16577650871) (lf 16577650871))) (node (node (lf 122056529363086) (lf 1008919575154917454) (lf 122056529363086) (lf 122056529363086)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 96763667529776) (lf 17114587355) (lf 17114587355)) (node (lf 991329) (lf 828752495550857252) (lf 991329) (lf 991329)))) (node (node (node (lf 188423) (lf 3547567) (lf 7674728343549600366652) (lf 188423)) (node (lf 11611234467) (lf 119858981978166) (lf 11611234467) (lf 11611234467)) (node (lf 43435743043599) (lf 123152013983828) (lf 43435743043599) (lf 43435743043599)) (node (lf 893027) (lf 6936714439023520940044) (lf 893027) (lf 893027))) (node (node (lf 113811198713999) (lf 3441003) (lf 113811198713999) (lf 113811198713999)) (node (lf 417827) (lf 16643981412) (lf 417827) (lf 417827)) (node (lf 65427317923927) (lf 1022435872064864268) (lf 65427317923927) (lf 65427317923927)) (node (lf 1007667) (lf 7231862348601457147924) (lf 1007667) (lf 1007667))) (node (node (lf 1253401) (lf 16644087928) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 1008901980754280494) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555817037) (lf 1022424877887946778) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238745) (lf 8560081968405024210970) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87650737709102135901454371) (lf 117656804687958) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466157489772093574) (lf 8265123232001670463546) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510321753) (lf 1022439173552586808) (lf 6510321753) (lf 6510321753)) (node (lf 3178765) (lf 8117450188125295378468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384583) (lf 3457357) (lf 990906273405468734) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 138550948364346) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781587041621250719886) (lf 1035945568885309526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958059) (lf 8560172032700990390284) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 7852040213) (lf 7600896322462261133356) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002144061571270) (lf 936826796073680910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 846758097967349780) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 1116988374025961518) (lf 14563877013) (lf 14563877013)) (node (lf 1432213954964701238) (lf 8265060179407863906358) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1135030266232520908) (lf 1022435873407041568) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056379) (lf 8191147090228696973344) (lf 2056379) (lf 2056379))) (node (node (lf 94569074278532) (lf 126452897726564) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012103) (lf 1117004865827668044) (lf 15638012103) (lf 15638012103)) (node (lf 123709890961569) (lf 122052435230782) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 936839987327385638) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 936845484885524528) (lf 548875)) (node (lf 8486322024707362447494) (lf 113261241024556) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698504331) (lf 9372062994310682837068) (lf 14698504331) (lf 14698504331)) (node (lf 107598678058756990325784612) (lf 1130531063778312272) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403029131) (lf 3293529) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 139651802185806) (lf 25841409253391) (lf 25841409253391)) (node (lf 1008921229322158224) (lf 9298194964217533874272) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1957999) (lf 6936768483318561112078) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 11678031918) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277862) (lf 9371981911925203976236) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136903762043081) (lf 1022438071625023508) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 6936723451720333836310) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797007) (lf 112159112200268) (lf 10805797007) (lf 10805797007)) (node (lf 55531042021443) (lf 9371954895824997842998) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321435) (lf 1022418281623388198) (lf 15101321435) (lf 15101321435)) (node (lf 140204511772894) (lf 8191345248612301635616) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1597587) (lf 3277113) (lf 8560289146082511536176) (lf 1597587)) (node (lf 15637749927) (lf 119858445107246) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 9372081009808703979598) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121032805) (lf 6936642381429482881036) (lf 8121032805) (lf 8121032805))) (node (node (lf 774698310208405636) (lf 3457381) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719405) (lf 123159932829786) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 1022399588180606988) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040714415) (lf 8117504219226196017166) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777027746147745798) (lf 14362402902) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 8265060175009817395246) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1022435872735952918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528440295481) (lf 7969885235038023893014) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 158331889188880) (lf 1135020364721520718) (lf 158331889188880) (lf 158331889188880)) (node (lf 98530627489893313900199942) (lf 8265069188806141919290) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114587343) (lf 1022431476434206768) (lf 17114587343) (lf 17114587343)) (node (lf 3227907) (lf 846766894060372004) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3195205) (lf 7969930291925018607676) (lf 1237127)) (node (lf 11745452171) (lf 136351656640566) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945547) (lf 136347495727188) (lf 122609573945547) (lf 122609573945547)) (node (lf 909355) (lf 792710504392294412) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 138553901154406) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1022398488803180558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 6789194534027151147028) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 17046741118) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 1135002771931299886) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605901) (lf 1022439171539320858) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531563521933496) (lf 8117504225823265783834) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 1135024762902249558) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 9298167921729048674362) (lf 5436416071) (lf 5436416071)) (node (lf 6510321697) (lf 1022425979681292348) (lf 6510321697) (lf 6510321697)) (node (lf 3162383) (lf 6789194543922755797030) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3457359) (lf 8117504248913009967172) (lf 1384581)) (node (lf 103915728511141) (lf 117661435084876) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 9298194958719975735382) (lf 1712209) (lf 1712209)) (node (lf 1663147) (lf 8560289126291302236172) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 11363716799950965997588) (lf 9371783753541599313964) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9076798002144061472918) (lf 1044959917650018318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 991349) (lf 990873288056487956) (lf 991349) (lf 991349))) (node (node (lf 7969822190145161576596) (lf 100064484294710) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416589985) (lf 8265069186607118663734) (lf 12416589985) (lf 12416589985)) (node (lf 53332690034775) (lf 1022408385884373028) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664395965) (lf 7969840204539308245024) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 56628540153895) (lf 139647037456484) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 8486466156383682871372) (lf 14564335817) (lf 14564335817)) (node (lf 8302034753247350751392) (lf 1022431477776384068) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162395) (lf 7674737338654227218470) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 7674728336952530599984) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 123156845821996) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 963883576666538062) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273252903) (lf 999920070199853148) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 819284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107603027) (lf 1117019159478976612) (lf 6107603027) (lf 6107603027)) (node (lf 909359) (lf 7674638246268285353998) (lf 909359) (lf 909359))) (node (node (lf 7748434236364146507923) (lf 12482723845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 819750795330633774) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570696) (lf 1022401787874983958) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 792716001950433302) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966595727) (lf 1008918475777507404) (lf 14966595727) (lf 14966595727)) (node (lf 97926681079912863791333380) (lf 9150620988537844842550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202833862863) (lf 1022425978204897318) (lf 140202833862863) (lf 140202833862863)) (node (lf 1040509) (lf 8560036937906308562980) (lf 1040509) (lf 1040509)))) (node (node (node (lf 172037) (lf 3440955) (lf 936849882932035640) (lf 172037)) (node (lf 12416589993) (lf 136351119769646) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132620) (lf 1035945568885194836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 6493929530858903093260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 138553095848026) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 1022408384273760268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 860241) (lf 7674539170375017906196) (lf 860241) (lf 860241))) (node (node (lf 12282175639) (lf 15033171975) (lf 12282175639) (lf 12282175639)) (node (lf 94905178115550791936065562) (lf 9298086850338686091310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 1130531059885998102) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121032793) (lf 7674566195271317061658) (lf 8121032793) (lf 8121032793))) (node (node (lf 1297089471455625232) (lf 119855827861588) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 118211393167559) (lf 981886979388637242) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690051105) (lf 1044959919931719728) (lf 53332690051105) (lf 53332690051105)) (node (lf 3514795) (lf 8191201135623248773156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3342661) (lf 972885277557686334) (lf 204817)) (node (lf 33538124898317) (lf 113262180548666) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858267791) (lf 1135043453861691476) (lf 114912858267791) (lf 114912858267791)) (node (lf 109412288176133264657432618) (lf 8117360102938608271372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 3424627) (lf 3288473615) (lf 3288473615)) (node (lf 3825623061) (lf 139654889193596) (lf 3825623061) (lf 3825623061)) (node (lf 119311441748167) (lf 1022408384407977998) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 7305703368091958116372) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 1008900883457245228) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021037) (lf 9372062977818008420398) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 1022413883174158368) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121530463204868280) (lf 6936714450018637217824) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351717) (lf 1135026961925505114) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 9372062984415078187066) (lf 5973286981) (lf 5973286981)) (node (lf 6510223393) (lf 1022439173821022268) (lf 6510223393) (lf 6510223393)) (node (lf 3326223) (lf 8117360117232259432486) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646737) (lf 3375445) (lf 8560289157077627813956) (lf 1646737)) (node (lf 103915460010125) (lf 126457528238156) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 1008926170010091610) (lf 6510223437) (lf 6510223437)) (node (lf 1024109) (lf 6493929531958414721038) (lf 1024109) (lf 1024109))) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (node (lf 65425170178103) (lf 8043699245025388494892) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526426882133) (lf 1022407285298987028) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 8560181044298291658772) (lf 7852564565) (lf 7852564565))) (node (node (lf 1270046982567772170) (lf 1035927978913873974) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12617908384) (lf 1035927976699134006) (lf 12617908384) (lf 12617908384)) (node (lf 69825498701911) (lf 124805576114212) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054572732) (lf 972865486348337184) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811084653856798556166) (lf 1144040758115811430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 9150566957436944203852) (lf 5302231115) (lf 5302231115)) (node (lf 1013430876934635680) (lf 1044959921273897028) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211553) (lf 8191291208715307974694) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 8117459201921619902512) (lf 1597573)) (node (lf 3825541157) (lf 138550008840236) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 8265123242996786741326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608413863) (lf 5903597691702104670220) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 17046683732) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1144050653250650212) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 8560117990604973473806) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981044251920580612) (lf 13690830853) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 9297978763947629002798) (lf 12416639145) (lf 12416639145)) (node (lf 9150593986187843141784) (lf 1022413882503069718) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783959) (lf 8560081966206000955414) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966513807) (lf 1144026463994478597) (lf 14966513807) (lf 14966513807)) (node (lf 918844288368394372) (lf 9372062982216054931510) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140202699612375) (lf 1022439172344627238) (lf 140202699612375) (lf 140202699612375)) (node (lf 1040481) (lf 7674638258362913259556) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1220741) (lf 3162431) (lf 8560226100085774745656) (lf 1220741)) (node (lf 3154485291) (lf 112162400469046) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 1008926169741606996) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108541313192) (lf 8559982881516640485388) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81605370723237347941498886) (lf 3539303) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 136354475212896) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 124803965501452) (lf 1761367) (lf 1761367)) (node (lf 13577299093589848621104) (lf 8117288049742616723476) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14429642899) (lf 1106020) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450858) (lf 9298122879135705120814) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224362949183415074970) (lf 1022413882771505178) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 113643491687329514818043960) (lf 6936768489915630878746) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813457) (lf 136348368306260) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 8265105217603160948794) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510338129) (lf 1022425979412856888) (lf 6510338129) (lf 6510338129)) (node (lf 3211529) (lf 999889283538468900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598057) (lf 3260743) (lf 972886377069330494) (lf 598057)) (node (lf 33538124849165) (lf 123157785346106) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 9371927891819419615318) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941675) (lf 8191201122429109239820) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (node (lf 4094107685) (lf 7527091331768779194412) (lf 4094107685) (lf 4094107685)) (node (lf 122610110881943) (lf 1022424877082640398) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 8560081965106489327636) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 1144008871808172039) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 8264979114614571089974) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103322218701) (lf 124805307678752) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007675) (lf 7231916398394055458848) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 1135030260326170720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 9371873843126332932172) (lf 7047159881) (lf 7047159881)) (node (lf 123710025179345) (lf 114355853721662) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 8117396146029278461990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7379454317793767374980) (lf 3408215) (lf 8191327260602071187536) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 13825114190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 1035947767908565082) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315693645) (lf 8560009904213916385294) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 927836086876094508) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865689) (lf 1022418280415428628) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023543) (lf 8560289130689348747284) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 927843786745823290) (lf 12550627475) (lf 12550627475)) (node (lf 97322144410151951708749891) (lf 9150548930943806783542) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364451407) (lf 1022431475628900388) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523800671) (lf 8560172043696106668064) (lf 8523800671) (lf 8523800671))) (node (node (lf 127005338443943) (lf 1144050653720461432) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893214411) (lf 9298167931624653324364) (lf 13893214411) (lf 13893214411)) (node (lf 811043) (lf 1022438074980466758) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 8560118009296671146032) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 8191201142220318539824) (lf 90119)) (node (lf 6715398561535624495238) (lf 100067101294636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 9298194953222417596492) (lf 14698537163) (lf 14698537163)) (node (lf 57731139018789) (lf 1022438075651555408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5033271307) (lf 3211609) (lf 8560289168072744091736) (lf 5033271307)) (node (lf 34637904994343) (lf 126457662455886) (lf 34637904994343) (lf 34637904994343)) (node (lf 8265082710607389065360) (lf 9372081016405773746266) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980484301) (lf 8560027918612425900046) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 3309953) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9298167914032467279916) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 1022425976996937748) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 6936714444521079078934) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868939) (lf 1035930177802911802) (lf 120409073868939) (lf 120409073868939)) (node (lf 14161600707) (lf 1008906378800791606) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 1044959919126413348) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457101795695841518534718) (lf 8560226086891635212320) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3522871) (lf 8560226095687728234544) (lf 1335435)) (node (lf 11342766245) (lf 113261375242286) (lf 11342766245) (lf 11342766245)) (node (lf 130306960662733) (lf 1117005965339426894) (lf 130306960662733) (lf 130306960662733)) (node (lf 7047274597) (lf 8559928838321111941132) (lf 7047274597) (lf 7047274597))) (node (node (lf 9887797121270329483268) (lf 3375461) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071953480082833550) (lf 136353804124246) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51132995624981) (lf 9372081032898448162936) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911023) (lf 7674728318260832927758) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1089620) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 9371783754641110941742) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 1022424877619511318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 7674692293861860409366) (lf 2039929) (lf 2039929))) (node (node (lf 122056529330318) (lf 113258623959118) (lf 122056529330318) (lf 122056529330318)) (node (lf 47834058006599) (lf 8265060181606887161914) (lf 47834058006599) (lf 47834058006599)) (node (lf 140202699579599) (lf 124806381420592) (lf 140202699579599) (lf 140202699579599)) (node (lf 1729451534465302624) (lf 7231952429390097743908) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 319495) (lf 3359043) (lf 8560172059089269456956) (lf 319495)) (node (lf 12550774955) (lf 123157516910646) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 1135030259721961556) (lf 52232104501263) (lf 52232104501263)) (node (lf 893003) (lf 7674584201973245181964) (lf 893003) (lf 893003))) (node (node (lf 11745222795) (lf 3457387) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 16912449636) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1022438071088152588) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 8117306064141126238228) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 16644104312) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 9298167915131978907694) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 1022425977399590938) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641107641) (lf 8560172040397571784730) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11208532131) (lf 1117010364258517078) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 9298140900131284402234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332555800609) (lf 1044959920468590648) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 8560172045895129923620) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3490125) (lf 1044949469739221054) (lf 1646727)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297806) (lf 1117010363385938006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859787) (lf 8560181039900245147660) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3219847) (lf 10805715087) (lf 10805715087)) (node (lf 11363716799950966112292) (lf 837764094328520748) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8191327264458147414166) (lf 1022435872199081998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 7674692292762348781588) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 12416458905) (lf 12416458905)) (node (lf 12685090993) (lf 918834386253217846) (lf 12685090993) (lf 12685090993)) (node (lf 138553297944780) (lf 1022438072430329888) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072701) (lf 8560081971703559094304) (lf 2072701) (lf 2072701))) (node (node (lf 94569275629700) (lf 136348368306276) (lf 94569275629700) (lf 94569275629700)) (node (lf 14027399365) (lf 1135019264605585484) (lf 14027399365) (lf 14027399365)) (node (lf 123709890896033) (lf 127550328954942) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 972868784883220518) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 990888681219276848) (lf 286739)) (node (lf 8486322024707295297670) (lf 11543412780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 107598678076771388835266596) (lf 1022438076188426328) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3342681) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743823) (lf 14362001492) (lf 34637770743823) (lf 34637770743823)) (node (lf 1008921229187940496) (lf 9371981940512506298464) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 909415) (lf 792711603903922190) (lf 909415) (lf 909415))) (node (node (lf 14161207443) (lf 11678048302) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685277846) (lf 9372062976718496792620) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 136903762043033) (lf 1022439171136667668) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798647) (lf 7674593214670058078230) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595739) (lf 963882479369502796) (lf 14966595739) (lf 14966595739)) (node (lf 46734412161093) (lf 1035927976699265078) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025162959) (lf 1022420480646676518) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204511707358) (lf 8560289137286418513952) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1597603) (lf 3309881) (lf 846777889176649784) (lf 1597603)) (node (lf 11879653541) (lf 123156980039726) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 981902372551442516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047258185) (lf 7231790286609372577804) (lf 7047258185) (lf 7047258185))) (node (node (lf 918813498284261508) (lf 3506533) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703017) (lf 14630551642) (lf 3288703017) (lf 3288703017)) (node (lf 51132995510293) (lf 1022401787203895308) (lf 51132995510293) (lf 51132995510293)) (node (lf 909417) (lf 8560226076996030562318) (lf 909417) (lf 909417))) (node (node (lf 84023517546404981246148614) (lf 14630821978) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 8486421103894734667822) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022438071759241238) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528440164409) (lf 8117504223624242528278) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1297089471455625232) (lf 1144027564110495822) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 927843784531230778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9371954918371161194702) (lf 1022435874480783408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260675) (lf 7231970443788607258660) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3227973) (lf 8117504244514963456060) (lf 1368199)) (node (lf 12550758563) (lf 138550679928886) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300559) (lf 138546787418196) (lf 114912858300559) (lf 114912858300559)) (node (lf 811083) (lf 7231916387398939181068) (lf 811083) (lf 811083))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1022399588314824718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 6936768486617095995412) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 17046683655) (lf 2214797333) (lf 2214797333)) (node (lf 8389107757) (lf 1144009971320258606) (lf 8389107757) (lf 8389107757)) (node (lf 53332555767885) (lf 1044959918455324698) (lf 53332555767885) (lf 53332555767885)) (node (lf 1121531563521802424) (lf 8191291202118238208026) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013854883) (lf 1008926172358901850) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 9371954898024021098554) (lf 5973286983) (lf 5973286983)) (node (lf 6510288977) (lf 1022431477239513148) (lf 6510288977) (lf 6510288977)) (node (lf 3211535) (lf 6936768496512700645414) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646725) (lf 3178833) (lf 8191291225207982391364) (lf 1646725)) (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 9371981935014948159574) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023323630321834) (lf 6493920524759159963662) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 7600977387255553949740) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1022399588717477908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 999880487445446676) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 963870384741597238) (lf 1269787) (lf 1269787)) (node (lf 103366442483872) (lf 9298086854736732602422) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690034767) (lf 1022413883442593828) (lf 53332690034767) (lf 53332690034767)) (node (lf 139104127525053) (lf 8117414157129253093408) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 30239724199971) (lf 1117019160351539302) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638077641) (lf 9371909871923351961676) (lf 15638077641) (lf 15638077641)) (node (lf 1013431976714764448) (lf 1022435875822960708) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195163) (lf 7969885243834116915238) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 8117450194722365145136) (lf 1138821)) (node (lf 3825541159) (lf 11543543852) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 8486466157483194499150) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798918) (lf 1022439175968505948) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3473755) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 15435874388) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 1135033558256894052) (lf 6107619411) (lf 6107619411)) (node (lf 8523735143) (lf 8117360104038119899150) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 8264961095818015064110) (lf 8120639543) (lf 8120639543)) (node (lf 1008925627905540248) (lf 1022405086409916438) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130775) (lf 7231916392896497319958) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111055) (lf 112159112331340) (lf 10403111055) (lf 10403111055)) (node (lf 97926681115941660810297348) (lf 9298194941127789690934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321423) (lf 1022431475763118118) (lf 15101321423) (lf 15101321423)) (node (lf 8523849825) (lf 6789194542823244169252) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 303109) (lf 3473723) (lf 990893079265787960) (lf 303109)) (node (lf 15637815465) (lf 138550143057966) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 1117010363385823316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915945) (lf 6936651388628737638412) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863553039) (lf 3424615) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 139652607492186) (lf 11879702673) (lf 11879702673)) (node (lf 102762974708232082422267924) (lf 1022413881831981068) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 860209) (lf 6493974571253223391252) (lf 860209) (lf 860209))) (node (node (lf 14429659287) (lf 15033491552) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124557991190806554) (lf 9371873826633658515502) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1022405086678351898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121032761) (lf 8191075029336124031002) (lf 8121032761) (lf 8121032761))) (node (node (lf 1297089471455625232) (lf 123154228576340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 118211393151171) (lf 1008908577555513402) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690018385) (lf 1022420481854636088) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 8560136017098110894116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3162439) (lf 990899676335603774) (lf 335889)) (node (lf 33538393350181) (lf 12482936890) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606508239) (lf 8265123247394833252438) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958125) (lf 8191147079233580695564) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 3473779) (lf 5435957263) (lf 5435957263)) (node (lf 4094058533) (lf 6715398563727063498796) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748119) (lf 1022413881966198798) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 7674638249566820237332) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 1116987274514333740) (lf 5972959257) (lf 5972959257)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 123709890977997) (lf 1130500274231050272) (lf 123709890977997) (lf 123709890977997)) (node (lf 1024123) (lf 8560027928508030550048) (lf 1024123) (lf 1024123))) (node (node (lf 6778298403) (lf 123154228609120) (lf 6778298403) (lf 6778298403)) (node (lf 7047028805) (lf 9372080998813587701818) (lf 7047028805) (lf 7047028805)) (node (lf 123710025212121) (lf 1044959920737026108) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178773) (lf 8560081975002093977638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384601) (lf 3424597) (lf 8560226107782356140102) (lf 1384601)) (node (lf 130304812884133) (lf 136353133035596) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553310987325458780586000) (lf 8486511200076538052698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893005) (lf 8559964868217642598414) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 8265060173910305767468) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1022408384810631188) (lf 66526963769431) (lf 66526963769431)) (node (lf 958565) (lf 8117504222524730900500) (lf 958565) (lf 958565))) (node (node (lf 1270064574753816586) (lf 1116992772072472630) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12349472928) (lf 1144014369366638646) (lf 12349472928) (lf 12349472928)) (node (lf 69825498701903) (lf 1022424878559035428) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139548160517701820) (lf 990879885126254624) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88859811120682653817520134) (lf 1144040758250029158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 9298140910026889052236) (lf 6107537483) (lf 6107537483)) (node (lf 827491) (lf 1044942873944719428) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 828759092620623920) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 8191246178216592326704) (lf 1138823)) (node (lf 7046766629) (lf 139649520484396) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 9298140911126400680014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266394310) (lf 6051171644292049518604) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217707533) (lf 3244383) (lf 42334217707533) (lf 42334217707533)) (node (lf 792729753094504590) (lf 119861129461846) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698569923) (lf 1144052852273938532) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 7674692289463813898254) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 13691297868) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416639129) (lf 9371765740242601426990) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454455960) (lf 792716006044074006) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783927) (lf 6936804516513626652694) (lf 17114783927) (lf 17114783927))) (node (node (lf 87971266216078) (lf 1144026463994478599) (lf 87971266216078) (lf 87971266216078)) (node (lf 109964384813188) (lf 9372080996614564446262) (lf 109964384813188) (lf 109964384813188)) (node (lf 14967070935) (lf 1044959919260631078) (lf 14967070935) (lf 14967070935)) (node (lf 1024121) (lf 8117360116132747804708) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1351813) (lf 3244351) (lf 8191327247407931654200) (lf 1351813)) (node (lf 3959791659) (lf 113261912113206) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 119853479051348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117020816129196200) (lf 6493974566855176880140) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 96216999387275) (lf 3309929) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (node (lf 52232775721043) (lf 1022424876948422668) (lf 52232775721043) (lf 52232775721043)) (node (lf 958547) (lf 8560009907512451268628) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 15435874309) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126003273486450842) (lf 9371909855430677545006) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956382669815962) (lf 1022418280818081818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 7305703371390492999706) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1843361) (lf 138547525812308) (lf 1843361) (lf 1843361)) (node (lf 7896134315035445444742) (lf 963872581550260282) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332689952801) (lf 1022431476971077688) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 1044925280483262500) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 990900775847247934) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 12483067962) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439662223) (lf 1008923970986836054) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958115) (lf 936825693676224524) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 4094107669) (lf 819749695819005996) (lf 4094107669) (lf 4094107669)) (node (lf 119311441649815) (lf 1022425976594284558) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 828743699457835028) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 918829990421299246) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 837769592960401462) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135030266232520908) (lf 1022424878290599968) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072827) (lf 7305703374689027883040) (lf 2072827) (lf 2072827))) (node (node (lf 95119098552483) (lf 1135030260460388448) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512069) (lf 963882476215369804) (lf 13490512069) (lf 13490512069)) (node (lf 123710025179297) (lf 124808529051710) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 8560118003799113007142) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3424599) (lf 8191345275000580702288) (lf 1138699)) (node (lf 8707709976289488486540) (lf 117661569302606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573265) (lf 1144034160576069722) (lf 123709085573265) (lf 123709085573265)) (node (lf 7315693613) (lf 6936714440123032567822) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 9371873825534146887724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 1022420479438716948) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 6493947550754970746902) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111123) (lf 102263507550266) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 9298122883533751631926) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 1022435873675477028) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523800639) (lf 8560181050895361425440) (lf 8523800639) (lf 8523800639))) (node (node (lf 100617059360931) (lf 1144050653854679160) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980291) (lf 9371954907919625748556) (lf 13758980291) (lf 13758980291)) (node (lf 1892579) (lf 1022439174492110918) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 7231970450385677025328) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3375405) (lf 8560136023695180660784) (lf 155659)) (node (lf 8486285992611741450374) (lf 102266124582956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 9371981929517390020684) (lf 13893197963) (lf 13893197963)) (node (lf 107598678076773038304280644) (lf 1022439175163199568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812062219) (lf 3227993) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 136353267253326) (lf 26941189316623) (lf 26941189316623)) (node (lf 941365585509941392) (lf 1035951066443448416) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980484269) (lf 8117315068041846112270) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 11543814188) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 9371954890327439704108) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930391) (lf 1022431474555158548) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 8191093041535610290198) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983751221386) (lf 1135009369605242938) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 8486511180285328752694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 1022413883576811558) (lf 123710025195727) (lf 123710025195727)) (node (lf 1148555360443678942) (lf 8117540257918819696672) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597579) (lf 3178809) (lf 8191345257408394657840) (lf 1597579)) (node (lf 11879653543) (lf 11677630510) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 9298194954321929224270) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500755045) (lf 5903624713299868942348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835723) (lf 3391845) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 138552827412566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076869) (lf 1022395190134030348) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718415) (lf 8560172033800502018062) (lf 17114718415) (lf 17114718415))) (node (node (lf 47832447000599) (lf 688135) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 918829987132964910) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 1022425977131155478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147481) (lf 936831191234363414) (lf 8121147481) (lf 8121147481))) (node (node (lf 122056126677134) (lf 1035941172919189582) (lf 122056126677134) (lf 122056126677134)) (node (lf 47834057990211) (lf 918836585276473402) (lf 47834057990211) (lf 47834057990211)) (node (lf 14967038159) (lf 1022424879364341808) (lf 14967038159) (lf 14967038159)) (node (lf 3162371) (lf 8117396144929766834212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3490115) (lf 7674737350748855124028) (lf 581639)) (node (lf 11745452195) (lf 12214632502) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644900102929465414) (lf 1144037459110920276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892971) (lf 6936723446222775697420) (lf 892971) (lf 892971))) (node (node (lf 13892706443) (lf 3506539) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 17046683748) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1022439170599796748) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 8191093040436098662420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 16912523388) (lf 2214797335) (lf 2214797335)) (node (lf 4094124077) (lf 9371954891426951331886) (lf 4094124077) (lf 4094124077)) (node (lf 51133398294605) (lf 1022431474957811738) (lf 51133398294605) (lf 51133398294605)) (node (lf 136904835801273) (lf 8191246166121964421146) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1008908577824047162) (lf 1646665) (lf 1646665)) (node (lf 6510321745) (lf 124807186726972) (lf 6510321745) (lf 6510321745)) (node (lf 3244301) (lf 8117504231320823922724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3408207) (lf 990910671452045374) (lf 1187973)) (node (lf 97318390292621) (lf 113263388508236) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125265038) (lf 1144031961552814166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859755) (lf 8117504218126684389388) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3375485) (lf 11879456911) (lf 11879456911)) (node (lf 11363716799950966112276) (lf 7896044227642150830124) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798002144061571222) (lf 1022438071222370318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 8117414150532183326740) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 1144009971924451374) (lf 14563942553) (lf 14563942553)) (node (lf 12685090977) (lf 8486421108292781178934) (lf 12685090977) (lf 12685090977)) (node (lf 138553499295948) (lf 1022439171941974048) (lf 138553499295948) (lf 138553499295948)) (node (lf 8389369917) (lf 8117396142730743578656) (lf 8389369917) (lf 8389369917))) (node (node (lf 1368103) (lf 138547391594596) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1144026463994544204) (lf 14564270277) (lf 14564270277)) (node (lf 123709622460577) (lf 127558583386174) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 990883183661137958) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3440943) (lf 1044931877553029168) (lf 548883)) (node (lf 1384489) (lf 117659287601196) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 8043744299713359953998) (lf 44535388921869) (lf 44535388921869)) (node (lf 65428391796839) (lf 1022439175700070488) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 14630469716) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 1040495) (lf 7231916388498450808846) (lf 1040495) (lf 1040495))) (node (node (lf 12013756563) (lf 12214902838) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685179542) (lf 9372080991117006307372) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136904298930377) (lf 1044959918052671508) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 8117315072439892623382) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764239) (lf 981896877879017548) (lf 10805764239) (lf 10805764239)) (node (lf 55531042086981) (lf 1116992771199893558) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862871) (lf 124805710331942) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 6936723459416915230756) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8117414170323392626744) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 11677761582) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 1008923970718318676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047258153) (lf 7674512144379207122956) (lf 7047258153) (lf 7047258153))) (node (node (lf 918828891447050372) (lf 3539301) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288702993) (lf 126458467762266) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 1022405085738827788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449944145) (lf 6493929535256949604372) (lf 7449944145) (lf 7449944145))) (node (node (lf 10256777044238889312262) (lf 14630838362) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665770) (lf 9298077843139431333934) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350227) (lf 1022439171270885398) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121131113) (lf 8560226081394077073430) (lf 8121131113) (lf 8121131113))) (node (node (lf 158336117121048) (lf 117656670355540) (lf 158336117121048) (lf 158336117121048)) (node (lf 98531217821732469624815622) (lf 9298086856935755857978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 1022438073504071728) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 7674692301558441803812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3260741) (lf 8191291220809935880252) (lf 1630343)) (node (lf 12550758539) (lf 139650191573046) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945543) (lf 1117019159478976596) (lf 122609573945543) (lf 122609573945543)) (node (lf 811051) (lf 7305703363693911605260) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 3359091) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 1022405085873045518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 792714902438805524) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 17046757502) (lf 3825410069) (lf 3825410069)) (node (lf 12685107373) (lf 9298194936729743179822) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057749) (lf 1022407286104293408) (lf 68725987057749) (lf 68725987057749)) (node (lf 9187586568371679461560) (lf 8560226083593100328986) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013887651) (lf 1035947769988956250) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 1035930175722520634) (lf 7047028807) (lf 7047028807)) (node (lf 53332287299617) (lf 1022435875286089788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 792724798043455526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3244369) (lf 8560226106682844512324) (lf 1253521)) (node (lf 130304007577765) (lf 123158993305676) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 9372062999808240975958) (lf 5436465229) (lf 5436465229)) (node (lf 1941613) (lf 7674512145478718750734) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 918828887621337132) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1022401787740766228) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 1044916484390240276) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 100064484425782) (lf 50031738707987) (lf 50031738707987)) (node (lf 12617973936) (lf 9371873831031705026614) (lf 12617973936) (lf 12617973936)) (node (lf 69825498701915) (lf 1022418281489170468) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054703836) (lf 882793492458749984) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 56628540203047) (lf 1135033558861054054) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 8265123241897275113548) (lf 15638143177) (lf 15638143177)) (node (lf 1013431976714698912) (lf 1022438074846249028) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277083) (lf 8560181054193896308774) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 8560172052492199690288) (lf 1204357)) (node (lf 7046766631) (lf 126455380754476) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 9298122896727891165262) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798886) (lf 1044959922884509788) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3490139) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 16643981396) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698602707) (lf 1144040757645852772) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 8560081961807954444302) (lf 7449927759) (lf 7449927759))) (node (node (lf 5704425491) (lf 12482723847) (lf 5704425491) (lf 5704425491)) (node (lf 8120639529) (lf 8486322024702932336686) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867454570648) (lf 1022407285433204758) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130743) (lf 7674638250666331865110) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966546583) (lf 1035940073407561804) (lf 14966546583) (lf 14966546583)) (node (lf 97926681115943860034904068) (lf 9371981917422762115126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114603743) (lf 1022435873809694758) (lf 17114603743) (lf 17114603743)) (node (lf 1040505) (lf 6936768495413189017636) (lf 1040505) (lf 1040505)))) (node (node (node (lf 565253) (lf 3506491) (lf 999900278654746680) (lf 565253)) (node (lf 15637881001) (lf 139649654702126) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 1135024762163740756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355080093896) (lf 8559964867118130970636) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9961448974183116652550) (lf 3457383) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686313) (lf 15033204832) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726246480931749908) (lf 1022418279878557708) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7047094321) (lf 6936696429023057936404) (lf 7047094321) (lf 7047094321))) (node (node (lf 118209782161559) (lf 1089636) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916399648923) (lf 1144009971320127534) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 1022407285701640218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8120901689) (lf 8560009910810986151962) (lf 8120901689) (lf 8120901689))) (node (node (lf 1319065) (lf 123154362794068) (lf 1319065) (lf 1319065)) (node (lf 127007486173379) (lf 102261292957754) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510338137) (lf 124806918291512) (lf 6510338137) (lf 6510338137)) (node (lf 3383707) (lf 936838887815757860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3211591) (lf 1044942872669356094) (lf 598033)) (node (lf 26941055082509) (lf 117660227125306) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 981902373222563926) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941731) (lf 8560081960708442816524) (lf 1941731) (lf 1941731))) (node (node (lf 2214731789) (lf 3506547) (lf 2214731789) (lf 2214731789)) (node (lf 4094058517) (lf 7527055302971760164908) (lf 4094058517) (lf 4094058517)) (node (lf 122610110881991) (lf 1022418280012775438) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 8117360107336654782484) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198956) (lf 7527109351664846848054) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218715) (lf 1022418281220735008) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040507) (lf 6494001599448057430048) (lf 1040507) (lf 1040507))) (node (node (lf 6778331173) (lf 123154362826848) (lf 6778331173) (lf 6778331173)) (node (lf 5973352521) (lf 8265069198701746569292) (lf 5973352521) (lf 5973352521)) (node (lf 123710025212113) (lf 124807723647038) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195157) (lf 6936804525309719674918) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646745) (lf 3473749) (lf 8560289158177139441734) (lf 1646745)) (node (lf 6936768500368374268044) (lf 138552156323916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 9298167939321234718810) (lf 123709085573325) (lf 123709085573325)) (node (lf 892973) (lf 6493974567954688507918) (lf 892973) (lf 892973))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 8486421102795223040044) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 1022413882368851988) (lf 66526963769429) (lf 66526963769429)) (node (lf 958549) (lf 8191291198819703324692) (lf 958549) (lf 958549))) (node (node (lf 1270064576834265106) (lf 1135007170581987382) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 103366442483872) (lf 8265105215404137693238) (lf 103366442483872) (lf 103366442483872)) (node (lf 52232909938767) (lf 882795695173042212) (lf 52232909938767) (lf 52232909938767)) (node (lf 9335178535360133824700) (lf 7305793446681575456800) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553286) (lf 1135043454465704056) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107553867) (lf 1008918473428697164) (lf 6107553867) (lf 6107553867)) (node (lf 843875) (lf 1022431477910601798) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 7674674293757002055728) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 8560181059691454447664) (lf 1204359)) (node (lf 3825606697) (lf 100067235512366) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 1008919572940324942) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 6493893502061884063756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071953480082866342) (lf 123159664394326) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569875) (lf 9298276032309361573990) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 8560136005003482988558) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572884127876) (lf 13690830855) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622839) (lf 7527109347266800336942) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1022418280549646358) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 7674674279463350894614) (lf 16577781975) (lf 16577781975))) (node (node (lf 999887088542466190) (lf 113258623828046) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 112163408068740) (lf 7600977394952135344186) (lf 112163408068740) (lf 112163408068740)) (node (lf 140202699612367) (lf 1022418282294476848) (lf 140202699612367) (lf 140202699612367)) (node (lf 8389599329) (lf 8191147092427720228900) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1613957) (lf 3309887) (lf 8560289150480558047288) (lf 1613957)) (node (lf 3959808043) (lf 12214501430) (lf 3959808043) (lf 3959808043)) (node (lf 61029271347279) (lf 1117012562409111636) (lf 61029271347279) (lf 61029271347279)) (node (lf 1117020816129196200) (lf 7674566187574735667212) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11745239183) (lf 3359083) (lf 11745239183) (lf 11745239183)) (node (lf 450611) (lf 139653010145376) (lf 450611) (lf 450611)) (node (lf 48934106587207) (lf 1022425976460066828) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 6936714443421567451156) (lf 974931) (lf 974931))) (node (node (lf 14429905047) (lf 15436128358) (lf 14429905047) (lf 14429905047)) (node (lf 1126003273486385306) (lf 9298140893534214635566) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1810525) (lf 1022420479841370138) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 7674638252865355120666) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813457) (lf 139646903238740) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 9298122885732774887482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510338081) (lf 1022435875017654328) (lf 6510338081) (lf 6510338081)) (node (lf 3260681) (lf 7674728330355460833316) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3342663) (lf 1044943972181000254) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 9298167937122211463254) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056431) (lf 990868890009976844) (lf 2056431) (lf 2056431))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 3825508373) (lf 9371765739143089799212) (lf 3825508373) (lf 3825508373)) (node (lf 135804250415255) (lf 936826794463068174) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 8117396136133673811988) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 981880385204600878) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 9150422830154240180278) (lf 69823216672815) (lf 69823216672815)) (node (lf 123160135155916) (lf 1022425977802244128) (lf 123160135155916) (lf 123160135155916)) (node (lf 2089211) (lf 7674638256163890004000) (lf 2089211) (lf 2089211))) (node (node (lf 774711505958748292) (lf 1144037459715145824) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027399367) (lf 981896874993287244) (lf 14027399367) (lf 14027399367)) (node (lf 123710025113761) (lf 124809065988158) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 846767993571999782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006739467) (lf 3473751) (lf 8560280156475442823248) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 119860592590926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 9298194960918998990938) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389501005) (lf 7674584203072756809742) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 1144008871808499756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048106303450790821912) (lf 81370504740884) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 8559982887014198624278) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 963872583764852794) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 9371909859828724056118) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756520526) (lf 990882084619517988) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 8523735103) (lf 7969930276531855818784) (lf 8523735103) (lf 8523735103))) (node (node (lf 127005338427555) (lf 1144052852743716988) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698520779) (lf 1035940071327170636) (lf 14698520779) (lf 14698520779)) (node (lf 1859779) (lf 1044959921408114758) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 7305757426680649449520) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p31609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229440a860905ca188c189874aa3671bb433c85f50eaa229440a88e70c1a0ba42568768904320cc46f882105fd46c640c880b919a202a8d7c3f7211d46b61d48dfca12f08fc84b51ab892a15e4293486b919a21aa8c3c4ab230d46a616886e2a34f1d6c11f8359065d469617288ab9156233440c51a384be468645488df1011467e4088834a18b4314363519d83b235c28cdc2111b390d0e14b8342a2f701748bd80a4a3330c7c1855197863e0dd28cac7150a0e1d228c9c31f0e2e1d2a45ac8b511be21a28c8c8cd1155463e34a86148f7b236c3de805c8fef1fdc0d9518d9152237c476518b82b601ea8b8c1550ba20f4c0d991710a011f7e47187dea2cf144403d416582ca459a468c8eb11a21b1a8c4c1ad183b30743f15187a2fe046c8c2c8850faf23943eb4887910e236c622518386922ba28c0c34915d545fe1e98502a2fb017404f917ba2d61eea622c7f5036931062a28c40987730ec2a98bee9883152c2a48be0983303ec0954c11982215ac2b6856f183130466088c230aee3182608c5790af63042607cc1b0afa31522b9c5730aea303a5facbf518822fec2a38c44988315042a18be497eb31dc5fa854d188143b60d587c5a1da1f128bcc8df104145de37a88d391be234c363517591b6221a8b9c7f10f97238c3e55171910e307646d87f4982f307460b8c58983b15e42be8c1ca2df22dc41a516d86b22e7243fc70b099621fc30a516b91ca1f128b4c16722cf03c403d4b1b86b60d7458d4c5787d61d224f5c56f18ad275e2bc857b182527564ea89d700f527a64f489eb00f54596074807aa2c705a403d4c178af6305a866c75f219920e641c8843113145863af87190d421e228a2d1450f1121f646f887c91831a4423786531182111a8afc0f500f545764218838a2b7208c45bc8cd116d45662cb878ca217194c8858834a20f1d6c1ad9106a2af42d44735155892a15ac292514d8ec64532887c5f7221d454e33286dd0a7545461d48614a29f0664153514d86761b443b8514b8ec60b1c1a1514987f610b2893c3e900f5422e3b190890682422c16682cf224d1fae47187eaa28f1fdc3dfc7bf00b942263b1866b049a093c84448c1918223ac433482d913e20b28a2c6d70675450e1a88896918b231432948978ec61dd43b9865b112d44962ab87730d9e14d2474c7630dc20b3416791250a791ec63d888e8a2830b1c88b513f8ec6092419f513d81921192447c8f7111d42be3b18185081642bc3b1824f030a0d0289dc3bb210d44e63b182c7067544de154836c8a2f1d8c163833c8a27144c03b8516a26b1d8c1a151338ec61e2a898c76303064472897c723027e0c42275c1bd0349139627586d509c944b62038403005d18662fb8618a25717f435183bb0e3e18823c3c71b0f0d22fe2fe8601040d1ede3db88bf0ca544a62c885f0912f1b4419d47b38f66225a448c8eb1121449e2059125881200ba891c40107fa00ba244c4891121448688a88faa23f17fc300802ea23b125c2ce853c90c7233443150a38ab6428a88dc4930a8e149288cc0c904920a8a88bc723027e0c32409c6e109d91ed63da8812901f203c88ac8df1169444e11f8290a22308ec1558290a127424c329510f8752186243fc8b7119a21fa886c653112a442e46688c4a213198c32f833aa20f0b141975105847e0b1419a51038922132a880c88f11ee218287fc6b90d6640aa87ec88f11ee239a408c8cd102143ee40888cd11f943e610286a5041143de02682050d4a435287ac31900ba20ac3dfc8c90f7d43ce1be83bea1e300f411281c503c102ae01c8271015543be3eb90ed91ca1fca0bcc4970a6d05de0bc800702ed43ae06b81aa820b041c08286e2823b00ec165811c824700ec09150878e42421a299c4d109b21b8a250c1110a661282874c03b02c201ea1c1c04f07060fec1de4f779eee3df41e48f7a9eef0f3c1ea8f76a1cf0f741ef842ca1cb1a8c1fd866ca1c70134114807aa1c3040c0b0811ca1bf090434483ff0cd9437602783e300f53e1635a86b91f09436e13986c2a1b3040c08e50d78d8602b434482788d8700e405546c18d8a1b0c36086530c2e230447588b28ff723943fd50d3809a434a86ac225009a071410450d38412006403d4005809a089c105400180160014000805d07561ee442ac8e310a943463af87112199433e23f807aa19b1aa43c450cb864a0c9c03d50c9863e0dc2863c3ed00f520be863876911ce1edc41788cf065e193c36350c78c86191c363832f218b234c46f8832a187060c85650c18202048284ec7610b0e427285fc06f0a2942f643286530f66231a85dc49109e2132a85cc6ab08d142de0be8181005d42d647b882ea16706e407b44898f6223e2241c48300e61222858c13f034d42be370853c893f127c29e50ad8ec609141a7833ea12b17d437a867d212942ae3b183510ee2196c19d50a98fc6236c3e750a78e461b8a852c76107fe14ea851c6850ee942861f38748a13f1d8424b8599213b101429a509b8ec2125c2cc84050a79426647c883191d620c284bc2c1065d42560ec860c90db1f2c471886ca12723ac460478d8ebe1e32848c2c50665423e3ac84930a921492846c37d07ba0e7247ac8f711e9422e29d86e10681422629d849f893a127c01750878bfa1a9410186208c7315c41f983a9088d18de31b80790c71) (ReplayFast.packedGroup 6 0x496e127833ea4b3188c30f5147a28e06aa92bc07900ea1472198c2c5066149561729253903a1b1a928c2290415493e32a865b0ebd493636486d122121e22925c073073509d613a866ca493091419d5247811a1b0a8dac3ff236949161dd845ea4871c64920c6a10f1d48fe37b88d2a47b210c437523ba322181a91cc6230e9148de01282d0a46b03a415152338cf613c437984910a9a48c61c784af083648be4318876a45b1b9c24a84f3243d48ae2ad9204a453143c3198748817b092c05e82a2a44f08ac1025225839a0812911c39110a60172910c3e107c61d2290fc38f2249487637c917b24370fbc3a6521988fa17c290bc2370c754856265887d1125484e124833aa423076447150918c4e421633d9090a07f1cdc399903ea07b421481e51258a8e4494268520f91f22244268520da1fa1da2905c6810ed1482609687df0f5d481e03a850d0c761d42902c6850edd480e23b83fb08bd4806388878ea3ff0ad4159807a918f150c1fa88c6a3fb1aa43c351fb8d521e328fcc6a90f1d47de30391f5895e47ce43c88aca3e30d1489f51ef8d0a15643b7463988da18e28f6c71b219947ae20285570a6946661fb9199211d47a64358894a3cf1a143b851e58d4e1e1a842c7352109478e3428774a3c320c446a51b58aaa14d28d5c6a70b261e3a8ccc89510d611228c7c2d3096545ee37c874aa2ab124c8a8c3f70a49451615c82b700f54496257911b90ea224a888c585220b125c29a50d7846a18ea84bc6f321230e3c3034c19847e0cd2482c2350c7d23de38888eb8d4e1e3a434c86910fa132a230c66108c123961be83c089a30fd426848e38dea46d246fc03122f523061f988c0905f1d54417487f8bee21fa24fc761093d236e01c90d691b31c2c8a848d78ec244923afc75f228918e634b863886871d8c1a148d58eb6425a467c043183123362fb918e82cb08cc0b248cb858e4662464c7572355231e3ac9154918b1a4c88848b186b24412268c7592235128626884a08c0f17d430346158bee18520edc03503b50e4e01b8392872300dc1c84395806e0e52051c0310145027e018809e814300c405040a580620292096c043025904ae021812a825f010c0974129808604a205bc041016d02ee02080ba8173010405c41f3808a07ca0fac04503e907c602281f0872f00dc1cb41f7808a07da08dc0330235229e3ad9090875b011c1d643af808e0eba1d5c04707550ec602383b08c2f17dc30b48a391d6229a3fcc8f70ff11eee47b87ba838723dc0e1485b91ee22c23d6c8c90f59213e464884e9007232440147d191921f4242cc8c910b51eae46d87aa909b236c426480191b620023f1c8db0fc51f6646d87d89087236c42c48259086209240ec84310392036421880c86f7228c1bd48819146220243cc8a310f121964518864917b233446248a9919a232a40bc8df102d21d646f88749143237c454484190822282429c84110a52236420888c90e32104438485f9082217a44fc89f117920fe44f883e900b227c40247fd913e1ff2461c89f12091ea647287a89097239442547ed91ca1fb23d3c8e30f4d226e471889a9077238c41d46c791b21b1a423c8d70d8d211646a86c68ff3233c3634653918e194a3e0c8c30ca50dee423837a8f7721141bd41c38ff2070a02ec7c100b91ee63dd805c8f5f1ee402e40138f5e004a3d6c7ad00251eae3d580128f531ea400951df871e19ec379841d013609fc0e9860c865f1d6c19743358eb60cd2198c75b06610cce3ad83328ed31d543b447858eae1e12294c7590a5114b63ac852c8a4b1d6429245278eb2149a295c7590a5518262fa86088c1717d4305460d8bea18328e5c5ff23951e1e3af8786a1ef089487b50f9809a43e2055c0ed015543ce02790f2a2331aac88c50a38eba428a88ec761223905e63b08178a1c300ec87050d9807643628eec08b21b508160268204840f01341034209809a0822106c04d04190f0602783c0878b013c1e243bf809e0efa1dec04f07790f0e02783c28f171d7c3c547898ebe1e223c7c75f0f1d082e026820a8a731d8429c45378ec214da29ec7610a7914d63b085348a771d8429d47738eba1dca057c039015d02b601c80ac83a318040e843878bfe0e1a090c03b0241032e02480ca8c4317f431050c1807643020a0c04b028102c601c80b0823f00ec08f461f8bfa187a30ec5fd0c39077e01e81de83cb00f40f241e1807a07820f1c03d03c50e6e01f839a873f00fc1cf439d807e0e721d0c03f07410cee3b1833a867b1d8c19e433f8ec60cfa1a0c76306811dde3ae87768eeb1d743ba47718eba1dc23b7c75d0edd32163aa8c84a2a71d848a948bf809a22fa846c03f2119476e28c85f08f4f1e9c00951d9878217fc1c286e2a3af1b8c0898098a3ab199c127824d0dc6474e24c849b005d02663338098a30f054401b91868133199404c911ea3a31b3436987488543012402682a0a39f19f40ec825ea38f0b1c8974c858eb21d5c64247538c02199c0f0827a86470c8c8e347518ea21b243a951cda2ce17ca8e5c3e107ce0e1a8b3c50f22cd46fe8df8a76a393143427251c7864201ea8e2c50f0be614c42f851c38be606342f451c18096013418851bf9532151c55951b98bee1a6438691b8a37b1c5c8cc51bb837a0dd28dcc1ef0c2d43d60a790f4a36f203c14851b58bea)) (q (ReplayFast.packedGroup 6 0x4d0a9aec3ff0a694d6e38b830c91b317dc46c5353a6a64d2e1758a35269628dc3ce8a3326b3165c93453578d66111a9aac2bf0e1e1fe29a9ca2d0f4228d49a5924d146d4d4638d878a91d314f420588e8a6971e6c51682eb0f2628d2993c49709c549161dd871f09c531163de8c44a433060c19e50e586a244e2850c5fd21c928be1ff911c919b4c9c304460b8b0a46d229bc5490a8228b41758a3489cb169c09f84e485d70bac37c8a330a6e28849268797146d14de466860b0eea14dc34383471405182e17582c10eb628bc51388cd2146288c1c7867b0df228cc9a585f5265e155c51584930ff22294994453785d60b045178a27119a428c511838f0df228cc9a585f50d9e4cbc3ba8687140608f40ec862b0a6e229430548cd85d628bc2fa86f91466289c367932f068a1dac9a5835506a248645018a210cfa08f40ec8537114a18ac30445378eb64cbc85a87f90666124c248816d145628a42c2853685d70bac519934b2456288c997867521421dc43b98a2f0caa196429f85570c56289c515838f09260fd430388a5115a223c42d886510f2149420d84af0ad211ac23784f3144a28a422f91e5248a0e8c51b88cd146142869158a230cea0bac519932f068a42843438a03145e18ac1a88a21047a0b040ec8609115e203440e825f05ca0aa49a7c31323754d360ec8845232218229a5c6ff14621c0437e8a29146e4d262c79242a4ff22f442250a1a456288c3b7855714560fd451384930eb214fc1758a33265e428444a85250ad21e5c51b9243146217dc37f884524330d441608a20a14348ac511876f0aae28ac1fa875905d642845188a330f2e28dc3509158a14319d42fb868d117a0d54501823d06a22882175d22b1446289c175838f145d0bae9158a230cea48ac51182eb0aae28ac513853f2692428451751258e2e49fa0ddc1bb24314286249932f0c0e188c3128a310e261d2427785070baa44948508a28a6930fd4249932f114a22b4447886510f2149420d84af0ad211ac2779347837a17c29a2d19111294d0e303841b2677219445650a1a48615e451b44b587420fa485042eba4561dbc3b986550cde1a1c1a28a27144628bc1c785f514064cbc0ec860d114a22b4457919110f2207499d82eb09de143c28383a11452124425784b50a8e28ac9a08a370e0e4d0c3ab88450e960afc18f8a1ea6871d1c99f8d771f4a0b4e16987f8a68316243c7533f84620792175c74905d64cf61f483a0a6774cbc37d87110e2a1c5c51b8a29143e1d5c2489339857e1fe2175c7490e9a0c4c11b82eb03ca3f0c2548fc0a66f21ac2235335824a0bfa999c3a910fd4cc611e832ea65f1bdc513532d847a280a8a4c47722914cae1c48434a65318ac303532791462372992c1630a29489631a92250c410436241848d01d211a2085c10b021a1cf63a1873d0dc504c6014802302624ada991c28f03e14c860a0931f821a042c371527987f61aac93c47d38756217c3e9531d8d4a0a7a98dc6550cc210c2932c63b24ca190221bc4370cb210ba3eec3c906f2046c3ee8390a633057c08f53178c2607ca98ac7df02514c4e01880db0f5d4c4632d866b08654c3e0148025030e15641ab530d87da1232974c3ef25d1119e42f87e888c3118423348538722214c3e4530b81ea1232984c42709194c1e077848aa60b04a400681f0a60719543308432a4f31a2493c47dd90a61f72980c1670a354bfe3128c68a5fb01e4038848aa5f718941c952f9879e1ef297bc71d0f15204e391813f102644ba187c7210d4a080c30f4309861e1b5c18452f582a203ec263812c821f043c0458337030d4bce45b8844a5e30aa41ba52ef821e1b8a976c0fb02354bae0e481e0a5d31d1c31f52e78c3618ea183c4bb0a290c0e18383030dc54b9607e811a89c3113c27083bca5c7022c0564105820a0482970c11b0faa1f7c46752df986a1e5c61c52dd85ea07040fa52db80fe02e405092d9a2d61f3296bc06f090d02ee03f80baa5ab1d1c1ba52d386fa0e72968c22d03c14b3e11781dea59b1c5c1855127807e449a965c49709cd4b2686288d499071d643ab8c82a58f084c1088f9aa58b034c0688f5ea587021c05c52c181be035473b52bf806600dc01a8ec2a57b0f5c70452bb9bf2365c3098e10a57321043f452b7a3a6139a472c3dd11c909b613681dea56b343c1708d8493d7319c4f58c5ca5671d8c16390a6a563058c09152af8492452a956c0eb01614aae07180b0a5531a743c252a7857e4972952c21d0f7d4a8e1a88516a4c31bbc93052a18492433436b9134a4171bbc905529f858e4a3c948529d867a0cfc36b86630f114a6e33d9272a5330fd420e52978df21d2294ac68706a61dc2949c20306214a4638e8788a51f198c89a528d8b9a106a91cc4ef24714a2e343928986aa1dc2943c6a30e3e0eec30e528583b21bd4304528386922352927c34f249149361a8924d249e1dc2940c71d219949fe18f86f90e9949f61648206a4f709041515279848219b293bc1d905c949d62498526a4e70e3c30652718f621da2937c3370dc544263c5878d0dae4422936c47707f649163519244a4d71934292525f8de21a0492f52698e221e2a933c089005d49963898620a4c709141b8837306760c9c8a286d12451498633f8768a2b71c340f791b922b60bf292fc34d0ed149762fb870d11a5) (ReplayFast.packedGroup 6 0x484a08fc5ff00ee0e72083c15f023e4364083853aa94703aca4fc08b0d8515460de8551291f523c2a08545153115460de8551155606f429f949f29420ffca4c86d52922528aa52c31f0619528e0de8793157d5286548855314dd527e0de8abca93b1a243618436a9371b543678748a92b0ea4312887e8aa314fc2a8854f0a9a2acc53b83ff292a1b54a4cc53b031a14d2a4bc3a90c4e21faa4ac54f2922524e3cd8ad2a20b167488254918b461e2a2a8c53f151e2a642a88a6907fe524c2d19490a92714d436a878b29231e5454d548f957a152454852ed828a4bb2a46c7bf111214021c1c46111ca51a41c186a308c9522e03c80750a2952268b59462a87f148454e52ef877a50fc1e0411182224bbaa43c07f019e0282008c01103b551861bc9460a90b07040f85483803e005c0b183eb00f550e61f0807a810f021ca1c54498062037c0a394488f8b1f1405053ff81de4ffaa40c08128c931062f181670a390a061f78c4084ef09dc32d8280a8ff04b4a3ec467075d51ee8548128a78312ac1bc92f527820e52620c167188151e62988560a8ef008c361547582d21d1c194547387d20e72a38c3e3078151be21580aca8db05a43a383ef0a3151ae07580aca8d30df41ee839aa8cf0f9c28a546581b6104c050546381020282a30c3cb0755517e0a391890255517611b807a905b20b43f3545b80fe516606780b8a8af022407180aca8ab08c486e54538d4e1e32a28c3eb0bce146a97cc04725f1513e00b801f00f5007600a801d00f551361e5843b08e9512e03780730a3951260219146a88f0fac07984848c3323444598618a88b001c0505223808e0de49115443846e18f2a20c47d22cd50fe351861e811f0534972408d811a023c336543d87d6057426d8514a877110405c536f851e02da112c22526dd50e621e80b8a81b00cca06543786f2184c1d651e581c61b0a620c03901d601ea226c44d08b219b261dc3c906f20eac1c8884b10ad16962d291e497eb0e041cf4bdf98822fd461d854f0aa22f7a620cc4117e946fe8df94372872154c5365439951e50de2a4854b14d150d607e84ad0fb9098e263812a84bb09743238262a86720140fa5431828e03fc8c48128a85f03f40a884a9230b046c8c284fca85b058c08f445d88ba0ef285fc073217d4b860a280fb25c150ae06e8c44a8531094243429781260a5c06550c781ea431aa13c087016d4a2634386cd251150962638d30a8471824451c8a3116550861868208a83f035c052541d8122447aa0dd393156d35266a485cf1a8d50662e78dbea82f50046b78db505c233eaa0ac0d119c1504e2559398a82333c40a88d62989318a462453fd828a03ec0944c4f8da61b7c0c78310980717f43158c4f071e189460153f9a7f237cc1e88e08a3374ff48cd8d84a81f05540a68d08a81b1efc3ed811aa81700f401c827ea813020404f54078c024b42a02c1630a39500e07080d319c14bfe2fe92ff18c95006a008cfd05b633caa00c2dd05be35c29ffc42701594ff610e82171ad54fee01b80351ae94fe61ec83d51bd54fde06b80df19814fd6539862714e14fce215839ea7e330c461a53ef9c12173c70853ed808a010466953eb8112032a9f4d3e91b66084c6ce53e98442085c6c353ab87c24eaa2dec5b91ac6359c2da8d608b7316f470085b91c0d16f62e785bd1c1d4f9e68485cf1a0d4f961f0851ca7c71f9409553e19a0a131c67653df81fa461a9eec8bd106a0cca9cfc5fd273d4f6e2558d0ca7b317943b753d79a0212ac6eb53d582be048a627c5fd1897312c3128c4ea7a7040c090539fa73e4f46314862b15811f163e281aca79f18049c553cd8c5218ac64353cba16a20529e4cdbd1b72104c65b53c79a7a34dc16f8ceea78b18146ae53c3828e04aa9e0c84f0fc94efe02380431a4d30ce2e88d68986317f4619862718614ef636986dd0bfa17fc27484e7089e0efa9ddd3bb0e661cd46df53bb9b8a1cdc70853b9818211929d1d3ad1aca4e8c6b153ada75a173c2e48e0ca75b38142e28e00a7534ea49d653b78c0208c40f051f78cf60e3c8fb53b3a76635729dacd5d0956358a9d9c5d31bd54ec62e98e08a75f17fc1ce53ad9ac217346b153ab8bfa17fc26b83c0a75317442e98e009217242c486807aa74f10841f2839aa74b0bd468a53a38b8235829c1c03b27054e866c28d0f05be37129cfc5fd273b2b0c3128ac8a737058409153998bfa2a543128a92a72f17f403280630c754e566b786051b714e4e3128ab8a61303bc98453919c121ae46d94c578da61b341f68c56a4431b4c3669220a71f0f843a4538d830205f488f538b845e07829c4c6f50c0a0b92607c7791822303a9c3cd571a9e0b7c67853859bfa383c2638d2ea707040c045911ea70317f49bfc07700ea18ea9bec6cd0edd4dee07a848aa6f3195432d82a289ff0f341bc84ab075e13fc42c8888a6ef0734168537582ba13741f08518a6e710142325371845208229b7c1c503bd391e07686c29c6b391c17c8e34a6db0b34126833aa44f1884913861ca6d744c40a04f8f8d1209fa782cfab1f1e0be4782536982c64362994c6e726514d9e38887889f6703cc07a83729cb7396c7d9825720094d9607680f508614d8e0258049034d4d860c188e991d2060c9b0913491d31b8447453618cd60934127849e8a5b1254296535f871e))) (q (q (ReplayFast.packedGroup 6 0x229260dcc75183631541d48629092213cc43f55ab84960a9aad4c7971921556e1fb955aab4f03240d2440b8812102c29a55a58c4e4a12ad1d4a726da081aad0c2c1047e0ccaacfc67111795676078959b844e0aea165c61718e90b2616482ca86ff0dfc5fa853cab33060cac955978b4647ea95cd2b90afd14e62028538ab2b29bc1c78ab68a73168429c55938b3a05e2916c579245949ce33d950f24e5478e2ac91e2ab2315ec8aa46c58eb620c4362448989124542ac7c79718f156360d281a10122032a051c07f019e028aac5c3e70a39562638d95878b361e2a475c59f11d5561638e9490ab0716a43c547878b361e1aa89c5a30306544a362c6c511a154ce1f283a0a657025ca99409b81364caaa97d4d107de54ba99cc703267155f62a0957cab030f9c1d050bda17a52ca44cc493113155fe374838f23ea4ca2abec56d22a940fe249903eaaf7154c53c449b87ee22f209ec13d0936044aabcc6d3058e452c0bf91c102f6447aabbc6650dc520be16286ef105d542e2ca950aaaeb1a8c30e46c58c9e1b14197482f892220ba965c5070e2a4b2aab9c4c311a555c62bb91aeaadf18141c9556d8a9249d2ab5c5110a0e0502a7bc54929ed55a62a48ab4aacf0e3ca59556583060cfa9ebd3d71bbd558e1e9948caa1711dca855561a4ba2b32584cb090c4a2c2aaafc7130c3955762bb9154aab71a7c45e482f8e1e20baaacc04d009e1882aabc1f110061f92a8dc4932a3555560f788c48c2f1a3431486ff0c2d554e05c917303591f1604080d70f8955460198037096d54a62fb9528aa9f1c2c93f554d82da10142c38538a35300ac01691a8aa9711bca595549880a44f28f9d1f30c19551e1c786f30bea0fd42a386752322218c45e90852a8b1abc20d55438b1614e2aa0c8b711b154fe05f80f6a6774cec94c553d895e21e4423553b892e1b8a993c585264d4a662a39298aa731644a9bc13f03410b2e165802eaa4b1ba4a925329871e4ca2a9ac0df28bd54ce0888186aa6301dca97c0750c8138ae76695091c5554b641f87e6aa57535ca88489991325442a94c70b11a5549e45087c0aa4b17dc37f94f2aa471a8438c861e91331d6c449889911a645743278334aa23151ca88551b87ee14aaa8ac54707ea546a217c3fb2a290f7621b83dd085d09de01e803904ed548636288bcaa3f151ca86551d89461fe2a8dd10d2a21546634188bcaa2f2b3c3148acaaa2b11dc2325513a26a198c335878f0daa14f2a66c5f70e1a07bca66550d8de60e3ca869511892654428efd19110c6477aa88c3f50a55543e3fc88a4aa1b4d14306550b87f644f2a84c0ed0161541e32a866108590dfe1bf839eaa0b1c4c30f5503809e0ee40175117858e445c8e38229040d540615f94f2a9ff198429e54fd8c4a328aa7dce97088a407a98ec20326394a4e3909292a9f318a464b54f7892614aaa7ac04b00920692a79c75909262342474c1830b1623a2267c70f0bee0ea430c884705f2220426754f18b2a03240d1513d8d5644f2a77c249226953b604580aea9d708fc16281ef10470bf41488811104553a60608460a3fb163c8fe46098cf21bb4304440b881600ba204c49d081214d2867c481219d537e1228278a36f07bc8db94dea7bb1d6c9ee54e78476473aa72c6272371538e1229138a9c3421c18783e30779182e24b860aa5a31a247c792d104f92bbe33d867d15dd235e3ba865911ad453634382452299508e33886252846537a479c80d11e5537e31291b8a9bb06f41b9533185820d1c99854d98dea20d44199191102e182439a82e4a98f0c4c1b74c498c56312230cc5f70c31488e1e49222a44b1b5c91251d58ec647528ecc04f23b1230633a88c0a8bf03fca2f53c1879a4f02974c147035913fe0a884fe826301a4098521f846e4ba281fc6f3243d40f681f903ca40f01dc90347538cae1d4aa1dc2c529b150de0a594c68853109c214408781aa021aa14c0d528754c5e1ea943684c7052c13152db87da50a2914c0cf25b51eee10b9316837716540dd45fb8e2648a22fcc5f90f75070e2fd81c286f717e41bd52418e324902482c3ed120951460b39450a87b176ca1e5475846e51d2a23c5e7288d4ca6338932891b31a5c46c44e187be138205dc0cf017509b6116826ca58b035496252c181c24b028f5c58723d5233e0a288ce91971c5c46548b18eb622c2250c381094128869a98a20a3cb02248f2429781ce0a5a9f5c0e327d543de1f393ae838b071487b50f387ba43caa6dc6ab01920a9aa6cc23d06b60cba8c2c1512309535e41c8332a9ab12243c254d38e421882920c5a9248153461f7851ca2c708cc8b154cf845a077aa66c8d1103e0bf2a65c0ef016153261f58518a98f131c07f812c83b7085c30281c103b5531632c8464a98703b4a4f486d90da11d2a60c0ef084e4b8aa5fc74706ed52f6a478aab151e153c55954bb8e2a13b2a5cc0e90195431e11a90c6812f025c04a866ca96f03d411a82baa96b03cc246464b8cfe0fd42a5841a8c2b1944325886b116e111c3598614a9670fcc20d54b18df248aaa57c6cf0daa1d32a56c5ff0bfa1b7436984e328f70f7c1df42a5a58603fca3d429d854a198c14e42938d260a4aa55c5f70d1a1edaa54c5ab175510a63b084290116454c046549da93a10b2969c2c7249d10be969842ea94b0b1ca5254a7858e) (ReplayFast.packedGroup 6 0x12963ce84a48a6f2cec5a783a916651296994916f094a190c29b82ed0b4647ec92194910f1a1e8c36a8661059614d4935853f068a2cbc4518b4b18ba3252597cc0518ba2cba994d5830949228e8b78703058a1d6c62c849118d6228c59d526b8b1247ecac19159037a1984353949106e60dc436a853d02fa573492ad58d01ce06928b7c643094a1c64a9250698cf652ca252d525094a1e5c56944a5a0d2190c29b86e90f2e1c0c162875b14f22b1caeb8675071e4ca418a848f115a22bc8f58865103a2a2c17384a52a9541a632183452ba131768d3916f2b892cae162926b234d1c662c485570e321dbc62e86c90cc24d0238cc5890caa19649a086d50a69190e3ce86428c8b1c6486646438c8614dc53692550e060b143ad9583153a12448348aac8c87573caae92550c8a190c1aa952509261ba438182c522b2165c0de86a905d64cb41ac952b062a1b140b6881f1655573e92a84930f460b2c2cb85370dd21c0c162875b248647ec53995dd144555761a292550c8b190c3d186450b2e0b2a321c7a30c860b2a92ac5370f2e29e455a87970e060b143ad84930a8e3164563523b8282008c0654de38282008c08480cb034531663748c58890b0fac2424c598bea446c1c7867b247519163c5878d0d9219543b8464389261ba42cb91592b06490c8fd86a72bc6190c2a3955d0bee2d3c61383590aee378a321c5370dd21c0c162875b165e577460241b1892615240d887690c8619144698893211d14de3ce95250a6e49548b095830dd2165c8fd878b0d921b5491591b518b114de29b9524a65b08fc9964537a4aa4584ac1859722b247ec3c586a70d9248ac29b52558f3a549492a879715a61e5c55a858b2b9d4956a92875b0e06124c18a86e90f2e0b1456990a3068a0d545638a1d0bea4952ae7c3ff0d0a156462e55258f460b2a62cd5df0922316229bc6e90e4a0b1424995e3159617dca92955d116614dca8b91b8aabb12443748703058a1d6c36388d3108a209444988b72aba309c59983592b9d57961a38b0eabc71c0c162875b18d6577459d52d780ee4b5aaf0c6a922b148be917841caa8705b4aa14c5b8926124462d54b3871e52ca85cc0c9217142f61f990bca96711b4a5955df8e060b143ad8c7f167e57763149156abb711ac2f851a7858a469a92ac1d924a9576611f832eabaf2b1c8348a78ab2f1c7cacb55198d365462aeac7610bfa1a9486f55d38bea19ec3ad869d047e22f2907d20f0f091226a9e857b091157462c588d78aae235aae5c0c905621aac93d54f1837a53c2addc62911b148ee42287332475565e1dd84ecaa7b1a6c2bd8784aa0306f42f754e58d3615f43c254a986560d5a936c69d24d94cd6038806f065109be2f694c90bdd0996132826f0cd949b634d8b32a2af17dc97991b8a23717d41c7953ca123163493650698dd217d4ae84c79847e306a62ed4a90edd315624888d291475394451909098370cbc8ab87689793205c17242cb859656ec92695ca967301bc15d464d9122124c295864d29e52cae99a81a08d071a0ca8a48e1876a0e1a46ec3ed28850b2e60d8a4511c20b1438187970dd21c941658b390a262f246448c5d22c213cc31b8c870c52549483488b311ba2cac30b4bc996720b2c47082c50e061ba42fa94f311ba18ac54f84f32a012ce63cb8b01ab062afa165c8e1058a1c0c3cb875b0dd21c94ae98513160231e46398bc918aa45842fa862b11a213cc31b88b311ba41a41658b2b85de1cea580d5d311c21e5cae587252baa14fc2ac95d706aa2afc8b08637156e446c3158b0106b22ce424884f32afe565c5954b39ab2e2ce2aebcab72b9657542ac853f2ba61e5caeb94d9a9221b24a6c8770abaf31845fe849109e655faaead5cb0f2e2afca4886c90ede536632a85a30f192c06392851320d213cca6c8b00aba71e5cae98c792b071c6cac155d38f2e562455f55d1aa1e4ca2a54c6cf0a694d3633e934ca4d707bc419917905f92f26249849118a92f0e47d878497770d541b948e198361ba45ad870324d645845e4862917862eec27994a923f62c848dc88b711c2540618a873aa95313cc248868d0c5215a443f83a929512f0e8b08bc90bee562438d8bc3219a2c848dc9501116549ae3cb8bcc836323b447388d3111e49aa0d7c1af00a606c2267c697099d56a63ce95a8ab9f1c0c0f791b90e6a0bf2ae6c15b0281572e3ce8abcab934f4c09082cf067954661f99518ab8f17d4a879084a1231ba484855c583de185aae1c6a70b561e32999d1d32a0613a4a68861c8ca719f43294c1bab862a7c2798c1b092656ec54f871d0f1645843c485690b562ae43458a810c524cca04bc097030d570e39195832b771e5c55f4c1b8f2e570cadd8c1b157e2a7c38e88eb0f16458424884f30f122a042b48ab90d16525aae1c7971836561c55f55c18ce20aac94295bfa342473aaddd5bb1835561e3919586aaeb1c84aba546b811651aaaddd5852b7556f6154831306e956ee3cb8c88ab734e6c9ea8370ab1f076494288ab05d1306e60d958eab6f474c2744c1b8e3a1e248b0878b0d161a9c2b4958318354f2e160823d03b20ccc9e582e8ab6b125c95955b38d0e1dd2ad8c67d29b1446e33b867515e914964498524896712cc88d8524ab5f44f433582a2a9b30b041a3933103b25362ad6c7570bee1a5493f4c75a16a)) (q (ReplayFast.packedGroup 6 0xb0437a823d03b2473c8d882e4ab4736043028deeaadf199432b85ff07ca540e219839ea98b1d341f790d6a83b0424a0e52418da617f436686370456472a90dc3ef0c75472e90d863aa38f1b4c366874aa2df1a8c1dd94d29f630b7416f8fb0a283512c88bc3eb0915403e6238aba9f7b08ecae04f0187da18f241ec83d0ba6174483c4ecf8f461e84ab78c9e907b3e1c2e68f808fc7141c94b436395a2093e3ce8ad2827b12ec176832b027e471c8a082292482093cac192d3044a04f42c881bd273654e40d2817b23ca45bcad1835106ca445c6298ecf0fc60d8a41dc6b51e011f8e566862915a10d8e3f183631f7a398450e8257201d1f8e41e883b0fc61fc49fe8e371e06470606b8eef829a06aa767cecf0d6a3af475891c11ddd3b3e75a8ecf1d5e47061b181472a5a04ba629c79718a5445e31f921f07da17c2629c793159d27de3cb8c52827b093c92089f70e460b1c8e091412736472ca77824d226a04f43319116a3974504ac1824f2482471c114817b22de568c1a8914ba296472c959c79b1575472e3cc95a8a297452c3d18c46a2972aec3d08ca4988f0b2c623424f849e05fc8a5516f93ee45bc8e382010e460b1c8e091d3256604fca8195ed005e56dca6292932482445c28e8661239553164fb8723058e47048a091c7027e05a4a62817f02f656da8b2c3eb22c953168a0816102d227dc8e382290e460b1c8e0813f226a531409e824f2b6d58961658abaab6f1c8c10095032b6d588e2b79274ac3f08ec31295c0a98b53bc126820693ff0304a7480f3034927ee32a94c493ef27dc4fd91ed0f26252a4fbc9fb294e47b4920835113fe1e5c4fb5241863e45024fdc019238e450411482072482587c4fd87970f3a27fa4fdd61f22820c7c00c91c70452081c92089f70f2627eab0fd141063e00648e38229040e4904033813f0e465884b0f83bb2c46252c4a18799059626d2b11c591037a5632b10c2c72155587e367806900da13a4af6851ca14f0b24853553f837254fab0ec6c90d9e586a9aec71b2af1481623b8460a27b125c9ae48b980ca018428a48818c4a297a43fc6f924091cc689e96132171164e2c991fa8997125445988b91122220496585c309951cbe0b48514899f1cbc39884ce8e5f1a5c1d4887f0e5e133aa2ac03d28a9586e025804f09d9544e158827aa9ff060ca8986d70dc253faaa9c07f2aa550e60279438ac3303b407a9310a0d315348345601892e1014b00425f91f220c447d881711fa202c8c8867d047a0b041a386f503b23174883825f05ca57fc174860d07aa088487a561787f611dc231561586aa428aa63c2b106ad1e563ca8abaa2270d641629113234e0bf41548345298d584e1ef83c098ab1c3c37b8c54ac23063c1ba510f8e16443aabbc7612aee14f2b07c20129a52cae3868b2aac1b4cc484cd09924d548fe249923ea6ef17f438f83bb0d46565c3718621027e4c7c9bb560b880e031c234559f8bea567a31ec5fd0c795826477919118b956ce8b0820685231a4c8dc81ef0d6a0a42999c67b0dda152c3b446538bea1d6c11e8652849b0b3412691348d7f07646b94649911e23d429485270c921afc3c2510f8d2e443a88bc2c7027e1c8c88b80f1266554ee045802ea6af1d84a9d511586aa56ca3e0c697075217dc3e09093222a219c9ab88d8991f57e464784f118dd581e0d0809103494ee623c93b8a92f1a5ca4b51338b5244caa7fd4ff0f1d58161f183be8d970ffc2aa842c84cf124c8fb408da6ca1b34365866d0862023413386c2ac07164436786c90a1204d427356018d460eecacb819508d157fe13080d904bd57f61ff90b7223957ee2a68a76abf313dc16555f789a240fc44a87332beb464484255d387e6574a591c16d24e92c6658c835b1645579eaf38a9688b719ac22d82a6a17b0e3c85e555b847e556aaf9d1af0a924832af8c54d28c31244a3055ef89260e3c2a384b6abdb1b3c364859109d9518627884aea6770e3c99d9262a18b1d5c16290c5220d48f6a30923d28990a4e1558292abd7189483755e981ea121aaf3c55314e9578e3129084abbf154c842918d0ed1577615d8374abaf101429e55cf87fe14f2ae6d29326ea421aae2c1ef172156be2a48aaca9ab15e4a6a88c8ab4b1b24abcc5970f15312e2cb92f698933124625556f8c52189464c523388da0fcc919528d89a2225443183f5071e19ec946903ea8bb13449a29262a163117c47bc3e10781139638a874e876b0fb4a2e43b3880a42e20b2c5ab11ed03c6099831d0619025609f87230b4e1aac06490b1034a03c41da81fd03f244bc95b84e509ce02541d986e105460594186512f82ce01ec1f0881387d611821dac5a7102644bca6d83b504960b22078c0c90d5603cc07895aeaabb0fb490b5549804a00a40c34295844e072c14a8204aa4b125c8f553058fc6200498254e580fe02daa59c6f90edd509e3a284d50dc54ba613894c2a2e703449749173284d4e2e842838f26754cb63d687ef02e54ca607684369793497c1a681d9179223b2965c4950aee454245ec3f511794a6e33e95a4a50b0f54ab750df8ec2437a098c061026149ae38394e4a4c71bcc94d51a58b0a4b2a8b7c6672af142163799084a29b1684aa44c5d8cfa4a12602c35322992d2e0e4938a965f437403d804908c1228e1a792628c8719f494281d92349) (q (ReplayFast.packedGroup 6 0x34c486092b49103029c0f08db316623754b1893711b3a1b3432b87710cce1b7c2fe93cf1b0a09e412a963d16162b7c90981ef15b112fe386869906b253aa0f0c6cd0cae2cc43b884bf02d258c49b886670c02326c8e2832503c22204b159629161209e48c086b51b412c2630081e10d9a195c3b891c505620ad458491811ae21acc0ec8dcd07d627a2440cc9b0c020c940f086cd0cae2cc43b891c50cce1b7c2fe8283166e0cec5a0940b057257141a4888117a15716300832503c22cc425f963126e217f46c687a112ce459cb344b418dbe199c19d86cd0cae1dc48e282bb23023ecc3598dcc966f199c32b8279161258b41a68da0966312fcb1893710bfa18041b28c3321ee2cc464d962b064a078435a96451b0e571464b4b31897e43dcb18937118660d9c1b280a70dba1b346ce8db31ad2379c6f98285163a2d3459b82f927220e3c6988b31287a38642df8b470bc248ac8da8e1716aa15245a0562d85562c22b15c5fd16a218945a64ca199422e6c0f78b52986719743338c32ac53197433386df242630ce1b2829e897f30cc05386cd0da61d2464d84bf2c624dc432e8667068a0d941a7829f2c8130ce05386cd0da61d2464d9631186637cc9d794fd80ee01e41944c33a79e029c36686d30e92326cb189371233630cc6ea917102c243646f38d4d065a2992619c0a70d9a1b4c3a48c9b1c220f4c01b963126e23674022836506ce36cc6b48c3302aa50aa619cc331c214fee2ff86cd24560e7a9f6d3ed1bed4f169e28d5ea57b4af41ed83d91c014af695e8e10a74f17fc9d353ed9c12184c6ca53c59aa2184c6b453718bfa18049b853b5877e37a2963cde90c0a35e2911cd7d095633ca4bcccbd198612ac654496792f227d40f78966a38b17f4a7e5171a56a3752893d3b519e1371e2558d0e993b4f146b44c8982f605fc88f47538de659520f5d6291b59029e2fe921707da4edc0f58c9d03d617f4b188601046e08246e396650e8e485c1f68c8906ce4edc91083c700da4e5cb139381224e47143a98123251217c49fd85af0e4a18042ff93ed081a029c017962b02120664b1691711b2a36ac9639222a2e34b0435c8dad1b4e36a46a984c722e158aeb3382190d72488e7008d611bee37ac68380dd02aa12ac91153ed8be217cc2d7856528ae4b8c056858527da599c0118141043258b435c8e011ac2052ca1551c5acca1d1c2fe921707da32246e383670be64e5cb1382372702449c33286670dbe195cb1f8357226a4714a4f962aac7f4edc9cb9627046e4e048938c890d9a48acb1f56679b5a369cb21ccf727be34ea6e3c1eb276e17f490b83ed0cce195c366877104f212fc6e38da10d7237326e3d63d193b35ec35c8d6c897f199c36f833a83d74e5cb1382372702449cb3293b727f617f490b922107da0f1c64485af0e8e1c94b18860104120c4c33386df0cae1b341b5836506761dc40f58d971b2a364c6b58d8f1aa23634023815501be58f415882f7097e2d541ac8bd4897f0d245e881d718890bde5ce834916c107ae36686570ee21b7c333833b2c6217f402281eb17222e5c5ce8b610ce21bb416083491ae2372c10884be83d71b3432b87710bfa371c64b8c9d03d619cc37882f69b8f1bd433885f30a7e1b3432b87711b8e07ac17b4dc78dbe199c19d85fd1946297c15f8bc906922c2c6e382b106b22d4217bc0450d9a195c3b886df0cce0cec2d781ef2c860bdc6fb8df91abe055406f8c44ac872d545ea82b12c850bde0f786df0cce0cec17b918105620d2459242f7808a371c17b84be98a331440f78b7499131974b3586670bfa58c4300823704120a7cb338b8b1912188c18986df0cae1b341b282b10ee20cec58382bf0dea32448c08642acdf17f4aae566d9c0e173470756678bfa599ab35c5fd2c62180411b8209276e59a4b33d55d2ccd59a6b1886df0bfa32346448b47171607bc6c78d6b06b207645e6924f160d599eb3293b70e8e199c36f86570d9a4ea41b3836b0ee20cec13c96672c7a35ec2e68d7caccf373c2e68dccaccb17f431b4c7598ba31d4998566381da598600e86c2ac7f58fc5638a9b071e29e2b1fd63f1ae9597e1f7965d846a18f2b2dc601299d596665e84151bd5507e8b5941eac7b58f48c0c34d2301595e65c8dc908263732b2ac6792bbd594e6578d5304ae353ab28cd4f1aae0b6c6ac564f87de18f2b26c21b043e35b2b25cd731b6e0b7c68056498da61b343a656479b16184c6dd56459ada18146d3442388460e6ab1dc5fd0bfe13741e056399ad618146c8519d869a46729e2d3c51a9d58c636696310c4658e2a7ed4fd193958c6b18963b0da61b7c186830b21e243049d05643ac7a2c3c1a38d70ac8328745638fbd146d58eeb1885fd2c7618dab18c31f193617f431b96312c824a245695641a79e3614b1fca1d03b22b1ab1ecc9d03b22c3ab1cd193193558ce16f8d7cac6358e4b1896332c771b7c92091bcac7358c43669192ac6f1d3431b56358da61b7c1865633863e58c63ce8ad0ac5f0554a4644bf9b9a373c3aa85af0be6356429f80df02aa1da4a4688ed097e54a2b16cd1b0d7234a2b15c4310ac958a667b84ab1b4d589e2fe960580e601c431d55ed8bfa17fcb0255c18c6e1b4c36694c4993717f464d4b098bfa2c2264dcc9b0c5653e63128ca0993717f4a7c8c9aab6f180413594ceab53) (ReplayFast.packedGroup 6 0x19745a686d30bfa1e2405387811be21384aae8df289c31ffc3e685ff09c2066c6f48cdb0f76034c00489f29a7b1b4c32e8d3d0f12029a69ecd910ffe1fcc33386df0bfa17fc3c08df106d60d946ae833b029a36d469e966f09c246046f94d3d9bd6037c69e51819bd2184c0fb835b14bd2d366c886d30cba46046eb91c516994dbe6f88dd70da6197459851c5a38a05340c88d5ca38b375c17687ff1b6a4712991d3cf1ae947169e78d7503824c8c0cd8cda9b6b015410982171b4e37ccb378db4a3030bb43f09180a34712ec2fe85ff098a13246f688f71bd1467618282ed23034ff46924db58fe634f46c3c36b1ab934f60d493b303692e3e3128b8e9a4302240554c9980fe17f42ff942928b237ac21c844528f637a25c1d1d91bd107c610a82f503e12dd615393a505452d868708db8969b37c4598c78f16131e04053420d8bfa1804141828f041927ce2fe8601016e4dbc141820d841a36424b3c0d101ba3352440c7930f2e3262376c31f26e11afe36986cd24821d2a17bc06d2389078668d810119ed029eb1882f7014e259c69e9180814f220417b81e10dda1afc053865d0cce1b7c0f382f905de0a9c5848d1f032a44d2440c2f70dda1afc053963113e6079c5bf888116c127ce59881e10656029c35f86ed192e58c44b393a50cba0bdc33382a313e60db46da818f05e234824f9c1e1166252a24b3c2f7014e58c45bf88811b390bde5ba860103c2078c37686bf014e0bbc6b78b4d0bfa58c44b386ed0d7e199c36f82f703de44d44f98c8896eb17f43009631041a07840f186ed0d7e029c6c58d6b05e2346486082df19e9078637686bf014e58c436f85fd0c02493c5c1820d1b0e2c940f08d8b05e20c5468c8bd3298a2dd26c3c6bf0dda2e0c2fe86012c62083405383591b0e2d84ae086bf0dda2e0c053835916622d541ba81bd0f422d1a6c3d62b17071afc37680a72c6219743338d8705620a7c69e8b82a30358c435f8d870dda029c5c1c88117054356024804d054d361e32e86670bfa4354a03829e96eb361c35f80a7051258446694b318d7e1bb45ba8b3106b24a2405396310bfa18040f19181041a2d346b782ef1ad54606300928903c61bb435f80a72c6222045bf8b839b8a4e8417890c11a612dfe32e86670bfa34f4ae0829e96eb1b3432b83510ee12cc694486ed0d7e029cb18860117a22bac0f181d911022cc25b7c2f91a3d2c265758bd1014e18040f18b0896c337141778d9c966335bc6c282ef1a7a35aa376d63117222dbc9448adf0cfa2cc437682a90cae1b343b8834506a257645b08c5d047a468a5b7d631173a1bb405394c523012cc6b1885fd172e2e4405386d30d9a188c313874b17351bb6b188b91014e1b4c33286570bfe1b341b78375068a2dbc58e8b7f0e961d34311919d0ce22e0c5ce86ed0f422e2c2f18b7528e610b45984b83ac622e0c5c8519d814e1b4c366874d0e96188cb188b910bce2e2c3d08b9d17074a247de8ade96ff58c42fe8b9717222e6c31380a706ea18dc3d193912bca4eea5b7c0a72c621b4c32e86670bfa1b34440829f21aa34f43a58d85230257645ce4b31abbe2da2365c4310acd1afeb1886bf1722029c36986cd166256c43a58623233a1b2c944835115be31d45b046cb8d7e58c45ce96310d7e2e443768679166256c48ce83450da61b34053874b0e9a188c2fe8b970cba199432b85ff17061e845c5850716ea51cc5bf94712bbe2da421686cb2ad217543b4845f11de55045b74b83ac622e0cb14c7a117152e0eb188b910dda19e431185fd172e199436e86570bfe141c2ed85e116ea51cc5bf94710a6a577c5c18b690a9245246fd83a916dd57962f38b8aa33b1b4c36680a70e961d341f796311722199c32b85fd0ee22e748ce863aab6358c435f86570d9a56c4af2519d846209e48ce8adeab6358c435f8b9b230256c45ce55d9ac6257645c855b1ac621afc5c8928906a22b7cad88b60abb34a240ec8ade96631afc05396312bb22cc45cd55e58ee22e748c0d6310f3a2e6a35fc5fd0d7e22048c04b319b6e1cd459846bf8d7e576605394c4ab8b199432b93650862007405554c58da617f436694c50e954e962fe8601044e082259bcb371aad1afe35f963111024e92a75c03b0c0217fc0488103005d4e9632e8667053e34f46f351c58bfa01ac31d46bf8d7e28da8c0c6371bcd306e11e8c1a9b4342d44714b4d969a076456c4d3d8bfa1804651c22b04113286569834914c9325e8c095e517a9320668c8d310c26349a628cd391a260bd469e4b37a74a3542584c1d91add1afe5848283166e07bc35f4b378bfa1804b18820d1b1d2c2658485fd0c0258c4141820d03c2363a35fc5fd192e1b7c300924f1616078c35f4b0991020b142fe86012c620a0c1068b09068a576441a88b723722cdc6518c511b1d2cde9448b3698a317f44f98c9713ea08fc16286010bfe1bb433c8c1b0a7e314485b915298a358c42fe8c810a923142584c0a706de1b3436980a716121d2c3a68c9b87de2d062fe90d6966f17f464b8c7516152cc66db8de70e6e59741f78dde961317f4b188b09050632842528c50961322042fe86012c620a0c10686371b39220605386d30d9a188c3a58c9a85ef0d640f0ca5f03de2c92053d63126e2029c33386df0cae1b34598877103c236746ea88810676379ca0382f705f2))))) (q (q (q (ReplayFast.packedGroup 6 0x221e9148cc28f9338342638d2c8b830d2c3b4439b892212da043c3a30796000c04385c10a7e19941d1865d016611ac23180030cae17f42ff8a83150a1f24219839b14ce0fa420a862519911f26001853f0cca0e8c32e80b308d6118c36e87c90a7629fc60a88871501305629f85451829221e29f86dd0cca14ec53f85fd150a2a0c2ff839f28e629ec6a685490c4e2a24a588a868f9319941d1865d0166118c00186d30dba528c482928915121f2427084e914f629f42a784c51502221c26391d1273e38423e4d0f700051706332865d016611ac2318d350b82248c9c190f719e2358c2548a7a8b8314fc06a846b0cca195c2ff8433195e0e6c03f841501420f9c3e48d6310e2170423a4d038ece3562043c5c70cca0e8c32e80b308d6118c043853f0dba19940b6853b1a062a249fd8a809a07152c53f4087879603540434c158cae1b343b78a889827304c3128c1485ef1b7436984e91bf60bdc706486d8da619743c485ac810f21b40434cdb800632f62ff93f2993317fc1cf44238bfe0f942114b619c2a37ec2648d2c969b0d740534573814e1b4c36e85fd21e613b46088573181d13169c28b4d098213146934b4d9bf21324695490d8bfe022c215924b28dd24160258109054123761f293ae910f17fc2ec93af28e60194ab782a1021220ae69886b31a5113862ff9472879b4ebc1f48d690d66358217bce171a5a1ccc26392fe825b4b6404f400385ee000c6a1812d26d2340a001c4e119b60bdc8c085af000617742ed93ab1aba37ac6f483cd010d000e2708cdb05ee46042d785fd0bfe37c46e48d5d00060fac4158439088a4ed2415c0d125860f363e583cc8007000c6e485ef2301138617b80031bde46042d7812d1a060124a758d4309c220ac69288871be217746ae814711ba32f4b2c87c491bb138432b80030cca10b4a2b4887800637bc024812d1a0653ac6a185210cae1994270842d0dba14eca2b965914d920ae2708deb009204b468182f7000637bc8c085af007604040cd911f1be201f40448cbd2cb2036c05087c910e251346f483e12c75138617b91810da619742ed878f1be2029c3c08dd6879b1fc40d742f79bda000c36e812d1a06430469282f7110e199441581030a76350c07c83cd1bde460436984e11aba177c6f884e7287d221e25d84c71ae913860a591810b5e17f4095945f0fd203744468da70a021c9448284e0905704b40908d0285ef000c17b85f3230113869cf8df285ef000c32b8665085a37bc0968d030d9a041c3b791be8007460400184e11ab9000e0968d0305ee350c9b48ded00060f5c6f590c10799000e0968d0305ee350c9b48d8719b624340d49181000637ac2eb94c11be232f464c87cf22ea430446e4003825a340c17b8d4326d22434235812d1a06361c66d80d11bda20ac6928b4d025a340c6c38cdb16c2220c44387df000604aa5b0c12d1a0646245b04887808217f4300888311121f2c3ef87bf025e04ac10782ed000e082405b81e91b210bde486918105ee175c2ea8deb01be221c8c48db9025a4e6c68151899bda37ac1eb91810b5e04b468187370a0243046928b4da6de1acc6f94887a30216bc44342f7825a340c8608df105ee24340d48d25169a1fa444688dd9be234948d18ded230216bc2fe85f1079a140439287370e6636e446e8df285ef24348c085af025a340c2f0942d1bd60bdc06f9188921b04b44868d02a7671b4c36e804b009e13a2933c04924cd4df61f58514a6df17f42ff84bb098e51c46f45323884e159a97ac79b014d46064f99180a43f0faca0251c78bfa4f328c0d181014e1e641658a90a38b040488f519d8bfa4fd28c0c0a72566029c8c085fd1be61e6ca0d5181825a340c2fe9181243e1afc6c890c11b723494b1a82f50f3629128c0c12d1a061b4c36e85fd0d9a37b43a690c1242e34941f683e31bd637a427485cd098e2a7a780d39b238d20ae09690c11a05200e0a482f503e20c64401882a9b9304b49ea8d029b6b195c9be4563a512158a6c3c04929d535d66f48b838bfa17fcb094b4d81fe468c095490d828e430469247cda2d6502217bc12d1a0603e40808d2523464f0a150c6010bfe00e4a9d420d844e0a6445f412d825a36e416f8d75276e1b4c3668df30e964e7a096c12d22d61f341068da71706357406e8b4d054208346f986b51b4d0a8632e86670bfa08dc78083ed05ee0c7c86586ed054225044888d9103de243269ec67b26852d3607780e9197a336c5a6807f013d2e0e5c182e126451f3610687cd1b4d2e0e1b38dc8969b18041288257259e35d2270c5d926dd08369e78d7505c20d946e4412d8fc204b48ce9370825b1f840198d91008a083469281451b6a13843dc812d169a37aa096c20d1a4a03ec09687e107d60f7c6f682631bd12d3607080df1b0e369a096cd91041a34943f086d30dbe1b642fe86cd025a37b49de91d91bd22d3497a412d9b22083469287e102d204b425d91a31be2176c28a412d81f605140968b4d85f2375a270cd250bfa17fc1e384e1079a2d346f983cf1bd20f0425d88ce969b08dc3a38f00879b0f1c36986df0db217f43668ded079a4ef45c144e18bfa13846f5420d841a375a270c3d727f237b43a39442841b2d34270820d19b627cc0538781033637c24f9c6d30cba1e22270cd3d1b4e13843e6c6b91bd513866c88d3d1b4e) (ReplayFast.packedGroup 6 0x11d402a80eb084511d69e78d6c884717f4300820705064dc4176820d279e33cc6588d1719a2539485493fc879b4f3c8cd4087836a00040ef8003023e4e9c04393ef1a1e4f3c02a80870006466c45f8d8526e20a0c10c82ed060a36cc698820d27fa33ac3f291730fa23534a72890d199106d600081df0006047c9d38087279e0584846919b21b24dc418281b5079a4fbc6e443cda79e466c9b8830500aa083c10e84230fb2345c69b85cf28bd06d6708821d1af90006001811f274e000470086b31c210006001811f274e021c0d493a9000617fc1e68003023e4e9c04388df023e000c9d392bd03be16e46bc8001197a021c0aa8313036a336c27084750f7245aca3188711a0a43846a24871a74e21c40b0888690e3341c677843d0876332c0cc8d0c836b047c00193a7257a077c6bc8cbd010e055401987bd0fea06d223ac003274e23720dac1b5010d000665e808702aa0c4c00193a7007e17fc9d7839f00ca10ac9fb84e10f7201748b5887108ea37dc66094631a8e0284a43800119c2131ca0e8d2889c300d401884e0997b37b407593be91bf03346eb93f7011251ba2dcc003211a021c001811f274e382406f93ef02aa4af46ff80470b7233240188c448b73000c65e811e83bf000c08f85ff0b72077c46f93f31991237e001811f0b72077c9d385ff073e10ac46ec6b3198116e62dc8221044608746cf94071add16e66e2821f043636cca038d8483bf077c0438deb0006047c9d392bd0b72021c06b8031000642346ff80471889221e3598d0721b2351a2dcc6d30d9a1d3c9cf41df810e37ac001811f274e4af49f788dd27ce16e46df81df211a37e20efc223010e035c00180470c0217fc9d7839f00f2103446f825103be58ca2dcc0870006047c9d393ef11ba4f9c2dc80d700621b4c366874f1bd64af401f86dd0bfa173c6de8739044635246bc8df7008e4be43dc87c70fae43cc2788887275e33840328079283a350c27493ed18d143ce97681971a5135e684680029a93021c001811f274e035c6a48d79211a37da6bcc081006217fc97c87c7079a028246ec08701ae00c46f58003023e4e9c2ff93af073e423403b840d21b2352404080a10f8e237497c8df90b9e37da46ec4230446506208fc00311ba047a6aec2210432087c6c293cf1b89326632e86670bfa1804114820721c603d491a47d98bfa18049e7919b1af2082426383051a2d138665893cf196d047e00185ff0cae047c33295028847088c10e8dbd279e35ea08fc08700061804211811f01be03746eb8dab011209b40558d7b1b9a13843ec886f85c2341a3ecc42323ca4a241068e050cca1b742fe8d870a7642349f691a2823f021c0018423275a17f487992bd023e326420693af211a01946ae8e111c2e38246ff8d0f09522a548c28c9f0752241423a8d4d10de1f64047518589524614a1780f9054235328d1cacb152a15245575189952656bc5624d5da1e63572618c6d30d9a30c43a48c34823f047c09151818096471208fc11f000543ce27080029be71bd4ac74df181ba035c65a4def82aa051c6954ded808e01146c94deb82aa37a60a98dbe917f083c45f919a9baf037ca0a4dc99a9a38246988c9f2a69350e36986df0bfa1804a104c9f9c2250946ff4b6f9b162dbc6db427d8cce195c30081e31b4e09f2472caa70a922a721e6c40d073d04066a78cf10dba1b7c08992e905c23562043c0870006040446e83cc8ae708dc874410180061b4c2fe86cd21ee327c472857307d20404b324573a1ee350c32e91d10da6199436e86df0d9a42340c7818b03261e2427684c52aee117c96f85732cda5892472c003193e239487b86d30cba199436e85ff27f617643c780a709c247441cf908d236a138c6e448e5a1ee1b7433294990cae1b343b784e10da6197433286dd23a2350c0c9818f0f1e239427680a71b93117c60b4db98d664e426d3c6010bfe0124044802f0dba1b7c0c7818b022536463c98b889aeb471c55d48e58da61b742fe88e5031e139a64fc8dd0005305e2fe88810f26305c7078e190e66189464f4d4399d61acc6704087810e000c9d783e50bfa10e487985ff28e6350c87b8d5d8da61b343a4939e9a87382421e8dfe9a4b1e5c4a24c1586b6029a607c4390aea303a491ccbf088a331a043c0870006237400185ff28e602cc32e8665211a118c6ff85fd1245021e05980030cba19942fe83a3010e138446e84631c12248e54286251505221e2ff84a9073e3814206842b290e3302436c6d30bfa1b342f386370203485c3a640eb860a4dc2043c46b0cca0e8c32e80b308c6021c00185ff28e617f45428a830c4a35a2043c0870cca0e8c32e80b308d6118c001810101d6221c4918c150cca1b74a4c859710d9305653e88870cca1b74a4c81910b5a17743e449238da61b740c890f709d1221e87b8e1507461b4c36e8e0d09c6130453e40eb81d61b4c32e90f70856138453380b125122a2444385d90f1e47440538791150d221e2398a808203000c043866507461974059846b08c6040487b818d0da61b742718189098a29f2080c0030746199432e80b308d6118c491803f0132040436980b30dba1b3449186df007e1b648eb85ff073e51cc87b8a7b081a06442718a7d110e13cc3a48a8682030e8c36986dd0bfe43dc08084e914fa13143e485d9073e29ec540840d09e2)) (q (ReplayFast.packedGroup 6 0x1b343a78cd703eb1ce464941f381a202ac08f8cdd0002021c0d78ceb0c0209b46688605007203342fe83eb03e633340f08cd30c26278c8b1963519ae0bd45c641f387d6058400080d10156047c66e8379010e06bc675860104da33443028039019a012c0ae916300f6335c1138cd30c2607cc4289285081a121a0f9c1c100ae0154402889f03ea0c54318416181a202ac08f80870c0209b466880390cba19942348161287a00e40558601010e09b40688cd1023e0584482843919ba00040d78ceb0cce1b7c2fe81f301d60d946698cd906824c5c309885714be1fec1a381da83e703440558ce50002021c0d78ceb0c0209b466886050da61b343a78cd70e722b0a0b0c43901a233740008087035e33ac30286d30dba33340b083eb19ca13a42638aa082c30344666800106f2021c0d78ceb0c0a015c06685fd03e633949de84c70756318c4e188570c26212c6698395274a089c255963500f6058466541f381a233340008605010e015406685fd03c2334c98b861310ba278c402916325ba335a0f0c04d274a458cb1a411580a6015c08a411f8002021c0d780d1015633ac300826d19a21814066804f17060f7c1e6844f19d207842df811e83c3034404380ab035e0f7cb1d8ce519d600040f084ab2182332a0f0c5fd23a2312208fc03903521b4c32e86dd199a139c8b1963519ae4e9466982f5170a067c21792e2815702ac08dc453079902ae32b808701564ba436694c10eee000402493830dba19940cc8535120a00e4044911f01f208340d7860104da1b4c2fe84ed03c210e48b8811f023633b46868cf319ea341430286130992318a08fc11f1a59046e0298057000212b408d87d50fb6215442781f3187a31342a5839683e700041c492c7262e58e20f0c0870112033406582b12985077e0008389258e184cb1c40ab809200e4044911f010e08340d7860104da014406686d30dbe02ac0ef80cb05060d0c0f983cd03c2066c13191f91b062c246b941e181f2000433286dd0bfa344c68b8d191a4e32049ff81c106f21eec52f853b03c21ffa1e6c5fd0bfe51ea131c00103e6181404480cd03be032c04380490072447c10686d30dba1b7c2fe86cd2302066c09d957723f22e0c05383cd1a1a33d41318d04879b022436980cd019647e405386df0d9a1b74abb80010c0a08342fe82e11a42374c6c68dcb04c7275c3098c7a83e7021c04480cd03be032c05581af0da634c46f3819b23f22c2470c41df809200e4044911f01f2021c0d7860104da1b4c32e843908ae114c0ef81f30f1e2c246f341f38c02021c136843908ae114c0f9820d00021b4c32e86670dbe17f469c8d371a8a4c5c0e0861310ba1e3c89a8d4114be2014053835d0f7507ce0648601010e09b40d78089009200e488f80f90872115c22981df0dbe1b3436986dd2aee06a432e86670f1e068489a80a7027207cc3c08dd883e7012401c8089223e03e4043820d0c0209b402881f30f02363a0f9c00106f217f4309931714be215c0f08d7306ba0d6c58b41e1800200dc2fe81c10c0a1ea40b88c7a83bf1b7c36686d30dba55dc043820d00a2000401b86670bfa366c6c18d4b1bfa38640e083790c0a184c98b8c7b10ae1ea489a8171179d06be1f68b408157021c04480490072447c300826d01f24ffc0ef820d00a6015c06680010156032c21c845708a606bc6cd8d9306f2132408ac115025506be36e86df024a044c07c808700a603340d793c30252131417a94830466370c2648dba835f021c02b87e50fbe21643f881e11bfa16cc0d741e1824a00041bc83ab262e13242628e1907d62d020bbc379075502ae300808704da02240248039223e03e436e86df024a044c9ff81df041a015414181770fce02ac4028d391a6e07cca42417781f2021c106804900a603349e1812909762e0c0bb82f905ea37646db8263046605848b28dde82ef03e46c78d9305e2098c6c58d970466520a055c0870506022405580490072447c07c820d0c0209b402b805500021f9c3f087df100a1fb442587f103c207cc6c78d8d065a06bc0bb81730a861504005839083e71804136803900aa033417c82f51ae636dc0e082332cde05840f9807b1bce0f7c3098dd883c320fc40283cd03c235cca428d8e879b3634a428d7083c30cb41b041df810e08340298055019a36046cc81c1023e032c1418de105f206d6aab8128823f04940298057000210e422b845316c237ec0958379022b1f9442c83aa810f037406f89671be236ac044808727fe36ba043c0dd12ce37c406f8dab010e012401c8089223e03e40298001023e12b467b93831a76045421c845708a636c46d485b30a42132495c812a822b037406f8dab0002047c2538dad07d637c44b38049019a021c01c8089223e03e408a8db10bb6122a08fc0dd1be2259c06f8dab0a7e021c02480390112447c07c86650dba04546d8819923ca4a2408f853b151d047e54c865d291e45643c980a6822b16cc0d787f10fbe4f0c25d84c9170636a2043c0490072022488f81e11a36241469d8087022a023c3eb87f3035d045668d89050dbe1b3436986dd033655dc02480390112447c0f0811500020e2425681eb1b5e109c2f085632555021e68d819b0b7e36c2001c3cf0f7d000600190f7000617fca398003023e17fc9f9800103be0f340da8001010e08740ef820f0442) (ReplayFast.packedGroup 6 0x5863028b8c81d701f406683eb01d6122a08fc19309d903ae08f805101b2033c66a811b01d6059c1f5807d0da61b7422b84ed0a29047e075816700fa014406780cd00021b4c32b85fd0d9a06bc0b0811b199a33ac1b5963519ae4e9466982f5023e50e41168cd10c0a2e141b4874b0ee23b3a08fc001007a047c4b7416186d605840d79635274a05d40d48ceb19ba184c6694175a74a00f401d81752c8e0da4a004175807600f49d04161835e0fac2fe816106d658d40ba81a9007a00ec4f089712742078600083890c0a58e49ca82f51a2d06a602481af07d61b4c36e86cd22d21d2c98084ed08ae4bf20bad635000217f46668ceb19a6335c17a8973171a25c43029169045a33420b0c0010bfa08340f08ceb007a278408fc60519a103ae1f5805101b2033c00980cd00020e242fe8ccf1aa6012408d81af041a35449e280eb22c600f464e89e081d735a468a86d30bfa1b346ab96350e960bd439a8b9280fb014406c80cf01b6004c00083890cca195c2fe80eb00fa047c2f38b830bc2176c68a8ccf1aa6357c6b28d67035e08342648417278a10d45f5411f81b6004c369865d1ac21774703878f014e1e046ee407d80020e243328657023e10c403e411f8da61b742f385db199e046c276407d8a0a141c00086d30cba195c3668d611b5617742f1965d0f1e1dbc704807d014d03ae02880db002600041c486d30cca1b7432b85fd0bfe1b3407584e909ce163c2c680a7079a0efcaf684311ac238242ec876f244201f2075c05101b2033c009800101d6047c0d481f302ea34542ef85e5098a058469641f3800217f46b18ce51b5a177c2f281af041a131470692bb082e2faa0d4c00107121b4c32e86650cae10d423b855b0bca175c2aa8d530f1e06bc05391d1182d05d62d780d9019e004c0298057000217f40ba8ccf1aa6357c0d7820d06f2131c9e283af17d6318c42a838f110613f20bac0010da619742ef85e5098a1e3c05381611c2a1e046f0411f81d6014406c80cf01b6004c6b08d291bee33846d58e01041a131c08f4161882e129c5ee411f9b2a313c6ee82f9148103ae02880db00262e0c0de8d60818f179c063407d98062202028c051197e004c657807d2756064c65380d51982031e5c1808787be4ef203eccc70da619745988cba80a332ac36986dd0746014465480fb00fa15a42768087099215a400083790746004c65786d30cba1b7436f86cd022a248c653818b01571e3cabb8c0f014d021e2648ca901f600041bc8013195e0e2408a843b1982179c4bc92e080fb004c6578cc700fa064c653407d80a2004c65780d3196a32a41b48cb905c2501c65840519956004c657815f00a212ec26484c7198e330c2ee807d194e03549be8cc080a300041bc8cab00a2330406a8ca71b0e32b407f8087198e10ec08a408781aa329c03ec013032632ba028c013195e00041bc8cab00a6015c0288ca701a632d40d78cc900fa331c0c68cad01fe04ac3f28859075e184c65993a506d658d203ec1af1992329c1d186d30cba199436e85fd0ad211142768469182501460098caf00020de41d18cab0da6197436e86df0d9a361c65680ff022a10e40c98cc709da55dc02885e5181e1e3c053405180020e243328657086a3314a2385211986129c616401380ae000406b80d1010e02ac9fb8ca7035e08346648cb3023632fc1bc8613002632ac0638cad01fe014403e83af08ce4f0a03ec11b197e12ec26484c7198e330c2ed83eb2649014605580d7002632ac02b93f701a2329c043820d196606bc664811b197e184c028800106f201240668ca900fa131c66183eb22c6501c65b82df1961031e000811b197e0de46c381991952331c264807da8fa233a009c0d70156021c9fb81af19920344653820d1966046c65f861300a20124a0e801280a300042fe803d00a22782009c0ab01ae021c0688ca7041a32cc9fb81af1992046c65f86130cce1b7c2fe8cad002632e41a08a5f065a32ea028c6051961004e009803b230202ac06b808701a2329c1068cb327ee06bc664811b197e184c00095b719621814369865d0cce1b7c2fe8cbb226a297c0cd80c50f1e2d345a4401381ae02ac656808701a2329c1068cb327ee06bc664811b197e184c02480010da6197433386df0bfa031cadb8cb10c0a004c4f0911f197644d452f819b02721e3c60a8b8c802702ac06b808701a2329c1068cb31962070400093f7035e332465480fd023632fc309837900a2015c01b807d00261eb442f87ef03364c5c1d781750aee331a063ccad041a32cc0d78cc90cce1b7c65c834101d632ec2fe832d14be184c06383cd197d03ae1068cb3035e332402485fd19760cb448a8a5f223e184c09d8b83197d02ae04380df0c0209b40558dd71a4235ec02480891b9a0584075811e82c318041368d7b270621ba08fc0df015634a40438dd7041a36546908dcd0da6199c36f8d470682377418882f9065a28e2075cdcd0072460443740ab8c02021c13680d100021b4c36681af015633ac6688605023e33740b081f319ca0d0c02693a505da06a4075874f19ae098c39c8c25075204fc63241a999ca33740d48001199a4f04665938303390d0e06880ab03e6339408f8cdd0002021c0d78ceb0c0209b466886050da617f43668cd30c260d0c3a48c92868706bc3998cea84c7339467586d30bfa))) (q (q (ReplayFast.packedGroup 6 0x38469484270aa234b2063c6d30bfa1b3411a836b050258da02bc05101aa034c69481af1a35014e029801300a2345400680571a5203540708ccd1a3647949448d310da617f4366836b0e9601f67678d7480af014c00980511a2a003402b8427255a4a242b3405780a234b40098d1500ab195c366805680a7004c0288d15001a033433286dd00aa014c698807d018e177c2f285e7010e131429a8d2d11ca30c203ec05100a620aa02ac0010712199432b86cd25124f64058855b0859014e00980511a2a003400083890da619743328657020634a406a8ccd28ae10b42ec8d2f0f1e029c3c08d2280a3199436e86570d9a014402a807d00a6031c2ef93d90bca179c29a84c501f2040e1f6886c81f31b3436e86d30e9a13a49dd8c3511ca0bda02bc76f0aa1014e006805501f2532c21391e500a6015c06686c30cba10a4080c6570d9a1dbca5e4053801a015407c94cb084e103406686c30046527c8f2807d00a2014c000860104da06bcb1a93a50202021c98c8b8302c206a46288dbb1b8250d467d4101835e1b4c36683eb0e96122c0d385a728a103e6028810102ce01541f580f9251201f436986dd0aa2147428a94c500ae046c08f410181f24a2403e805500a2003436986010d9a021c5c185511c1a37ec3e4810104da06bc3a78e1727aa07cc9f8410180a24a2407c85510202003402b86570cce09e401c93d504f9040602a8087170603e4000928900a200341388101297a36bc7068dfb01a61f246739457081a040c25593d51a15040e0008c2f185a30ec2b681931c29040636e8665293103e694480552646003203ec05100fa199c32b836706d64f3c13c407d80aa0034a6584271b6a003402a94cb084e4794028836b0aa2015e6d780d319cd0156028800d00fa015402b80391b4d02ae369865d0f1e029c000838927ae1e049ed8e0e80ab01f4300800d00aa09b40288369282d015603e8051001a00e46d3805480fb4f54028405786d60156a018cd501aa36aa028c00d00261b7436f860100a201f400980511a6a03fc0558765001a014c02b8055019a000436e86df01f2007c0118113015a1b0c9ff840d1aca04046a980d3199e046c6af837902ea040c1f681e10ae6355c59b81f1262a0a0c413884927d60c641c884770a9e0b2a0f8c013001a02ac0288d3501f21b7436f8113019a008c36187650202354c0698ccf02ea353c00f810303c235440e0811b1abe355c59b81f1100a1f9ca1b92b11ac5040e00980010712327408141e187da08ac8748d4282eb008c9ff8d6504e6340a081c013001a1b74332802327fe14ec6b287652311040636e866500464ffc29d8d6500020e24300826d035e32748c440f982ea0032028c00d002600041c485fd0c0204046b080f905420144026804f199e034c6a9826d035e32749e289e281f3004c0808d61001a180408180f9199e034c6a9826d03c103e60008013001a04046b094c11aca040c67884ad01f20334971840d00a6046c3ee8d5e83c30004a608d6519e212b41c481af193a2a4a080c00d0026180408040ab801a004c30080ab03c23584080c0d501c2333c6a980511b0e09b408041e1801a0334055949f2512004c00094c11aca07840818cf1095a2a620f0c0130bfa0a840288065009a013c4f88ccf278a034c5a08d5281570034055817580a20672075c44f079902ae0558013001a033436e86df0046044c36193ff2512359495880011ac6021c2538b83186e131c6af40ab8026003436e86df0c0201f66b080d501c2333c6a9805104da3484089939b2ca1014601c86010bfe499a006c05101b201f40758175010e2e0c0068da91a3603646d684c700020de40678cd50026354c369865d0dba1b7c36681e11b0e34ec07f8193022a02ac6d841e181b200041c481eb1519003600981e1001a0bb49d2836b1a2a354417c8d5a801b078402880cf00260034106836b199d00360f08175035e03ac0438b830026014c02b8055000207d41b58d631aa24f146af8379098e0ebca3f885d001a50ca0fac1e100260dac68a41e182ea06bc0758087170601f402880cf00261b4c2fe86cd2c6a1d3c9d281e1062207d46958d311a3e320413143118da61b343a78d570bfa358c6b493c504c71ce45c941f5ac6a4e9436981af0d9a1d3c0438b830bfa4eec5c98b7b2576131c262819319b90786b1a93a50da606bc366874f010e2e0c18881e12cb64eec55d81f505ea0bc46c741f5a51217f47678d3083c31b4c366874f0bfa06a46958d31190207840fa41a98da61b343a7826303510c46b1a93a516dd098e000838905ea364c6ce9639098e1ce463240878da61b7404384e883e7000491184ab2bf2343c9f0860518c906a66df82f51b2d058600086cd0da61d3c2fe81f3244606a495d81611c2107ce2fe8b7116e6077c9d041a9800212acafc93e116f505d6075807d00a2036406780db002635846948ce11b5608346ca836b1b7a58d417a8dbd1c021b4c32b86cd06d227cc3a68771014e1cdc3ca8b9881d7014406c80db002603ac6b08dab06d61b4c36681a907c2014406d80eb01b236ac0678ce1041a36546948dbd2c6a0bd45a08e0902ea1d2c39a8b8e8353014406d80eb0026358406c8dab06d6326c02880d901b636ac0678ce1041a4fb40bac05101b603646d580cf19c208346ca8d290bfa36f4b1a82f51491) (ReplayFast.packedGroup 6 0x1ec48498769047e0d3c4c3406985b24bdc16c806900d649a4194401788de019c0368573081a121c16c826303c2006400d806b0d52490c10383bf25ee005c4f7864112ed005e16c80172b06191200bc2d925ee005403381e10ae6032c03480172af21c6c0a084ea8d53019c0368573081a121c16c82630b2e16a42d1864513b627244e888c7112a21ac8b0863913dd1916036801b0ae60ef416c806900ce01ac3d089c122c227544ec863b0752189483a464183de3fac2228ff28c6300e401f8ea5082e388a2dcc66b086116ce15594e68ae7570c16c4563a66207646d045218df21c443b886550f110f0631583c089fb1bd493b426389fa0b6438886f9249a098c3ae8069002e0064035806d24d245843c4863b0cba464c3a482d10a66145227ec26312861e8c498440f83c2019c01e806b04a20aac0ec82bb1f410a2e0f7910e84ef15a42ea84d10e92225431195f484c7103c14594b104ee019c00d806b00da098c4df898b0e2246ac8b0899f090e26e41df863b08de18943f19075075226ba131c2771296103c14594b10df20784035806d0e321c448d591610c761d2427792690ad213f4131895d207e257a27ec989207e2682131c06b00da0a2c38c871122c218ec03394b12356121c207803f0d3e13f44c789cf071e098a27ec49305161c4420794b10df201ac036863b0e921f8c27792690ad240fc4c69495132d103e145827700d2019c035806d26b227a2145c93703c201a4033806b00da242c4a1892505160b6613b894a851713f41c7867b081a07840338039002a006401f806b00da190416c85a50b1e032c2439243040e18ac8428df51cc63a9c8378fe9114a24fc207828b29550b66035806d0c8201a428c862b071e00ec01e803f20e23bc47e28df5094612a439382d918b113f648e95a524550a8633e82a089f70fdc886957c89f30d7446a42778f2607843cd827712ca0bac4b0427784ee1e4c4a3427784ee1e5c0f0806700d60aec270894284ef1e6c3cb84f904ee241a27cc2ab1262250ca5884f903b224da27cc03d007e3e6448e8937071e249213bc35504ed105620a901289cf1be43b844e18df24a2a233c039007a09141a78f8e87230afc1cb41f3871e154c27441e189c2251c49b81e103e6241c1a884670df21dc4342891d0cde44fc0b68897124a14fc1c881d92a1a24b43cd85571261078648a894703c2243c23386f900d2005c00a801b00d601b489291930c76421c273827d0dc21374a70851529e247ac0c344f7892612220f0c1e1120e0e441ad84f9106a202c1a384f7126d13e61c8835b266113de11e8c750d6a473a27acc750d6a20d440591ce83c307844a344e9a4be463484a44e7861e080c3a392cc89c31e4c1c844cf8e124312233c467128511d61c781d91f85119e3cb839088af010c904442f8492080ca6d4423a71242521e0c62913c10e5e2fa917683e70d3c0f943958baa1e3a1c8c39121a2252a1c8c94b072201a400d806d25020e544dd897d12d61d6c16295e10a3a26d48f691fb0b4626bc8b085690b5626c427a89b90782267c24a83a9099e416a1cac395072e578455d4397872a57841654395a50201a403685af0a3a108c217839708ae12944b483950c8a25c21cac571092213dc1ca4457892213dc940897b0ae245844c28395a92e0e521cbc39723da25fa1cbd281094a0e5a217c5ab23f5108e940897500d2019c00b801b00d601b48fd90cd22c21c6c86989ed078205044e284f10b5626a41d48fed1e560be482d4397a3da25b21cac96f094a26021c8c94b2542252c94082490d5201a4033806b00da45843c690d3229d04b63408c1a80ff01fc067812d29c90d0e0ec8547071e3f0a188c5070bd90c1e06486ab05460a7433582030e610a862fa87b7100e473a140c6f323ed09f618782030e8e0c22133cc5d068e56fa131c46f2bd507d61c7909483e70ac413b41f18a0e44920f0c35504821a1ca0541a986f2017442f8307075500463028011250905d6073959a82c308ac1f192e6823f06f428a411b82f60b3ca774103844e0c2207ecc1d0355031eb128a9080a7014c063805314b61be407cc7a114c5015e386915680a71b24029957914c9014e0298a610df21e4c531405380a61e44531405380a629742fa86f914c22954364862b0f2e1e8c3388a65059646ac38c90cd222a294c52c82eb140e1a443ac83f70476549c62e40538df2298407e86f914c2295452e85570ab6296452880530ad257da029ca5514ba156c528838f0aae296424987590ed614fc37c8a610dca1b3c364805301f2046c081805709c6139c84690c1208a3bc439382d718b1046e3158a5c81f31be45308a5514ba1b9427780f90c56015a07cc6f9018f03f453040538df2298452a8a5d0dca188c07c8a65018e13bc02980578a7e015a063c62302061b3c36480c709c5044e33d935e820714fc37c8a6114aa29743728a57092213cc8fb8a510ab603f63d18a5a818f1be41f18a550c821be407c8a650c46298410780c700a503e69218636818f14fc52e86f914c2244c48b86e50aae156c52c8a5109260fd433d838f210a47dc9a1938b114a22b427d84f901b6223c43c87b90a5612dc3f6808101fa05ca02bc5570ab629641338a5080a71e6452d40518ace573c2b0400d8026014468a800d00a6015c666804928ae479494480c71a36)) (q (ReplayFast.packedGroup 6 0xdc2a383f50cea48bc4b5497f8ad217ba4bdc1bd0b2a06ec4bd85f092fb1bc415f861892f711ec2a549798e2e0c7c3a686d10ea206f48cb80f1128617c24bbc3130ea122d61af88b492eb1a9c8ac49738e2a4c9a4b8c6d1237925be2c285ec92db1c44a48496b89265542434c2e92362098234bc70b07521a5c2bb83f7092a21a42234015802a32624b4c01522c9259e00a8c8892cb0054a1c4963802a429a4b0c0152bf9025600a809492bf0054897495d802a2cba4abc01526c10b2600a82c892ab005485b440b802a102a474c01511d1254e00a90ce929700548b14947802a51024a1c015218d24fe00a938c926f005495b48a3802a228a498c01523a524b600a91fe924b00548ea4923802a475a04cc0150131247600a9144922f00548e64323802a0c8a48ac01522cd244e00a9168921f0054844490d802a422a483c0152259241600a9122893f005424f48e1802a438a46fc01521b900be00a802e80f7005403d441591be105481084132029105620b841491bf394c72884111c99237636b874c916b07bc45a425984b2095470e48d584b20954722443da0023ffc21e8e8a83530f240d448bf96320d7c1ae8b5e916b443c890926a913f082c928822b0ea1221e94095b2910700541f5915e8e371c6c89948718e2a509a0d8c755036121be3ac923e8023087400842e385820b8a401c215100521b63c989f690cf19ecab3485f8e0e535242ec7592ab521463788bc8909f150494648498dde57ca41fd56915a520b633e8df29057504c00044b98b4e12e2133c23d04cd209e1a395a88d0311ac6dc45c18d021702402c2b52a7d1ffe2cc96008fdf0fec9dc454f8a9e57ea3f6c6f32bdd116e355845a8fbb19ec9c547db8cf64cea3ecc35916551e561a38794853319eca8f4177879205da0bac29902e90ece2d083b28933126447047d5819e53923e4c6f322351eee38295ac8f631d64a8a47ad8d1a46da3d4c7572a31190e37a86428f2b1bd49e5474f8dd64ce239cc7592a8d1cde60180008e6b19d4aa54731802a0fbc11a91688e4f087ca1546bd828a03ec26480b927c5193e116836e8a4b19443278759092648fc29246a98f262772322c6f90eed151632285450a8226f2322c9b30a9e274a320c7a1140118e6027804b092e52ea318c4d1268a4212310c8c723d218e22a5c01521950ed600a83b48757528455e433589261c24347835b29e61b1c93f88f922ba1e14291833486c32b3c53a854b156102e63e888590172002c1d5432186424b32094c1292a5a0d822b9c8b5088d13ae184927d061912e600a86ab0e3e0eec31090b92c1607fc89691d3027613b2258d05d1d4210f4831446781ae518a221c0330062389a097c21505ea0c64416812e88330a241438fe6881f3a5474382851d410f060f78fe285b33eb499f904484c7009c015818683c3005436b86e12c36238401740cb806a4a92036c47308de2eaa035c6f90c4618943a480698e26297a033c4b90d7a12c201fc01500f6458c11a874a807b005407a90c722c61d2a01dc0150096462a01cd0631cbe104c82a401b9d560a3c7f840198dde152490694f6802f4ab4a848372802b005c13181e1003200544b2895d003601a200ac64100721e7400a403985b24584035806d0c75005600a86410f4200e400d846712aa103c4f24039802e0b644cc93591321006616c9161002e0f0400c801b13da18944f2401b89d60b6200cc9970c4a265200ac01b05b2458400b857300ce00e401f806b00da18ec20c801500ce07842b980cb1d46006403581e105b24584103801500ce15cc065803b007a3a247428e71050a0b8416f8e971d3e0d9474d401b8c82006403581e105b2458410380170ae600e4036801b12f6269c1a4863b134a189432292291cc1006e16c95830c8219cc349857300da006c8b083bf002e019c01c803f00d618ec2218419878218c431289ed0832265a318c01705b215cc0338039007e01b44f284191329110e00c806b03c2081c221898512fe0ea43188fee88871d541a4823f0c8a417c6f292830886442a322c03b007a0a241478fe11f263b247ea82df06ca3f72320c57300da006c16c9161077e006403581e1040e005403380cb04c626ac4f789e70c761894ac189c907523fbc7548631851e417a171c6f105c513ae2b98067007200fc0368419a4d24d9c32a8661263610d42eb848a85c70d2463c4017802e15cc13189ab05b21e843ce89a326b226a200bc2d904c6078400b89650f421e744b0935912c501a63ce8962802f0b64131801700d2255c3d0879d12a64d644aa406980d2019c0f0806b002e0aec0368573081a121c16c80150196006c92183bf08de106417184eb2046111480c4419807200f47118e7f04ae3a4a034c46f0ad2019c0f0806b002e0aec0368573081a121c01f806905c61064275901300ce01b42b9840d090e0b6413184172042165c2d1855c89d700f414482571f6d106616c826312ae1e842cb895285c700e472882891cb901a603381e100d6005c15d869f07e601b42b9840d090e00540658263007600e401e803f1d4a388c73f8e6f0c623a4c224841904ae0b84171886724e2255a00bc69f07e6019c0368573081a121c00a81e10196098c01d8039007a00fc237801719c63a947118e7f1cde337c318841905c20b7c1718e9d1d3201a42b4844910ce) (q (ReplayFast.packedGroup 6 0xd644e04291852223e417e84e110624cc450442fd852223f48c886f905fa0af415f8993062a2d5c4089192862b464437c83511392484c3b8865516ca0c5442d8b669327138457089c915b50bf627082fd138a2bd217ec29111fa464437c82fd23262724408c62318ba2e9a17ec2fd10222fe44e18a5e90230a4447e919110b6204404a88c58f362fda408c29111fa20445d28b572aaa1e6c4c942fd85fa2fdc4e18ba685fb1c4c14888fb22f223f4408919111ea1be44e78c5d068a188c3b8919322f61954189861f03ce23144c982fd137f1e6c5b142fd8e120bf24c9c0951752434458f4291937e0a444c9809513a6275438986f905820d1c99890b5139e059460049d393260a444eb82c113a5275e04a89d582ca2ea24e9c993137e1be41a39331216a274c60387110cee48445ff49d3937e264c1488165180227463128c74939f19f490849c98df258824c9c79b14dd0b262af8772852326fc37c829117ae264c4e7926b17d21c544e48ba506a20b243b88b630cb21c24a9e913117dd27261488bd7137e273c9358be90e2a19dc37c89c8939f19dc37c809517fa2e9438889c985820d1c99890b524222fda148c483137e1be44e482c1068e4cc485a82910cee1e6c5ed871124222f62148c9bf090627243cd9331216a0d1c16086f90cee0a4438a92112b063002148c4710d2219dc9988835115222dc85a834705821be414887172326484431186bb055630048688b2922c2236459642918cee4cc4419887d216a0d1c16086f905222da45f6870f13a2273c60349d18ae20ea485d8be6939f1c4c9088c00852311c43489331106621f4868829116522c4438789cf22c22cb24e7c571075242ec59342918cee4cc441a88a9116e2044405823d068e0aac46285b30d76079c311952317fe0a445b249c993921e6c04a8ba908e243443888b1f2b062e844e88571139d2746388831f243a45841e18a5f075241624e7cb57292245845d184cb14bd27264e18b9e938b2b844e1c79b0129270657c90d115ad26fe2708a0892ef188c4bb4423858231d49988623106a20cc3a89191102e0c4c21149bd8baa16742af49bb8dea0b0433d9085071e22949a190b50ca20cba4dcc9b90ba2174c83049b99ee617347b849b59fca17447ac49b3805600b416849b1803a513c0c349af942626b63cd8a1c93570afc5ab4803857e2d620e0c1c1100526a656f835915b1269e1ae835b15a92696184827d045618ea4d1cfab205a0b7c77149a18b2217b24ccc7150a0e25ec3a64997839e19b24cac4710d2d132e38781ef0752132c887498d843e3112498c5a112ad216e3128c5c8fff0b3c0bd833c8e07413c77b82e11f91061655f847314f102560c2924d012a2ad2102c70304091cee498836e812b26541a880950df21dc432d877323ce13840c2924d0abe0cfc0b6873a862b1c4c8c88c5d062a496239dc98d14390c5618a8703845208ac3a54315a6da081204acc05030a493455a87ff10b619f40ec80950eb226542498997133257e418a87030c561cea4cfc49307ea0e3c931945d131e22b42da8865083526669268ad0932f493430d8ad103b217d43a788a524c629e204ac0950926265204ac095132b493454d4095a49a0254527498f871e47d4931409590b649348a192a302da2634563900f0eb214fc56895f9131e02542938895232226463158c5c931f19f40ec85f50dee1bfc313929b0e76229445687f910f2463a4c6d24d0c36262e56381d9053229e242dd24d143906161a88897249a2a6c0c287ffa49a2b1a0c2c351131615649268a79071e19ec2ab8abf0dee14fc053835108e64a5450e9095114a22b442d886510f241a420d946115160fc4554909b0ffe16640c28acd0fde56d43129213149e46e49a947ef8dae0b3416787ef03c1262e368921893131c448b091cb0e950b8e1ac82e2924b0b041cb42478406091a1c0c3e907020e72460c5f7075223023ffc7ff2135214ea32841310a50b2616386f9124a43920dac6f9215502de3189239207d002610993050f9e02dc00380090369091e35194d3076e0324153824b048e0b2401781392525261e1ae92a892631be48bd874d0e620dc2466ca192662298216bc5f505c20b5ca87860c8fdf51a45fa958109c5186e1a890a2860f15241fb80192a36191ca6b40958ad24bdc2b780951599080606081b90349025604a856f0ada2a2a04ac0950ade15ac2b48201060e2c0c3d087a318e2138463743078ad21c842b5856f04020c1c15587a10f4631c4637831f22f6188c30d88cb18ce099c5e0445b8556099a183d5750d46534c115960b0e42556418383fb0fde117c1f6807b0266147c07881b705920b1c13181a0860f08041838c38861f117c1f6810c860f16bc1008bed0a8655d435194d30456188cb05960f0e425564249830f01824c3422f8403059203c403d8633060d0c3e2348461120e0fb409c89ff09190c1e647828118cd080639086a32ab2080204ac56d0ade15ac2b480950e4223343519559060e2cf4100d16f077604fc100960b126213b2183c7210d4655641879087040644ec1db83070192536c22d84650496250c16480f0919b15b42b785af182226b459a813f210e080c352929307720b2406295aa812b2d4463689f5012a30a239dc6e7119a1cea45ec759117926161fe8386930303bc243496b8062) (ReplayFast.packedGroup 6 0x5594036805f0f36296c1ad8a4480bf138437c8717063e464c462873b046a017c15d4017837a096c03682a90df21dc432a93670cb619648f384e106e20c4c1928327002e04a451f8a5512522a6c1af936d06760cfc1bf82ea802f096c37c87730aae1dc432a93670cb614fc8f3801714e217d451d8a7914da0afc1ad877d0f0221bc528889316460cfa00bc289002e096c37c87730aae1dc432a93670cde14fc2708067016e0fd41738781054a0b54a2e42e794ca0d1c50e42a589261d6437985f50efa1dfc3c0843c816f2ad452c835b1485019e144838f002e0dc4192825b0df21dcc2ab95b900da193c8f384e10ee219bc32d809506761d5c3be87810dae12d405b8a4306be1bcc5088a2b125e076415a8ec3122a0b5c2518fc0802f0dc4189825b0df21dcc2ab85af2b7201b4154864f23ce13843b8865526ce19bc29f872505120a9415f80171d6e3afc71580d7006a075c0ec8a0d0dea0b9c40d88791032464450487ed071e42144a88067073618b4b174017854a0afc37a85f506e20c4c00b82fd071e0f1c50e8a110eae1df43bf878109260fd421ec52524fd0f1e27e88ab21290bf637a85f5141229e453684fd0eae1df42499252802f0afc1b883130b5e005c17e8a0c86ff1b5c37082cf02fe0ad425a802f122a0e1c46f874885fb00cc0ec86431ea6390c06b814d124e18b43178c44854b28fc5028a43149e28ec0ec878128b90a2612d8a4706e20c9c15f86f90ee6155c03687710caa4d9c337853f23ce24ec5638a71155a2a4c3be878106be0fd424986f70a4a0bac3dd892d0bf62b0212dc6f90ee644942f190c883ff096c3028a1482530cac54d835b134903160398079057501b637c87710caa4d9c32d91e70ee60dbc1b9831f018a01b47d985e5261a14bc24183eb13aa1d2436b833b04b22992036c6f90ee219541b7837303720c94193831f00da062c9bc87d7031a062486c80c50c9e4d9c0948193812a2992094c78102521e0438186b9200a0b8476c41299d063e7c7638f911e0e0a2417c80fb028a04a2036c0c50c9e1be48f384e10ee2196c19f8373002e19549b381bd03fe29941b981bd0cb60cfc1b7831f0caa4d9c3c0825926f227540c9806d1cb6235481142598f3620a2036c06d174a11c45cf41ff95d61e6c57440c586e606f4062418f831e1ae435a8f4e831f3cfc3598f42818b0dbc18f83730c9e1be48f387710caa4d9c32d865905924f5412c8993053e4de406480c50316064c241911d0a7a127c24e81ff078a063c19682a51e7e3d0479e85bb13810a9619684830d723acc1708f38831f1be43b8825926f20dbc1b980e50192195432d829f13260b2406286590316064c24f81ff223a14f424e83c523ce0dfc241854b078e063c9ea831f0c9e138400b9367087a131c27f80470d720a947d78e591dca3c9482182fd142a086406c80fb028a0e3ca0644ff937e16ec82344c793821ae4823443da00a3ffc21e89c084b30dcc37c877305924f54195836f063e0c9c192864f23ce138400b87710caa4d9c32c8829112e131c12c85150a5e13fc21e89bd138913fe27086f90ee219549b3836f063e225c416864f23ce005c27f82a48a5f3ecc24644ff8df2479c27080170c9e1dc432a936706de0c7c2dd859d1389096644b832b105220b403983eb07c21f5c12c852f138a10f42dd82a59f5e095c72c4259912e0cac414882d09fe0a9429e89c50316096421ec5bb20010a96298819304b239247888fcd1d9a3a2c79d843d019e0be40a282a4898f1be43b8865526ce0cac1b7831f10520b24193832506260dcc32791e709c2005c32c84c700e61f5c30982c90df21dc432a936706560dbc18f8829098e01cc27088970c9e479c00b8773293614bc98689c50b6e16ec8254613878e225c9ea84ff0c26064c0c5853c8c270cac414882d04b23e5c7248f111f9a400c7668e8b135200d4067804301f6052c10882f909e2482227fc191031214f2263c4e10df21dc432a936706de0c7c44b882d06e64f5419383250c9e479c00b8725074206e42a587d70076013c93284c700920962263cfff1e223f348018ecd1ffa401c263861309fd27661ad8b1285931be48f382c884b3096414489d71e0a095c71a49d78f362c7212cc2591cfa095c71049d581924de24e9c6b52045271641688971cb5007619383250a96513c00e818726c5193e27081e5064a193a4e0c9c1138a0ea45bb835b18c127165b5835b184527065c3835b191926fe824832d1e8d26a64d28a9b06b6269e3cd8bb4934b2d645b8882715b9264e32d865521a9231637c91250e2e0c7c8c9921d0e76012c4d24897868e20b64d389a8905320a45e68b8b06b22d1a414c82916420d7c5ad482986ba0d6c58a47d7841623843898633271e1872157c29106b626fc148835b05fa1be41579192863308f41a3872503b2099c471882d0c860ab485a814f06660c6441487d725c90abe37c855f0ede19bc3118717047a0d1c39288c503b2099c4718c5d105a190c15682af216a22bc0a78333101a0c6413094891051204638b831f0e7501a633b81d911c6216c0344315844a0794159829e85fb138417e8ae1132602541a8889706be2b5c89f81830abd0bf62708af505fa2b6c89284ef062a2be4270879b15e90c5617e8adb22c24d9c57b86a715da11c4ac2958315e61a5c57842fd86b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc24100825f809a08ac03d406d845601ec0dc8715027e465c49684ea8053097c38a801706a2138437c8a07140a1d6c160806d245646542838a090c461d349cd935d00522872036c4e100d9097e27081f100d9061615f805680db560c4d7402986b61c2450a84b50bea1bcc1c790851dd2414ca8e88a4802f138400b8a150bea1be43b980290aae09dc3b886550a7e1bd40368909141a0e3c12f8a0f030a20442489461140a4d54439425f8f0e26b20c2c6f90ee600a42ab801704ee138450a87570eb602545738aeb24661c444758ae280db138400b86f90ee600a42ab8a12802f1be43b980290aae005c3b8866f00da061412f8a5b18ea0e6c389939284bf01b40ec80170df21dcc014855723ce0a443b8866f0f36097c998839b106a1c448c88289a4c62a6a12fc017005201b40c286f90ee6155c8f382910f36076437a87710caa097c1c7926314ca22b43c388792be2295a12fc029030a1e6ca6c8bb884b71244267418580521be43b98557002e479c0c2829084a71c4c8bd4185812a1e6c4e4809500da1be43b980290aae005c3b886590cae479c3ab85f50a7e1bd40ec8a91148a0e3c931868f057e1c2445288ad0ff223d443284910f0a1cd454f856915021c549ab90af0fdd01b637c87730052155c187825280d7054c3934029805201ac37c87710caa01b49b38c7c80db00a4035806d0f3631ca035c06b00da00a400b86f90ee219bc5558185138629620c2c9d107361c4c557406d80d600a40c280170df21dc4337865723ce13843ae806d0e2a07c48ca8507096a041499f8aad0dea07641578a8f148629641c780951f5a3b0c7e08d770e12128c16b406d80522ab437c806b0052061400b87730a7e17d437a81d9151e2a749318491114a46444c790b509de4cc48928a591486025415f870f0eae2112035c02909c22842014c0290df21dc432d833f00da01ac129c6f90ee219549b38ac680db01ac12f8759002e1be43b8866f00da0b0499882fd10661bec3888715072e1254554406d94aa097c0ec806b030a1be43b8865528ba15a49008a6480d7097c0c283f50eb21be43b8866f0ee614fc8f384e1051201b42fa86f503b21a3c52a8493071e498c4c787db114a13bc3db81b500d6094c7da933d05b101b612f82890ef2061400b86f90ee614fc4c18bb70d1e124c3cd8bc704b62d74384920f00da15e44cc8bbc861f1e6c55b4289802e4cc441b87b3106a08f416081850df21dc433786590caa1dcc29f91e70f360a241878a9309a20cd649d857b0af22a0c4cc8aa0861f4cc441a880b047a0d1c2fa8c75239e1ac445e4289a3221de41fa875905121bdc24984d12b221eec2bc81f50ad227ac60f8c87250e0eec187428998861a3cacf425f89c2097c144825b08450a2600b825f0512138419a44238f36284a19ac7790df2479c24f42898af215ec2b486f923ce1dcc2af84e1030a1be43b8866f0caa1dcc29f8a0f0e2a285437a83f50512141c5074289837a28543a687490be20c9431183ed08d618ec9a19559071e25ec57d425f8a42138450e41c9858a0cd20c2c1850052005c37c87710cb6479c2708a0914e20abc19f8a50836b079499f83250ea1061601486f923ce29b400b86f923ce1384392818504ee141c0da8a6b14a2246c504891f14e215e4383825f051106d637c87710cb60cfa0c2c0170df2479c14886f90ee219548f387730baa480453c40298df21dcc8f3855f030a1be43b88655005215a49008773036a13bc270816d0a7e141c0e482c90dee5444249889310ea12bc1c78ac70af22a82164ca9b0af22a320e4ca8f153a2ab450886f7092207644c741858df21dc432a80290ad248043b981b523ce005c29f82910a0e29b40b6818514f100a637c8773036a4da400b802905921754211418594d61a3c42f402989c2078c0128029039206121cdc2c105fb0d1c2b142d5a46e061a144c68f0f0906d60da82c884ef005c37c91e7052106d614484e10df2479c0b6801709fe06d404a85970b220e6c17e41b589fe1be43b982890ad24494270816d002e14fc3bc81b50b2210f417e869b10be131c54641b58ef213fc37c8773051215a4270912523ce05b400b853f036a1b5c24f87490c4614942b4853f0c9209dc452870918ba29c416a8a9284ef28fc51d8277148d14965478a6d155a0e3c84288ad10ca1cd453f44ff8b2a0a22263d2750f6623fc42f87850e12290216ac68f241d0a2637c877105aa131c144877323ce25ec2af447b88fa11ec03d44c78cb21954024804f08d10b562708289064a0794870801705aa108a24fca09143a28345088a050d1e1c2490744239dda41041708fba85ab1be48f384e105921dc432a92010ee605b400b82d5084617c221eca8314160abc52944238cb63ecc96d91950e921b5c19d82fd06fe0e6e54d898b14390dfe2bc857b14f90bf655a8a9d142229fcb068a5885ab06f416442af868e108a152c5d30ba241ea144c6f923ce1dcc2af82890bb20dc2144c6f90ee61d4414483ed23ce4d1c2af42898ea21be43a6871321ae0dba0c2c1b5030d02de537846f150101b65e884891759019e1af8a2080bf0b0415740178df21dc432a936700be2b1c27086f90ee219549b3865b0ee6479c00b855f2aca017c3278a79143a2a6c1c781d905ce06147d695331f5d017e37c87710cb61dcc8f380170abe) (ReplayFast.packedGroup 6 0xaac24f40e5802e1be43b7868506a20c7c32a9367065e06da02fc02500bd030e32a861f0c3a073447083bd040a030c9bc402b857a14541f0861d005501b60e682088057506c0724029802e1be43b7865706ce0d9418f8327064a0c4c00e835109c21d7401586230e7e1b8c15e89b304b200a403680e5898e284a036c6f90ede1a1400b8367036900a600e8325064e0c7c00b836506ce1be43b7802b0eba195c39f86e306a226cc12c80290caa4d9c32d83a100da18ec1f680e5053e0734651406d89c2005c1a8801d064a0c9c18f836506ce1be43b7865526ce00ac39f875d0cae00a437189b304b21a1432c86332ab2152c2049225077a01b429a853b08ba113ca7680f680db072c0364409817e4de21d0c75d0df21dbc32b86e30cb6196432a8829053e073410482d10c660444a27853b00d9096639f86550be60fb490b9559076a11ec07483bd26f24892015c0170df21dbc32a93670d0a0c7c1a887490e2600ac12c83a1036d0e5e52f89ab174e0e5c57043a184b21be43a48713065d0e7e52f8803176e0e5e3128642825304a41ad82c116e20cc635a8642865f005c37c876f0caa4d9c18f831306a20d1427082af065e0b545248a05148e1894160864285ab0d6c1628ac705aa2872157c01706a22a6c52a826386b628fa12cc6f90e921c4c00b876f0caa4d9c18f8313003a0d441a284e104b2098c5068a55055e2a4a131c263065f281c51c8a5d057e0b561c783c684c71bdc131825b942a2b1c5238ac1154208f42fb825a84c70abc1c78a170c4a415a12cc6f90ede1a1400b835109c229445398a7113a228220dac1b504b2153414842599eea174483341b7947629e41ad8a50836b1be43b7865526ce06d2016c359149d00ae00b86f90ede19549b386850cb619641b38365063e0c941a8908d07420e7c1f2802d0be6082414f802b081214ec2d08199036e0964072c0170df21dbc32a93670d0a0d9c18f835101ca098c52883311445098e2a6883c81cb005c1a88a9b01ca295212cc01706ce17cc37c876f0d0a0d442708291087a11cc25885c320c100ae37c876f0cb6195400b8365064a0c7c342839f005a082414f8327003a00ac0a0836707420f942f984e126ce0c4c1a8834504c606842b48259105213fc24f9393072d096600b8367063e1be43b78685073e196c32a8365064a00b4104829f07420f942f99367065e096400b834509c20b5441641b7905206da2b1cf350ba63d32297c5bb0b7e3cca292c2a92639096600b835114be096400b835117a2189429242d585aa0d741ac8b972c3e2e42197c4e1135a1e6c148801d002e0d4455a8a65068a0b0411e832f106e1ecc4638aa8872f0d141e08c75072e2ada292c01706a20d142708aeb17a23ef459245218e121c143838b788a072a1451287d9147913fe5c28c8716861f645e344c7868a190c55b43c19442281c7de8a5c86630d641ae8b6885ab275c1ad8a3684fb53a44ae41b7890602dc5228a2d07822ae2036c06d033a03042d6416b836e05aa13bc3d70a0507c6073807a8397044416a4097812e38bc06f8e26812f036c06b8eb880530c9c39f9320803b09dcac180290e2a005c1a8834509c21be43ae84c703e2465428381bd0b22072c311874d0bda17c4189832506ca1db41f6827d003a05b4b1380e90222069404b8187024a009487c8a9b053a03941988add16263ef45b84331858a1c244108330898f560c01484b995361e6c5484319858231d41ad831884ef005c1a8802914a906d63cd8a9a81cb0d744ec406da6c6069c0d080e500f5017e01182d0805306d42d7806d00521c5400b83450df209dc25a82fd00be11cc25c8483098e07641c78fbe898f06d43cd9583158d12e638a84b5058208f42d284b9213605b419990b5139e0e5a25cc54d0b5e157c23a8396894722f444a405f8e2a09dc1608029047a06d42d7806d002e0d1437c8a71139e223c85a833302da128c2d2909b00be29e2251ca672afa29b43cd958914f10e5e3cd8ac685fb13840f2933f064a45ea13bc1b500da00a400b835114a229740ec9263115a21948348a530b4a09da0dac01706a206d452d8715005207c437c91950c46141c3a68313002e0d441a28a39057e190c52e41b580521c5400b8351068a1be411e81b5232a141c311874d06260d9c9ae81cb0582190c4d0853f0b2217c41f6827d02da0ccc41b87b3155a2b1c19a927484fb068c074801c8397155c4b741b5805201b438a8017068a13840da8a6f058208f438a86f9156e12d40ec89cf071e42d41e38333062605b48bd909b267e120c05b8fbe836b29bc37b84e10df2157c55584930a8e2adc25a81d9071e263c7e184ef036901b60e594b1160200a40e594b1002e19dc1a88a5b0df247bc55589350e2a0d1417e8a45224a0c7c8c9850b0a1a0e5c1ae8a2d027e0c2413e806c872f0e6c55b42fd8582124c3ac943b0e1220cc1cb8ab68397005c1a881cb2b0609de3cd8a648397560c37c91ef03961e6c55a41cb89261bdc01481cb047a1d6c3cd8a8b0d2255f41fb88952b3e2b1a0e5c2c10eb61a1438a8017068a1be43ae82770f36293c0e5912b159a17dc38682d98ff2273c56341cb929e293c2d383fb03ce0b6456686a3097242841dd81cb244d0b663ad868d24ba1c3430c88330746469c85c8a3684ef169c37c9125063e464c09f850b0a1a)) (q (ReplayFast.packedGroup 6 0x29442708a070dee007c3ae85fd0e261d3408282fd14ba56042fa81d901ee0e3c7618fa505a62292015c6f9245600e437b801f003a13843ad82c1005628745078a0909221c1c0948a170e2645ec50a86232b8d04a638384910bee1fe445295e3142900ae160875b0df248ac01c86f7003e007400b83450cee08f4015853f0aae06fc0948a6b14da12443838579040a29cca9487bb106623ec1fb8333130e299c0b694f105d50816389806d14e104a600e801f00721bdc37c922b0eb60b0433b823d005614fc2ab81bf02522a7424983f50f762a8c389874d22f6094c5504129802e007400f80390dee1be4915875b058219dc11e802b0a7e155c0df834509220964102892f155e17dca9484cf1066290c998912506ba143c094420584b2007400f80390dee1be4915875b058219dc11e802b0a7e155c0df870709221a3c2bc83f5241e1eec1ad835d040a250452482eb037a44948cb82b31229096600b801d003e00e437b86f924561d6c1608677047a00ac29f8557037e1c1c248868f068a1c4c3a6917b00da18d449d8aad066a2454102920e837f1be453c8aa918b62ad41fa81bf159a1c4c3a6917b158e094e2778623050106fe2fb868d2a9d06d60ec91cf2342498a015c23d05821d6c37c922b00721bdc00e8017068a1dbc32d802b14f22aa4563838f092217d484a88a5115e1fe4406870b0e1e16cc8e78acd149e1494175402b847a19dc160875b0df248ac01c801d002e0d14347802b154229ac2fa81d924c6229485a87b706660fcc1fa816d14fa14e454e402b8d1e19dc16086f9245600e437b8017068a1244383802b224a1c5c8c9851100da29c449d81b50bee2b0431a8915037e0814b0686c5150623e423d897f0f0908160df801f06ba0dd415a82ea836b08f43ad88d3108a20cc3d488bd06662a0caa68aac80db0b043ad806c80571c1c01c849105821d6c37c922b0dee00ac5238a3b0bea0764939402b8e0e00e4248868f047a1bdc00f801d002e0d441a284e10df250ec1ad84cf22ba58342fa8901150600ac49d87850e2615a43a6917b037a17bc31a8946825300a4175403989c2283401c801706a2295207bcc5d10b6188c1298a5e8073007c5498a9b01ee1c4c01c8a9481ef19c437c917b0c460c6201cca93153619c437c89d10c4a0abc38b83188053144449691ba804317d4267401f8042005c00f831f062600741a284e1005200e48689161140a285c3ec8a02807300e45028a0f0a3e1be450e835b0af226bc915849e807328745088557084500a601086770052005c1b2831f064e0c9400e8351068a138401c80f702520c4c01582c50662209a094c6770df21c4c0948aa915420d6c1cd41298dee124438781290bea2b1c49d835b0f3658346d18ab715061ae423d8dda82530b1411e875b099e0b6207bc75b0df2293c52084910e0e1bdc16080f70e26291c036c5f500d903de16086f7149e290438384910eb60c4c52485f70d8e207427e802a8073008411e867700521d6c00b8365063e0c4c00e83450df2434438893670f16458435385690a0600e45208a49143e124446086f7058217dc3858a3b108a47bc42e8a4280731d6c162803914620bac5168a29265e17dc38584f109220ea4468887b220500e6162875b05560d643ec91a71b462a8c62a88328053008400b831f06260d140148a9b147e43448b08a270fb22a52014c021063e098c00e831f0052148434787790042007c2708a0d26621e6c8ae8a911202155c3c282c9151d00a62708a0d002e138418f877900420c4c1a286770252138400b871306a21be401c4021802e007c18f801d06a20d14270802115ca03dc5dc82050e262edc33b8bb10df200a424a81b4840b0c4c1cf41b5836a2eca0e5c6150f8106d62ab89a681ef0c7c1899161073d008600b8365063e00741a884e1004243449b3916124a21a2c3538a5f0dee295c5038a391442294c248870b05560afc0f783a91b121862010c021002e0d4452e40e58af21342010c4e1002e0d141a88313063e00845328a512962030e3cd8a5a80430e3c5038a39057e0f1a00fc017063e0c4c00e8351068a138437c876f0caa19bc3429367003e123c36a8021036e0abc0618a6514ae281c51c8a5d0eae1bdc0ec82bf0e0e17d43fc88e281870b545028a47071e0b041e3406d8ff24842014c7570bea200c5d892110dea1c1c3fc4021864a005c27081e527361be43b78685003e2fd436a848f0caa4d9c337836706ca0c7c1a883450072008450a8ac7148e2974538823d0f3600a437b84cf00da12b467f402180420e3c7b7806d0b964152036d0091dd200a425490530e8e1ad482b40218042294201cca0d14aa0e6c549402b94ba1bdc12d4029a57e3dd47758fb9201a415406e814d04320e3c1c689391889007e00b86f90ede19549b384e10d0a195c18f8327062600741a8875d005256043a087470dc6017c057801f0a2a00ac1f083eb0c3a039414880390a9a12e200fc01709c21be43b7868506a20c7c3ae865700521d0437189b3064a1d1c32a93670cde196c32c836706ca0c9c189801d068a143c061806d053e0394175801f072e29c4010c39b1411007e371805f2b02007c0a082d1004203dc2ed89690a6a072c0ce40f7815e17bc20a85690b1603da00fc6e300be02bcac0801f263e044429d819d12d217bc20a856901ef) (ReplayFast.packedGroup 6 0x98a219c79d15310ff635c843c84c7165c131439d886e1a1421983fd073913ae4728a8c84c7098c85f911702ca144a18ccfa10d663e6a131c5130e2242fc45c82630b464334275852f002e1e2418c854b07ce184a18cc513002e144c38887890ac21cfc18c9506873715841cd473f8a261c443c4819d02ba14541f3921d0c271584a8344eb8a261c442d18263002e1e242b0930283631bbc0d8446787ee1f02204d0ed08cd0e6ea5e82c8871b03741c6428f9dea1ae476b42438d12090c13d40d388120e6a004d0210012034c75541c19e323fe41478fd303823e72227c31f09d50cbe1b9837101da252a196c3ad065e2e22131c597217e1b14289826309de05942d1855f089e46fc3589161253a3d2c8269063065a1af43d08612889f1be43b9400980124082211c6b9089d0cc621186b506611b8e35a8f2e89d74a04275432f8f460cba131c2630b2e144a1e0c6e31f010c861e086b506411cee1d68acf0f462af200dc01b20c51c9e1b294c48e0736bc30ac6b51c2d087e10f914684c74ac413142c98c2a0b22371c6b91ec11b1e48e83568c2b1ae430a46c587d61232350c0170acd1a067c08eb91c7e0b447bc445f9d261ad4756426b8d723a32131c71102ca43342d18597291642fc13182bb04d60d541b2855d17be120c358845e84c7098c2cb81650b461c443c486550abe52cc5ef92d509061ac416446158d6640a2164d0210d6a41fa131c5970b461c443c486a12916059486684ef06ce0b24105826288bf3f1c30a8ef4807f039c01f44198f4228d2207c63500f5098e24181910612098a147c419081e0a3c80643cba7221a0435a8daa86fb3e141e54149886e0fec1f3839d06fa117a004cf2d20723fc47558149001116e632d85b8885b195c332842c886b195c332843485ab4db43ff82d489c3199c5ba428f851e3f4a004c2f5001101ce039806f0a31131e0ae8334843b131c2708f95043a3fea03fce6700fe3aaa194c169065107c611a81f08d7b2af41a48a5a88331064207402ba75600aa036d0231daa3a4c728901900da3c5a13fc6570cce09fa131c6b10a76098a056d49d01591ac605b847308e2299a13ad3d1273909a613482748d5308f49ee466f838e078a327c64f20c9118e48384628c9f40ec1788f2e8c932e242388b6c882b105478b42f99e3a40b417c8fd680bf017c3714621829a451a30fd4fb2055023e77790ef011d185616f90388c27297c5df8baf0d2e2f122e7c033006e00c471640d181a2173a263c4e1098d034606e80d08b9f034407080d91c7d158e64e9653142914ee29d90331e4e0bd47f1453b8a763c7c1778f0c8a770bc417c8fd88a730bc417c8fda8a5f16ac9f544eb8e3a13aa292c5ff235112e601b80df0971148606e80df2049102606e840887371024070839a89c3088410c821f05fa3ea222ec4e108b9140e28190170792407a281c3d5079e404227fc0cd091a0342263c4c705fb43c417e44e187a20f6480b44c78436088c7d044b987a2311212ac255142912c6346949489530134113807a854b16fc152449f8f361aa2247d3cd157507c602481f088bb40941ea9012889f1acc78d443d9d261acc74b44239cae1acc72840d181a2035c06f8e5081a338f406d8f5e819f034473b80cf1c7910567fb82f12015000e81280032031038e02480e300f5102696292c11d250f2e7af86b31ec90f0676d86b31da90ef676c8e6d088a3b4a068c0d701a2387a1d0c3a113f21e5c50043ad8f3a1e8455d43a18f261e744fe439f8d4a55621cdc0d31cf10e5e011814084ef173c13b425784ae02921c6c0d301b2386a001c04700050cd6084814086631ae4734432f95761e845cc43218d723be218cc16728cd0c3e32b866508610bf617e830f0442084c7ee430f85fa3f2c10b8ffa85fb0854111821f1fa90b6616e82e11f4504561bc811485ab496c017426785820d1c13395bd0c850a1e35a8efe80130a1c00441458a5e158a097c149025d003e0a381451d69001e8c384ab000e003c42942d3879610ec35e42d1895a105c534406d888a01b2164d0cd25ee064427542b38f9e516a157c4a514f50a7e3cb8a64852304d40b54263947a29145208a43132a292212dca2b145a288c5128a290c4228c212cc79f15a1094e56982058f422afa0fcc793149d06fe24a9215259504a62839128820b1524ab690fd241503de00b8aba818701244b4406d819e1af2034c3791086213497d83ac80730f94985402b8cca1974231401f82ce145200ec0751671005e00f80170e22487437c874d21a2007427093670f161954a5985d5217e145403a81672bb900a62878028802f0074015810501ee0414270801706a200e4015806905821bdc1a28491084601b438b8713018501b608287070072124400b8351005601a437b83450df219dc036830e820b138400b8351003a007c01c802b00d21bdc37c8a1d15522b1c2488105159a1c4c3a6917b243a1454311816725e2099a082c5f505821d6c385950f10b503de3cd8a9e81871d6c06195290f362ae2061c8330f362914a1d8a1280d3030c532402b8072007400b8351068a138437c802b14ca281c52b80f714be17dc03482bd057e28e489291930a1e188c31d83c103f20c82034c70709221d5c37c86f70ff222940348a5c81ef005c1a8802b14ca007452b8707007212443ab86f92456))) (q (q (ReplayFast.packedGroup 6 0x3a421c945b1ce90046699840d084a0294a43825704a239d4784881b0cde1132001c00925620c8413181470086022425d88cf0fce1f843f287df0ffa212c08780ff0116000c06680df0a42527c97191dd28de0042001d2b1064200cc3f88003204a174c0d940038d6609cc02d845d0812000a139c6b30f5e032c10b83191fa209cc11240ff84c612ec9588321119e1f7c3f880fe821f098c25d800925620c8446787df0fe2051c04480dd01fe1ae435a81b31c1616fc06a853128f2043c37c8532881310aca3440ff828e43ac198408980124ac428584bb011203f41be930901fe38f47988eb5119e1f843f2916b0fa2216420480cd019e13fc88b84210872114c7ad848d82ee3d72204d463081a1b1424180e908724b0c73b40ff81fe1ad479b40ff850e036407f42878d6a390207fc6b51c823af446787e10fca45ac3e894632812103415586c50faa03a473d40fd90763c0a044c50b00124ac40449309097603f406680d701ba033c88b848d0ede38e421c8453084203fc72781151c9903f600492b10a16022498484bb050e103407e42878d060a1c0a381ab02571fc43f987df22d6511409540fd8d8a120c07485a7033d022600484bb04c60c8446787e70fc21ff442580fd019a037406f852101a2034ca2b91e5011251bc86d8011881a09448098011063103f613184bb01f90a1e143842308111a0e3b781470e261a0c71c47138e261ad471d476f9c661ad471b4423829a3abc35a8eb084c7108c13140fd81f6053407e4713828e1a0e07f80fd81fa04aa327c8cf1c6116ae410879b0f42303220ac64f0d6a10521e0c14d07810bf62cb85aa84af036412b427782aa09da081c31b020500ae01582fc89c3197427046818a0e25ca32cc7150fc512662d194fe8807100c24c46558e26228a01ec3eb00790bde8e882f68a8b0904a8944018b4e4dda1e7c7590d050f0606b955285931e845ea414982921e6c6c84149ac522e72004c14906ce00220a4c00902d2560c0a494d10a3a0fac1be88530b960b22147c1a529ea04240174149802e122a0a2c655168a1e4c5a34009ab060024401406b879201aa004cdb50eba002400b944b06ea059c28e835507d60f9c92386c3255a541c20086850cd904d632f866908d100269588008811f1e5c50c40098012564c09a828f0b4e16940a483cf011e059c28e94d107ce0b24943885a811f03440638145078254bc3d4832106fa150404743cf851e169440e43c1878216fc3ec428f851e122a168c78910050a3e09a82d1086e005ca9782c9051e1ac41e741358012151409a80f30d8a0fac0b3851d10fe169440146558f3620b209ac5450b4a169c1f581a10caa04d4060851d0d8a21fc40146558b4a169c0cf8655102515168a0848310fe122eac18802881715144db89dd0a9227320eec3eb01e6122a004c00903160dd20bed58322950026ac18008815b512c8a080ac801300242ce913d02fa51ac1ba417d8012427c2ce913d0906441432c849702fa07748a5876f0d021b240c4816727ca13b20eed1050cd619642ce9599092e142c28686392966102c1ab827b03ba42cc03d40098012512c426949f222a452a426c009289621342d3885f02ce1474032807912bd217e004884d1026169c0d248138b4e04d426e88130a39216e14782750dc52136004884d2a5e4da48a082d1086e0b24340818d051e15bc358906c8d034504a9782c922820b4421b93690d621a042e5885395761e5c807484da296002600485a70cab1954401482d8f422d5232ac71522f652cc43f86550cb21194234930d07765812410cbfb0f262ff240ec01710050026004818906e9002600b881d0a1a142c392936906ea06340dc855100120e6a40ed11701e60dd240dc0e9222d0bf6332865d08c9087617e821c90231d8c937480d919e15ee3f087e522d61f4405182ab0fa915be2bd880d151615bc53f480d8ada15d455a457b957e2a042bd8aaa8c830bc41778f0e82934c0c0a4449f8612097c8c941c1893e19044ef40d5a1fe274c840400984be035400494550d720702401c39d0fdf1e84a49439d957e1e4c55e42d187ce0e74ac0428f86420b4419840d585921f64147825f00121ae474a8f1901aa406a3ecd0270d7241f23ebc8bf0fae2f4c1ac8b9a8faf22fc5a947c19a4a253a1bfc7c106fe29fc2be8a9c8f832aa455a857715151eee2ff85fd0cca197485847a995621e5c55a479f9dce3b7c16d8ec48f1b053476f477f806643d208ec11d0619184e1f58612887b29ec544854914fd0b4e35c90ff087a407c78d80d581aa0b4a3bed2e3033d1cfe1a7910884870774121444f9f1a39ec2228f7c850f0a1c77e43cf8dc61ad4809406da04a01b41e790188037113c00d91fb25ee144c0398975037a56340ae8de28dc7405c35c906e8c2703a424345abaaf21e3436b928e8abb19cc33a8a76871b309c1fb8c7e819f0e34067452f87ea0062227c01b24d10ff61b8823306510cbe1fe845e8037165c00d42638dc63c5a00dc5130b2e006a0b2c001188a12e41e48df68037006c85f8165222d096e3d08a4c8037006c3a383ef04c606348b090d706e9006e131852f0e221e2400d825b002e168c45c94790736541c97483e7065d096e00b94792605006e38882630b5645840cc90cd0b46065ca4580170aba2f7c227820b0d62006c12d452f831a) (ReplayFast.packedGroup 6 0x11d456140b994ca129452740a58002105c2088cc08147028c61f854317c5028e2a0854d17e5024e00083d5079237fa02fc4930965016615f81b080a3287453c81f3158d01261718a36806700041c493f91ad2382466494491a61002e053879b10a5000e245803309b201240018355002e43340054049891600fe00b806c8067122c00b935100d90046a4392d90fa9003e024803e8017031400e851c801300243d0879b1855002661187931841000e001800900160f2c1f5800f002e004402f851c80230fac620400f8012000c00583cb0126003c0be83eb0da61b74366850d0e96159ca3c832509da00441e6400f8c0217fc025800e8017002400185fd0c6e4e5c30085ff002e002c007c9550ac1002e00480030bfa002c31b400380120144001816729a200cc0c687430e8e0fbc00b8567001e1c5400b8561092e20443b081110c724d5c2b383ff0f161c9425d81890372060424f84ed04be01ec846829d00b205240a2853b0d72028c414835906be0b22051cf131fea04bc7e74059884a016497e400b802e002a019c00300a2059c01994d081270024005c00b0acd022655d82cb17c102165458797150d0146001805129a2017e0b4837480b311444cb81e080a34b54001403380121a840048a2f002e1582008c5a508f2070403d40038006004400483eb0a3a05a462083748023004400180090abe56240364011802204fc004805909b6137c26a8003289600cc0c4805106aa0d443ae876b00be1b0a019c0030022136c01980d480b3004426d800302ba562c98d85b901aa00cc0c480588023000c00885a900db214c034c7a300b71e6c56840118022000ca25805b06aa05f202dd1e5293e069a008c0030012035420684bb006631041f083e70b724c6c02c93690316004202cd583001228bc1cd875d0eda19b41fd856e80670df42df80c68007002428587150a1a000c019930901e60774a5a83670b4e108400b874b08061584b0e8961213624c403d8243261d00ce00486a10012000c01984d509b6005c0c4805080670024001871500660d9c00b874b0ac21b3c2ce84ec80230cc41318321002201b435982d28067098c0048003001e1c5495883210976135c06a83672b06005c3a58561119e1b4428f87e9061a1fbc42081490afe160420a8781088209aa008c6b9101a117a007c0170316002e51785608007143428580090976000c26d84dd00161a84958837d26121034212841f08423ddc00780111c7a3d947b18f5d1eb639dc222803280230a1c35a8f7d1ef639ec227817710ae210c8b587cf01460aac05d400f86fa206c06184590872003c6aa8f651eba3d6c226837902ee215c42592851ea209a4337400f841e110c14380d90d6a3af47be8f7b02ee022442b814f22d63da412b822f1ea9002e00486a1081a142c004800b2612000c26e84db2562004402c800f1cae035c042861f24523a5a007c0092562000c26d84dd0a16002c984840d002201642108503084a107c25d805b019e003c0a68e291da20ef4736803380d20aca007c0470b9e003c7268e5506f216fc019400f83561fc43f9885522d6212ca43800f1d1d016e26e85030b9e136c28687150976206c0618439041e029402d814d02a633e40498eca814b393472a80690b7e22742c187811c95016e02380d7228d01667278ed3203a035c0a685bf035a1f143f98f3d22d6521c0ca8e9080231084206850b2612137426d850d0976037435a805b010a004402c814d1c623bc47388efb06f211143e9945a80231ad406e85cf002239ac7318e250b7e0f2422280b90fed004602386b5014a03341e480111ce2111477d4011a382004406587f2819b41cc2228ea6814b1ad406e80a502ee022442b80cb855a507a052d0731de23a9c2df83c0810b108420f8425081a142c98484db0a1a1c5440d80c30872083c042814d02a634447708093889a1d144388093263e073c0f040858b9e02240428e628113011c0d44085a0e616fc3e281951e89016e7798e6520ee05348e085bf0fe61f148b58f49290e0654754401181ba451a007c37925f60eba005c0092562000c26d80d509ba143428584bb001e004435080d50b7e1034215805b204a148480f800b0dc5016e06a85bf0d6649a48058781157d00ce04281b2802316fc9588321029a00cc06e86b50d7206cc83a87f10fea215400886e308565602008c04702ee0f2422287bd1d5a083c071400f81aa16fc190814d066203440d587f322d6003c20686a0801f1f14a43818f032a0cba005c43b2479000e00492b10a1612ec001837d01fa4c24350840d0842110c021837d00163d9475a800f1eb6233c1ea87e510b2004406680cf222e10e4229848c80233d9406587bf1ea2085c8788f5680170a1c35a8ebd1ef6233c3f2857b10b239ec40d843908a605dc7be4003800600243508421081a142c98492b10976002c008805b019a035c06791171c52393421c845301f60454727408587aa1fcc3fa884b0f7a18bc1c9405b828e06ac3f8812b0fbe233c71440118a164c24958840d0976037435a814703561fc409587df0c9d002e958834508461dbc06b80111e361ab40d587f10fe61f2c8b5884b00161b1424180e90872516c739400b9a3a103421080a1014a3c540058083010a0f5415083928023035c95886b51d6247043f887f30f9645ac00886c50906)) (q (ReplayFast.packedGroup 6 0x1a06cc0d91ac6170c6b240d98b960452051c0131aa603646574007800e00041c480a3085a4e8c1e04213894e12b468440ab9b6a2f7a051c0070146005c05594790b7902ae00b8a9128f202aa0f5cdc71c21028e00387250cba199c36f81eb002e0d9418f834127524d9c20f821310520ac405143c18002565454840e1802635840708d5283d74ea4003872500020e2454881eb0d72380468393df1a8d001e36986cd000e1d320edc001006e466c3dc948d0ff635f46cb81db1c21001e00382378da617f436683fb0e91084649d8929071e2482069c3c10001001e36986cd000e1d32067cd170422346204bc001006e1ee4622916b1ac234d4a408cae800f4e6c003408b84fe00041c486650cae10c4b2b8d7114e207645044007a3a216bc0458657019e139c2f985f1000e0f4404b800107121994218842b006e17f42ff85650b0a14c4a388cbd02ca4edc39283d100021bb421282111afa33cc9ef8d368117022c8e840cd9b9e37544158cfc81174edc069808b0cae033c273823700020e2432e86df07ce530c193831f26ce492405380cd0f264f5c54c40d3819e08dc2d7865d0cce1b7c1a080d3064e0c7c9b3841f019b03b432b84e7019a4794b3084e10189033605382b10199084e0008dcf19fa4f7c69f40d3a76e08dc32b93812c4e237c65e80cf07a216bc392866704f21bb4109840f23ca034a207c42b0e4a000401b87bf188a22246b1842322fd084e00082132c8636b21e9c40f2c9a08646b7414b9bde052a0abc1571bd2358a003c3d10e4a00046b18d61000e33c2020c047008233721e8c00107a20f4c700442ba81e504204bc7250002004c04b8d631ac2001e0038cae884b1c940008cb31b2e36540038cf4819f1b4c366874d06ca033a211c0010712449a20fc7250002377c68093df1a81033e36986cd0e9219749cb874d002e1bb418f93671866029c20f80cf019b1e4c0668a62883f377435c8da4882f00041c485fd1aca35649e28c9d0ece325220ad39b0e9508c6118921a8057515c015415782ae05546ab440fac9a367a204c36507950fee62b92168297358c0a58d14808701140218d1887d3005c2b243e78cce589c46d42138432084c6b5406380ca018c31e43e58da619743c4914a879b452c2d1856087830f241e98df88073144c01c43bf8006006a1ded0e7077d0b5616a817f005d0ebea2b877c85f3091492342ef8f2e4aca090c12105f23c8c17a8fde827f4de409f412185f20bc41778f0a80df048c090806f28ed0e7e29c86411e4109ee13d81530f1909ee7b3814f1d75090638a8130830f41e477a84ab20d504fe120818704f504eea7a813f0e4604ea0e2d2490575061e93d81c5053904eeb039549126e04ec0c3439b8c66103a186c30d249d0e4e074819c85b30b6476082db1db90c365a594de845308a487c413182460484958813086130f5c28041cd8e3a0c2418681cd110d0e1e25e957286fb076433e826086631e5c04a41bf87ee4b2c0df88950b9a4cda180c1ef06be1a542fb82bf0e0e0cc44688619103e1324180437982da42b21a1c70f0721072e1d481ca86631a741af82bf24ba2f0a197c58b04850c86352955e863b4b8c03782d280af08ec360805686331a3c18c431b8bea42f218cc7070af2483a066cb1b01990c3e0c4935a85bf152c13942d3834a0cd40d141fb83f618d4a8242cb82b64c82164c9150e91091e3908246856745d42804247873e091a156c75b05821bdc96442a5a192531c8cb428790ba2112139c3710d8e0dd2134c2652b862a7c1328273249a2a048b08ab90e760ea43858abd0d221264555849509322aac3ac90d104d228b452281ef12f909ce1318265157a19cc540873b0e2249a4a4885690d7a2aac4248a9084d712543808577075245440df8895116e1ccc46c4269a4d2035c0cb929e84cb0e74131c017018d095e35195048487060c9b18956845f25dca66420f89224bca0f0c70f058a234a0eec74106e9063e0d1818f034902f687c80bc839f197c3348464838f1b3c36a874a838344d41ab41b380020e24187412b83660a9409541b3854a3e242dd8f7e835b0fa412f412b8b9a16dc7c1403980721b3432b8777035a52f46e8812b019e1af2095c0390d9a195c3bb81ad297a04aa0d6c039035718042ff895522a500e601c81ab00720e720d5c01710a506a699e875081af1c5ca5240a381460d348c140a3960a0d1c5e5403981be038c1b980d710061d742d6844b08aa03d40d48017222a1dd43428039014506a61168265299e089415d81c729b5069e0288ad2831f056c18f833483170d7460c410f94c60d1c50d40dd89e212c206bc0e301ae037c8f185a10905035e087818b01ba035a0c5c79b194106063398677143505f6569834d143905de18f875080a3014454d414987ca0f7c1c34145863a0c6c03d412f8f2e3022095cd65022b174470641118bea1d6c160950f2129043e0c1890c81fb1d6c49240e381fa20f206fc0df01c616dc2df8f8681ff172c2e18f7281fb171c2e585c31efd037e2d880de81c7420c2e88f8a81bf170c2e58f8881bb170c2e58f6a81af41442e88f6c81a33bb481b82df1f7502e605c8ad0819f199c36f8967226903365aa916d17a9032e3cb8ab081772a5c2a08ab0817302e454d40a381461e6453c8a9b156a28741a18ac68147028c53a8a971432) (q (ReplayFast.packedGroup 6 0x7aa004c00900d6022a04cc7932a2d025e0d9800700023824664841300df1e4c097406b8cba001cb2f86d3072a17540538007273e38643c08de680870e3c44040418f22029a019c001006e004c62240098cae1b34035800900661dc2004c06b00de01049cd90c1011658d49d28007024601dcb2e8008808301ac32b86cd0ee217c4037855b0da619740208789014e022cadb835106ca065cb1a819909c20bacb25835d06be28e2020c42b0cae1b343b885f10b5e1b4c32e85fd0bfe022cadb804306a20d949c387892c9616542c883c50336004c0038001006e0e2404c813909c21f5c0db804102ca0c5c9e440438cae1b343b8808b2b6e10ac1e885af0da6197436e86df0db20034491820d00860d9404b93872c6a00249e38789019e592c5bf80a728620d7c175406f8ab64a24a84808a80d706f4035403386d2022a004c00700124e7c019406b825a01ac860806b07a216bc00386d30dbe1b642fe86010d9a00340a5808b04da0334b1a93a50086051c9dd812300de01dc12881db097647649cf8c9e819b4e6c035c06b000e1804045826d028e03349cf92b4828f001cb32406b80d604b60d9804c80d7001c2fe812d25d201aa096c6670dbe022c13881c08117001c2fe806b8c6e0f2a026c5f10b16159200ac34b0259001e00386d30d9a005432b87710cba0b42003c1bd000d0056003801502ce000c02685e726f9013600a8003009a195ca5986d30cba0b4432b94b300020e2421680070cba177490087bb0299013600386d30cba178c3c4881c802b1b4c36680150e9900f61098000802b0d9c00340098012088c10b8d8a8013371410a8d9c800f053ca628007256201ac32b86cd000e1dc40a782330e8e05a400083890da61994a03818f00124d94216896507d6005401e8cbd012600ec8cd8417028e24d402685cb1c2d00260c7814f280e01ac32b86cd000e1dc43a381690da60024a8480e1007a022c0d58767014a29da004c18f029e501c03586570d9a001c3b882330e8e05a413f80ed12ca32f4049800907d6005401d919b082e4c2c0a3c147001a000401b85af18890026003814f046605a4035940704fe03b44b2818f0cae1b343b887470dbe1bb418f82b1249e466c20b81df005600220efc01302d2259465e8001006e16bc28781650076051a0c7c14f0466001c0b48313055201ac00083890da6197433286670dbe195c2fe86cd031e4d940ef821107d6005401e80c3063e0cec15381fe8423053c11980010712199432b93650cba199c0d982bb0dda479415341df831e197432b806b0d9a1dc436986df249e1e244018001071219940a7865726ca08cc00381690a1e15544d881de83ff2464488890b097e25020c7c06b0cae1b343b88567029e001c0b486d30d9a141c28785d5001e063a004c6d30cba1e2432b86cd0ee24bd441485ab001211bc6ee41df800e053c11981690da61b3428785d5001e00ec0cf414f80d60ddc0038169024601ac003874703fe4f3c0ef8657029e00041c4842d086a03bc1f5864504224c1c397909f0816152a108c0070e8e05a40a78001071207fc21683eb002a4fa403586570c8a17f42ff85af0a0e23dc65e8093082e0f041f441ff80d60ddc00382310bc205a41f5851500d6195c36687710cba15843c3880283bf199c32b827900020e246e88daf1c2e3604ad182548357000470b8d8103fe33120a7c06b0cae1b343b880070da608c41f5814f0e9606ac0ef84830e5e427c1df41df8356001c366814f0cae08c403587710cca1b742ed8535077d06ae00386cd0462195c03587710bc2159a0a7c06b297e001a0a6c6650dba14d48df837f1c2901ae393806a828f05340a38cec81c30844000404d8bfa01344a081df127501ae003814f0cae52cc070806b000622e40d594bc81c3053c6d780070006359430a80010bfa17fc47b8dfb0792011c00980370e8e37040a9821e80d71b4c366827b082a001c070865d0bb648040a78657296609ec9b491530b5e17f42ff800311ee1d1c1f38001006e35946e08dfb1b5e011c03540e181c23c0413d40e181c2053c0008389085a001c13d936922a616bc2fe85ff000623dc32b8747276e52cc1e992411bda46fc00080371aca37040a981648783000401b83c087d333dc35a8d0e8783004c0a68c4484f7001c2d7814f0bfa17fc00188f7000200dc32e86650dba195ca5982310bb614d490083c10e8e0f9c6b28dc11bf636bc13d8013008e0f244c643e78bfa46fc8d184eb08ee0dfc8d6843c8783199436e853500020efc23b837f1c2a386468684ad27310efe8df87028463001c96a83ca8007141c001414f829e4ac4003414f800e053c2f083be829f0f0436986cd0e960f04a6283bf000e0f0432e86bf272e038411883d307ce1b4c2fe85ff0b5e141c2ea839511ee1eec6f6814f127e0dfa118c5fd04610f9e1f483e7002e00041c486650cae0fec13886ca87f7199c36f81c087d30f9c11a800707de00041c486650dba14442ea95c50a7a0fa21f3c3c107a603841f383bf877e001a1f3c3c10d7e001c369865d0cca1b742fe85ff0b5e141c2ea839511ee14f43dd8ded06fe053e00080371ace370c686814f02c90f0600383c10bc20efa1e0c0070e8e10221dfc3bf1039001e0039648868301041068dec800f4e6c00342379c2e17147084115951a4e6464f4007846e) (ReplayFast.packedGroup 6 0x2b4c54c8047092604a42f88aa714c61c1c2ca8a8909120d741ad8a35054a2932049c0410be21e4c04986730ad216545458ca11091010602080470be214fc54c84930ad21d642ca859115122a9c8aa88951126464404b8a4d25a60c7c50d87510c463174562409786862b12020c041008d023692f8a1c8083013404986ef0be215a429f80410e2e0b1c96990c9063e232c1a287510e9a0dd40ba81610ce621243b488e7111e49d4847816d07e244d432d8663011a585c1c48a8309d2282a020c5910081016602c8a4e80831e4c2498759149e2aa42ca870f151655c4020889280b32aa40be870f00b1024e3c98a9a811304eca9c40878f3a2a1a03ec79714e9019e1ad806680e31bf43848a4a80cb0194558406f869a0d24503406ba6da0b52032c5791549018e15f956080c3165c2f8405594c20d6c5254025816254240388024809f515c18e81a2809729841ae8a32808f314c1b140438dfa1c1c5524025a8ae02bc058829d004a02f2020c391158d00f636888dc806f1bd408840098a820022019c6a503f500ae37a82d680270a3c0d1400d8cde0c52005c57109950026379899e800f1bcc4c740018012000402a800c800300240a38e17000236d400385fd00f90006005800d001200041c486d30cba195c366842d0bce177c9ec878f009e029a005c013001a002400380010da6197433286dd0bfa002c2ee85e7028e14d43c78db506c2029c03784111c121e44a8b400b801236d40048013001a001c369865d0cca1b7400591bf22a64d0429a810728d6029c2ef803d014a1e445f240138026003400486d30cba17743c78db5008d004e03193d5001b004c03080650066001c28e800c80270104004802b0066004c08080070012144c0008389085a10d432e86650dba14d42148599015900ae01980130056001c2fe848f008615349cc402b802601040198009000e144ca259257009635a40158e09090a427c055402b800e000420885c90111004e0048d6500260104019800700020e24289944b24ae12ec035803700f60fac2168033000e17f400492570096385c2478e050002021c8ce838f08da104c541802b198900de00080090096385c1ea80370bfa18040a1816302d205746858dc11a5a03ec111845705da0bd41048d98810f001c0008a75071e2b0a035c009008200cc003925700964e6470b404b800e593a021d19d000e29d2020c0090066001c2fe804101b2123a020c147001200cc0038d69046e031a019c0091b6a051c0358041010e002400083890cca195c2fe85ff008645241de85db0cba1b4c3c780a7000e000436e804b095a024c0b180332991024e00385fd0132343a021c65d0da6176c3c78043014d01be003806e8087001c000804b008601ba043c65d008201ac36985db0f1e011e02380a680d700242f781470082021c0048001071210b4003809300d63824208806f014e163c00d40938082051c043800900020e2421680070cca16248a99111014e01cc00592e3012e02948ce4087801217bc0238597014d01ae00385fd2a2e4e6439b85530a922fc2031c0070bfa18dc00480011c1a385ca098d0a809f001c2fe86370002011c02584a701323842025c00710d9011e00385fd0c6e002404c8e16808300242f685f30b2e03ac053806b2182021c2c58009000e17f431b939f022a0bdc64f88e48017579c5674009800e1b4c36e800900ca002c02085e32602586c2d487c0801700240308065000e002c28e8041801200369d9800700c6013c02585fd1256251449d89410c4e327a005c0090016156c070400b800e0024027804b0da6197436e800b2c3600342f084c50f1e271c02089ca801b002400586dd0da6586c0308065000e476a005c009000e165c1d04009801a002400386d30cba1e3c0054033a18213b2006c6570d9a00343b880cc801b00341b4800d2b6e0024003814700020e242fe803306ca011c90f93bb15762b0c64e85d104ea3842023c007001a0d94adb8009028e00049cf8d691c1236146e293b102a6086c0234033828e0034adb8007273e0d949d0400d8146003400486570d9a051c0198770808f24cc25c4033800e1b4c9cf80331ad2057c6f383671b8a4ac486093bb1a6204741788a4a8067001c9cf8db31aba0f2c90f80eb1c22034c6ff81550ba2011c019400d8cae1b34066800d0ee24a2400385fd0c0218dc9cf836703c64e82006c0cd001a001c94493ab000200dc2fe86010c6e4e7c0498d0f1b6635a46ff8013008e078c6c282190c41033600480070799028e004800707c900360048147000e0004063939f1c22343c25587a3152d002600486570d9a00343b880cd014606bc32e86d30bae1e3c05385e1000e03ba006c0cd0012028c0d785d70bc217942d795b706ca055c9dd90c1035e001c00080370bfa0034043963517064e941a084c5233631a4ab192ba8147002406685e50bc2175c06780a3000e17f431b86d30b5e000401b83890c02048c944939b2182055c09881e3043a2e0c2b180d3277e3112091c5e10cba1b4c2eb878f000e17f431b80a701df03bc2aa8477295a305a077c5e10bae197433286dd21821594043853d1706361c86c846925ad033e077842721820eba066c0090bc2197436985d70f1e029c00385fd0c6e00049cf8e111a1e12ac045c797152d01ae00387930bfa18dc000886d2a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3430b88b3117620c43da8825222503ee02b801701f602bc1ac810503de0402082c359047a0aac3d68ac28203185c407955481f7015c11e80fb2bc2005c03a8a9681f747ec2b490cd0d9247b438682ed0bee1d6c9268017094a024c0808a7511822a1c4ba859f01f50406252801723de48ac07dcab101f6031a02bd24d002e298402b80758f46031a02bd24d14be040451c801714c2295437480532516281c33b86290d1a1c649158a5914a21d6424983f50a8e015c057859323fa01d4049405783de015a080d24d002e29843d18c4b018d03ee162801710de224cabe95c3150d03beae18a3c81c32b2452484a51529037606e80af0f46005c11f8a192b06038455240ebab062a92070c56b0cee005c3ac95c322c22a1c2338ac881bb005c07095c325164584ac186c90f1615a43d18aa5150e2b245618a97092a0372070c01700d102be9a58a2d015e4d2c20c8a2c815f1e8c00b8a328087010c554870115a101be2ca950080c701bc08740598baa004a024d37308c21a8c47b400f8092004c288850f0a0e17842ea84ef0eca14fc97b831f232e432448e8345001e068c0b680590f261594139808d15522a6c50e8ab511961bdc47686730922041400c84a910ea12bc1bf83f1071227ec9b2400f8e2e003c0ba897080b323a41ab404f925a0dd2024c7650026141c070867300360124288850f0bc2175429f804f05a615949a98793156a2a6c031956b066a0b3c856913500b2479433185b906fe423490140638eca293c15f86ef15521c3c55a849305a606840b6864d1166018c1bf80af0caa0162031c7550402152c1b88375068a0d3c0ba81f10ed2095c03188ec81c323a4024404f8a22141c02782d2805b038451b802d14c903860338a3906ba287a027c50f005202fc2a540498026144428785070baa1d9402482d301ce0b7a024c0130a22143c28385e10baa01242aa935905a60dd43a3854b01aa03041bf40498026143c28385e10baa4d6429f8673009e0dd42a588050091008e384869d0045034e1c7803680ef165cac195e10be225d403b40cb857e08bc0c2403b8c4a0612011c35f241d004e00980230122312c2ab855b14862a3c2cb85f1002e00ec55884a514b1024601180130aae2ad400b80ca8047004c011855b0113560c2cb85f12bc2312cae18077a5ae0b4c04894b9072e068203aca6101a6297a01dcc4b2bc2165c38d82fd28a605ec04892d702820692011c03b0026156c2ab807500ee0384045807d011203a43cb868f07ea010c03284d1241e1ecc02580231432194c56140898b220222070c55b0a7e03a43cb808b00fa19d424980711496015416284890dee2264042816d29e20bac11f80e081d31e5c53040e18eb2292c56185f50de6072206cc3190f2e015203ac01300ee2b442ad853f14f22a6c03a8ac681630764003403b8026156c2ab853f00ee02c41fa803b0cea04f404a8043180a0b1c3ac8351254643941b98371242605b411c823305d60aec34e81bb01ea0dfc2f8852901b2548444a403b87ea02540388351180a0dcc1b8823329fa4cd415d803b227e484c0b682bd01b217c4ad395e881b31d642b485290f66022c24986f7108e17d405ec797158502c603e8a7880ef005c00940758dd20fd41c7862b0c6234f42b495da809b28640fa8ac280470ac45dd4013808201340098c4b2bc2175c921853f24d255e4ac1915912ea1b5433080bd01d252e4048958d004614f40a0807700ea056c31f80b0817b175c29f82d3034a01dc03a92d702b618fc2aa80b186e2024c1a280d9017a40f42bb80b081b3292c5308a3306b20362048c0912971004e62595e10bae490c884871b05fa55e419b833928a605fc36a94b905a601dc03a92d70786082c21089850026074439f81e481b32b3c5258a61105e2a5a069c26b14a502f651e82af14a502c63ce8ab281272a945208a8d094a295a026c0410bae14fc026809315661554058804715a62a64474897908d629dc5448a63149a0d6c0698aa70d020f7c34d8757090e57a44c0855d01d202f451a823f06362b12069d26b11fa218c067c867158902c6049804d1566155456980410bae14fc023846b14ee2a64474897912f6298c5268751295e0d6c31195d727a606a4562838f13763ba416e9030815f2aa45278a8b05162b32049c04d0126011c05785650082175c29f868107be02c406795e9232d033e0578565234a14fc02085d7016204dc34083df0e2a11f4191803d0ea2033612f830a81631a041ef86730162121c4c095e901d223a405e80498f26293c0248a64817b04fc1ab94dc81631a041ef91a5092e11f420292452bae152c084920726d609ca057c04d01261e4c02680410bae14fc55a8a9b155229e4474804714ca12444bc8a4f0e1e328493088ed01fa2b1a026c51f008211ac29f804d15a6159454c8477090211fc3478a892b2222544548797159e152c3a8862306ea0aa456286710d75013602085d708d6013423b848108fe02bc02382410a960a443a8894306e902be023851f06fe152c3a886230f262a6c54591af0d2219cc44a884911520d1489b86ba8003000416540ad80022042055c0012655029e0008302814b00044b140a38002437a04cc00124f1025e000810a80c3000439e404d8a3e1592020c04d0aaa01045598061012715543c98ab48083018429f80410126) (ReplayFast.packedGroup 6 0x44543728705158609d450c82c1269902de283807b14c21d6c564868d0bee01e453a8675016e035c29f8547222a2ac456182751432161424b8535210a08f41f8952681af01e428384ef0dee0b04564805715a21c1406b8ab12a4a2a1c1f9846f158609d408940d78eb6124c3e48ac2816f141c56787932b062b4203dc79d00f62b2c02b8797159901ee03c879d00f617dc37f80d70c161d6c3748797016e015c2ad8ab5222a124c5638a1d0582543c4c840d78d1a17dc03c879d00f613bc3cb808b016e19d402b80d7156a161424b855702f214d446b911502da0fc416083450d52287206bc0570926151cabf8ac6816f4d74569408b94ee015c53c407b94c6015c14f40798a0e2a5c03c8a9b00ae10ca03cc5070115010609e835107fa0dca017c3bb005d007e06b88cb063e4b4c0208079003e0dd411381150ea252dc097820326fd007e079815901d605dc1f585e7003d01e602088cb063e4b4ca53836f296e089c06e4041808206e406b804100f206249574079a5a6232c18f80d700820564ace836f00f601e411581770006047a03dc0d700820564465831f0e2e0b1c1879135049a198c103814f01de05da020c041063e0dc40bb800309de035c4658375044e0aa41a292d3044a049400b807b023a03b415a80b70baa003c934853f015e286c5628ad315322a9c11d81b50b661a4c3ab84910e0e29dc40488070542155443e888f1566133429188c8816f0b1c2f78197253e44d408893112b0246fc0d3879314362b1453b8475153101ee18f8371008205dc00188cb06ea089c00b92d3217e0aec030d0d11005010618f837106ea055402083ef025a1d8c05782c700c2232c11392d32cc601ec3a18623068a005c4c480fb070202dc00784370f26069a05bca1b1f7a2b12020c31f06ea232c969815502ea035c8608227002e01040b08157035a0aec957829b03fa0424a4f815302b6038c21b8a91075602dc0c3415b830615820abc0172c0a4584020880282ab1c5c16380f0822b057409f40dd82ee0c7c1f5811506e1025e04b80dc80b3025c02c40bd812e02f2063c097018d013e04b804e8123025c048400f812e003a009c097002501ae04b806a82a7025c2314039812e00e20a7c0970735053604b82c8828b025c0a2414b812e1b1a0a3c097126100a604b80288287025c4bc413f812e220a09dc0970e6104e604b83b4814b025c0524137812e254a09ac097129504c604b8946825f025c4a1412d812e24b2094c0971239048e04b8916823b025c48a4115812e244a088c097121d043e04b890480f7025c03d410d812e152a082c2f92621030e33d8104812f025c4a48057002e1f0204bc0970f26253a04bc0970f3a251204bd3590f4224d2017c10f0222565c0ae928729a21c7c3519559250e0fbc895822b0222565c0ae807b0e8653a423c80c3096a043409a8403080e025c030802f059a1002088d28707de44ac115871f0d46556408894d100f6000c3a394e901ea11e4a5a8376822313548e49531250d043e94383ef225608ac38f86a32ab2142423d827c821713c483c410589260fd491841018cfe14ba07dd44b000642fa077c9650c39007e001801e81d70fb412f40e98aa64982070ca4d15a62a9c54488b51595010602085f281bb52c448b89150081036600184e480bf1bbc02f40c7802617b205ec0130bd502c62a383f50e7208e48ef405f87ee152402f40938b5209a203ed58304d101de880886680cb16442d48abe809b165c0de92f7003601da010c017012a02f401092d3012a186c951816d21ca08e48a1853f0aae0d44a5380af0d3a01342fa806514d6283c1e78a9c80cb0d448728095294e02bc34e91430aae14fc11c92a302da186c969801700fa12442fa867b0f622ac450884f3016101365468a6915262bbc54788c90bea128a010c01700420254045861b012a005c0268a4b1482244451d8a47245a23a4521404d8dee02543ab861b002e015c0218331154a29d45618491057e17d41a187f911262294072804d1562155c88a40218042005c02b80e90171008600b832b0126015c05c808b092201942ab9115011e1bdc11e95d1068a1e5c525802115850196347832b002e015c02187971562019402a80d90f0a01f447c90a310620d544664057a2c2005c02b80c701d60374557958701c1037607591ed018e015c06e935d157103ae0638057002e03ac54286a725220382075c017018e2b24551870100ae1d6c0758aaf092a2b0437386710bea03bc97b91fb149202bc162828681df031c00b8ac90f46165c55c40eb8e321e8c55c40c7ab06040407d80c701de1c7494886a72af21e8c54040c781d619dc346810100ae08f407d85f70eb6005c0638a412b7622cc84983f70209031e38e8101002e031a080c05701f61d6c00b8a4b25221a9c1608a872b062a9454b86f704ea041a075c0fb00ae1d6c00b810114962864948928b0d4e1b941608a8704ea2a5c07581078bee1c2c10788d8820303ec02b801702024a2c36480c78f4655e4063410594861c6403a41018eb6281497b929125021a9c37582c114160404507935d0b36284c06e8a1082031bfc2fb95bb116623442488a0c81f7015c00b80fb020202bc86686c9251628642528a0c820303ec02b82c5002e0d640808a1925161b9413a8ac32372456ca1188b305b64782080c1ef0d32)) (q (ReplayFast.packedGroup 6 0x124c37b80070bea1d6428f894d058219c40048ad3107e32843b488ef11da239c8c8886f111e42d40188015143a1a2401586090c0e074c1c481bd006602bcad0885d05c605b45458a4f229254e40078042806706f400386890656328456982c11536147cae58545151602a418391af02da15a41bf807b2a6e02e2015c6f7065632843388ad30ed223b431186250c562b3456885af0056293c171834326962aa4019806501ae4654b018136805706f48cb817705720adc08e40158ce21da4476881711de202c8c882c103b208f407d8851002a2644aff802b05d100c6003800904a500ae316862f010900260048abf002e0292004d4b115a218ac05b8a1d037a099a003ca9b0012299453c8547071e0fd424980070dea0914018889511261ecc8c8887511e2498c25b82e1266600ac5694031800e29e41bc951080570d4c34391de801329e4015887310c20424004860503ae180c01a82c1000e094437a83f51536124c2a392990fda03cc257841b01b60b841ed894d0f7245aca04809f010654aa015ca9b02120cac1608009006a180c0eb860514f2223c26886f50bea1d6424987f90056151c24983f50dea17d43ac894d19422b4c07488ef11da218c43a841b253203cc25783d90b6a036c3948387291900ae16086f50bea1d6424987f90212002453c888f09a2151c1fa86030c46147c01587b70c1e2b340188aa9250e15bc5458659087e2b4439480c28063151c26186af018500ae0048a79111e544428f817102de0b0437a85f50eb2124c3fc84d1047e02bc01584bb0e1e1c2c1bf8a4f048e2b32015c007129a223ca88854709260fd4084860503aa180c01a82510dea00ac06184af07b221dc431929901b650243e388430f56189439a811080571bec31184ef0e524a5c568400994f200c401586510c8e0b04003825102121bd454d85f50eb2124c1c7854700120a6493187db28ba1fe404788ad09861ca44328879083603cc06d8071061100ae0158031914a0a2453c402b94f204242fa875907ea19ec3db8a9b071e151c93188ad10ca5512003c1090dea17d43ac81151536124c003899d13362be45d4867d03b20b041a3823d0c5a01748e795ff04c20884018802b014204643e382e90f2a200440c881502de464485a87f90c1a4cc41c587ab03860bec142808080bb0d1c16081d90cfa124c31186f51012202c450881701fa23bc30682e905ca1bec25683130e56497c605917b181900c611e83470582076433e84930dea1ef43e3803100ba09844048807102e03f485a82e526621cac042c2f30efd020630881f680bb00ac0504031847a0d1c16081d90cfa1bd43ca886902e20282015c34701020fe40204007822a2a6c24981090dea1d641fa867b071e151c04285af01d607640fa87db28ba001c4568031013a0f6c432887908361fb40798101129a03dc02e802b111a130c394830882030884111882714c903de0fa88ad10f21fb408b86f501e619ec1fa8547071e219420d849303b2001c1ed87db0532020498987eb0d6e06d411e817281d7045454d8547071e19ec1fa81090dea25644ad80eb192e2c3c3b4811f020103ae084862b002e2c32042c6f5010a19ec0ec80eb0012311c07b40eb83b219ec0f98009192102160758aff160e02142dd884e823f23bc476919110c621d4931841d0c9603cc0eb808107b2036c8be41158042069a084ca790dea17d43ac83f51536124c4b5838f0a8e1f74318908505022294456888f10f254443f68081022e042426084c306f61fe416082c3129a4cb2084ca9b0fba18c42a386f507ea044c06d8473210a2294447951108de0424a0487c31136160a084c25102120d1c0c981a682132a6c2a38493210a0a0408495f90dea0fd408984ef0c6215a445287590a3e045437a85f50c861cb43fc411588d60b042f481930ac904461d885f882131d6424987dd0c62151c14086f507ea044c06d847307ae4214452888f2a2222b443c87ed01e60424280888b11861e92084c38f0ce207cc3ce8753281200ac3e384c3056503eeb04925e81e7124c2a3838f0fda05442574041892608f41608795066620d441b91910f664254256852a8043025400b82ef249a06f48a1809100820082077c5d900b103ae2a18547152103762c880c681af06f405ec507017902deb0a80b7002e0bba05bc01706aa2b4485187a304c502963d18ad0811f1bcc8f984ae811349d429483f500a9021642785b7018501c63e6888480ab02145f380552b0629aa02ac08517ce12ec00d808900e201545f24071810a2f9c25d801b002e2f8c0388089837a0222042c7930f2e2f9400b8be280f7003c2f785ed07d604340144079837a560c00d801280e31e8c54840558f422a42025c50700824d7402340418096450c02585070bc60102025c5090a0a141c03d934901ae0154052934b00e2012c5688a65143a2b1c315845a8097141428480d700aa01c4283807b014a012a038c12906aa44542f1837280971e5c02580dd1431015606b807b016e4d2403c850701720214038879700aa03ac88a80dd011d03ae29f855709ee2ac206eca61047a0d1c46684f51585035e03d934901b9029609690872b9a4c7426983b90da21b6c12580a4816f1634017407b80f2141c03d8a61016e182c558849301ae560c06ec507008d035e3ad8ac90bee015c2ad922b15a2) (ReplayFast.packedGroup 6 0x29600b8a74806f029401b84930eb6005c02b8a751586286456885f50de60d5434382c101622254422877b09a100de052801700ae29d45618ad10bea0e3c1fa867b047a124c3ad81f503b200dc452945d0f061eda052c017152d00360de804b001901a600b8068814300ac536409d837a560c02e809d037a560c036409f80ba01b404ec0170fdd02667d88fa705c240ba040c4dd26ea1d140404093aaf62b4a048c0130be5023e1d48573051502360158a76810f1d6c0f040778b2e024a017c02f248901862f0807680b70dbc0028370809b15b40df403d8eae0c02002c005037a016c01e806125ee06440de800500b600f4030836b0099018602b832c807b016c00281bd06d6005c934803d00c24d6c12d809280c3016c0c8926880b706f440e81bd00d9013608181cc800b4f540de8005031a027c0de805b0042200a002c04d05da06f41b5808d00b6458402b808f24d201840c885a3000a15442b08086811f015c39d405b837a0174176808f002e016c3cc80b880b706f402d805c811f06f4401408d86d20dac9b690ad299e0232026c1bd06d20dac02e804d011e027489f833d00ce00f404a825915a5023e1b58369037a0174048808f0322015c0908063056202bc1ac80f8809b06f402e82ed06d20a5419f808f22c2015c0268004811f023c04c4091837a024404c809f80ae49a439d409da212063494e4099815e019c04c403d807a1b4436b813b0e9502661ac8a64812306f402e91fb011f018417780a480c3005c0304087873e021a046c2d91345021e7f3839f1e520bd481a408187c21d1c3a08001060a029c1c292ee80ef179400940718a2a1d42032c26316890176131807d07390136868873a805701c40268047009a01c4206802b15a60174401858b013206f400785ed011a17ba02ec02b009a2ad420680710aca01740328a9b15a60fcc40181bd00ee2254ab8908f155215a418840779536154c4318867158d00ae038806500ba021c0158793156601dc562402b8f260204043804d00e2019402e840d011e0244553859d0132120c2b3802b0aea41f204cc59d037a012c06340918e0e15f493588030b160cbc531898706b602bc526831f0052050a047c53f0a9e1544015858b0bda17bc283808d8a1e1444af48613232e0b4a040c08700e2019402e840d11fa23e4431889110621e4c04680810b3a033c29f854f220a5664ac9802b0cd61984531816d0d024694160818b032a062405780bd05460f7caf4408da37e5644559408191fa021c3ab804d00e2019402e88030f26162c1218aa714c61c1c2be8081015e574c562408780e21e4c54c408187e61a4433a919110d6072c2238acb07460c845628623212d01e62c881bd018d0136038804d081a01e42b3404d81021e84026808715760066ac18018810f0204042c7a126b2024c9344081809a01c454c8acf26b201c402e840d090600ac2a795830036042c553404d80e21c9439d840d2b060132038c05700d701ac00b806500ba01c456882ef152e02045618ad1071e01dc5588ac30eea235c34385851432010c5528491006e020e0108a6080ef151c03b959081032b4429f855715622a5cac88077158501c6035806500ba1e5c1f986910cea2b1c54d86e70c56044c29f8773222a0254038805280d3015c034407b8eca00ac02b805a80d70d1400b806507e61a4402b835106aa00fc035829f07e61a4433a879700e31d6c50e8ac7047a17d4a93899080d7298450c8ac30eb608f4160959f05422064154934f09f900fe02b803e80cb01ac01dca8900ca00ec0358057151101ae043806b0f2649a4545406b8f261e8454585971501017620686b108de01ac545859708de01ac545805d24d2021a035c79300bb11bc544805d00cb005c543405d88de2a243cb8057151500ee3cb8a8a806b079c977402b84c62af2003cac7000e2ad2008c035154e00ac0088aa90033006c00c40358022015c55440338d36126a015c7a1153d00662cb81bd00f217b200ac7ff00d5004600880170f262a9a008c7971549003604885ea800f004400b8ad3153600440038019001a005437b8a65048a0d3c9b692d10152081428f834f25a609143b18017107e1a24249875926a6293c01d8acd21422a2c015889306862aa4283833b0da200f42fd810c80570de4a8d4019802a00340158011002e006450e40318eb213ea015c011002e2a6c28f883e803329949a98ad302fa006404640118022011a00cc8f30b650036006801180420054532400d802a2994003800d0d1200aa006cad3001a2a6c018816d0032004457e401982da19e41a6801907ee2a2a018c00d15162a6c0068ad3143a19e42a491f10a3e212401892af00662b42018c0fb0c46092489f91350da20af4428831301b20dfa008c5492a361ecc478808c801b2b4c003950b153600c400380350ec6001c04c86ab001a2a6c2a4925f11de202c1a681d90506103428f911901920aa42b0825d00223a0201ac5490ec6026424986f70eb22b7c04688ed06864a9c5818b0b21221e845834031803e1d8c003809915361bdc01a842f049e2c3465294f9006100d624985f50eb200cc5868ca5173607641a68549057e46cc07d93550c4653e49438c6e8067124c2fa87590c5600cc3a788a50f3a3174587403395be2e74018c54901f500ae1a782b1061a0dba00ac32b1536))) (q (q (ReplayFast.packedGroup 6 0x5bc0b88895112601344359179074a0e9c22482ff0f4e02d409387ae800700640b080030056465a005d2690b4649a403b95830e2202143c486a70d1643348b0803d003e03ac01d80af01e603ec00580f6807b03f452f810301b60ea402b403582924dea015c09d0021000eac18365000600ac86880c5003a01c411a91610c75000e00185a32b0600acae1800502b20174866803702b500beac1801080070014001935123f64bdca29802b24aa00d400e80e72475000e0a9800280570d3c008400384d20174015800501be000c036402b806e01b424b83650e2a000c271875107c608d431d802f26f600aa01ad58325ee0074169402b80560174002812a80570014063401180560042016c05d2b06054a015c155008e018c0de802d008200f40aa8a4f01e20b140158a791516002401a875b1536021c3778833112655c455a81572baa2b340348ac6808300f40aa802d001219cc25d8a9b02a20104024858b018d01262878511027d01065458009156a0dfc424402d82aa00f4016831f000e1c5c004800f0b0e427406385ef0dc2071c287851108fa0332016c155007a03c40438833007a055454d8035005a293c00480f102a2055c41786ab02be028c092403d806a055425d80f10e0e0264023815300ba01cc016879301ee06f4ae58595015e031c2878511013604a424880410e8a1bdc192810d0e8200f409894e9018203ac4fd81cf01020edc0cf86a3009202aa020c09300820dda039c09901e21e4c07b803b06b649ac47d80a700e6026a052c79301c102660aa80470e0e00d40aa80f10eb60c7c0a9805d05821e4c04d84910dee024c4698833037a016c8cb8345056213e405740938bea029a039c5f500e500d60aa809f006a05540de80470152432201ac155006a02e401a8155143a0b9c0318155149e03c411e8009037a003c54d80870132024c4199569114e0ffcaa1406382aa027a01ac155013e00d4052879301e203e401d823d01ca03dc03180b281cb0c7c054805a81670d6c84c9106814b055402340358f2600d407880f9047a1a3c0a58595014a03a407d85790136045c04180e51c26128a052c47702aa011c3c9803501f603c49a38477092a15e407c8707097613bc04d81bd0bde14fc05280b30746440c43d887d112223ec293898702da53c405740b388ee480c90291e5263502962878477047a0e0c059908d24061aac057835d130e43ec1494035837a1e4c07c8133015e1a74078835d0b0e08f438381550976011c06382ab0a1e144409f80f7058a051418983250e8e04343a08745104604c4052803529d1051607b851101f206f41ae8587047a0b4c02d80b3068a0a4c8cf91a6827f06f418f9197027e016a099c58709760ecc8a681bd29e2569c1ef847d018e131c0998145009d05560aa80190f4201720aad5c30076006402e916101d611c40aa8711292203ec34b84f1013503c6078805d02c6006453240dd80960372078c7a101e1058e3c980f082c30c7c02d402dab9600b20afc093153505761ba875107da435a0adc0c5003a146c9bd80e282b31c44010409980121bbc043809882af02bc0048a65005a4a0a043ca4f1536124400486ef010e17d4563403f826e005e00b803e82ab005c39d4093802e024a046c0170119054e00b87ee81c3005c0704063802e018a0a8c0171941053e00b86488297005c0c04143802e0e3209fc017029504f600b94bc8277005c29b4125802e20fa090c01724d9047e00b8bde8233005c6424117802e46fa08ac0171729044e00b8b808223005c5be410b802e2cfa084c017169d041e00b8b3a8207005c5d74101802e31da07ec017177d03ee00b8ab281f3005c50d40f7802e2932079c017154d03c600b8a6281d7005c56540e9802e29da06dc0171789036600b8c7e81af005c5c440d3802e322a067c01716d9030e00b8c5e817b005c61040bb802e309a05bc017166502c600b8c6a8153005c1ab40a7802e2b12052c761093a149204dc0171531026647685c0812b02643cf408b8bda04fc2f74083802e159203dc02b14cd01d611692ea80e71244379808680ab00ac02a406b80e60242034c625020d00260048ad28043011c01080190759010e45888390a5900860218021159d015e23880538e1601342e18696808f010c010804680871e5c0218009008d010e00c807480830d14156403f805602343c98a78806f00fc2b0400d801a0dfa00bc0210f2e002600b80950012015c0358a65153601a413280371552010c2488041251628740698ac680831b3c8f58006806f015c0348265001201aca92800680670014062801d0a32004a004c057158e002402b81928013015c3b280090115008601b8021002e428c03d4021810600dc0108017068a0d5402b8a97143229845588ad119061bdc24982c1047a01040b6806904ca48ac2ad81bd0d921b4456185f50cfa133c52580f12a7209bc0218595108a00cc54340419432298411e82c115622a5c19988370f66010455d80bb2c4501065308a19152e1a14915855b1586014c1f88040810700dc01080170d0a478c8f7855907fe0d141aa86cf214a05b4029c05314322b0c11e82c1066620d48c8880b212a026c1be4037802e020c0528037002e286455880a72229029600b805715a22a5c052823d05820d1c561838f036a0f1c154831323764aca053c55700f5) (ReplayFast.packedGroup 5 0x44001801f0f26293c15f8aa90e1e027c1978ab5000a0d141bf8016800f008400680110006007c3c98a4f057e2aa4387809f065e2ad40de800f000a0d140378007002f06c454d40058006027c00294dc801b000c04f804b00f1001e2b48019001900060de80210022001c0778249226a1b5c36892af0ec6005c2f9874d0e92000419383930271005e957811b2ad6143c014819d017e0432003c59501de00440018249000e06340108199002e470c288850f003a04b402782a303ba1d14a8384a101590076124800522724db4151829d04520db2003c0210b2a16bc03b85df003a065c2d780770bb6001c1b28751025e4f4c0b5401d86ea0c9c192803e80330cbc00c401b869e0066015801101ba00b200ac0af055603e2001c0030041004e0288008800b001c00c8013093200dc00987ff002a4db400395c30032006c087800501ea4bf401a86e124260712002c01326da1ffc00d810f002a009c0038499003201f4002801d0732572409e8023020a0cec03a8095026a038a011c0ed2c324c0c3af401da652527200dc013000e126400c807d2b86023403d84830d62047c050904d0ada41f400d8283056244fca53802503320d3403f401b80f615b400c84830d62380c831808d0ce602bc34f805500620a348cc4013805e001e002800701ba027a003c05b046600140088013000e493c15c86d10dae027c023810d02460fb40a64007813e004400a80271c8e007402d8233002600cc3ff936d000a011c193808b02824b3c2b48595007202bc15d80e701ea0674048816d09de51b43a0801b021e4c0c1ee80070c3a029200dc023057e0464050808d00f6015408b80890036125402f86730de22124449870f11a60b846bf4039864e08cc00282b5242604b4091811d0da21b5c1f6874880670014a5394e3003e0aec01c80f500d5004e00e80370026529ca71801f0065004e002801d006e004c0b4806100b2020c11982d301ce025c194401d8ffe001486181472aca060c14b82490a2e067400e8140804707e407b401b951a29ac5548a9d00462902005c1210f09000e042800b0656560c38887890d4e1a2c8669161003225b4001803d0036044c06b8111019e053c08a83a900a500f6083813b00ca042c0848057016d006e005832b0032560c388896d000643348b087890d4e006c44f802b0eb61a2c93485690ef21c941ac803d0186040405e80d30f4a12541fb81ef1206032c0478fe51eb245d437b8276807b002c1ac832b2b061c444b6800322c243343c486a70582006c44f802b0d1649a42b489b501fe26e402281ef03da07a4235815d127a036405d814301620c4c02192cb0e1e)) (q (ReplayFast.packedGroup 2 0x1c1c010801f01ee00140de80c70a22002c192836528ea04dc06a400b857e024c014886f00ce23ec005400f801a001c07980110006027c19780fb001215e4010801f01ee06f42ca80c70a22143c95882d301820324086811d00ce0dd411680d0800f001400d8003013e1e4c003800f08ee004a007c021001a) (q (ReplayFast.packedGroup 1 0x1c07d800f00760fdc004868f000a006c07c83450232002c00080af002a08ec15080a68017001c007808d001a03cc0088003013e0cbc07d80090af2) (ReplayFast.packedGroup 0 0x3809b001a0044001809f065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31609 : (runProg 6 (evenMask 217) (s31609,get4 s31609 0) p31609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h26 h56 h64 h78 h79 h90 h95 h96 h106 h114 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7646,(R u1 Z4 1)⟩,⟨Z958,Z4732,Z958,Z958⟩,⟨(R u117 Z1907 117),(R Z5697 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6654,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3722,Z7840,(R u1 Z180 1)⟩,⟨Z1128,(R (R Z4852 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2071,Z5831,Z2071,Z2071⟩,⟨(R u53 Z2762 53),Z6955,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,Z5158,Z1367,Z1367⟩,⟨Z2267,(R Z6134 u95 95),Z2267,Z2267⟩,⟨(R u57 Z3002 57),Z7190,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4398 u114 114),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2424 u15 15),Z6386,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R u64 Z3221 64),Z7475,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z7674,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R Z4770 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,Z5736,Z1961,Z1961⟩,⟨Z2665,Z6721,Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),Z3757,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1178,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1178,Z1178⟩,⟨(R Z2131 u106 106),Z5867,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2843 117),(R Z7005 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4004 u14 14) u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1429,Z5228,Z1429,Z1429⟩,⟨Z2299,Z6194,Z2299,Z2299⟩,⟨(R u121 Z3040 121),Z7244,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4522,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5523,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u79 Z2442 79),Z6454,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7510,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R Z7738 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4804 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1986,(R Z5766 u106 106),Z1986,Z1986⟩,⟨(R (R Z2718 u114 114) u120 120),Z6791,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z316 79),Z3803,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨(R u57 Z2922 57),(R Z7086 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z543,(R (R Z4032 u14 14) u78 78),Z543,Z543⟩,⟨Z1498,Z5291,Z1498,Z1498⟩,⟨Z2349,(R Z6258 u95 95),Z2349,Z2349⟩,⟨Z3088,Z7340,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z814 1),Z4594,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z5558,Z1815,Z1815⟩,⟨Z2465,Z6518,Z2465,Z2465⟩,⟨Z3359,Z7541,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3671,(R Z7782 u95 95),(R u68 Z161 68)⟩,⟨Z1101,(R (R Z4823 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2025,Z5801,Z2025,Z2025⟩,⟨(R u117 Z2744 117),(R Z6854 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u26 Z1305 26),Z5103,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2233,Z6078,Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z7126,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4226,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5430,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6326,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7430,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4674 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u68 Z1853 68),(R Z5665 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2491,(R Z6586 u95 95),Z2491,Z2491⟩,⟨Z3424,Z7595,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,(R Z7652 u95 95),(R u1 Z13 1)⟩,⟨Z967,(R (R Z4756 u14 14) u78 78),Z967,Z967⟩,⟨(R u117 Z1914 117),Z5705,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2582,Z6666,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R (R Z4857 u14 14) u78 78),Z1137,Z1137⟩,⟨(R Z2080 u120 120),(R Z5842 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2789 117),Z6969,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3980 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u95 95),(R Z5182 u114 114),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2275,Z6150,Z2275,Z2275⟩,⟨(R u57 Z3012 57),Z7213,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4470,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨Z2430,Z6403,Z2430,Z2430⟩,⟨(R (R Z3259 u95 95) u128 128),Z7480,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,Z7683,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R Z4775 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,Z5746,Z1966,Z1966⟩,⟨(R u56 Z2671 56),Z6736,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z270,Z3778,Z270,Z270⟩,⟨Z1182,(R (R Z4875 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2149,Z5958,Z2149,Z2149⟩,⟨(R u117 Z2847 117),Z7020,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1444 u90 90),Z5249,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2319,Z6210,Z2319,Z2319⟩,⟨Z3060,(R Z7261 u95 95),Z3060,Z3060⟩⟩,⟨⟨Z758,Z4542,Z758,Z758⟩,⟨Z1782,Z5531,Z1782,Z1782⟩,⟨(R u79 Z2446 79),Z6466,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3319,Z7520,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,Z7751,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4808 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2001,(R (R Z5774 u106 106) u114 114),Z2001,Z2001⟩,⟨(R u53 Z2728 53),Z6819,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3823,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1276 121),(R (R Z4895 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z7105,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4044 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u26 Z1507 26),(R Z5298 u114 114),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2354,Z6274,Z2354,Z2354⟩,⟨(R Z3099 u128 128),Z7381,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5567,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2469,Z6538,Z2469,Z2469⟩,⟨Z3380,Z7554,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,(R Z7789 u95 95),(R u68 Z165 68)⟩,⟨Z1107,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1107,Z1107⟩,⟨Z2029,Z5808,Z2029,Z2029⟩,⟨(R u117 Z2749 117),Z6872,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u26 Z1313 26),Z5108,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2239,Z6090,Z2239,Z2239⟩,⟨(R u57 Z2949 57),(R Z7137 u95 95),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4326,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1646 96),Z5453,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6342,Z2401,Z2401⟩,⟨Z3183,Z7442,Z3183,Z3183⟩⟩,⟨⟨Z922,(R Z4690 u114 114),Z922,Z922⟩,⟨(R u68 Z1860 68),Z5673,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2501 u128 128),Z6602,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3430,Z7610,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3540,Z7660,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R (R Z4760 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,Z5718,Z1935,Z1935⟩,⟨Z2622,Z6682,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z212 65),Z3735,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1151,Z1151⟩,⟨(R u57 Z2086 57),Z5852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6975,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3992 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1393 u95 95),Z5210,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2287,Z6164,Z2287,Z2287⟩,⟨(R u121 Z3026 121),Z7228,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4486,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1734,(R Z5498 u114 114),Z1734,Z1734⟩,⟨(R u79 Z2434 79),Z6418,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 Z3265 64),Z7498,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R Z7697 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4779 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,(R (R Z5755 u106 106) u114 114),Z1973,Z1973⟩,⟨Z2690,Z6746,Z2690,Z2690⟩⟩,⟨⟨(R Z280 u78 78),Z3784,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z4880 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2158,Z5974,Z2158,Z2158⟩,⟨(R u56 Z2866 56),Z7051,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z523,(R (R Z4022 u14 14) u78 78),Z523,Z523⟩,⟨Z1470,Z5257,Z1470,Z1470⟩,⟨Z2325,Z6226,Z2325,Z2325⟩,⟨(R u64 Z3064 64),Z7295,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4558 u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1790,(R Z5542 u106 106),Z1790,Z1790⟩,⟨(R u64 Z2457 64),Z6482,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3331,Z7527,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,Z7759,(R u4 Z144 4)⟩,⟨Z1076,(R (R Z4814 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2009,(R Z5782 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1282 u90 90),(R (R Z4902 u14 14) u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2216,Z6046,Z2216,Z2216⟩,⟨(R u121 Z2934 121),Z7110,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4159,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1530 96),Z5306,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2362,Z6298,Z2362,Z2362⟩,⟨(R Z3103 u128 128),Z7399,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z859,Z4642,Z859,Z859⟩,⟨(R u4 Z1831 4),(R Z5576 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 Z2473 64),Z6554,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,Z7810,(R u68 Z169 68)⟩,⟨Z1116,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1116,Z1116⟩,⟨(R u56 Z2038 56),Z5816,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6899,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z377 68),Z3878,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1347,Z5129,Z1347,Z1347⟩,⟨Z2243,Z6110,Z2243,Z2243⟩,⟨(R u57 (R u26 Z2953 26) 57),Z7150,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z619,Z4350,Z619,Z619⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5467 u106 106) u114 114),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2406,Z6362,Z2406,Z2406⟩,⟨(R Z3206 u128 128),(R Z7455 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z938,Z4704,Z938,Z938⟩,⟨Z1871,(R Z5681 u114 114),Z1871,Z1871⟩,⟨(R Z2505 u128 128),Z6618,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3469,Z7619,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7667,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z4765 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1943,Z5724,Z1943,Z1943⟩,⟨Z2639,Z6702,Z2639,Z2639⟩⟩,⟨⟨Z225,Z3741,Z225,Z225⟩,⟨Z1161,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R Z5860 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z6986,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z3996 u14 14) u78 78),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1419 u32 32),Z5219,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2292 u106 106),Z6182,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3036 121),Z7234,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4502,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1739,Z5506,Z1739,Z1739⟩,⟨Z2438,Z6434,Z2438,Z2438⟩,⟨(R u64 Z3270 64),Z7504,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z7719,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z4799 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1977,(R Z5760 u106 106),Z1977,Z1977⟩,⟨(R (R Z2714 u114 114) u120 120),Z6767,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R Z303 u15 15),Z3791,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1222 96),(R (R Z4884 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2162,Z5990,Z2162,Z2162⟩,⟨(R u64 (R u56 Z2879 56) 64),Z7076,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4027 u14 14) u78 78) u114 114),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1481,Z5278,Z1481,Z1481⟩,⟨Z2345,Z6242,Z2345,Z2345⟩,⟨Z3072,Z7314,Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4570 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1805,(R Z5550 u106 106),Z1805,Z1805⟩,⟨Z2461,Z6502,Z2461,Z2461⟩,⟨Z3351,(R Z7535 u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,(R Z7776 u95 95),(R u4 Z156 4)⟩,⟨Z1090,(R (R Z4818 u14 14) u78 78),Z1090,Z1090⟩,⟨Z2013,Z5794,Z2013,Z2013⟩,⟨(R u117 Z2740 117),Z6842,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3841,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u26 Z1296 26),Z5072,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2221,Z6062,Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z7115,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4185,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1564,(R Z5421 u106 106),Z1564,Z1564⟩,⟨Z2382,Z6310,Z2382,Z2382⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7414 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u26 Z882 26),Z4654,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1837 4),(R Z5657 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2484,(R Z6574 u95 95),Z2484,Z2484⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3713,Z7833,(R u68 Z173 68)⟩,⟨Z1124,(R (R Z4848 u14 14) u78 78),Z1124,Z1124⟩,⟨Z2060,Z5822,Z2060,Z2060⟩,⟨(R u53 Z2758 53),Z6940,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨Z2256,Z6124,Z2256,Z2256⟩,⟨(R u121 Z2973 121),Z7161,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4368,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z6374,Z2413,Z2413⟩,⟨Z3211,Z7462,Z3211,Z3211⟩⟩,⟨⟨Z948,Z4724,Z948,Z948⟩,⟨(R u53 Z1891 53),Z5688,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6634,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3477,Z7639,Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7647,(R u1 Z5 1)⟩,⟨Z961,(R (R Z4751 u14 14) u78 78),Z961,Z961⟩,⟨(R u117 Z1909 117),Z5699,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2573,Z6657,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z181 1),Z3725,Z7843,(R u1 Z181 1)⟩,⟨Z1129,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1129,Z1129⟩,⟨(R Z2077 u120 120),Z5836,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2763 53),Z6956,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3889,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5164,Z1370,Z1370⟩,⟨Z2268,Z6138,Z2268,Z2268⟩,⟨(R u57 Z3003 57),Z7200,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4400 u114 114),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1698 65),Z5487,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u15 15),Z6390,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3228,Z7476,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,Z7675,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R Z4772 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨Z2666,Z6725,Z2666,Z2666⟩⟩,⟨⟨Z251,Z3763,Z251,Z251⟩,⟨(R Z1179 u95 95),(R (R Z4871 u14 14) u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2140,Z5868,Z2140,Z2140⟩,⟨(R u117 Z2844 117),(R Z7007 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4008 u14 14) u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1430,Z5232,Z1430,Z1430⟩,⟨Z2310,(R Z6198 u95 95),Z2310,Z2310⟩,⟨(R u121 Z3041 121),(R Z7248 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4526,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨(R u79 Z2443 79),(R Z6457 u95 95),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z7513 u95 95),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,Z7742,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4805 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1990,(R (R Z5768 u106 106) u114 114),Z1990,Z1990⟩,⟨(R u53 Z2722 53),Z6796,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z317,Z3805,Z317,Z317⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z4891 u14 14) u78 78) u114 114),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2195,Z6010,Z2195,Z2195⟩,⟨(R u57 Z2925 57),Z7087,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z546,(R (R Z4038 u14 14) u78 78),Z546,Z546⟩,⟨(R Z1499 u95 95),(R Z5292 u114 114),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2350,Z6262,Z2350,Z2350⟩,⟨Z3092,Z7341,Z3092,Z3092⟩⟩,⟨⟨Z833,(R Z4600 u114 114),Z833,Z833⟩,⟨Z1816,Z5559,Z1816,Z1816⟩,⟨(R u64 Z2466 64),Z6522,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3372,Z7542,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,(R Z7783 u95 95),(R u68 Z162 68)⟩,⟨Z1102,(R (R Z4824 u14 14) u78 78),Z1102,Z1102⟩,⟨Z2026,(R Z5802 u114 114),Z2026,Z2026⟩,⟨(R u117 Z2745 117),Z6861,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1308 26),Z5104,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2236,Z6079,Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z7128 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4242,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5447,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2398 u78 78),Z6330,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7431,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4676 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1854 68),(R Z5669 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2493,(R Z6589 u95 95),Z2493,Z2493⟩,⟨Z3425,(R Z7599 u95 95),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,(R Z7654 u95 95),(R u1 Z14 1)⟩,⟨Z968,(R (R Z4757 u14 14) u78 78),Z968,Z968⟩,⟨(R u117 Z1917 117),Z5706,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2584,Z6668,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z206 65),Z3730,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R (R Z4858 u14 14) u78 78),Z1141,Z1141⟩,⟨(R Z2081 u120 120),Z5845,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2806,Z6972,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3982 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u95 95),Z5186,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2276,Z6154,Z2276,Z2276⟩,⟨(R u57 Z3013 57),Z7217,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4474 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1720,Z5493,Z1720,Z1720⟩,⟨(R u79 Z2431 79),Z6406,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7483,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7685,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R Z4776 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z5752,Z1968,Z1968⟩,⟨(R u56 Z2677 56),Z6738,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R Z275 u78 78),Z3780,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u56 Z1186 56),(R (R Z4876 u14 14) u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨(R u117 Z2848 117),Z7023,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4016 u14 14) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,Z5251,Z1447,Z1447⟩,⟨Z2320,Z6214,Z2320,Z2320⟩,⟨Z3061,Z7273,Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4546,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨(R u79 Z2447 79),Z6470,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3321,(R Z7522 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,Z7754,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4810 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2005,(R (R Z5776 u106 106) u114 114),Z2005,Z2005⟩,⟨(R u53 Z2729 53),(R Z6820 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,Z3829,Z330,Z330⟩,⟨(R u121 Z1277 121),(R (R Z4896 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R u121 Z2931 121),Z7107,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4046 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R Z5301 u114 114),Z1509,Z1509⟩,⟨Z2356,Z6282,Z2356,Z2356⟩,⟨(R Z3100 u128 128),Z7384,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4616,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5570,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2470 64),Z6542,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3382,Z7567,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z7804,(R u68 Z166 68)⟩,⟨Z1113,(R (R Z4840 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,⟨(R u117 Z2751 117),Z6881,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u26 Z1314 26),Z5114,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7141 u95 95),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z595,(R Z4330 u106 106),Z595,Z595⟩,⟨(R u96 Z1649 96),Z5457,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2402,Z6350,Z2402,Z2402⟩,⟨Z3203,Z7448,Z3203,Z3203⟩⟩,⟨⟨Z926,(R Z4692 u114 114),Z926,Z926⟩,⟨(R u68 Z1862 68),Z5675,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2502,Z6606,Z2502,Z2502⟩,⟨Z3441,Z7612,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z7661,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z4761 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z5719 u114 114),Z1937,Z1937⟩,⟨Z2623,Z6689,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),Z1153,Z1153⟩,⟨(R u57 Z2089 57),(R Z5854 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6976,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z436,(R (R Z3993 u14 14) u78 78),Z436,Z436⟩,⟨Z1394,(R Z5212 u106 106),Z1394,Z1394⟩,⟨(R Z2289 u106 106),Z6170,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3027 121),(R Z7229 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4488,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1735,Z5500,Z1735,Z1735⟩,⟨Z2435,Z6422,Z2435,Z2435⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7499,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R Z7699 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4781 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1974,(R Z5756 u106 106),Z1974,Z1974⟩,⟨Z2700,Z6752,Z2700,Z2700⟩⟩,⟨⟨Z281,Z3786,Z281,Z281⟩,⟨(R u96 Z1213 96),(R (R Z4881 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2159,Z5978,Z2159,Z2159⟩,⟨(R u64 (R u56 Z2876 56) 64),Z7062,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4023 u14 14) u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1472,Z5266,Z1472,Z1472⟩,⟨Z2334,Z6228,Z2334,Z2334⟩,⟨(R u64 Z3069 64),Z7301,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4560 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1796,(R Z5543 u106 106),Z1796,Z1796⟩,⟨Z2458,Z6486,Z2458,Z2458⟩,⟨Z3337,Z7528,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,(R Z7771 u95 95),(R u4 Z152 4)⟩,⟨Z1084,(R (R Z4815 u14 14) u78 78),Z1084,Z1084⟩,⟨Z2010,(R Z5786 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2736 53),Z6825,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1291 26),(R (R Z4903 u14 14) u78 78),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2217,Z6050,Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z7111,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4162,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1535,Z5311,Z1535,Z1535⟩,⟨Z2365,Z6302,Z2365,Z2365⟩,⟨(R Z3104 u128 128),Z7401,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z864,Z4644,Z864,Z864⟩,⟨(R u4 Z1833 4),Z5585,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2474 64),Z6558,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3390,Z7574,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3707,Z7815,(R u68 Z170 68)⟩,⟨Z1119,(R (R Z4844 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u56 Z2044 56),(R Z5817 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6905,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z378 68),Z3879,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1348,Z5130,Z1348,Z1348⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨(R u57 Z2954 57),Z7156,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4352,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5468 u106 106),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2407,(R Z6366 u95 95),Z2407,Z2407⟩,⟨(R Z3207 u128 128),(R Z7456 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z940,Z4706,Z940,Z940⟩,⟨(R u53 Z1874 53),Z5684,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2506 u128 128),Z6622,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3470,Z7620,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7669,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R Z4766 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,Z5725,Z1945,Z1945⟩,⟨Z2649,Z6716,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3750,Z228,Z228⟩,⟨Z1162,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1162,Z1162⟩,⟨(R u121 Z2125 121),(R Z5861 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z6990,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4001 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1425 96),Z5220,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2293,Z6186,Z2293,Z2293⟩,⟨(R u121 Z3037 121),Z7236,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4509,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1760 u106 106),Z5507,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2439,Z6438,Z2439,Z2439⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7506,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3606,Z7721,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4801 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,(R Z5761 u106 106),Z1982,Z1982⟩,⟨(R (R Z2715 u114 114) u120 120),Z6777,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z304,Z3792,Z304,Z304⟩,⟨(R Z1231 u120 120),(R (R Z4886 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2189,(R Z5994 u95 95),Z2189,Z2189⟩,⟨(R u56 Z2882 56),Z7078,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1495 u95 95),Z5283,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2346,Z6246,Z2346,Z2346⟩,⟨Z3076,Z7333,Z3076,Z3076⟩⟩,⟨⟨(R u79 Z793 79),(R Z4578 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,Z5552,Z1808,Z1808⟩,⟨(R u64 Z2462 64),Z6506,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3352,(R Z7536 u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,(R Z7777 u95 95),(R u4 Z157 4)⟩,⟨Z1093,(R (R Z4819 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2016,Z5795,Z2016,Z2016⟩,⟨(R u117 Z2741 117),Z6845,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3854,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u26 Z1299 26),Z5090,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2222,Z6070,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7116,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4187,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,Z5424,Z1566,Z1566⟩,⟨Z2388,(R Z6314 u95 95),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7426,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z887,Z4666,Z887,Z887⟩,⟨(R u4 Z1838 4),Z5662,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2485,(R Z6577 u95 95),Z2485,Z2485⟩,⟨Z3417,Z7584,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3718,Z7834,(R u68 Z174 68)⟩,⟨Z1125,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1125,Z1125⟩,⟨Z2061,(R Z5823 u114 114),Z2061,Z2061⟩,⟨(R u53 Z2759 53),Z6944,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,(R Z5138 u106 106),Z1359,Z1359⟩,⟨Z2258,Z6126,Z2258,Z2258⟩,⟨Z2999,Z7170,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z637 79),Z4378,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1680,Z5478,Z1680,Z1680⟩,⟨Z2415,Z6378,Z2415,Z2415⟩,⟨(R u64 Z3217 64),Z7466,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z950,Z4726,Z950,Z950⟩,⟨(R u117 Z1900 117),Z5691,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6638,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7649,(R u1 Z8 1)⟩,⟨Z964,(R (R Z4753 u14 14) u78 78),Z964,Z964⟩,⟨(R u117 Z1911 117),Z5700,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2576,Z6658,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z182 1),Z3726,Z7846,(R u1 Z182 1)⟩,⟨Z1134,(R (R Z4854 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2078,Z5837,Z2078,Z2078⟩,⟨(R u117 Z2787 117),Z6957,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3891,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5176,Z1375,Z1375⟩,⟨Z2273,Z6142,Z2273,Z2273⟩,⟨(R u57 Z3010 57),Z7205,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z645,Z4402,Z645,Z645⟩,⟨(R u65 Z1700 65),(R Z5488 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,Z6394,Z2428,Z2428⟩,⟨Z3237,Z7477,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7676,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z4773 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1964,(R Z5740 u114 114),Z1964,Z1964⟩,⟨(R u56 Z2667 56),Z6729,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z254 u14 14),Z3775,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1180 u95 95),(R (R Z4873 u14 14) u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2143,Z5872,Z2143,Z2143⟩,⟨(R u117 Z2845 117),Z7010,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,(R (R (R Z4010 u14 14) u78 78) u106 106),Z493,Z493⟩,⟨(R u96 Z1438 96),Z5234,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2316,Z6202,Z2316,Z2316⟩,⟨Z3052,Z7251,Z3052,Z3052⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4530 u114 114),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1770,Z5525,Z1770,Z1770⟩,⟨Z2444,(R Z6458 u95 95),Z2444,Z2444⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7514,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3621,Z7746,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4806 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,(R Z5772 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2724 53),Z6800,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3806,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1248 57),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6014,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z7091,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4040 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨Z2351,Z6266,Z2351,Z2351⟩,⟨Z3094,Z7375,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z840 65),Z4610,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5564,Z1817,Z1817⟩,⟨Z2467,Z6526,Z2467,Z2467⟩,⟨Z3373,Z7544,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,(R Z7785 u95 95),(R u68 Z163 68)⟩,⟨Z1103,(R (R Z4825 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2027,(R Z5804 u114 114),Z2027,Z2027⟩,⟨(R u117 Z2747 117),Z6867,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1310 26),(R Z5105 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2237,Z6082,Z2237,Z2237⟩,⟨Z2946,Z7131,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),Z4246,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1643 96),(R Z5448 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6334,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z4682 u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u68 Z1857 68),(R Z5670 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2495,(R Z6593 u95 95),Z2495,Z2495⟩,⟨Z3427,(R Z7600 u95 95),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R Z7656 u95 95),(R u1 Z15 1)⟩,⟨Z969,(R (R (R Z4758 u14 14) u78 78) u106 106),Z969,Z969⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨Z2585,Z6674,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3732,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1143,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1143,Z1143⟩,⟨(R Z2082 u120 120),Z5846,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6973 u95 95),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3984 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u95 95),Z5191,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2278,Z6158,Z2278,Z2278⟩,⟨(R u57 Z3014 57),Z7221,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4478,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1723,(R Z5494 u114 114),Z1723,Z1723⟩,⟨Z2432,Z6410,Z2432,Z2432⟩,⟨(R (R Z3261 u95 95) u128 128),Z7486,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R Z7688 u95 95),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z4777 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1971,(R Z5753 u106 106),Z1971,Z1971⟩,⟨(R u56 Z2678 56),Z6740,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R Z276 u78 78),Z3782,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u56 Z1195 56),(R (R (R Z4877 u14 14) u78 78) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2154,Z5966,Z2154,Z2154⟩,⟨(R u64 (R u56 Z2864 56) 64),Z7025,(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩⟩,⟨⟨Z517,(R (R Z4018 u14 14) u78 78),Z517,Z517⟩,⟨Z1450,Z5253,Z1450,Z1450⟩,⟨Z2321,Z6218,Z2321,Z2321⟩,⟨Z3062,Z7279,Z3062,Z3062⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4552,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1788,(R Z5536 u114 114),Z1788,Z1788⟩,⟨Z2448,Z6474,Z2448,Z2448⟩,⟨Z3323,Z7523,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,Z7755,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4811 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2007,(R (R Z5777 u106 106) u114 114),Z2007,Z2007⟩,⟨(R u53 Z2731 53),Z6821,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R Z4897 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6034,Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z7108,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4047 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u26 Z1518 26),(R Z5302 u114 114),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2359,Z6286,Z2359,Z2359⟩,⟨(R Z3101 u128 128),Z7385,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4624,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z5571,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 Z2471 64),Z6546,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3384,Z7568,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3689,Z7805,(R u68 Z167 68)⟩,⟨Z1114,(R (R Z4841 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2032,Z5810,Z2032,Z2032⟩,⟨(R u117 Z2752 117),Z6889,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨(R u57 Z2951 57),(R Z7142 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4334,Z599,Z599⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5462,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2403,Z6354,Z2403,Z2403⟩,⟨Z3204,Z7449,Z3204,Z3204⟩⟩,⟨⟨Z928,Z4698,Z928,Z928⟩,⟨(R u68 Z1863 68),Z5679,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2503 u128 128),Z6610,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3443,Z7613,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7663,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z5720,Z1939,Z1939⟩,⟨Z2634,Z6690,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3738,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1156,Z1156⟩,⟨(R u57 Z2095 57),(R Z5855 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2817 53),Z6978,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,(R (R Z3994 u14 14) u78 78),Z440,Z440⟩,⟨(R u26 Z1398 26),Z5215,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2290 u106 106),Z6174,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3028 121),Z7230,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4490 u114 114),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,Z5501,Z1736,Z1736⟩,⟨(R u79 Z2436 79),Z6426,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u64 Z3267 64),Z7501,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R Z7701 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4782 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1975,(R Z5758 u106 106),Z1975,Z1975⟩,⟨Z2701,Z6754,Z2701,Z2701⟩⟩,⟨⟨Z291,Z3787,Z291,Z291⟩,⟨(R u96 Z1216 96),(R (R Z4882 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2160,Z5982,Z2160,Z2160⟩,⟨(R u64 (R u56 Z2877 56) 64),Z7070,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4024 u14 14) u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1473,Z5267,Z1473,Z1473⟩,⟨Z2342,Z6234,Z2342,Z2342⟩,⟨(R u64 Z3070 64),Z7304,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4562 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1802,(R Z5544 u106 106),Z1802,Z1802⟩,⟨Z2459,Z6494,Z2459,Z2459⟩,⟨Z3339,Z7529,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R Z7772 u95 95),(R u4 Z153 4)⟩,⟨Z1087,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1087,Z1087⟩,⟨Z2011,Z5789,Z2011,Z2011⟩,⟨(R u117 Z2737 117),Z6826,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3839,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1293 26),Z5058,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2219,Z6054,Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z7112,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4178,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1541 96),Z5312,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2376,Z6304,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7409,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u26 Z873 26),(R Z4650 u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u4 Z1834 4),Z5586,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2481,Z6562,Z2481,Z2481⟩,⟨Z3412,Z7576,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,Z7821,(R u68 Z171 68)⟩,⟨Z1120,(R (R Z4846 u14 14) u78 78),Z1120,Z1120⟩,⟨Z2052,Z5818,Z2052,Z2052⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6915,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,Z5131,Z1349,Z1349⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7159,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4358,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5472 u106 106),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2409,Z6370,Z2409,Z2409⟩,⟨(R Z3208 u128 128),(R Z7457 u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z941,Z4708,Z941,Z941⟩,⟨(R u53 Z1879 53),Z5685,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6623,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R Z7634 u95 95),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7670,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z4767 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z5730,Z1949,Z1949⟩,⟨Z2660,Z6717,Z2660,Z2660⟩⟩,⟨⟨Z244,Z3753,Z244,Z244⟩,⟨(R Z1176 u95 95),(R (R Z4868 u14 14) u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2126 121),(R Z5862 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6995,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4002 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1426 96),Z5221,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2294 u106 106),Z6187,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3038 121),Z7238,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4511,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5508,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u79 Z2440 79),Z6442,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7508,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3609,Z7724,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4802 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,(R (R Z5762 u106 106) u114 114),Z1984,Z1984⟩,⟨(R Z2716 u114 114),Z6781,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z310,Z3799,Z310,Z310⟩,⟨Z1235,(R (R Z4887 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2190,Z5998,Z2190,Z2190⟩,⟨(R u57 Z2917 57),Z7080,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z535,(R (R Z4029 u14 14) u78 78),Z535,Z535⟩,⟨(R Z1496 u95 95),Z5284,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2347,Z6250,Z2347,Z2347⟩,⟨Z3086,Z7336,Z3086,Z3086⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4584 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1813,(R Z5553 u114 114),Z1813,Z1813⟩,⟨Z2463,Z6510,Z2463,Z2463⟩,⟨Z3353,(R Z7537 u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,(R Z7778 u95 95),(R u4 Z158 4)⟩,⟨Z1097,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1097,Z1097⟩,⟨Z2021,(R Z5796 u114 114),Z2021,Z2021⟩,⟨(R u117 Z2742 117),(R Z6850 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3859,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u26 Z1300 26),(R Z5092 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R Z7119 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4206,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R Z5425 u114 114),Z1568,Z1568⟩,⟨(R Z2395 u106 106),Z6318,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7427,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z891,Z4668,Z891,Z891⟩,⟨(R u68 Z1848 68),(R Z5663 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2487,(R Z6578 u95 95),Z2487,Z2487⟩,⟨Z3420,Z7586,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z175,Z3719,Z7837,Z175⟩,⟨Z1126,(R (R Z4850 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2065,(R Z5827 u114 114),Z2065,Z2065⟩,⟨(R u53 Z2760 53),Z6949,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,Z5147,Z1363,Z1363⟩,⟨Z2264,Z6130,Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z7176,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4382 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1689 65),Z5479,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,Z6382,Z2418,Z2418⟩,⟨(R u64 Z3218 64),Z7472,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z954,Z4728,Z954,Z954⟩,⟨(R u117 Z1903 117),Z5692,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6642,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,Z7644,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3527,Z7650,(R u1 Z12 1)⟩,⟨Z966,(R (R Z4754 u14 14) u78 78),Z966,Z966⟩,⟨(R u117 Z1913 117),Z5701,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2581,Z6662,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z186 1),Z3727,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R (R Z4856 u14 14) u78 78),Z1135,Z1135⟩,⟨(R Z2079 u120 120),(R Z5838 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2788 117),Z6967,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3978 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,Z5177,Z1377,Z1377⟩,⟨Z2274,Z6146,Z2274,Z2274⟩,⟨(R u57 Z3011 57),Z7212,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4414,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1706,Z5489,Z1706,Z1706⟩,⟨Z2429,Z6402,Z2429,Z2429⟩,⟨(R Z3258 u128 128),Z7479,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7682,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,Z5745,Z1965,Z1965⟩,⟨Z2668,Z6733,Z2668,Z2668⟩⟩,⟨⟨Z264,Z3776,Z264,Z264⟩,⟨(R Z1181 u95 95),(R (R Z4874 u14 14) u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2147,Z5954,Z2147,Z2147⟩,⟨(R u117 Z2846 117),Z7014,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z503,(R (R (R Z4011 u14 14) u78 78) u106 106),Z503,Z503⟩,⟨(R u96 Z1439 96),(R Z5248 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2318,Z6206,Z2318,Z2318⟩,⟨(R u64 Z3058 64),(R Z7259 u95 95),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4534,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1776,(R Z5526 u114 114),Z1776,Z1776⟩,⟨(R u79 Z2445 79),Z6462,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3629,Z7748,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4807 u14 14) u78 78) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1998,(R Z5773 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2725 53),Z6808,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3808,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1274 121),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨(R u57 Z2929 57),Z7092,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4042 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u26 Z1505 26),Z5297,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2353,Z6270,Z2353,Z2353⟩,⟨Z3098,Z7380,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z843 65),Z4612,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5566 u114 114),Z1818,Z1818⟩,⟨(R u64 Z2468 64),(R Z6534 u95 95),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3375,Z7553,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,(R Z7787 u95 95),(R u68 Z164 68)⟩,⟨Z1105,(R (R Z4838 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2028,(R Z5806 u114 114),Z2028,Z2028⟩,⟨(R u117 Z2748 117),Z6870,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u26 Z1311 26),Z5106,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2238,Z6086,Z2238,Z2238⟩,⟨(R u57 Z2948 57),Z7133,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4252,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1644 96),Z5449,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6338,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3174 64),Z7440,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z917,(R Z4686 u114 114),Z917,Z917⟩,⟨(R u68 Z1859 68),(R Z5671 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2498,(R Z6594 u95 95),Z2498,Z2498⟩,⟨Z3428,(R Z7601 u95 95),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3539,(R Z7658 u95 95),(R u1 Z16 1)⟩,⟨Z970,(R (R Z4759 u14 14) u78 78),Z970,Z970⟩,⟨Z1928,Z5717,Z1928,Z1928⟩,⟨Z2618,Z6678,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z208 65),Z3733,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1146,Z1146⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6974,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3990 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u95 95),Z5192,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2285,Z6162,Z2285,Z2285⟩,⟨(R u57 Z3015 57),Z7223,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4482,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1729,(R Z5496 u114 114),Z1729,Z1729⟩,⟨Z2433,(R Z6414 u95 95),Z2433,Z2433⟩,⟨(R Z3263 u95 95),Z7491,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7693,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1972,(R Z5754 u106 106),Z1972,Z1972⟩,⟨(R u56 Z2679 56),Z6742,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R Z279 u78 78),Z3783,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u56 Z1198 56),(R (R Z4878 u14 14) u78 78),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2157,Z5970,Z2157,Z2157⟩,⟨(R u56 Z2865 56),Z7041,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4020 u14 14) u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1469,Z5256,Z1469,Z1469⟩,⟨Z2322,Z6222,Z2322,Z2322⟩,⟨(R u64 Z3063 64),Z7281,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4554 u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨Z2454,Z6478,Z2454,Z2454⟩,⟨Z3327,Z7525,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,Z7756,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4812 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2008,(R Z5780 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2732 53),Z6822,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3833,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z4901 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,Z6042,Z2215,Z2215⟩,⟨(R u121 Z2933 121),(R Z7109 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4048 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1528 96),Z5305,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2360,Z6294,Z2360,Z2360⟩,⟨Z3102,Z7386,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z854 65),Z4630,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),(R Z5572 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2472,Z6550,Z2472,Z2472⟩,⟨Z3385,(R Z7569 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,Z7806,(R u68 Z168 68)⟩,⟨Z1115,(R (R Z4842 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u56 Z2033 56),Z5815,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2753,Z6895,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3877,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R Z5128 u106 106),Z1346,Z1346⟩,⟨Z2242,Z6106,Z2242,Z2242⟩,⟨(R u57 Z2952 57),(R Z7143 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,(R Z4346 u114 114),Z618,Z618⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5463,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2404,Z6358,Z2404,Z2404⟩,⟨(R Z3205 u128 128),(R Z7453 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z935,Z4702,Z935,Z935⟩,⟨(R u68 Z1864 68),Z5680,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2504 u128 128),Z6614,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3446,Z7616,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7665,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z4763 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z5723,Z1942,Z1942⟩,⟨Z2635,Z6694,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3739,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1158,Z1158⟩,⟨(R u121 Z2121 121),(R Z5856 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z6980,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z3995 u14 14) u78 78),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u26 Z1409 26),Z5217,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2291 u106 106),Z6178,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3029 121),Z7232,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4494,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1738,Z5502,Z1738,Z1738⟩,⟨(R u79 Z2437 79),Z6430,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7502,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R Z7702 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4783 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1976,(R Z5759 u106 106),Z1976,Z1976⟩,⟨(R (R Z2713 u114 114) u120 120),Z6762,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z302 u15 15),Z3789,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1219 96),(R (R (R Z4883 u14 14) u78 78) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2161,Z5986,Z2161,Z2161⟩,⟨(R u56 Z2878 56),Z7072,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z529,(R (R (R Z4026 u14 14) u78 78) u114 114),Z529,Z529⟩,⟨Z1479,(R Z5276 u106 106),Z1479,Z1479⟩,⟨Z2344,Z6238,Z2344,Z2344⟩,⟨(R u64 Z3071 64),Z7305,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4564 u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1803,(R (R Z5545 u106 106) u114 114),Z1803,Z1803⟩,⟨(R u64 Z2460 64),(R Z6498 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3341,(R Z7533 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R Z7774 u95 95),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z4817 u14 14) u78 78),Z1088,Z1088⟩,⟨Z2012,(R Z5790 u114 114),Z2012,Z2012⟩,⟨(R u117 Z2738 117),Z6827,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3840,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1294 26),Z5061,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2220,Z6058,Z2220,Z2220⟩,⟨(R u121 Z2938 121),Z7114,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4182,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5419,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2377,Z6306,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7411,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u26 Z879 26),(R Z4652 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1836 4),Z5656,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2482,(R Z6570 u95 95),Z2482,Z2482⟩,⟨Z3413,Z7578,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3712,Z7830,(R u68 Z172 68)⟩,⟨Z1123,(R (R Z4847 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2058,Z5821,Z2058,Z2058⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6934,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨Z1352,Z5133,Z1352,Z1352⟩,⟨Z2254,Z6122,Z2254,Z2254⟩,⟨(R u57 (R u26 Z2956 26) 57),Z7160,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4362,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5474,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2412,Z6371,Z2412,Z2412⟩,⟨Z3209,Z7461,Z3209,Z3209⟩⟩,⟨⟨Z942,Z4722,Z942,Z942⟩,⟨(R u53 Z1885 53),(R Z5687 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6630,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,Z7637,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7671,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z4769 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R Z5732 u114 114),Z1952,Z1952⟩,⟨Z2661,Z6719,Z2661,Z2661⟩⟩,⟨⟨(R Z249 u14 14),Z3756,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1177 u95 95),(R (R Z4869 u14 14) u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2128 121),Z5866,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),Z6999,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4003 u14 14) u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1427 96),Z5223,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2295,Z6190,Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z7242,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4514 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5521,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2441,Z6450,Z2441,Z2441⟩,⟨(R u64 Z3276 64),Z7509,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3611,Z7730,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4803 u14 14) u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1985,(R Z5765 u106 106),Z1985,Z1985⟩,⟨(R Z2717 u120 120),Z6787,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u79 Z315 79),Z3801,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4888 u14 14) u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2191,Z6002,Z2191,Z2191⟩,⟨(R u57 Z2921 57),Z7085,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4030 u14 14) u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1497 u95 95),Z5290,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2348,Z6254,Z2348,Z2348⟩,⟨Z3087,Z7337,Z3087,Z3087⟩⟩,⟨⟨(R u96 Z804 96),(R Z4586 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨(R u64 Z2464 64),Z6514,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3355,Z7540,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R Z7780 u95 95),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z4821 u14 14) u78 78),Z1098,Z1098⟩,⟨Z2024,Z5800,Z2024,Z2024⟩,⟨(R u117 Z2743 117),(R Z6852 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u26 Z1302 26),Z5101,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2225,Z6077,Z2225,Z2225⟩,⟨(R u121 Z2943 121),Z7124,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4222,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,Z5428,Z1571,Z1571⟩,⟨(R (R Z2396 u78 78) u106 106),Z6322,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7428,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z911 u90 90),Z4672,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1851 68),(R Z5664 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2489,(R Z6582 u95 95),Z2489,Z2489⟩,⟨Z3422,(R Z7588 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3721,Z7838,(R u1 Z176 1)⟩,⟨Z1127,(R (R Z4851 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2067,Z5830,Z2067,Z2067⟩,⟨(R u53 Z2761 53),Z6953,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R Z5156 u106 106),Z1364,Z1364⟩,⟨Z2266,(R Z6133 u95 95),Z2266,Z2266⟩,⟨(R u57 Z3001 57),Z7186,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4386,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1692 65),Z5480,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u15 15),Z6385,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u64 Z3220 64),Z7474,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z956,Z4730,Z956,Z956⟩,⟨(R u117 Z1905 117),(R Z5693 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6646,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,Z7645,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31609 ok31609)
