import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25714 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 51211318) (lf 3589) (lf 3589)) (node (lf 6587435529) (lf 6345027140737048) (lf 6587435529) (lf 6587435529)) (node (lf 17480567057566) (lf 28358762516) (lf 17480567057566) (lf 17480567057566)) (node (lf 31779413) (lf 22026412068) (lf 31779413) (lf 31779413))) (node (node (lf 11565309168772) (lf 21918938142) (lf 11565309168772) (lf 11565309168772)) (node (lf 8316454338906252) (lf 12531118139420) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 42515) (lf 28369254456) (lf 42515) (lf 42515)) (node (lf 33353327) (lf 8317006091683900) (lf 33353327) (lf 33353327))) (node (node (lf 28635900549) (lf 34131213336) (lf 28635900549) (lf 28635900549)) (node (lf 7664323093) (lf 12529508576296) (lf 7664323093) (lf 7664323093)) (node (lf 24422989) (lf 11703822603276) (lf 24422989) (lf 24422989)) (lf 208165)) (node (node (lf 25677872783) (lf 34138553396) (lf 25677872783) (lf 25677872783)) (node (lf 5622748059043647512) (lf 13218315531316) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 64869095) (lf 8598062579612686) (lf 64869095) (lf 64869095)) (lf 221519))) (node (node (node (lf 83595) (lf 66684542) (lf 83595) (lf 83595)) (node (lf 31182900360) (lf 12389927381016) (lf 31182900360) (lf 31182900360)) (node (lf 50691232) (lf 14522132745252) (lf 50691232) (lf 50691232)) (node (lf 8742593090398388) (lf 22294847526) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 40705675) (lf 23128218668) (lf 40705675) (lf 40705675)) (node (lf 8468057615) (lf 14594320924700) (lf 8468057615) (lf 8468057615)) (node (lf 8600134121530516) (lf 16246166313022) (lf 8600134121530516) (lf 8600134121530516)) (lf 199555)) (node (node (lf 48050839) (lf 23126890526) (lf 48050839) (lf 48050839)) (node (lf 32932981413) (lf 6415536008748076) (lf 32932981413) (lf 32932981413)) (node (lf 58981) (lf 8314800625960972) (lf 58981) (lf 58981)) (lf 208177)) (node (node (lf 87715) (lf 50368576) (lf 87715) (lf 87715)) (node (lf 17070651) (lf 34124372026) (lf 17070651) (lf 17070651)) (node (lf 65393381) (lf 6626913899537428) (lf 65393381) (lf 65393381)) (lf 221531))) (node (node (node (lf 37032581) (lf 13426107645976) (lf 37032581) (lf 37032581)) (node (lf 88621) (lf 8738938850148376) (lf 88621) (lf 88621)) (node (lf 15696546595972) (lf 14525086070822) (lf 15696546595972) (lf 15696546595972)) (node (lf 127609) (lf 6909079025907754) (lf 127609) (lf 127609))) (node (node (lf 45161098) (lf 24470385718) (lf 45161098) (lf 45161098)) (node (lf 10700453750265896) (lf 7470927861274654) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 126675) (lf 8313150821636104) (lf 126675) (lf 126675)) (lf 199949)) (node (node (lf 21649239701) (lf 28498241576) (lf 21649239701) (lf 21649239701)) (node (lf 5588619561984091174) (lf 14591636567084) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 120515) (lf 13487825772556) (lf 120515) (lf 120515)) (lf 205113)) (node (node (lf 8033879178167428) (lf 65073230) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 49637548) (lf 14522125405192) (lf 49637548) (lf 49637548)) (node (lf 61707947) (lf 22322110502) (lf 61707947) (lf 61707947)) (lf 209261))) (node (node (node (lf 43848327) (lf 25812566044) (lf 43848327) (lf 43848327)) (node (lf 14642600461) (lf 17065010286620) (lf 14642600461) (lf 14642600461)) (node (lf 12502469133) (lf 16795916888106) (lf 12502469133) (lf 12502469133)) (node (lf 33484820696) (lf 16799258171440) (lf 33484820696) (lf 33484820696))) (node (node (lf 40708755) (lf 17070935568468) (lf 40708755) (lf 40708755)) (node (lf 16654319568018) (lf 21226353694) (lf 16654319568018) (lf 16654319568018)) (node (lf 63069) (lf 15961199501320) (lf 63069) (lf 63069)) (lf 212253)) (node (node (lf 3899402765) (lf 45642798) (lf 3899402765) (lf 3899402765)) (node (lf 7664855577) (lf 7471479764576302) (lf 7664855577) (lf 7664855577)) (node (lf 64344805) (lf 8316587332369420) (lf 64344805) (lf 64344805)) (lf 204101)) (node (node (lf 8104935923207842) (lf 6344065068055576) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8470158879) (lf 14522126978062) (lf 8470158879) (lf 8470158879)) (node (lf 66969263) (lf 32791128112) (lf 66969263) (lf 66969263)) (lf 215421)))) (node (node (node (node (lf 34323) (lf 50415168) (lf 34323) (lf 34323)) (node (lf 14103628297) (lf 11840171563032) (lf 14103628297) (lf 14103628297)) (node (lf 98881) (lf 14525349788692) (lf 98881) (lf 98881)) (node (lf 30714421) (lf 16239836553252) (lf 30714421) (lf 30714421))) (node (node (lf 22588494468) (lf 21918948382) (lf 22588494468) (lf 22588494468)) (node (lf 8468586027) (lf 17478939338780) (lf 8468586027) (lf 8468586027)) (node (lf 108179) (lf 31193878584) (lf 108179) (lf 108179)) (lf 34291445439)) (node (node (lf 14592727393412) (lf 45636636) (lf 14592727393412) (lf 14592727393412)) (node (lf 15719492133) (lf 13216704918568) (lf 15719492133) (lf 15719492133)) (node (lf 24418845) (lf 12940773193740) (lf 24418845) (lf 24418845)) (lf 204071)) (node (node (lf 13078081645710) (lf 47749174) (lf 13078081645710) (lf 13078081645710)) (node (lf 5624718865319612440) (lf 17066620917812) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 62770855) (lf 13490531108884) (lf 62770855) (lf 62770855)) (lf 217429))) (node (node (node (lf 6836920372497540) (lf 13421544225816) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5370334616419582986) (lf 12527361092632) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 102083) (lf 28362960932) (lf 102083) (lf 102083)) (node (lf 31780407) (lf 15965226037286) (lf 31780407) (lf 31780407))) (node (node (lf 7118946179815563) (lf 17065547171372) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23533014671) (lf 20486172) (lf 23533014671) (lf 23533014671)) (node (lf 61017) (lf 16383606840388) (lf 61017) (lf 61017)) (lf 205711)) (node (node (lf 48049799) (lf 25811255326) (lf 48049799) (lf 48049799)) (node (lf 16792832795812) (lf 12392611211308) (lf 16792832795812) (lf 16792832795812)) (node (lf 58987) (lf 11701114131468) (lf 58987) (lf 58987)) (lf 205107)) (node (node (lf 5263726381306497570) (lf 33336389696) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 16021037) (lf 8740318608402496) (lf 16021037) (lf 16021037)) (node (lf 17073763371176) (lf 13488899518484) (lf 17073763371176) (lf 17073763371176)) (lf 200035))) (node (node (node (lf 39131781) (lf 26212341784) (lf 39131781) (lf 39131781)) (node (lf 14642600491) (lf 12528165338140) (lf 14642600491) (lf 14642600491)) (node (lf 30922343558) (lf 16246160021542) (lf 30922343558) (lf 30922343558)) (node (lf 16271594041) (lf 25248690224) (lf 16271594041) (lf 16271594041))) (node (node (lf 10615528967) (lf 25812566074) (lf 10615528967) (lf 10615528967)) (node (lf 20899323729960) (lf 11978410581022) (lf 20899323729960) (lf 20899323729960)) (node (lf 23374409) (lf 6906325683415048) (lf 23374409) (lf 23374409)) (lf 206095)) (node (node (lf 14864921996436) (lf 24204306476) (lf 14864921996436) (lf 14864921996436)) (node (lf 25683650199) (lf 23105933356) (lf 25683650199) (lf 25683650199)) (node (lf 8530729332999330) (lf 16786373238796) (lf 8530729332999330) (lf 8530729332999330)) (lf 219451)) (node (node (lf 7394316839) (lf 34156379256) (lf 7394316839) (lf 7394316839)) (node (lf 8740697647) (lf 28355620872) (lf 8740697647) (lf 8740697647)) (node (lf 28613165) (lf 12942120613930) (lf 28613165) (lf 28613165)) (lf 199029))) (node (node (node (lf 43855495) (lf 51157020) (lf 43855495) (lf 43855495)) (node (lf 14645746189) (lf 12530044393500) (lf 14645746189) (lf 14645746189)) (node (lf 11688645605233676) (lf 28369254448) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 63035) (lf 8316454993688626) (lf 63035) (lf 63035))) (node (node (lf 11415071251) (lf 22588444696) (lf 11415071251) (lf 11415071251)) (node (lf 7664330277) (lf 17063668125726) (lf 7664330277) (lf 7664330277)) (node (lf 38427) (lf 16785836371976) (lf 38427) (lf 38427)) (lf 220445)) (node (node (lf 9998691925767188) (lf 45653038) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 16257413687) (lf 8738254608165934) (lf 16257413687) (lf 16257413687)) (node (lf 62245573) (lf 8601223407130636) (lf 62245573) (lf 62245573)) (lf 213321)) (node (node (lf 86569) (lf 10878098881560) (lf 86569) (lf 86569)) (node (lf 25954184879) (lf 28357193742) (lf 25954184879) (lf 25954184879)) (node (lf 62773993) (lf 16243071440956) (lf 62773993) (lf 62773993)) (lf 213375)))) (node (node (node (node (lf 75397) (lf 83532) (lf 75397) (lf 75397)) (node (lf 14107824649) (lf 6345164579691544) (lf 14107824649) (lf 14107824649)) (node (lf 17071665) (lf 16383594257428) (lf 17071665) (lf 17071665)) (node (lf 32947153589) (lf 12941289091108) (lf 32947153589) (lf 32947153589))) (node (node (lf 11278859) (lf 22591337512) (lf 11278859) (lf 11278859)) (node (lf 6589009423) (lf 14592978742300) (lf 6589009423) (lf 6589009423)) (node (lf 15725791765) (lf 32804497464) (lf 15725791765) (lf 15725791765)) (lf 34291178686)) (node (node (lf 8139287) (lf 50364444) (lf 8139287) (lf 8139287)) (node (lf 5552520258781464596) (lf 7472303592996904) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 65119) (lf 16376747056140) (lf 65119) (lf 65119)) (lf 199979)) (node (node (lf 50676377) (lf 34139077686) (lf 50676377) (lf 50676377)) (node (lf 8471209515) (lf 17479207777334) (lf 8471209515) (lf 8471209515)) (node (lf 119401) (lf 6696320571557908) (lf 119401) (lf 119401)) (lf 214359))) (node (node (node (lf 9703941) (lf 13423691717656) (lf 9703941) (lf 9703941)) (node (lf 23533541003) (lf 13214557434904) (lf 23533541003) (lf 23533541003)) (node (lf 13576213061) (lf 15971281588260) (lf 13576213061) (lf 13576213061)) (node (lf 66974455) (lf 22831718442) (lf 66974455) (lf 66974455))) (node (node (lf 10346576397) (lf 14594747181102) (lf 10346576397) (lf 10346576397)) (node (lf 32123999887) (lf 17070915889180) (lf 32123999887) (lf 32123999887)) (node (lf 48663) (lf 16798746208360) (lf 48663) (lf 48663)) (lf 222127)) (node (node (lf 7656975881) (lf 28495620126) (lf 7656975881) (lf 7656975881)) (node (lf 93751) (lf 12530049117228) (lf 93751) (lf 93751)) (node (lf 118501) (lf 6696731814679564) (lf 118501) (lf 118501)) (lf 219445)) (node (node (lf 24338846373) (lf 55617608) (lf 24338846373) (lf 24338846373)) (node (lf 8740166173) (lf 28362980900) (lf 8740166173) (lf 8740166173)) (node (lf 29152811) (lf 8316450967156756) (lf 29152811) (lf 29152811)) (lf 201065))) (node (node (node (lf 51718789) (lf 21918923804) (lf 51718789) (lf 51718789)) (node (lf 8199099917) (lf 11979749609500) (lf 8199099917) (lf 8199099917)) (node (lf 14112033289) (lf 14523744937002) (lf 14112033289) (lf 14112033289)) (node (lf 16271061561) (lf 13081949796400) (lf 16271061561) (lf 16271061561))) (node (node (lf 23529856647) (lf 25812572224) (lf 23529856647) (lf 23529856647)) (node (lf 5516420955310679586) (lf 8738115021727774) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 23368217) (lf 21510516744) (lf 23368217) (lf 23368217)) (lf 205077)) (node (node (lf 8141339) (lf 45125676) (lf 8141339) (lf 8141339)) (node (lf 13081309170838) (lf 14591636576300) (lf 13081309170838) (lf 13081309170838)) (node (lf 27576901) (lf 16236615331852) (lf 27576901) (lf 27576901)) (lf 209815)) (node (node (lf 5299825683971458054) (lf 12389920552984) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062723127) (lf 14526151952392) (lf 17062723127) (lf 17062723127)) (node (lf 31871060140) (lf 16378094476330) (lf 31871060140) (lf 31871060140)) (lf 203659))) (node (node (node (lf 5509485063) (lf 11566791020574) (lf 5509485063) (lf 5509485063)) (node (lf 25412586125) (lf 23105919004) (lf 25412586125) (lf 25412586125)) (node (lf 14918915599) (lf 14525089216562) (lf 14918915599) (lf 14918915599)) (node (lf 66975467) (lf 13494268229688) (lf 66975467) (lf 66975467))) (node (node (lf 11422415381) (lf 24467500056) (lf 11422415381) (lf 11422415381)) (node (lf 8201201173) (lf 17475986562078) (lf 8201201173) (lf 8201201173)) (node (lf 113307) (lf 9776968768524) (lf 113307) (lf 113307)) (lf 217375)) (node (node (lf 81439) (lf 24474840116) (lf 81439) (lf 81439)) (node (lf 8739121705) (lf 17065815611438) (lf 8739121705) (lf 8739121705)) (node (lf 60132005) (lf 8174475721856014) (lf 60132005) (lf 60132005)) (lf 212301)) (node (node (lf 14103629349) (lf 6344752262828056) (lf 14103629349) (lf 14103629349)) (node (lf 34276212399) (lf 15971275821070) (lf 34276212399) (lf 34276212399)) (node (lf 62511336) (lf 11429457447972) (lf 62511336) (lf 62511336)) (lf 51195928)))) (node (node (node (node (lf 75399) (lf 55674452) (lf 75399) (lf 75399)) (node (lf 31317117577) (lf 8737701899557912) (lf 31317117577) (lf 31317117577)) (node (lf 17068593) (lf 28364587050) (lf 17068593) (lf 17068593)) (node (lf 32943483573) (lf 8175715625236516) (lf 32943483573) (lf 32943483573))) (node (node (lf 37558923) (lf 23128215596) (lf 37558923) (lf 37558923)) (node (lf 14911036943) (lf 28476208156) (lf 14911036943) (lf 14911036943)) (node (lf 6128983214008076308) (lf 16246165788732) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 65089)) (node (node (lf 14429703) (lf 55617564) (lf 14429703) (lf 14429703)) (node (lf 24340417173) (lf 14591099705384) (lf 24340417173) (lf 24340417173)) (node (lf 111265) (lf 6274107029604364) (lf 111265) (lf 111265)) (lf 208171)) (node (node (lf 22051) (lf 39994) (lf 22051) (lf 22051)) (node (lf 5660817894048289818) (lf 17479207786550) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 12674634408300584) (lf 13076581081108) (lf 12674634408300584) (lf 12674634408300584)) (lf 210267))) (node (node (node (lf 18094597) (lf 13424765463576) (lf 18094597) (lf 18094597)) (node (lf 16103756617378) (lf 13214559535128) (lf 16103756617378) (lf 16103756617378)) (node (lf 30657317570) (lf 14522670142502) (lf 30657317570) (lf 30657317570)) (node (lf 64874167) (lf 15965762904106) (lf 64874167) (lf 64874167))) (node (node (lf 9434640312965636) (lf 14592731031604) (lf 9434640312965636) (lf 9434640312965636)) (node (lf 32128196239) (lf 6415396690745374) (lf 32128196239) (lf 32128196239)) (node (lf 111315) (lf 11013942417416) (lf 111315) (lf 111315)) (lf 201993)) (node (node (lf 9857674860046344) (lf 44069928) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 15986880051) (lf 8738254339730476) (lf 15986880051) (lf 15986880051)) (node (lf 117411) (lf 8385581687526412) (lf 117411) (lf 117411)) (lf 219447)) (node (node (lf 24338844293) (lf 55617612) (lf 24338844293) (lf 24338844293)) (node (lf 5694805928496355356) (lf 14518904167432) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 65920747) (lf 8598475701782548) (lf 65920747) (lf 65920747)) (lf 199021))) (node (node (node (lf 10228231) (lf 24201947164) (lf 10228231) (lf 10228231)) (node (lf 6588484109) (lf 13216704909340) (lf 6588484109) (lf 6588484109)) (node (lf 11547632701048840) (lf 14526160865322) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 17144231350488) (lf 16792815695920) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 23395376778) (lf 17480559688768) (lf 23395376778) (lf 23395376778)) (node (lf 32662973107) (lf 7471615056047134) (lf 32662973107) (lf 32662973107)) (node (lf 56994457) (lf 11425701448712) (lf 56994457) (lf 56994457)) (lf 214297)) (node (node (lf 15480339) (lf 33331146796) (lf 15480339) (lf 15480339)) (node (lf 16930540702870) (lf 8740315924047916) (lf 16930540702870) (lf 16930540702870)) (node (lf 30722629) (lf 8316449893414924) (lf 30722629) (lf 30722629)) (lf 222127)) (node (node (lf 24606232199) (lf 14588952197144) (lf 24606232199) (lf 24606232199)) (node (lf 17062196791) (lf 16795907975176) (lf 17062196791) (lf 17062196791)) (node (lf 66969323) (lf 25274906672) (lf 66969323) (lf 66969323)) (lf 201607))) (node (node (node (lf 9293627404848132) (lf 11979107884062) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 12942525941900) (lf 12392873352220) (lf 12942525941900) (lf 12942525941900)) (node (lf 11759152057322510) (lf 16246163167282) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 55869) (lf 16792815695928) (lf 55869) (lf 55869))) (node (node (lf 4974933053049678340) (lf 39884824) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15717393941) (lf 6415535471877160) (lf 15717393941) (lf 15717393941)) (node (lf 128715) (lf 10189285632012) (lf 128715) (lf 128715)) (lf 199973)) (node (node (lf 10069198377856014) (lf 47224884) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16255314473) (lf 8951422426589230) (lf 16255314473) (lf 16255314473)) (node (lf 27577895) (lf 13488094212110) (lf 27577895) (lf 27577895)) (lf 210255)) (node (node (lf 7661178377) (lf 11565293129752) (lf 7661178377) (lf 7661178377)) (node (lf 34275683999) (lf 28361959444) (lf 34275683999) (lf 34275683999)) (node (lf 64874163) (lf 6274522567693348) (lf 64874163) (lf 64874163)) (lf 51199006))))) (node (node (node (node (node (lf 5639) (lf 83514) (lf 5639) (lf 5639)) (node (lf 14105727525) (lf 6415395885439000) (lf 14105727525) (lf 14105727525)) (node (lf 17480567053470) (lf 14523739169812) (lf 17480567053470) (lf 17480567053470)) (node (lf 31779381) (lf 12941289087012) (lf 31779381) (lf 31779381))) (node (node (lf 20437077124) (lf 26213905438) (lf 20437077124) (lf 20437077124)) (node (lf 16243074877580) (lf 24174422044) (lf 16243074877580) (lf 16243074877580)) (node (lf 109267) (lf 25523158072) (lf 109267) (lf 109267)) (node (lf 33353279) (lf 8319479992864828) (lf 33353279) (lf 33353279))) (node (node (lf 12389946041476) (lf 41434140) (lf 12389946041476) (lf 12389946041476)) (node (lf 15718443557) (lf 6767928951204904) (lf 15718443557) (lf 15718443557)) (node (lf 47701) (lf 21511561228) (lf 47701) (lf 47701)) (lf 197927)) (node (node (lf 11016497343630) (lf 47739958) (lf 11016497343630) (lf 11016497343630)) (node (lf 5624718865320142888) (lf 17066620908596) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 61198023) (lf 11703824700436) (lf 61198023) (lf 61198023)) (lf 211285))) (node (node (node (lf 99979) (lf 21917349912) (lf 99979) (lf 99979)) (node (lf 31182899336) (lf 7471476811786264) (lf 31182899336) (lf 31182899336)) (node (lf 50690208) (lf 14522669618212) (lf 50690208) (lf 50690208)) (node (lf 16868812368052) (lf 15965226033190) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 44899979) (lf 26217585708) (lf 44899979) (lf 44899979)) (node (lf 14914706983) (lf 17068231524380) (lf 14914706983) (lf 14914706983)) (node (lf 8599858840176788) (lf 16383605267518) (lf 8599858840176788) (lf 8599858840176788)) (lf 201987)) (node (node (lf 41758355) (lf 24200636446) (lf 41758355) (lf 41758355)) (node (lf 32932981397) (lf 7471067179277356) (lf 32932981397) (lf 32932981397)) (node (lf 51779) (lf 5992769489751052) (lf 51779) (lf 51779)) (lf 197939)) (node (node (lf 91811) (lf 50370624) (lf 91811) (lf 91811)) (node (lf 8202775069) (lf 17070915889210) (lf 8202775069) (lf 8202775069)) (node (lf 61196969) (lf 6697282644239380) (lf 61196969) (lf 61196969)) (lf 207763))) (node (node (node (lf 39129733) (lf 21917372440) (lf 39129733) (lf 39129733)) (node (lf 6588487205) (lf 14588952219672) (lf 6588487205) (lf 6588487205)) (node (lf 20746823) (lf 14525354507302) (lf 20746823) (lf 20746823)) (node (lf 16271600185) (lf 8175716430542890) (lf 16271600185) (lf 16271600185))) (node (node (lf 23122482308) (lf 26220196918) (lf 23122482308) (lf 23122482308)) (node (lf 10700453750265896) (lf 8737565265909790) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 108183) (lf 8383519566338056) (lf 108183) (lf 108183)) (lf 203021)) (node (node (lf 21649238665) (lf 33330098216) (lf 21649238665) (lf 21649238665)) (node (lf 5588619561984091158) (lf 17065547166764) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 120483) (lf 15961736372236) (lf 120483) (lf 120483)) (lf 207161)) (node (node (lf 8034428933981316) (lf 66649166) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 25819441324) (lf 14522662278152) (lf 25819441324) (lf 25819441324)) (node (lf 8812479994762410) (lf 22858981418) (lf 8812479994762410) (lf 8812479994762410)) (lf 205711))) (node (node (node (lf 52236935) (lf 26222821404) (lf 52236935) (lf 52236935)) (node (lf 8199096845) (lf 17477328719900) (lf 8199096845) (lf 8199096845)) (node (lf 14649952781) (lf 28366627888) (lf 14649952781) (lf 14649952781)) (node (lf 33484296408) (lf 12943168139314) (lf 33484296408) (lf 33484296408))) (node (node (lf 47000211) (lf 17483252431956) (lf 47000211) (lf 47000211)) (node (lf 16654588003474) (lf 17063668118558) (lf 16654588003474) (lf 16654588003474)) (node (lf 47643) (lf 12250335175688) (lf 47643) (lf 47643)) (lf 215325)) (node (node (lf 8194894349) (lf 25815449646) (lf 8194894349) (lf 8194894349)) (node (lf 16255315509) (lf 8738117169211438) (lf 16255315509) (lf 16255315509)) (node (lf 61196997) (lf 8316999649232908) (lf 61196997) (lf 61196997)) (lf 206149)) (node (node (lf 8104385361822854) (lf 6414433812757528) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062194735) (lf 14522663851022) (lf 17062194735) (lf 17062194735)) (node (lf 34288293551) (lf 25274906680) (lf 34288293551) (lf 34288293551)) (lf 219517)))) (node (node (node (node (lf 4650039322884967428) (lf 50366016) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7663276553) (lf 7470927055968280) (lf 7663276553) (lf 7663276553)) (node (lf 8740698673) (lf 14526155098132) (lf 8740698673) (lf 8740698673)) (node (lf 6705586425683814452) (lf 12254093272100) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 71179) (lf 14594742986782) (lf 71179) (lf 71179)) (node (lf 6589011471) (lf 24442858524) (lf 6589011471) (lf 6589011471)) (node (lf 109141) (lf 31730751544) (lf 109141) (lf 109141)) (lf 34291441343)) (node (node (lf 14592728181380) (lf 47212572) (lf 14592728181380) (lf 14592728181380)) (node (lf 15719492117) (lf 17065010295848) (lf 15719492117) (lf 15719492117)) (node (lf 47645) (lf 13490529011724) (lf 47645) (lf 47645)) (lf 207143)) (node (node (lf 25946308249) (lf 47750198) (lf 25946308249) (lf 25946308249)) (node (lf 8471737907) (lf 17478939351092) (lf 8471737907) (lf 8471737907)) (node (lf 64868007) (lf 6274108103346196) (lf 64868007) (lf 64868007)) (lf 218453))) (node (node (node (lf 68101) (lf 11566789447704) (lf 68101) (lf 68101)) (node (lf 5372024291182269986) (lf 12527364762648) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 104131) (lf 14525085546532) (lf 104131) (lf 104131)) (node (lf 31254071) (lf 6697972254930982) (lf 31254071) (lf 31254071))) (node (node (lf 72205) (lf 12530341407790) (lf 72205) (lf 72205)) (node (lf 32123999911) (lf 33317492764) (lf 32123999911) (lf 32123999911)) (node (lf 45591) (lf 16795923703876) (lf 45591) (lf 45591)) (lf 206083)) (node (node (lf 6414433838244998) (lf 41455646) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16792832795796) (lf 7471479496140844) (lf 16792832795796) (lf 16792832795796)) (node (lf 54851) (lf 6274519346467852) (lf 54851) (lf 54851)) (lf 207155)) (node (node (lf 5263725831013024772) (lf 34141699136) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 16021021) (lf 33317492808) (lf 16021021) (lf 16021021)) (node (lf 120427) (lf 16787446984724) (lf 120427) (lf 120427)) (lf 202083))) (node (node (node (lf 43326085) (lf 21917375512) (lf 43326085) (lf 43326085)) (node (lf 8199099941) (lf 13215362726940) (lf 8199099941) (lf 8199099941)) (node (lf 14112034373) (lf 16383598976038) (lf 14112034373) (lf 14112034373)) (node (lf 31779433) (lf 31165804592) (lf 31779433) (lf 31779433))) (node (node (lf 10615537167) (lf 33328787514) (lf 10615537167) (lf 10615537167)) (node (lf 91699) (lf 11978414251038) (lf 91699) (lf 91699)) (node (lf 31765077) (lf 11291504691208) (lf 31765077) (lf 31765077)) (lf 198933)) (node (node (lf 14863981684872) (lf 24472742956) (lf 14863981684872) (lf 14863981684872)) (node (lf 33201942195) (lf 14591636574252) (lf 33201942195) (lf 33201942195)) (node (lf 117349) (lf 6626912825795596) (lf 117349) (lf 117349)) (lf 220475)) (node (node (lf 5298136284355380230) (lf 10878086297624) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740697631) (lf 14525078206472) (lf 8740697631) (lf 8740697631)) (node (lf 12814616116631596) (lf 13491876431914) (lf 12814616116631596) (lf 12814616116631596)) (lf 202101))) (node (node (node (lf 52252295) (lf 28496930844) (lf 52252295) (lf 52252295)) (node (lf 25412589221) (lf 23100676124) (lf 25412589221) (lf 25412589221)) (node (lf 5984586549879670796) (lf 31730751536) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 33355323) (lf 8386823738390578) (lf 33355323) (lf 33355323))) (node (node (lf 7121154581) (lf 23125317656) (lf 7121154581) (lf 7121154581)) (node (lf 7664330261) (lf 17063668127774) (lf 7664330261) (lf 7664330261)) (node (lf 6237280849675981850) (lf 6909074462504968) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 210207)) (node (node (lf 9998691925767180) (lf 28499814446) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 7664849433) (lf 17065815602222) (lf 7664849433) (lf 7664849433)) (node (lf 62245541) (lf 11428945218574) (lf 62245541) (lf 62245541)) (lf 216393)) (node (node (lf 6587436581) (lf 7469964983286808) (lf 6587436581) (lf 6587436581)) (node (lf 25954184863) (lf 12938342332430) (lf 25954184863) (lf 25954184863)) (node (lf 122605) (lf 16792827258940) (lf 122605) (lf 122605)) (lf 215423)))) (node (node (node (node (lf 83589) (lf 99916) (lf 83589) (lf 83589)) (node (lf 22726658697) (lf 6415533324393496) (lf 22726658697) (lf 22726658697)) (node (lf 8740172337) (lf 16795911120916) (lf 8740172337) (lf 8740172337)) (node (lf 33484557013) (lf 15964957601828) (lf 33484557013) (lf 33484557013))) (node (node (lf 19667467) (lf 14594745608232) (lf 19667467) (lf 19667467)) (node (lf 14911036967) (lf 17066889341980) (lf 14911036967) (lf 14911036967)) (node (lf 6128983214411523140) (lf 14525360274492) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34290130110)) (node (node (lf 6565383) (lf 36892) (lf 6565383) (lf 6565383)) (node (lf 25414690469) (lf 8738940997632040) (lf 25414690469) (lf 25414690469)) (node (lf 48671) (lf 16789063919628) (lf 48671) (lf 48671)) (lf 203051)) (node (node (lf 25812090008) (lf 50364474) (lf 25812090008) (lf 25812090008)) (node (lf 7932237339) (lf 13218586066998) (lf 7932237339) (lf 7932237339)) (node (lf 12674634408839208) (lf 8596276678510612) (lf 12674634408839208) (lf 12674634408839208)) (lf 217431))) (node (node (node (lf 18092549) (lf 12391423174680) (lf 18092549) (lf 18092549)) (node (lf 31587130027) (lf 20419998744) (lf 31587130027) (lf 31587130027)) (node (lf 5840188786643076100) (lf 16246159497252) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 65400551) (lf 12942094393386) (lf 65400551) (lf 65400551))) (node (node (lf 9432439138292740) (lf 13218341486644) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 25681546895) (lf 17488066179100) (lf 25681546895) (lf 25681546895)) (node (lf 36375) (lf 16386966215788) (lf 36375) (lf 36375)) (lf 216327)) (node (node (lf 7656974857) (lf 33327476766) (lf 7656974857) (lf 7656974857)) (node (lf 8470687283) (lf 12530050165804) (lf 8470687283) (lf 8470687283)) (node (lf 120549) (lf 6907838048785420) (lf 120549) (lf 120549)) (lf 220469)) (node (node (lf 30781297317) (lf 65073224) (lf 30781297317) (lf 30781297317)) (node (lf 17070621) (lf 28364553770) (lf 17070621) (lf 17070621)) (node (lf 28087851) (lf 8597925945964564) (lf 28087851) (lf 28087851)) (lf 202089))) (node (node (node (lf 51726981) (lf 26213891100) (lf 51726981) (lf 51726981)) (node (lf 14645746219) (lf 12392068042780) (lf 14645746219) (lf 14645746219)) (node (lf 11547632701049924) (lf 28364533802) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 31773241) (lf 13494268229680) (lf 31773241) (lf 31773241))) (node (node (lf 11978432910470) (lf 25812573248) (lf 11978432910470) (lf 11978432910470)) (node (lf 5516420680164066322) (lf 8949221255833630) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31765017) (lf 11288262494216) (lf 31765017) (lf 31765017)) (lf 206101)) (node (node (lf 7616019) (lf 45127724) (lf 7616019) (lf 7616019)) (node (lf 16930540709030) (lf 17065547175980) (lf 16930540709030) (lf 16930540709030)) (node (lf 27576869) (lf 16786373242892) (lf 27576869) (lf 27576869)) (lf 211265)) (node (node (lf 24607806119) (lf 20416313368) (lf 24607806119) (lf 24607806119)) (node (lf 8740691487) (lf 15971274248200) (lf 8740691487) (lf 8740691487)) (node (lf 122479) (lf 16790411339818) (lf 122479) (lf 122479)) (lf 214393))) (node (node (node (lf 9808646663) (lf 13422887981086) (lf 9808646663) (lf 9808646663)) (node (lf 31859235493) (lf 14591636559900) (lf 31859235493) (lf 31859235493)) (node (lf 11759152057324614) (lf 14525357653042) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 34157225194) (lf 15968178829368) (lf 34157225194) (lf 34157225194))) (node (node (lf 4973805503337735172) (lf 39875608) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15719492147) (lf 8740314044999710) (lf 15719492147) (lf 15719492147)) (node (lf 108235) (lf 6624438924614668) (lf 108235) (lf 108235)) (lf 218399)) (node (node (lf 10069194215795726) (lf 47215668) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8739121689) (lf 17478134044718) (lf 8739121689) (lf 8739121689)) (node (lf 8601235784829092) (lf 15962004807694) (lf 8601235784829092) (lf 8601235784829092)) (lf 216397)) (node (node (lf 7663276583) (lf 6415121007530008) (lf 7663276583) (lf 7663276583)) (node (lf 34276212383) (lf 16246153730062) (lf 34276212383) (lf 34276212383)) (node (lf 30729779) (lf 11429459545124) (lf 30729779) (lf 30729779)) (lf 83484)))) (node (node (node (node (lf 83591) (lf 65095288) (lf 83591) (lf 83591)) (node (lf 22726396040) (lf 6415945641256984) (lf 22726396040) (lf 22726396040)) (node (lf 11263474171670576) (lf 28366684210) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 17075377129684) (lf 8316453114640420) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 40704651) (lf 26217582636) (lf 40704651) (lf 40704651)) (node (lf 6319525391) (lf 33317483548) (lf 6319525391) (lf 6319525391)) (node (lf 32939281045) (lf 16383604743228) (lf 32939281045) (lf 32939281045)) (lf 62017)) (node (node (lf 40185491) (lf 65073180) (lf 40185491) (lf 40185491)) (node (lf 32930883237) (lf 17065010305064) (lf 32930883237) (lf 32930883237)) (node (lf 57782432) (lf 11288799365132) (lf 57782432) (lf 57782432)) (lf 198961)) (node (node (lf 26147) (lf 55617594) (lf 26147) (lf 26147)) (node (lf 96829) (lf 8740317266225206) (lf 96829) (lf 96829)) (node (lf 65393383) (lf 16237689069588) (lf 65393383) (lf 65393383)) (lf 212315))) (node (node (node (lf 9710085) (lf 21917365272) (lf 9710085) (lf 9710085)) (node (lf 8245123388097674) (lf 13214560583704) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28505900164) (lf 28363481126) (lf 28505900164) (lf 28505900164)) (node (lf 66973415) (lf 16240641859626) (lf 66973415) (lf 66973415))) (node (node (lf 23122482308) (lf 14594748753972) (lf 23122482308) (lf 23122482308)) (node (lf 16380782793894) (lf 11840971626526) (lf 16380782793894) (lf 16380782793894)) (node (lf 126681) (lf 5990982246471688) (lf 126681) (lf 126681)) (lf 206089)) (node (node (lf 9857679021583380) (lf 25813876776) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8470687271) (lf 8949360573836332) (lf 8470687271) (lf 8470687271)) (node (lf 120551) (lf 18805186572) (lf 120551) (lf 120551)) (lf 198969)) (node (node (lf 30783396517) (lf 65073228) (lf 30783396517) (lf 30783396517)) (node (lf 25953659565) (lf 14519709476872) (lf 25953659565) (lf 25953659565)) (node (lf 62772939) (lf 8600949602963476) (lf 62772939) (lf 62772939)) (lf 200045))) (node (node (node (lf 10231303) (lf 26219669532) (lf 10231303) (lf 10231303)) (node (lf 14642600485) (lf 22567473180) (lf 14642600485) (lf 14642600485)) (node (lf 20748875) (lf 15971283161130) (lf 20748875) (lf 20748875)) (node (lf 33484826856) (lf 13494536666160) (lf 33484826856) (lf 33484826856))) (node (node (lf 23395376774) (lf 51157064) (lf 23395376774) (lf 23395376774)) (node (lf 32662447763) (lf 8738252460682270) (lf 32662447763) (lf 32662447763)) (node (lf 127705) (lf 8174200038640648) (lf 127705) (lf 127705)) (lf 217369)) (node (node (lf 41760403) (lf 34136456236) (lf 41760403) (lf 41760403)) (node (lf 8668436843023510) (lf 8951422158153772) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 30722597) (lf 8386818638116876) (lf 30722597) (lf 30722597)) (lf 198981)) (node (node (lf 31052354215) (lf 17062862796824) (lf 31052354215) (lf 31052354215)) (node (lf 8471207455) (lf 14522663326732) (lf 8471207455) (lf 8471207455)) (node (lf 62772911) (lf 26348652592) (lf 62772911) (lf 62772911)) (lf 211325))) (node (node (node (lf 9293627408781830) (lf 12391424747550) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 16243074880676) (lf 12530312829980) (lf 16243074880676) (lf 16243074880676)) (node (lf 6020685853350202382) (lf 16383602121778) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 30726717) (lf 16793889441848) (lf 30726717) (lf 30726717))) (node (node (lf 28635900563) (lf 39885848) (lf 28635900563) (lf 28635900563)) (node (lf 8202250789) (lf 6767379195386920) (lf 8202250789) (lf 8202250789)) (node (lf 128667) (lf 6624851241478156) (lf 128667) (lf 128667)) (lf 202021)) (node (node (lf 5155429569463331854) (lf 47225908) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255314457) (lf 12531119189044) (lf 16255314457) (lf 16255314457)) (node (lf 29150759) (lf 6697969033705486) (lf 29150759) (lf 29150759)) (lf 213327)) (node (node (lf 14107824679) (lf 7470652178059288) (lf 14107824679) (lf 14107824679)) (node (lf 34275679903) (lf 14521860114452) (lf 34275679903) (lf 34275679903)) (node (lf 65922739) (lf 6626366291203108) (lf 65922739) (lf 65922739)) (lf 45172268))))) (node (node (node (node (node (lf 9735) (lf 99898) (lf 9735) (lf 9735)) (node (lf 7661177353) (lf 11840169990168) (lf 7661177353) (lf 7661177353)) (node (lf 8950050333482142) (lf 28358766612) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 16271059509) (lf 13078728564772) (lf 16271059509) (lf 16271059509))) (node (node (lf 22584560772) (lf 21918945310) (lf 22584560772) (lf 22584560772)) (node (lf 89647) (lf 13218315528220) (lf 89647) (lf 89647)) (node (lf 108227) (lf 28369779768) (lf 108227) (lf 108227)) (node (lf 33349183) (lf 8390123615475772) (lf 33349183) (lf 33349183))) (node (node (lf 14588969297028) (lf 44060700) (lf 14588969297028) (lf 14588969297028)) (node (lf 15718443541) (lf 12529513294888) (lf 15718443541) (lf 15718443541)) (node (lf 24422941) (lf 12253578421260) (lf 24422941) (lf 24422941)) (lf 200999)) (node (node (lf 13078217176214) (lf 25817546806) (lf 13078217176214) (lf 13078217176214)) (node (lf 5624718865320142872) (lf 7472305203609652) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 61197991) (lf 21513658388) (lf 61197991) (lf 61197991)) (lf 212309))) (node (node (node (lf 83603) (lf 26212317208) (lf 83603) (lf 83603)) (node (lf 87595) (lf 8738114216421400) (lf 87595) (lf 87595)) (node (lf 35395) (lf 14523743364132) (lf 35395) (lf 35395)) (node (lf 17075373451444) (lf 12254361707558) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 44906123) (lf 14591657289772) (lf 44906123) (lf 44906123)) (node (lf 14910508559) (lf 19959836) (lf 14910508559) (lf 14910508559)) (node (lf 8600133718083732) (lf 15971289976900) (lf 8600133718083732) (lf 8600133718083732)) (lf 203659)) (node (node (lf 48049811) (lf 24469072926) (lf 48049811) (lf 48049811)) (node (lf 32930876053) (lf 8737704583912492) (lf 32930876053) (lf 32930876053)) (node (lf 54887) (lf 11426236222476) (lf 54887) (lf 54887)) (lf 199987)) (node (node (lf 84517) (lf 50371648) (lf 84517) (lf 84517)) (node (lf 16021045) (lf 25789763648) (lf 16021045) (lf 16021045)) (node (lf 33481411241) (lf 8597238751192084) (lf 33481411241) (lf 33481411241)) (lf 220075))) (node (node (node (lf 43324037) (lf 26212339736) (lf 43324037) (lf 43324037)) (node (lf 8200149547) (lf 14588952221720) (lf 8200149547) (lf 8200149547)) (node (lf 27038279) (lf 14526159816742) (lf 27038279) (lf 27038279)) (node (lf 31780457) (lf 8316453919946794) (lf 31780457) (lf 31780457))) (node (node (lf 45161092) (lf 26220206134) (lf 45161092) (lf 45161092)) (node (lf 20897309677608) (lf 8948671500015646) (lf 20897309677608) (lf 20897309677608)) (node (lf 126615) (lf 11015016163336) (lf 126615) (lf 126615)) (lf 206093)) (node (node (lf 11015690987656) (lf 34135407656) (lf 11015690987656) (lf 11015690987656)) (node (lf 5588619561984085014) (lf 17477865600044) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 124611) (lf 16236615327756) (lf 124611) (lf 124611)) (lf 210235)) (node (node (lf 8034429470852228) (lf 33341632596) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 97855) (lf 28355616776) (lf 97855) (lf 97855)) (node (lf 121453) (lf 12254925841450) (lf 121453) (lf 121453)) (lf 209263))) (node (node (node (lf 43851399) (lf 51154972) (lf 43851399) (lf 43851399)) (node (lf 14645746213) (lf 11980286482460) (lf 14645746213) (lf 14645746213)) (node (lf 11688645605233732) (lf 21786672) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 128635) (lf 16791473516594) (lf 128635) (lf 128635))) (node (node (lf 47001235) (lf 39860248) (lf 47001235) (lf 47001235)) (node (lf 92725) (lf 17475986551838) (lf 92725) (lf 92725)) (node (lf 42571) (lf 12937530994696) (lf 42571) (lf 42571)) (lf 217373)) (node (node (lf 12489861645) (lf 45649966) (lf 12489861645) (lf 12489861645)) (node (lf 8739122729) (lf 12530313882670) (lf 8739122729) (lf 8739122729)) (node (lf 61196965) (lf 8598474628040716) (lf 61196965) (lf 61196965)) (lf 209221)) (node (node (lf 8104935117636742) (lf 10878093638680) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062194719) (lf 14523737596942) (lf 17062194719) (lf 17062194719)) (node (lf 34288291503) (lf 31180509240) (lf 34288291503) (lf 34288291503)) (lf 221565)))) (node (node (node (node (lf 69253) (lf 51216448) (lf 69253) (lf 69253)) (node (lf 14107828777) (lf 8737564460603416) (lf 14107828777) (lf 14107828777)) (node (lf 8740696625) (lf 15971277393940) (lf 8740696625) (lf 8740696625)) (node (lf 33484564181) (lf 6626916047021092) (lf 33484564181) (lf 33484564181))) (node (node (lf 3938827) (lf 17480961031198) (lf 3938827) (lf 3938827)) (node (lf 14911036971) (lf 13218583964700) (lf 14911036971) (lf 14911036971)) (node (lf 15727897157) (lf 31999188024) (lf 15727897157) (lf 15727897157)) (lf 34291182830)) (node (node (lf 77335) (lf 47737884) (lf 77335) (lf 77335)) (node (lf 15717386773) (lf 13216707018792) (lf 15717386773) (lf 15717386773)) (node (lf 113365) (lf 15964430192652) (lf 113365) (lf 113365)) (lf 208167)) (node (node (lf 42286745) (lf 28501911606) (lf 42286745) (lf 42286745)) (node (lf 8471737899) (lf 8740316997789748) (lf 8471737899) (lf 8471737899)) (node (lf 60657319) (lf 11289873106964) (lf 60657319) (lf 60657319)) (lf 221525))) (node (node (node (lf 3412485) (lf 11565290770456) (lf 3412485) (lf 3412485)) (node (lf 5372023466279846922) (lf 7471614250740760) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 100933) (lf 14525353983012) (lf 100933) (lf 100933)) (node (lf 33353271) (lf 8316453383075878) (lf 33353271) (lf 33353271))) (node (node (lf 10342373899) (lf 23396643886) (lf 10342373899) (lf 10342373899)) (node (lf 25681548943) (lf 34124371996) (lf 25681548943) (lf 25681548943)) (node (lf 42567) (lf 16248990390376) (lf 42567) (lf 42567)) (lf 207763)) (node (node (lf 78361) (lf 41457694) (lf 78361) (lf 78361)) (node (lf 16791892478100) (lf 8949223134881836) (lf 16791892478100) (lf 16791892478100)) (node (lf 58947) (lf 11701116228620) (lf 58947) (lf 58947)) (lf 208179)) (node (node (lf 5263726380768838660) (lf 38984) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740170269) (lf 34124372040) (lf 8740170269) (lf 8740170269)) (node (lf 29153899) (lf 6697969839011860) (lf 29153899) (lf 29153899)) (lf 209251))) (node (node (node (lf 51714693) (lf 14594741413912) (lf 51714693) (lf 51714693)) (node (lf 6051088909) (lf 14589757504540) (lf 6051088909) (lf 6051088909)) (node (lf 9816541705) (lf 16795915839526) (lf 9816541705) (lf 9816541705)) (node (lf 31779385) (lf 31703724080) (lf 31779385) (lf 31779385))) (node (node (lf 9502945590383622) (lf 33337176122) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 7933291059) (lf 6415946446563358) (lf 7933291059) (lf 7933291059)) (node (lf 23374361) (lf 11703821554696) (lf 23374361) (lf 23374361)) (lf 199957)) (node (node (lf 14864921996424) (lf 45118508) (lf 14864921996424) (lf 14864921996424)) (node (lf 25683644055) (lf 17477865607212) (lf 25683644055) (lf 25683644055)) (node (lf 28627557) (lf 12938067865612) (lf 28627557) (lf 28627557)) (lf 198973)) (node (node (lf 5299825684777029154) (lf 11565283686424) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740695599) (lf 13074975980552) (lf 8740695599) (lf 8740695599)) (node (lf 62248621) (lf 15965777612842) (lf 62248621) (lf 62248621)) (lf 205173))) (node (node (node (lf 6977933276680327) (lf 28505319452) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31855040165) (lf 23104346140) (lf 31855040165) (lf 31855040165)) (node (lf 11688645605230604) (lf 31999188016) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 32302651) (lf 8597929972496434) (lf 32302651) (lf 32302651))) (node (node (lf 11416121877) (lf 23393754136) (lf 11416121877) (lf 11416121877)) (node (lf 15718443571) (lf 17475986561054) (lf 15718443571) (lf 15718443571)) (node (lf 113363) (lf 8175711867140104) (lf 113363) (lf 113363)) (lf 213279)) (node (node (lf 5119330265992800268) (lf 33331671086) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16255315497) (lf 17065815609390) (lf 16255315497) (lf 16255315497)) (node (lf 64342725) (lf 21512085518) (lf 64342725) (lf 64342725)) (lf 221513)) (node (node (lf 7661178405) (lf 8736602387921944) (lf 7661178405) (lf 7661178405)) (node (lf 34276212407) (lf 14525079779342) (lf 34276212407) (lf 34276212407)) (node (lf 122601) (lf 16381584137284) (lf 122601) (lf 122601)) (lf 217471)))) (node (node (node (node (lf 99973) (lf 99918) (lf 99973) (lf 99973)) (node (lf 31317118629) (lf 11977605274648) (lf 31317118629) (lf 31317118629)) (node (lf 17070649) (lf 28363014180) (lf 17070649) (lf 17070649)) (node (lf 33484556981) (lf 16789594468388) (lf 33484556981) (lf 33484556981))) (node (node (lf 11279883) (lf 12392634017836) (lf 11279883) (lf 11279883)) (node (lf 8468585999) (lf 25786610716) (lf 8468585999) (lf 8468585999)) (node (lf 6128138514200037396) (lf 14526165583932) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 17557085609150)) (node (node (lf 14430743) (lf 38940) (lf 14430743) (lf 14430743)) (node (lf 25414690453) (lf 8950047231737896) (lf 25414690453) (lf 25414690453)) (node (lf 58045089) (lf 5992632050796556) (lf 58045089) (lf 58045089)) (lf 204075)) (node (node (lf 18979) (lf 36922) (lf 18979) (lf 18979)) (node (lf 16524273195) (lf 13218587115574) (lf 16524273195) (lf 16524273195)) (node (lf 12673603213496360) (lf 6626364143719444) (lf 12673603213496360) (lf 12673603213496360)) (lf 218455))) (node (node (node (lf 5511685) (lf 13424497027096) (lf 5511685) (lf 5511685)) (node (lf 31587128971) (lf 14588952212504) (lf 31587128971) (lf 31587128971)) (node (lf 5840189336398889988) (lf 16383598451748) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65400503) (lf 13079533871146) (lf 65400503) (lf 65400503))) (node (node (lf 9434640309031940) (lf 13426114986036) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 32128196263) (lf 6133921711937566) (lf 32128196263) (lf 32128196263)) (node (lf 60951) (lf 16799283079276) (lf 60951) (lf 60951)) (lf 198921)) (node (node (lf 11960332821) (lf 34132786206) (lf 11960332821) (lf 11960332821)) (node (lf 7664854567) (lf 12530050690092) (lf 7664854567) (lf 7664854567)) (node (lf 124645) (lf 8174475453420556) (lf 124645) (lf 124645)) (lf 213303)) (node (node (lf 24337795717) (lf 66649160) (lf 24337795717) (lf 24337795717)) (node (lf 16017949) (lf 31999188063) (lf 16017949) (lf 16017949)) (node (lf 62773995) (lf 6909213512072212) (lf 62773995) (lf 62773995)) (lf 207209))) (node (node (node (lf 69127) (lf 23128201244) (lf 69127) (lf 69127)) (node (lf 14641550861) (lf 12529507520540) (lf 14641550861) (lf 14641550861)) (node (lf 11546531175368712) (lf 14525087119402) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 31765049) (lf 15968178829360) (lf 31765049) (lf 31765049))) (node (node (lf 21243958406) (lf 14594341644352) (lf 21243958406) (lf 21243958406)) (node (lf 5516420955041973266) (lf 12528166399006) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 111317) (lf 6625950216243208) (lf 111317) (lf 111317)) (lf 211225)) (node (node (lf 15481371) (lf 45128748) (lf 15481371) (lf 15481371)) (node (lf 16930540709014) (lf 17477865609260) (lf 16930540709014) (lf 16930540709014)) (node (lf 28625477) (lf 6909074999375884) (lf 28625477) (lf 28625477)) (lf 213313)) (node (node (lf 23532490375) (lf 13214557419544) (lf 23532490375) (lf 23532490375)) (node (lf 8471211567) (lf 16246152157192) (lf 8471211567) (lf 8471211567)) (node (lf 17074789935) (lf 23932724272) (lf 17074789935) (lf 17074789935)) (lf 215971))) (node (node (node (lf 9808654857) (lf 11841668929566) (lf 9808654857) (lf 9808654857)) (node (lf 31855037069) (lf 17065547159580) (lf 31855037069) (lf 31855037069)) (node (lf 11758050531118094) (lf 14526162962482) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 60013) (lf 16243057784888) (lf 60013) (lf 60013))) (node (node (lf 4974933052512019460) (lf 25809682456) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 7126927893) (lf 6133923054114856) (lf 7126927893) (lf 7126927893)) (node (lf 128723) (lf 8313288797461516) (lf 128723) (lf 128723)) (lf 220447)) (node (node (lf 10069198377858070) (lf 25817022516) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16257413685) (lf 17065815612462) (lf 16257413685) (lf 16257413685)) (node (lf 118375) (lf 12938336301070) (lf 118375) (lf 118375)) (lf 218445)) (node (node (lf 6587436553) (lf 11565288411160) (lf 6587436553) (lf 6587436553)) (node (lf 25683648159) (lf 16383592684558) (lf 25683648159) (lf 25683648159)) (node (lf 65923827) (lf 8174203796737060) (lf 65923827) (lf 65923827)) (lf 99868)))) (node (node (node (node (lf 99975) (lf 65073219) (lf 99975) (lf 99975)) (node (lf 31182900388) (lf 6767789364766744) (lf 31182900388) (lf 31182900388)) (node (lf 25954187937) (lf 55394360) (lf 25954187937) (lf 25954187937)) (node (lf 17075377129652) (lf 8597928093448228) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 44898955) (lf 23128217644) (lf 44898955) (lf 44898955)) (node (lf 14910510631) (lf 34124362780) (lf 14910510631) (lf 14910510631)) (node (lf 8600134121530564) (lf 16795921606716) (lf 8600134121530564) (lf 8600134121530564)) (lf 51572699200)) (node (node (lf 41759383) (lf 66649116) (lf 41759383) (lf 41759383)) (node (lf 32930883221) (lf 17477328738344) (lf 32930883221) (lf 32930883221)) (node (lf 52837) (lf 6625950753114124) (lf 52837) (lf 52837)) (lf 201009)) (node (node (lf 84643) (lf 65073210) (lf 84643) (lf 84643)) (node (lf 8740173365) (lf 33317490746) (lf 8740173365) (lf 8740173365)) (node (lf 61197993) (lf 16787446980628) (lf 61197993) (lf 61197993)) (lf 215387))) (node (node (node (lf 18098693) (lf 26212332568) (lf 18098693) (lf 18098693)) (node (lf 16103487915146) (lf 13214561107992) (lf 16103487915146) (lf 16103487915146)) (node (lf 30653383812) (lf 14523743888422) (lf 30653383812) (lf 30653383812)) (node (lf 66973367) (lf 6626916852327466) (lf 66973367) (lf 66973367))) (node (node (lf 37033092) (lf 17066632212532) (lf 37033092) (lf 37033092)) (node (lf 16378768215182) (lf 11840975296542) (lf 16378768215182) (lf 16378768215182)) (node (lf 111255) (lf 9638992943112) (lf 111255) (lf 111255)) (lf 208137)) (node (node (lf 9857679021583368) (lf 44079144) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8470160935) (lf 23104353324) (lf 8470160935) (lf 8470160935)) (node (lf 124647) (lf 12938067861516) (lf 124647) (lf 124647)) (lf 201017)) (node (node (lf 6345029317903492) (lf 66649164) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 50428596) (lf 28361953288) (lf 50428596) (lf 50428596)) (node (lf 62772907) (lf 11704364717092) (lf 62772907) (lf 62772907)) (lf 203117))) (node (node (node (lf 4722237929827078151) (lf 24470383644) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 8200149517) (lf 22568521756) (lf 8200149517) (lf 8200149517)) (node (lf 31460263050) (lf 16246161070122) (lf 31460263050) (lf 31460263050)) (node (lf 33484826840) (lf 16244131530800) (lf 33484826840) (lf 33484826840))) (node (node (lf 13380115) (lf 28496930892) (lf 13380115) (lf 13380115)) (node (lf 16654588274338) (lf 13215362741278) (lf 16654588274338) (lf 16654588274338)) (node (lf 111257) (lf 11700577260552) (lf 111257) (lf 111257)) (lf 220441)) (node (node (lf 41760395) (lf 24204830766) (lf 41760395) (lf 41760395)) (node (lf 8739122741) (lf 8953896059334700) (lf 8739122741) (lf 8739122741)) (node (lf 26511909) (lf 8597924872222732) (lf 26511909) (lf 26511909)) (lf 200005)) (node (node (lf 24607805063) (lf 17475181230104) (lf 24607805063) (lf 24607805063)) (node (lf 17062196783) (lf 14519711049742) (lf 17062196783) (lf 17062196783)) (node (lf 66969319) (lf 31180509232) (lf 66969319) (lf 66969319)) (lf 212349))) (node (node (node (lf 9293627408781828) (lf 12528863702046) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 16241060825228) (lf 13217510218780) (lf 16241060825228) (lf 16241060825228)) (node (lf 108115) (lf 16795918985266) (lf 108115) (lf 108115)) (node (lf 13378460767533116) (lf 8316593774820412) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 28628560517) (lf 28494047256) (lf 28628560517) (lf 28628560517)) (node (lf 8202250773) (lf 7471478959269928) (lf 8202250773) (lf 8202250773)) (node (lf 17209452237978) (lf 8313701114325004) (lf 17209452237978) (lf 17209452237978)) (lf 204069)) (node (node (lf 21650812559) (lf 28501387316) (lf 21650812559) (lf 21650812559)) (node (lf 8739115545) (lf 6767930561817652) (lf 8739115545) (lf 8739115545)) (node (lf 31247911) (lf 8316450161850382) (lf 31247911) (lf 31247911)) (lf 215375)) (node (node (lf 14103629321) (lf 8737289582694424) (lf 14103629321) (lf 14103629321)) (node (lf 13219822918814) (lf 14522128550932) (lf 13219822918814) (lf 13219822918814)) (node (lf 125557) (lf 6696735035905060) (lf 125557) (lf 125557)) (lf 51206188))))) (node (node (node (node (node (lf 9739) (lf 50364451) (lf 9739) (lf 9739)) (node (lf 14107824677) (lf 11840171038744) (lf 14107824677) (lf 14107824677)) (node (lf 17480430476446) (lf 14525081352212) (lf 17480430476446) (lf 17480430476446)) (node (lf 30722645) (lf 15964957597732) (lf 30722645) (lf 30722645))) (node (node (lf 22588494470) (lf 21918947358) (lf 22588494470) (lf 22588494470)) (node (lf 6589011495) (lf 17066620905500) (lf 6589011495) (lf 6589011495)) (node (lf 124627) (lf 28371355704) (lf 124627) (lf 124627)) (node (lf 6885977045520137278) (lf 8601229849581628) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14592728181394) (lf 45111324) (lf 14592728181394) (lf 14592728181394)) (node (lf 8201194005) (lf 7471616398224424) (lf 8201194005) (lf 8201194005)) (node (lf 47693) (lf 21511565324) (lf 47693) (lf 47693)) (lf 202023)) (node (node (lf 13078217174158) (lf 47747126) (lf 13078217174158) (lf 13078217174158)) (node (lf 5624718383880622104) (lf 8738942608244788) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 62770887) (lf 12940775290900) (lf 62770887) (lf 62770887)) (lf 214357))) (node (node (node (lf 99987) (lf 11222520970264) (lf 99987) (lf 99987)) (node (lf 7931189803) (lf 8949220450527256) (lf 7931189803) (lf 7931189803)) (node (lf 101059) (lf 22033494052) (lf 101059) (lf 101059)) (node (lf 126583) (lf 12941557526566) (lf 126583) (lf 126583))) (node (node (lf 53302923) (lf 14594746656812) (lf 53302923) (lf 53302923)) (node (lf 25681548967) (lf 33317490716) (lf 25681548967) (lf 25681548967)) (node (lf 45651) (lf 16246167885892) (lf 45651) (lf 45651)) (lf 204035)) (node (node (lf 48053911) (lf 41448478) (lf 48053911) (lf 48053911)) (node (lf 12943601780884) (lf 12392610162732) (lf 12943601780884) (lf 12943601780884)) (node (lf 58983) (lf 6626088192068620) (lf 58983) (lf 58983)) (lf 202035)) (node (node (lf 5262036981152760836) (lf 28504533056) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8202770973) (lf 14594320930880) (lf 8202770973) (lf 8202770973)) (node (lf 65393321) (lf 12939141607444) (lf 65393321) (lf 65393321)) (lf 197987))) (node (node (node (lf 51712645) (lf 21917374488) (lf 51712645) (lf 51712645)) (node (lf 6588487181) (lf 8740313239693336) (lf 6588487181) (lf 6588487181)) (node (lf 19172871) (lf 15971282112550) (lf 19172871) (lf 19172871)) (node (lf 31780409) (lf 8175853869497386) (lf 31780409) (lf 31780409))) (node (node (lf 73231) (lf 17066889348662) (lf 73231) (lf 73231)) (node (lf 20899323730984) (lf 6415534129699870) (lf 20899323730984) (lf 20899323730984)) (node (lf 16934037458070) (lf 10188750858248) (lf 16934037458070) (lf 16934037458070)) (lf 208141)) (node (node (lf 7610840062175368) (lf 23398997036) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25683650215) (lf 23105409068) (lf 25683650215) (lf 25683650215)) (node (lf 124579) (lf 16374054805516) (lf 124579) (lf 124579)) (lf 212283)) (node (node (lf 85543) (lf 34146942036) (lf 85543) (lf 85543)) (node (lf 8740697655) (lf 14523736024072) (lf 8740697655) (lf 8740697655)) (node (lf 28625485) (lf 22858985514) (lf 28625485) (lf 28625485)) (lf 218023))) (node (node (node (lf 52240007) (lf 42768412) (lf 52240007) (lf 52240007)) (node (lf 14641547789) (lf 12392604915740) (lf 14641547789) (lf 14641547789)) (node (lf 11687544079550476) (lf 55341104) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 65147) (lf 6697973865543730) (lf 65147) (lf 65147))) (node (node (lf 76309) (lf 21246262296) (lf 76309) (lf 76309)) (node (lf 8202250803) (lf 21226885150) (lf 8202250803) (lf 8202250803)) (node (lf 42523) (lf 15961199505416) (lf 42523) (lf 42523)) (lf 218397)) (node (node (lf 9996488740972556) (lf 45652014) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8739122713) (lf 7471617203530798) (lf 8739122713) (lf 8739122713)) (node (lf 64346853) (lf 8600948529221644) (lf 64346853) (lf 64346853)) (lf 211273)) (node (node (lf 8104935922943110) (lf 10878097308696) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062190623) (lf 19080704014) (lf 17062190623) (lf 17062190623)) (node (lf 17486886587566) (lf 32791128120) (lf 17486886587566) (lf 17486886587566)) (lf 211867)))) (node (node (node (node (lf 71301) (lf 99912) (lf 71301) (lf 71301)) (node (lf 14105727497) (lf 8948670694709272) (lf 14105727497) (lf 14105727497)) (node (lf 17071673) (lf 16246155302932) (lf 17071673) (lf 17071673)) (node (lf 33484564149) (lf 8597240898675748) (lf 33484564149) (lf 33484564149))) (node (node (lf 7084555) (lf 12529536101416) (lf 7084555) (lf 7084555)) (node (lf 8468586023) (lf 24447577116) (lf 8468586023) (lf 8468586023)) (node (lf 15727897109) (lf 32779576888) (lf 15727897109) (lf 15727897109)) (lf 34291182782)) (node (node (lf 6565395) (lf 29724) (lf 6565395) (lf 6565395)) (node (lf 5552520258781471764) (lf 13216708067368) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 48719) (lf 16239308101644) (lf 48719) (lf 48719)) (lf 197931)) (node (node (lf 50676383) (lf 33333768246) (lf 50676383) (lf 50676383)) (node (lf 8202774059) (lf 17066889344054) (lf 8202774059) (lf 8202774059)) (node (lf 8671741968485542) (lf 6625951826855956) (lf 8671741968485542) (lf 8671741968485542)) (lf 210263))) (node (node (node (lf 5509637) (lf 11979106311192) (lf 5509637) (lf 5509637)) (node (lf 5372024290913567754) (lf 8738251655375896) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 11428729413) (lf 14526159292452) (lf 11428729413) (lf 11428729413)) (node (lf 65400563) (lf 8386822127777830) (lf 65400563) (lf 65400563))) (node (node (lf 10342373893) (lf 13217511014446) (lf 10342373893) (lf 10342373893)) (node (lf 32128196267) (lf 33317493788) (lf 32128196267) (lf 32128196267)) (node (lf 42519) (lf 16386429344872) (lf 42519) (lf 42519)) (lf 209815)) (node (node (lf 7656975893) (lf 41458718) (lf 7656975893) (lf 7656975893)) (node (lf 16792832788628) (lf 12530045447212) (lf 16792832788628) (lf 16792832788628)) (node (lf 6381115388755739682) (lf 6626363069977612) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 214325)) (node (node (lf 5263726381305709572) (lf 40008) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17070645) (lf 33317493832) (lf 17070645) (lf 17070645)) (node (lf 28628523) (lf 6909076073117716) (lf 28628523) (lf 28628523)) (lf 199017))) (node (node (node (lf 43330181) (lf 17480959458328) (lf 43330181) (lf 43330181)) (node (lf 14641550885) (lf 17063668104220) (lf 14641550885) (lf 14641550885)) (node (lf 11964549641) (lf 28364529706) (lf 11964549641) (lf 11964549641)) (node (lf 16271069753) (lf 32779563056) (lf 16271069753) (lf 16271069753))) (node (node (lf 23529856651) (lf 25812570176) (lf 23529856651) (lf 23529856651)) (node (lf 5514450355327091730) (lf 7471477617092638) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31765065) (lf 21510512648) (lf 31765065) (lf 31765065)) (lf 202005)) (node (node (lf 14864921995400) (lf 25814925356) (lf 14864921995400) (lf 14864921995400)) (node (lf 33201942183) (lf 23105935404) (lf 33201942183) (lf 33201942183)) (node (lf 30724709) (lf 15961736376332) (lf 30724709) (lf 30724709)) (lf 207165)) (node (node (lf 5299825134215644166) (lf 11840162641944) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740695583) (lf 14525346642952) (lf 8740695583) (lf 8740695583)) (node (lf 62245549) (lf 16240655521834) (lf 62245549) (lf 62245549)) (lf 209269))) (node (node (node (lf 70153) (lf 34134096924) (lf 70153) (lf 70153)) (node (lf 31859235499) (lf 23105394716) (lf 31859235499) (lf 31859235499)) (node (lf 14918915655) (lf 28366630962) (lf 14918915655) (lf 14918915655)) (node (lf 66975475) (lf 13081949796408) (lf 66975475) (lf 66975475))) (node (node (lf 11422413333) (lf 24199063576) (lf 11422413333) (lf 11422413333)) (node (lf 8201201189) (lf 17063668128798) (lf 8201201189) (lf 8201201189)) (node (lf 128733) (lf 8316449356544008) (lf 128733) (lf 128733)) (lf 215327)) (node (node (lf 9998691925764108) (lf 34136980526) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16255315481) (lf 17478134042670) (lf 16255315481) (lf 16255315481)) (node (lf 64342693) (lf 15964430716942) (lf 64342693) (lf 64342693)) (lf 211277)) (node (node (lf 5513169417) (lf 6133646028722200) (lf 5513169417) (lf 5513169417)) (node (lf 25954180767) (lf 14525348215822) (lf 25954180767) (lf 25954180767)) (node (lf 121577) (lf 16798732839016) (lf 121577) (lf 121577)) (lf 203137)))) (node (node (node (node (lf 71303) (lf 55658068) (lf 71303) (lf 71303)) (node (lf 31317118601) (lf 6767377047903256) (lf 31317118601) (lf 31317118601)) (node (lf 17070641) (lf 28363538470) (lf 17070641) (lf 17070641)) (node (lf 33484548789) (lf 6697971986495524) (lf 33484548789) (lf 33484548789))) (node (node (lf 19682827) (lf 13424502269996) (lf 19682827) (lf 19682827)) (node (lf 14914708015) (lf 19952668) (lf 14914708015) (lf 14914708015)) (node (lf 6128983214411523092) (lf 15971287879740) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65145)) (node (node (lf 14433815) (lf 39964) (lf 14433815) (lf 14433815)) (node (lf 32932981427) (lf 17065010303016) (lf 32932981427) (lf 32932981427)) (node (lf 113313) (lf 11288797267980) (lf 113313) (lf 113313)) (lf 207147)) (node (node (lf 20003) (lf 38970) (lf 20003) (lf 20003)) (node (lf 5660817894048293914) (lf 8738942876680246) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 12674634408824872) (lf 12939141603348) (lf 12674634408824872) (lf 12674634408824872)) (lf 221527))) (node (node (node (lf 9705989) (lf 12528862129176) (lf 9705989) (lf 9705989)) (node (lf 11980319310986) (lf 17062862812184) (lf 11980319310986) (lf 11980319310986)) (node (lf 5840189336935760900) (lf 16795915315236) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 66973427) (lf 13491852304426) (lf 66973427) (lf 66973427))) (node (node (lf 4830535840238408708) (lf 26219681844) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 32123997839) (lf 6345027946043422) (lf 32123997839) (lf 32123997839)) (node (lf 6165082517612825622) (lf 16799551514734) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 200969)) (node (node (lf 9855475836790792) (lf 23129511976) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 7664854551) (lf 7471616935095340) (lf 7664854551) (lf 7664854551)) (node (lf 117443) (lf 8315212942824460) (lf 117443) (lf 117443)) (lf 214327)) (node (node (lf 30783394469) (lf 40012) (lf 30783394469) (lf 30783394469)) (node (lf 16013853) (lf 14518635730952) (lf 16013853) (lf 16013853)) (node (lf 62248619) (lf 8175850916707348) (lf 62248619) (lf 62248619)) (lf 209257))) (node (node (node (lf 3936775) (lf 26217568284) (lf 3936775) (lf 3936775)) (node (lf 8200149541) (lf 22563803164) (lf 8200149541) (lf 8200149541)) (node (lf 11547632701049864) (lf 14525355555882) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 6777679273082794040) (lf 16243057784880) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 23391442054) (lf 14594751899712) (lf 23391442054) (lf 23391442054)) (node (lf 24609384083) (lf 12528170069022) (lf 24609384083) (lf 24609384083)) (node (lf 65385173) (lf 11425699351560) (lf 65385173) (lf 65385173)) (lf 213273)) (node (node (lf 15482395) (lf 28499290156) (lf 15482395) (lf 15482395)) (node (lf 16929599868054) (lf 14591636577324) (lf 16929599868054) (lf 16929599868054)) (node (lf 28625445) (lf 8175712404011020) (lf 28625445) (lf 28625445)) (lf 220481)) (node (node (lf 31050257063) (lf 20421031960) (lf 31050257063) (lf 31050257063)) (node (lf 8471211551) (lf 16383591111688) (lf 8471211551) (lf 8471211551)) (node (lf 12886153764588590) (lf 41971760) (lf 12886153764588590) (lf 12886153764588590)) (lf 199555))) (node (node (node (lf 9291426234108932) (lf 13423424854046) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 31859235469) (lf 17477865592860) (lf 31859235469) (lf 31859235469)) (node (lf 11759152057324558) (lf 15971285258290) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 59965) (lf 16380497262648) (lf 59965) (lf 59965))) (node (node (lf 4974933053048890372) (lf 39882776) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15717393957) (lf 6345166727175208) (lf 15717393957) (lf 15717393957)) (node (lf 108187) (lf 11015017211916) (lf 108187) (lf 108187)) (lf 198949)) (node (node (lf 10069198377858062) (lf 47222836) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 7664325145) (lf 8740316192483374) (lf 7664325145) (lf 7664325145)) (node (lf 29151847) (lf 13075775778830) (lf 29151847) (lf 29151847)) (lf 221517)) (node (node (lf 14105727527) (lf 6766964731039768) (lf 14105727527) (lf 14105727527)) (node (lf 34275684015) (lf 16795909548046) (lf 34275684015) (lf 34275684015)) (node (lf 64349875) (lf 11704335356964) (lf 64349875) (lf 64349875)) (lf 42810398)))) (node (node (node (node (lf 75403) (lf 65111672) (lf 75403) (lf 75403)) (node (lf 15965644998792) (lf 12389925808152) (lf 15965644998792) (lf 15965644998792)) (node (lf 50691260) (lf 31999213678) (lf 50691260) (lf 50691260)) (node (lf 17075377121460) (lf 8600951750447140) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 53287563) (lf 26217584684) (lf 53287563) (lf 53287563)) (node (lf 14910510607) (lf 25788710940) (lf 14910510607) (lf 14910510607)) (node (lf 7755433910044820) (lf 15971288404030) (lf 7755433910044820) (lf 7755433910044820)) (lf 197891)) (node (node (lf 40185479) (lf 22590017566) (lf 40185479) (lf 40185479)) (node (lf 25414683285) (lf 8740315387177000) (lf 25414683285) (lf 25414683285)) (node (lf 54885) (lf 6696319497816076) (lf 54885) (lf 54885)) (lf 203057)) (node (node (lf 85667) (lf 66649146) (lf 85667) (lf 85667)) (node (lf 8740173341) (lf 33317492794) (lf 8740173341) (lf 8740173341)) (node (lf 33481412265) (lf 12251945788436) (lf 33481412265) (lf 33481412265)) (lf 218459))) (node (node (node (lf 18106885) (lf 13216056901656) (lf 18106885) (lf 18106885)) (node (lf 16103756350602) (lf 7472301445513240) (lf 16103756350602) (lf 16103756350602)) (node (lf 15696546595972) (lf 28363485222) (lf 15696546595972) (lf 15696546595972)) (node (lf 64868023) (lf 12942094397482) (lf 64868023) (lf 64868023))) (node (node (lf 23122482308) (lf 17068649934900) (lf 23122482308) (lf 23122482308)) (node (lf 8737021481) (lf 11840976345118) (lf 8737021481) (lf 8737021481)) (node (lf 108231) (lf 6624300948789256) (lf 108231) (lf 108231)) (lf 198925)) (node (node (lf 9857679021582344) (lf 44080168) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5586648824694721558) (lf 23105401900) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 124651) (lf 13075507339276) (lf 124651) (lf 124651)) (lf 202041)) (node (node (lf 8034429471640226) (lf 55617614) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 50428588) (lf 14521856968712) (lf 50428588) (lf 50428588)) (node (lf 65918635) (lf 22053675044) (lf 65918635) (lf 65918635)) (lf 207213))) (node (node (node (lf 37556871) (lf 42759196) (lf 37556871) (lf 37556871)) (node (lf 14645748269) (lf 14591099686940) (lf 14645748269) (lf 14645748269)) (node (lf 10354461197) (lf 16383600024618) (lf 10354461197) (lf 10354461197)) (node (lf 17144231350488) (lf 16798721298480) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 39660179) (lf 28505319500) (lf 39660179) (lf 39660179)) (node (lf 8527149196461202) (lf 21225305118) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 65385113) (lf 18268315656) (lf 65385113) (lf 65385113)) (lf 211229)) (node (node (lf 21247108234) (lf 24473267246) (lf 21247108234) (lf 21247108234)) (node (lf 7664855593) (lf 6415948594047022) (lf 7664855593) (lf 7664855593)) (node (lf 62247653) (lf 6909212438330380) (lf 62247653) (lf 62247653)) (lf 202053)) (node (node (lf 6415535501558918) (lf 6132958833949720) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062196767) (lf 14521858541582) (lf 17062196767) (lf 17062196767)) (node (lf 62770863) (lf 31717382192) (lf 62770863) (lf 62770863)) (lf 213919))) (node (node (node (lf 22722974343) (lf 13424767036446) (lf 22722974343) (lf 22722974343)) (node (lf 16243074880652) (lf 23373831196) (lf 16243074880652) (lf 16243074880652)) (node (lf 43603) (lf 25254721592) (lf 43603) (lf 43603)) (node (lf 130687) (lf 8598068753628220) (lf 130687) (lf 130687))) (node (node (lf 28635902613) (lf 33325903896) (lf 28635902613) (lf 28635902613)) (node (lf 15719494197) (lf 8738116363905064) (lf 15719494197) (lf 15719494197)) (node (lf 113245) (lf 11291505739788) (lf 113245) (lf 113245)) (lf 207141)) (node (node (lf 25677872791) (lf 33333243956) (lf 25677872791) (lf 25677872791)) (node (lf 16257413657) (lf 8738255413472308) (lf 16257413657) (lf 16257413657)) (node (lf 62771943) (lf 8175850111400974) (lf 62771943) (lf 62771943)) (lf 216399)) (node (node (lf 7663276581) (lf 6133920906631192) (lf 7663276581) (lf 7663276581)) (node (lf 17480567057582) (lf 14522665423892) (lf 17480567057582) (lf 17480567057582)) (node (lf 30729813) (lf 8315216164049956) (lf 30729813) (lf 30729813)) (lf 47269428))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7dcccc22c1898d7dbc1e279e5f6b3188cb939bc1e20b4468b3778e6e1a25f673958d570058f463555f632af8a917d7c22209d413f28987ca04f4f1728987c204f4ef33d28f15033c0ce06b427f3f38ef109bc27e255826d7d6c31a7c95f5723f89960788c0a282892d22bc88622b5f5315f879a20d5f4f2f08d217d2c97a2628cb97d1c57e7245f1f2669f1d66bdc4610899ad250c9062505f4328581d67c19f3f7b782757cec8fe0769f39771c2aa1d181d60b446a70788a0a3029e791a8c6a226286a5388ce2277185817cecc0224b5f3728589a63009ec97aac9e27aa5f331a19f2f1cb8e6b39a8e8f3ef8e8d7cac8fe21789257c9c9ba28d4bc72f19f213c7cfce3c7896d7c8cc6e31d8a913abceb23ab4fdb3f68eff3e38efd7c7c1da09d5d2331486c67485f1b1b78a0a0769f173009e857c4c98a0c2429f166829d250c1fe2505f0f24389f97c2cc6a32e5f07075876a0b45f032b2837d784c9067844deb3ac8de97bfcdde1a18e6f3ea8e6d36ccfaa36c5efb3049e853e5cfa23e55ef731889b632e5ef31f9830a27d8d1d7bbcce23378a917bac906250493b24189397b9c2aa1cf82d17b8c2d27b7cdc236b5e5f0a8822279782e974edd3a09d5edb0889e957b5c7f6044cbc2349410f043801a0445e6f2d09e6d2f2cbc62f28a9179ccc1a30989b679c5ed31fc86a97b3cc1e30a8a917b2c1da79ec8fe79e5ec73309ec32b08c457afc59a7335ebb2ec9eb72ee8a917acc9be0a45eaf1f59eab09383097a9c9be79a5e8726688fe7a15ea309e85fa09c5e9f2868a357a6c2ae3348a2608b859a1eb872e3a38fbe37682e979ccc6279c4fbb3ef8fb97a5ca261e582ae0ba5e93166861d7a3c8b23c2cf0a7a2cfbe3b44f0f3ea8f0d7a1c92e09d9e833c28fbe36b5e7f3c28fbe3765e7b24b9e773c38faa37182d179cccc279bcc622cd8a923388bb23465e6b09082912ddc9063098b762a44de73d28de5370cfbe3705e670908c7a1aa5e630a89d26797c2d2375cdd63f38dbd796cc62795cc2e2c6c9ae32e42bb0ae83090d5c07e0d54b172c68b162635e5331e8d1d793ca9e3258b25357c33e2c68d5d792c0920615e471198a91790cdba37b5e3f2b6893631255ef37c8fb238e858957ad5ea57b877657d5e3b7718df1151c6762bd854578bcb0a78b5e372b38ba177dc14a27e418b0d19df5060c182007818978cc9be0a55e2f03283cd78ac8c62e55e270d19e25381cada30e453702d85360ca8e060e78a3a29283527829e1d381c32a3818e0a3eb8fb237b8e220d48a3e7875e27071863a7625e230ca8aa632983521c18df23ec8e79787c12a14d8459786caf62eb5e170c087f9784ca1a25045470ca83da1518399783c84a231886d782ce1e37b4ec73d18ec5781ddc237b5e03212892221a5dff0d18a7629f83ce00c85c577ec2c677c5df700b803e0f38a7a1715df3046816577bc0a224d82113e7cb9a2a44d5f03583c9331cd5e3e74cb732d89763314f673e88f65205c3321c688167675deb02a8051360cfb23605d6b3898d4a75a4d3f34f8015779c552032847629d83cd778c52e1615ddf0cb866a1685ddb76d858d775c84a2ac892221b5dd30ce809e18f8389391c4822e84dbb3eb8e45358c27a3588db93e6ce4e3e88e253a6ce9a391488321388813b0c0d62634e9b3eb8e99354cb6e2e84d4306e8be60cd8eb63b08d423548e463688f9a1698c161b781e975ccb5e0cc81222319d71773c0ca0f15dcb3609dc73ec8e3975cdd721164f833578f81770cfae3814e0f0ce80a62b88385352cd4a3834f5b2978d5e3d65dbf21480ce2c3889176ec58676dce063eb8e3576cc2521ac5d770ce9d7576bc81a1615dab3829da73ec8e21768c1ba1674e533548e51767c2c604884a21dc84523878e9935fce1e35f4da721380a62b8887921fc84e0298ae221f4d5b3568da5387cfae3875d9b3828e4b3ec8e49765c33600280aa16986620f25d4f0cd83f619a9d4d764dd6a3818d423d78b25753dd4e00285a5763cf7e362cf463624ebf3e88ebd762cbee1705d870ce80a62b88381760c9225055d7f3de8df73e88df575ecaae01d835d75dcade2fb85c200883893d5cd4a3d58a5d75ccb963878fae3dc5d6f2bb8b2575ac33202d85360e741b73f38dd506cc1b200b81b573dd2fe3049389674d9d22288ca673d5d672fb8ac230d59d33298c966745d630518b6e11f4ed73e38ed5757c90626a898d756c9b628d4bf32fc83461a585c5755dd2e0c482ba0145d5320985ce1c05d4f2bc83a12ddcb762dc89f92cccfbe3c24b2f2cc8a3a2cb5d4b3c38faa3715d4722d88cd750c98e34489f92fdcbf617059af66b99be0fd99c174fcb7a11f5d3b3758fce36a5d3726f829974ccc7e2a4429f0aa87461cb428b0a7897a0a25d2f09182b60c45d2b15b83cd749ca260a89d1d748c59a1a15d1f1e7813d746dd1e746972e1b0970d747d48251786ba5125d1b1b986ce5bf413f08b82e904dc13604f89f9745c32a0d55d130248179) (ReplayFast.packedGroup 6 0x3749fa283a878a3478d263fd8ffa8335ff32649ff179fc2ea79f892d80cc99a0768a0a318a0fa80c8cb9839d296839929983fe0e65a160fb3c68dd27ef92993dbc1463db60f759686c259d60f32c282520f160ef1cd883d83adfbe5a260e71d587ae3eb48f380388f1838c6c27a160df1f4883d7a8c2727a8827a175872d836deba34660d72b78c352d2cb4a32d5ec731ea0d27b19f69834cc6a7da87da3308d1e3498c2a833cafe7bb60cb3478d267da8cc23388cde831cafe2b08a91830c2ae1ed82ed82fc0960e260bb0e9843982dcace82ccb6a2a460af0e9844182ac7da7bb8d1d80dc2ae80d60a73b28e01828cad221e60933468d1e2e9878a82488f104fc2a204f609f0a882e97fbc89226348db2499fee236609b2809d467fb8925825ccd23ca60933c08dea0bb608f30f8c12078876a6d9608b3598fd5821ca7a30e60832b6887181fcbea30e607b08f810981dc2420a6607322d8f2981bc09a21d606b2628291819cada22060632219de5817c9be068cb4e330419f06781a20144eb30328eb1816cc6234660572d28a91814cae22205d671939d66197604f2628299812c23a0a660470da8051810c7ae0ab9fd97a7c9aa7a7603f030843980ec7f20c25e8f2178a027a39f8180dc7be7e860332fe892d80bc09a21e602b3f38445809c13205f60232cc892d807cb4e32d5e23788892d7b4ca060778c1224b4c7f0938c7a7b443b70ed8c7e2c7601b2348dcb3b98dc9805c0be0416013041803208148ef3478d1a1e28ba60bc88ee803cefe37849d37a0826d235c9d22354f432d68a9a2ca8b963d08f61802c086041600700f8205800ca7a30d48b322c8f0b3c289250b9cdde3be82e57ffc08205f802e0415ffb22188e93cdcb263cd8f617fdc08e21d4fdb1908445239cfda2395ff32179f822329fef3b98f117ecca022179fb27e05e8b2299e8a2325feb2c88cbd7f9cada21e4c4b2fe8b8a33e4c3f3128a6a30f5fe37459fcf78e85917dbc9d223a5f073c288a97b2cf1e3c15d9728481da7c7885e7655e5f2b18879788de8209c5e1f0e986b176cc3b276c5e0f0298ae20e25de722d88e5768c63210a86ad767c0a221e5d977a09f8175ecb8a2f85d732b1887174acd463614fcf021808e24f40c709480c62634b773068b750b9ca1e0b94fbf26f9fb53ecca0a7db4faf2899e5d3eaca0a7b24d431768d413e9c40e7884fa30cf9d953e3c3327674f8b2859f053e1c4aa75c481714488152fcc03e2fc4f771859fcd0d5caba0d54f6f0d09de53d4c32e7874f4f2aa9e0d3d2c3367684f470ca9d790bbca260bb43970cb83953acc33e74a45a70cd85a5168c33616845ab0cd85a9167c336167439f0cb839d0e6c32e0e6445b0cc8459114c332114445f0cc845d115c3321154867212886521ac84a21a486f212886d0d4c32a0d4435f0ca835d23aca1e23a492f23f892d249c8fe249493323f89310bdca260bd42f328982f1343ca2234348f728788f523cca1e23c48e728788e523bca1e23b435b0ca83590d3c32a0d34e973ac8e95399ceb23994f2f3d28f2d353cf4a3534dcf3d28dcd351cfa23514d9f3e88d9d35ccfa235c4e7f3e88e7d3cdcfb23cd4ebb3ec8eb9366cfb23664df33ec8df13d0cfb23dd40bb3e380b93b9cf8e3b94d673ea8d653cfcfaa3e94e5f3ea8e5d3c9cfbe3c94ee33ef8ee13cacfce3ca4e8b3f38e893a8cea23e24f3b3a88f6d3b2cea23b24d933d18d9135dcf4635d4e833e18e81368cf863684a5f3eb8a5d34fcfae34f4a5f3d38a5d3cdcf5229749d73d089d53cccf3a2754f2f3cf89d53cacf322754f273cd89d525bcf2625b4f233cb896d359cf2225b4d4f3ca896d02ecd6602e40173538015351cd460055fdf2bc83a30cb83a17f6c22e0baca260ba5d1f2899d1d7e4c9be7e45dd701e9dd578bc33e78b5dcf0cf9dcd758c3427585d8b0d19d8975dc63675d4bf70d18bf574fc34274f438b0ce83890e1c33a0e1487321388710dfc33a0df43830ce83810dec33a0de43cb0cf83c90f3c33e0f3446f0d0846d0f1c33e0f143c30cf83c10efc33e0ef494b241894924fc90624f4947241894522ec85622e4877213887521ec84e21e4893214889111fc34211f44730d0847111ec34211e44770d08475170c34617045c70d185c516fc34616f45bb0d185b974dc24274d5fd71e29fa10b9c2e627488e97f4c7f27aa5fcf182861a7085fcb3a38dd97f1cc627b55fc33188cc17efca160aa87560b45faf3049fad3bacfc63d28ee97a2de8a3b85fbb09082957edcc6232e8cc23079e6d7eccf0a2295f3b2698a167ce5faf285876a7db5fab7b8826d7e9c31a0a45fa328982220ba5f9f28281da7b95f030ce9f0124ac8fe0769ee675289297e6c0ea1be9f953aaceaa20d4dd33ac8dd17e5ca0a076826e7b79ee57d4c0ea4a846cb1b29f51393cfa23935f9331a8cc17e3ccd61ec829d7e2c7f27945f8709f8ecd7e0c8fe24a5f7f0c98a357dec1da7a14eab3708ea979eca0a79e5f7726f8cb9)) (q (ReplayFast.packedGroup 6 0x2829e7d89fc2aa3ea627b26b893d89dc9be242885231a8242263627308e9eb189bc7460aa82d179fc1e20a89e7d89ac24e1ac62670d88445898c9be7da5c5f73b866a717625f12d9c91896ca1a24f493724d888180ce03206f801a08160572cfa0553eac99a3ea4b732bf8b722a4619726d8c6283256774aa81964a355730518b7a86550eb59d90ea55c6257026a2532b488812efcbbe2ed8a91589d6263009621893d33e1eb9321892cb862a44ecb02d8ec9790de4216a4103030810185bc09685b624704e846d890caca025838188fde0a869623b10d926d88dcbe616a62330ab9fa188bcaca10ca22b0228381884c42e884622737fa22335d80ed866c48e8665dfb01a9df9887e0de0f2610f1b5a10d886cb0a0f262171a386593e1caaa3e162132c280c20f2620f2d78459882c06e0d762072c483c13a7cd8a3a76203021810987fc0c20f161fb030a1f72c283c587cc0ae03b60eb83a8cf987bc66a52a61eb15384f11ecc7ca1ec95b9879c0b286e61e311284f9877c0c22c483c5876c72219985a1875c6760e661d302c83a1873c0c210b8109872cb621164b2b2a98aee2ca8351871c0b6152a1b9870c0c201461bf76e839986ecaf60e761b72d8958986cc14674f561352c875658461af145958b562858186acb1277361a701b834d1a0c9be33045fb17e860270e467f1a0896a19f61a3051855211d5d7f2aba1a275f8b95866c12286661a301b9d15867cda621e808e111619b2d8851a162958b562845976dc0b676d6197158847576dcaf23b2c5221629db60e74d7b3b28d79864c1221438459863e18e6cf860e705618f17885de6c646871b08685851ccd21eb8a160a89fda3768dc23a38fba0b5873212a8cf946ed1be46e8051777c9ba0c8829171ec0828515bf32b1808e22048db26488d9050c1c205080516a5da7a70184ce72b5a5711c847e04e850568ccbe677753e70239e5d1bcc6f21b186f64f9449768c849671e84c66954497125849a6a55a336fc9c1a1289a31862c65e07185c5861cc96248963d860c3e20d4617f007803e082617b00680320826177011802a0616173022a16f2b5838185acca66a661673299c7d858c3160c2615f1d18fb10dfcade0df615b48781624cb4e673028e65855c1624c45f57155a151399df5607886233c68e6618861532de8471847d5a284795b53acceb28549c1e1829b15854c6061809b493acdcca6cf861a70546a726586a5271ca1205882d90b7cb123ac42cf0b389c60b7614f31d9eed272c9ca359614b026a14704c8179850c13a05e613f02780a624f613b29c80262a3820630e9ee984dc93a7ba80a208161332f08d26348897631d89de24f9eea2b69eed84bcb160f347c71f188e584ac092026893d239cbaa22188b62398d0d849df223495f1b0259f19848c13206b4bc73478bc63484b2b2ca8f3a3805e9b1d29e99091c2b60918309847c59a571611b8298865187df560788746166861d7cfcd763da5d237cf9dc5379dd22379a04174ec1de74e611708a8222566611330496fd843c1da26682a23985487265899e521610b34b93b97c4c22a08894917bcdf1228d897625e9ef17c4c9e227787e67c487e63475f7b282822a7de61070a89fa1748c22e7484e973a58f215aec1de5ae4e7322e89f9379cde639c48f306588f20bd60ff1d29b65236ca0221788d983ec7b65095d231eb9d2183acf2e3f15d3b2819e85398c22e74e9fd9187ce62187609b826a0fa83a9c661319a5183ec48612c84ae69760eb125849a69e609b8269c0668b84a26fb609b8269a2a12e9bf5839c48612d84ae72260e3125849e72b609b123848a68e603306f8255808c09e7f5cade0e25f530889d3a7e84b07280892d2c0cb062c0898d7c6cad613a83897c5c22a09d5ec72179f817a4c99a7b48b923c38fc233e56bb281a0e15a1c85e826565b04a85161144e633bc8e6139ac74a7a4468708a859a1ec8c5a7e38e6a1a1558b7698e3955dc2aa28587560b54dcf37392ad55bc6c27d04dcf475929e0c78dce48350ef2e98be1373d29e37390ee55b957634b958555dd29e2669fd630092b155bc9b68408c6a2fe8cc22d3926e490899a0768a0a0889f5278850ef49082a226681da28290ee8089fa143bc7ca43ac7be5974dcf0768a0a373957655ba0ea56290ea43b9ec555dd65a0769f3a3c6a0f655d565b0a8a0f955bd6ba5618c7a1f6968634987562f08fae1ed9649373df1637389b655b965a56290ea43b9fb5596c1da282a0e555bc1da282965a55ca0e255b565b0768a0a088a0325965f170768a0a7c69f1655c5f1b4a582227c64dcf0768a0a59ca0fe56142173738e91083c216008820d838c22a304a0e183dcdd27ef5f1708a86de7c55efb2c283cd596e0f67be96597f5c2a20768a0a24b8faa3c1873606d9fd620f60233eb8dda33ba0217b1cc7a1f68d1e33789b67b1610326d9f0983ae0ea4ac60fb7cd87564a660eb0a8899a0768a0a26d8c6a32e8cc22fe8ac224b8f063c681b6) (ReplayFast.packedGroup 6 0x2849e128a481ce2168dca0b3607b0a4a07a0a26243138a241079c1ba07964872b6a02d920c03200f81ad070c1c20af647f051847d874c44610e80c20f34d7b7708dba8748a4e16948672a888a203d8d7a219647b1149daa0e6437b33984fe0de41430a6829202f80860506477022a4732b2838591bc912241821191ad91232699610a3c9b207e828d919cbee16e64630ab822e1eb82f58d1c64a8d1645f02b805a03c5a9700781ad68eda9668e494326c8941875c3e6875645b2df8479732e45a7079cda17d9cc9916e45a70e85d273c645b17385de70a64571af83921669c49832c7da31e89ae8326433311a27a30e5a9318984d690c85c200f9a91914c06a0b18165913c0b6148839d700dc0270983ee6f95b1b6c685f270a5a979139a9612b84b26ac5a979139a8a1319a95913c4ca13384b669e5a3b9139a3a68b84d26a55a3b12f9a39913dc1269084ba70d644b2c59fed911cb7e11c64432ef8be190fc1d63eb643b241890e31149cf27382f590dc23a0c6830d90cc02200784d611e8a7e170642f136a2f990adb4e6d586126c6615f0aaa15d909cc628174b8334c929d11dcb8211d4f633d886552dccac22dc632b1a88a7a31ca329908c1da3eb641f0ab87960bb5f4f0908c6a8b051570d1833e1a891557b1c7e27d35dff2649ec5062c68e153818a77f847d84ec04a84e61471dba1451f1cc5a1f1556f08a956d22cc99222c5d972669d9582acc7a82a5e232669e21906cc628d660af2fb8c4576cc7d282ea0ae76c808a04164173049745904cbc28165a3b1309a39903cc66330640b244890e16f64072cd8a918e1e0561115f6f2d08cb50bcc2f20bb89667db62db5aa836258e60d78e185013d8e0d619340c703181090eac3468b640db0ea80d93aeceba3d8640331e87da349604f25da04d8ffc1da24b63fb009804a08163f71d3a3b98fccda625262ab8aa8d1d8fbc0622ab83598fac09e084493702889355b2c79e5b244431109da210d63e724489f98f8c93e7f99ee98f7c3460cf86b58f6c3ea8795e9706d9e958f5c88622a4f172b48ace24e468b08b87c23c583921a263d302482098f3cba681863cb3478d1a2f087f98f1c8b682563c31f688417f2dfca1cc63bf02f80513e4ca5e3e463bb28481620b55d8f05a9d8e2e556cb1e996c93cbcf2e3a463b72a9835d4e7c5aa290835d4e6d39e0d893998dfc85e8dfa0618ece12a05e4dcb22d8dca2335b030659b018eac1ce79e639b2f0a399381c93e3819ee98dfe37e8ea63af217a3ab2658a0224963a72b4887132bc88632b63a32e088b9784c9aa784639f26aa12a8cb639b31e87ee34a639731e87ee04443a70e984358e4cc7a346638f3c98dd98e2c8b643563871978ace8a85eff3558e15398c2223989fda1789efd8e0c44a13c637f3bf8f11779c8b609f8f2a2569de58deca722a38c398ddca662e7847e13e63732e78ade13e636f025a2f5821ca62821636b73c860e70a618f8639c2273185ea6d3636729b8a8a30e62872a28a82215a2858d8c132069635f1538439069c0be069635b1f881118d5c87621c8da60238ac611163532f58d198d3c8b6221a34b3598f318d1c09e0e163431569d618cfc09e8be618b86286518cec1c61706337369a2918ccc3be0f080d22c5632f26a9e127f9a2598cac3c603486a98c9cfce21e63232db84798c7c33a0d084f18c6c36213c4ce72b583852facbea33963172998a7e30e607f2fa8ce6299a07d893e24e1ef87ca4c15e531f69e518c4ca6629f8c353a6ce9a1dc630f1a385c58c2c6a21ac824a17063071a58692263630331e8d25825ca2682562ff2db84718becad60e2417f04e817d8bdcade0e162f30ec805175ecb2275e603f80f84458bbc7b688c62eb1f6883d8b9e2660d8a03f80f81058b8c0c204262df2b78c398b6c33a19362d711387310a3cfce0a362d3006801e06962cf80388e98b2cb3a2d19eed8b1dc128389c7581acc0630097096a4c47a29983892c1c852242898d188c6222c159f36a4892267c423f25da069036c23e03662c30d1833e1ab62bf260890e17086ad436dca672c89226cb50d723f8a023c94f0b43590da01440fb3c288a503dc0f600080f9825c2ae8255e1f1fb8c7a0909e1d856c65e1938bee1715ec72809ec52cac4062ca5d7f1339d7d76dc3ee76d5fb3856929974ecc1274e5e8f2649e8d32bc9927ec47b32698cad1e8c7a21ec6193123a1918aec77620f5a331769a31860caa686045fb18285f9838c48683849372b68935858c23a8585487269948580ec24e80e5ed32669ed10d5c32a0d54f4f01c8f4d896c9aa8965ef30c79ef1808c64a80862b776f9d5d8acc24277762af0c89e9d8aacc7631b9eee7ae8d218a9c1b62898cd27a582ae257c95e3ca62a3197864e2fb8c3532bcc521b78cad7fec8b67fe629f242885226f8c62263629b73a9a9a2319ce18a5cc0630091758a4c9aa28689398a3c776211628b31886818a1cce627e62833ac9b561749b25695da5613d5e7f))) (q (q (ReplayFast.packedGroup 6 0x2f25bf72b18cb11eec7ba2ea8cd6343414308e81416c5cade8d146a30d1833e1a85b03003800619a85a65d4ca4e0e849cb2bd8b6214ea49923dcde23bf8dde289888606589ca23d570f31a89be7e48cba2b0a0ad08fc23e81381ce0379e8d5b2c6fa07680ea27455931e281124d3558f1e787965c7538f00d804206b53734df93714e2d37e5684db78a58db54dfcc0630495e54d3d34e4df95aa1e4958d4dfc78e1e695914dccc02567534f1e596c9470c4aa6fb517f73d8c020ad4ed781a9752304970d36dd1c2304917d313c33e0d0857922bcc6a79542732218a1e26888fe0768a0a78882722fe8daa36d8f1e3b58c4e7fa88ad4cdcdd23c840c774d82427ac808631a89ba756a05e27680c54c6e4468548d194bed2fa839a0e271952fb7019c361249bf54b5c99a08882a2078a43e7d485fe79f528300885c53dde42a3dda369498dcf217c9b4d184c61270545e71799cc948cd2321768606706523370885ee73148b321788b147ec75a0a89fae39b90332559e9636f4e6f2828e6d40bc9be318823a0c69f2627689de278898e8169dbe0c14fcb2f6a4552d0cc6a1aa495b1dba3b91cbc76e0bacb926ac42b7256934e0ad82ea1dd88461cb938e4cd895a4d3831e49887be0c891fa88c8dda3ee8e8e37092320aa8cd60ad82ea1dd8a161d595767ef8f021cc81560738b41357c2aa1d595761cc81568e0472f256934e0ad82ea1dd93367bc926235789de794931a1eb8fca21183221cb4fcb256934e0ada2ba0ba4d5f256934e0ad82ea1dd8d5e4b58eeb1f8883d357c95a4d382ea0ada2ba256934e7bc92624cd87b6922872f47e895a4d387da4c693363349ef249882ae0ad82ea1dda04248c8dda28587563eb8dc23a38fba07395761cc872e0558b43112859613f8c4a19548f322188f10bad2324ab93720588b920608a164cd895a4d382ea4e28d2e4e39ef249882ae1d48cd28ee8dbe37481b63f2a04233e931a3268c961f6a3026a78bd26a842eb4ab82b64cd895a4d3903240b89b648c82ea0c792622d0938e7bda0d22fea1464c64b43256934e0ba832247e831e498933648c82aa4ab875280da4ba37642eb48c93364ab875233493720608b920589a1e4ab92324dc81622e48a162f7937e32d88b62fe88d23ba8cf90adc95a4d382b60ba8b421f48d5e31a824226f9f7681786b21aa9d8a78983ba008810a0a54d5f48c895a4d392fa47e820e0758d5e4a09b1604386ee6634d5f31a8b4e76c4b430ad82ea256934e2d092621f58d5d2d0d2d60ba82b631a92fa4cd87b61d29b0247e824226f9f761a0a05e2cd8b423118bee1ab83c6006803203082120a55b0348c8a1690f4d5f31aa10226d8cc22d38b423118bee8ca42eb0ad92fa4cd895a4d3938a0ba926230f8c0634b938e1f6a3964b5937e06c87b66c04317277a4890bac95a0c5934d0adc95a4d382ea49882b64e283177bc8d2e4e342b77b582ea498823a256934e0c589be7ac829a02182120ad82460c187de92042eb4c693361eb822e0ab9ed64be895a4d3923237982ea4e28dda3578e8e7e3938d7b5d31a4be93367b59e9a4985ed74c691fa4be933648c895a4d386867bc938d4d8c2aa1d3a2d53e4ccd21d4a2d53c0ccd21d582aa1cb4efb3e48c15256d3624988a264cd82ae3348d3234d938e4e2a4c62e98bc24dc92d64df8a0e06588b69078dda3788f263bf895a23d49cf2898efa3c08d6637a89cd4d8d36234d93890aec4fe18f84f9050c31a26e814290d40cf0c689ba0938c7a1fca03a90d82ba27b80ce26353634d88d324e340d703583c54d8d03240b93621fca1954d8c9b640c902e4d89fb64be5363318933648c82aa4c69ed64b5878e1d08cd21aea4ca4d88dbe15f8f8a4a0a42647e53634c68c6240c902e9338d1e7908cde4cd878e20d8ea679b8bd609f93728f39361933c78a20d8ea609fa4c62e993724dfa0624d864cb3a2829e48c64c740b9032915a4c326d9fc1915de6e337a059050c1420c24d5f26f903240ba28a8988ac2357931a834a0aa29e8c45357c6628a2a2622b0933626f903240b8c623efa42679ba41a2cd92fa90e92823578bee91592d509dc22a1b782758f3cbe28f3937d748c1d61b99d2192fcd5638b64bb4dc8dc28ee64b726d8c6232c624b26189720a55d6b2868fcf3f3a32d38fc58638f8d4a8714f5375a8f51790cc623495cdb28f8a52790835d70ec5522c29dcd707c90a24389e627aa2496e0d1fa6c5d28203a93616b6cac6220539f3898df6393939d6b5cb5e1174d5f35783ca034898d183c60e14c854a6e0460f6b685266b545e300b801e04245df178860e73686121779b49178db161789c3a17c9c19178c5e21859c1d6c5db166c785e66c95cdb1839b4217b9b65183c61a18385ea73664b306e81e992bcbe616964ab2ad861a01d8359929c02e00783c61188381928caa60d64d7b19a8d79927c3da0d6649b0e78006116649727d83117c5c6ce7c564933c19dfd923c0be848648b0c89f25274c9d277f4dcb) (ReplayFast.packedGroup 6 0x4a387e242b884108fcc9a32989ce9009ef208f88f60c8a48a8ab89de27f8d1a31da04e183966259b966603e9669183c50a06c86da49b80fe0f3860d23de4023f2423f32a8c9a3238ca6273a4027bc912e7a788421e288f65a4969e5ab913292289de08f8d1944cd66a1b7941144bc9ce90090af0c88fcb3f291d5273def242b8bc244a8ca606c8bda44b9ae523dc9ce5a3957e59988f659f49cf44c89ce560957a44eca0e03e49cf22d8a1e065822e273969659e8a0e23f8cd20aba38e91849cf22189ce8185133598a37e59b512b33f81864ac50af7bc8cfe0618bc206c90ae0c88bda4ac912a44bd676490512b3299add42bd1d633f81864ac8bc24a39ef206c8ca61b7929631e87da4c68bda42b851614a9c8d42bdafe1449ae142ae13e7f54fcb1b792952a1c33e0ce8439061c1862a189b642b90aa3f24c4f00d804206a8c4d2a1c18653b4a830c081b1061c186507929e26d96aa44e913e7f09fb69158b4e1e196522f0926e1d99145061d41e4ad89b63188cc27bd91320619e5a307914e4529e6d061c9b63188cc22d3926e7bd8ac24a787862a08fca01080262a1912a0619fe64504a832a0884e44ba176450cba21d986e28a64fcb3188fca33051373b0a44944cd1427bd89b63188cc22c88bfa28480fa26d8c62330929e44d91321d99fb69158b4e2f08786593926e451d28e1b89f4503ec992217888603e514326d8c6233091424518fc97afc6ce7de541f50792b68a2a48a2778bda816541f26d941e28d89de4ad9e03318a05a764cbda330569b0a88fa9507d41e5a692b56c1c0268fea32d5a6c8123738c2e0c796995adc04e00a82068cb569b3fe8ff64a492424a6a0ca7a69295507e01e7bd89b632d8b2253b9f4a49b9c4a5ad941e0c89dde0a681ce03796aa7a39699507d6b650796aa6c19699712de128a480a27975bdf10ba1f92cdcc662cd8cc16f3c7d287f5bcb817a01e2d38c66808a1d13f6c0de03a926e8078b4e3f68845398c6c23985bc31f788416efc7d620f5bbb17086a96edc0868045baf03a99c91b1c7be90f461f30286c61875bab7e79ede7c75ba71f6a3022eea0a96e8cc2e0815b9f00e804e0958b056e6c9ae3305b9779b8cc16e4dc521019c416e1c6620e486be1669b867125b8f3189e428338d1d6e2cc6291586816e1e2067b5a3316dfc56a88156570288875398c7ca316822a335859a39854e759594e65335b7b285876a90f467f7cb867d6c2c2a27eb5b0703a81da7a356570759655689cd2e4ad5a23282a421595c1da5955a1b0759b59685c78e7af5a130a882227d05a0f7b79f1523dc22e23da041398c2ae3985a0b0a89f51681c3267a749532549f31539c1de07594e5398ce627cc52af4a592ae5ae92912cbc0ae22880f27cf8b2d680c5da92b59ff2b1a02d67bcaf20fd9d9104ac33204a80ae34f407b01e9e0135ec1ba35e599b19885c5522c1ba88d4efb24880723508f4d3aed1f205891c92d4c8c6248948907bc1ee6f38ca66f741ef3268c966f240a71209b9e8519a0667b99fe2b581ee7748056029808a3be848e6c19b966668eba6e989220ad894626b8ba229d9972680836a2d49b8e3279b99680da020588c064bc5a03301921565cd37605892353aecad6190837e2e883d229fa3163118c822d389163ae9b993bee14668199fe67b81ee02280a60159b9e2b5848268599723be9a26190837e2e883d229fa3163118c822d389163ae9a193bee14668199fe67b81ee02984826e78bfa3be878167fda0a680848667f5a0b12c848e6de59ef67b84ba1239b9167bda121229a0107bc4826e7a2fa851a05207b8da63beda261899a0a2f983362b584827749a0e2e89a266858ab267b89222128b6a6888b561728bde6868c9a2bb8ef907bdb9e120a2fa2b59dd28149a061239ba66c18a5e2da9ba207b89162489bbd297c4822b58ba107bda061239b8e1899b8a6e78ad61209dd26c19ba617281ba2f9833601a8ad61208ba22d58da66e5884a2ac8d42775816207b8d962f78a5e2bb9b99681e1466e79b86681849a6df8da612084a26ec849a6df8ad67749b0a01a8ba28789bc229d9bb624882b66f09bb62ac849a6df84a26ec84822b59dd26c2892201a894626b9bba8be86266ea9bae3509dd60588c9a48d5bbb2ac8ad67749b0a248808a6678782189836a6ea9bae2d48d426ee88a278061e329f86420dfa0528c58c460f480a60228c822d389166ed999e6ee8ebb2a888a221a8eba2cb61471208181838cf663895b9f1209b9e060a0e1814c6427f55bbf8149b956e7db9e13084aa6e15b9f6e7848e6ef60e36819a1e1249a01755c19e75560d307f9e1182bc32221042f33bd8dda0bc60a72ae886a829835579fde7e77f606b1cc8b8a8785feb28281da1e5873e3eb5f831f888417b5c9ea816587763398c619a98757a5c1da7e05e7f3c1827e8185e23282a3fd76cc02e05e5d370c79e9d73dc1b68275c1b32d9f762c8823d5a1c99e3009685705c8860638ef623a5c073068c26)) (q (ReplayFast.packedGroup 6 0xbd8a6e30d832226e802a013a2b2171918a187916e196828a81e843207b403b3f8803a4069026011831e3fc404700a804e7a7820a3fa82b621381da6c4885e407403b40682f60b8914a095803a3f882b63fa82ae83b9f3500ec83a1e282e2095948600a804e08280460af82ae2a2890a214803a1eca2ea8a189fe28aa3063d88db62159fa23768dc22cc8f3e43290d28eb8f093cfde2277191751ecca8a29b8c36521802a013820a00e810621385c64248f623778db63cf88561ec99d24074857412909a85790691ecc7b24004257011804e0af884e215890a214803a26aa25a8a48a1a5ad86468a1883e1f68256750514b00a804e7a7820a2138fea3f8902640782b621781da6c4501b40682f634d903d449c8b6284a3ba058a019429e25a808a291427c7f27e2824e925508b15b81ad3acc6c21669b3d17bd2aa3ac85da17b9b193f4d14a7029bfa1239a3d184dcca3f4861248c4fd373285fe48c42f70bd901a409902a3f4832292289e2418908a89d8ff20ab88b62878cd24358dda424e042400508b8ab82b5418c04600ea16208e87de06b83053f4d2b20ad902a0bd908a40690263f48fea3348a0223f88b628782aa076a0f62754fd322d92b226d8a1e426904a41482aa7bc831e4a38cd242790724358c5a3f487ba6f09061422d02a40992b222d901e44682b5410d2b246b42f726d90423fc90a640a91260bd9b9e3188d3242742f70ab87964ab821a34c909e8e59092422906222d888606588ea80382f5449e27640090423fc902a4098cd20ab8a1e22d91264358dda747512728387420ad884e89681ce7988fe9446ca0e23f885e264a096439cede3c188ca33a8925410d0a63f890e634c9041439c23a8a750a743990a5445c59a6d050e709692b226d928e3fa900208a86ce6ea82b5429c25a34c91264468c6226d92a66e7821a28d90e61be90a64ac9baa445512740a8d3226d9eda37682ae334825a287802a013804600e92b24b28f0a4718a163189b9e46ea39628d88b645891263c986fa15f98c94b2deda37a82ae3348a1e23f9fea28189d622d90d14b0cfaa4afcbfa7bd52b3213802a013a25a6e8a2914abcc6a4a9494730b89b225152ab3aca28217585ea70a52a726d8b054a6c43291d52970c888454a4c84e4a48c2e8a4528f31a928d4a4c84e00a804e896a2ae081528f0938b053ecc9923048fb1453c9ea263514b45284b21269c69452da7e1219a61451cb6e8685143300969944fc77603e513303a9fa944bc9a61bd9a1144ae13e91c50af0589379325d0ae3258c9a7259c2612c9a9d42bd0ae44a8ca670a84b26a9512b70f84b26b350af72f8ca67274f9f2e78f9d3fecace2a44bef2fba466762a30a0139d313f6c83e21181a70c0855a0694c8f2d7a191234ca1e22d8f2a23448df2fe9c190a6c7de0a692c11f5dd1213c460f084801a6a5429b0c79e9e1f787e61f5823a9229dde26e860e27881ce0a68306037808671e80be063a48206b821205188468a3864618f928e3238fda3fd88de69d9a361219a593fdc1624844fdb5b98d2e5b848df2378fda3fd8d2e5b74ff72179e8e3279ac9237d6da5bb96ea264888621788b68f59f8623a47d70c79e9e1f587de1f992be4b7921247682b64b292ce08a8a223358c5a0aa88fe282899a0769dfe3c1827e3c78f2a4b488de8184c4b32d8c4a2f84fdb34b96f13d6c32e2bd8f593f2c2aa7e388b63cb4f3310d9efa1114cab1b386d25064b830f69c9528dcc6a06849cf0078389251c1fe25141a326d81a1234cede23441872e99d7903ec18603e9a2509cca0a2689f067a5418727392b226d818609c8b8228d89e234c8cce4a79bc27ab928e323940e50294121f19405323deae6f0823a0c19eb20a680be6f2a2012e0cb82061427332a825a26d818634c929e3238dce6f089e24a39eae09c94de53694e25348cce1f142734a8825a06189b634c8dce4a782723f692ad09cd29608a92aa09c82b532ac1867a78b830c78b81273d2b22739241323d29e28da48a37349cf4a9818634c8186288929e2738c8e475832292282b648392a203189fe23f82a2264929633392aa316822e8d34c8f4a789ce0618a2226d825a3738a360ad920e4a889fe4aa8cce23f81da0a888b63caa491273c1868ab920e47589ce6de9292322cc2e31ddc4a32d49cf1ef92990b9cc6a068423f1fca30103ec0fa4a78cfe0618d364ac40fb4a89ef2490823e7bc80fa0c8a48a8ab89de0ad92a61839ec621781b259d9af103ed2aa221912a267823e7bc881203e8dce48391d60a88a1668482224a492a622d89ce0b98c5232292964a687da8e5a3024a381b259d8bda1ed9afd273d2a64838a1626a8a1a44a899e08f89ce24e991e2168cea3259e89273cff63fe920e08f8c326e992964a687ae1d5990620e98fd0b9ca2635982e63cc96763329ec503eca26221912a2679e9e47582b64a9822223f8a0230080fa8eb8c8a7b248f73c78f068eb460f5959ff60a2423f33f81864ac89ce900823e) (ReplayFast.packedGroup 6 0x91b43db43498ba0ca98b622884ce24f432b2b0a439059c38e05985ca3bd85f5059c3da24191be37f8d760598aba2ab8ab62a998b262e98c262da2566fc97b65e1806e02c80ee09989365ff4167059866a628890e1988912171416705997b646f8dee36e9dc215183da13185be5e180b20e585020ca97c5140c50206c45bf131989e16f839a0e58a4e00280b616997c6628834647145bf14897c68d885030c09831131c50a0e683962bd80b662f85725f1432b148989d059d1be4a998b201f8dfe37e8e8237b8dba77085460f6832a05988c213198c2140866220a8c9a1c1450360c81660ca83da15191be37f8dee7708dba4a998b201f88c21cd834a13189122438afa62885be197808624191b9131c34a0f6854646f8dee7708dba37f92a662c807e059832a2308afa628890e244999a0d283da15191be37b9dc236e8dfe4a998b201f81660ca8dfa3a088c21318afa6288156241863a5ff82c6140983220a87360d287061c08c82096a0d637345031cd890e27694ce1408ace90c463b2418912021863a0844afb0e389062448982261859619a86ae2be97fe0218ee30828ca30a19831321c08691b4afb1cd891207382c68569501230d8aa2be98311c3cc821c3486f21b88be2308c163348c86328a3492bec84a20e82b25ff92aa3b88afa63052ab0e3898226186ae628866a6c081ba35585a602d8a4e5f1839a0c0850a1fe4ee3243891218b85c12bec9060f7c9220ad42b3241891202191b9059d1be4a998b201f8dfe35d8dee36e9dc2151878a0f6838e5d988fa241978602c83de03b80f25ff825a268826222681661cd820e191862a63098a219a9a0268c83a20ac8afa3538e923348731059c1560d298aa13184f288e4127241816605c81262318ee20ad52a737f8d764a997b64aa8e023ce83da24192ae5e19bf262da0662bc9e4e63052af01b83da241891202c83de03b97fe09682094aac08e02897865ff80b20f752a73808f3a0f6890602692a66b698b54a9c9060268af22c98c9e81998c146fd1be0f689064aa45470f6838e241898226186b217d85463828df24a992ab2ae8aae62c98ba89597b686984b262752a71518e0a37c8982261838e1ac85f646fe49e015806201d97865ff8a3b46f9831151c982261838e1ac85f662b86760f689061518dba37b92a67f783a262d8a3a927807e01898b26fc97854a9c3da241800202ca49e92897862ae98b66fc98b1150c0b6150839517dc5ca174a40a628454762b86760f685464aa8399151c5f662a98ae19d83da293854662885a600292ad151caf262d98ae15198be19d8982261838e1ac83da24389120d185be18a862e5ff98c22f4a4aa62e8dfe3b192a64abc3964aac51e62752a724180b602c97c65e19bf247198b25ed88c677545f762b867626089860e386b20f6890e24485f617198a21c5859e168800a5d451c7020890a24481328ef51bf241891246ec28608251b724189128f451af60482665e7518b60382665e551775e082665fe516f60082665e243df0f780621808266889a49d458c48a6ac514b452916269484a669e516313484aa719514b6a29c761289cad121c48612c84c21239bfd121d14a690848669b514b12484b668a511b12c84c261950d73699b1624e50d32b3a439432e46a32999213ddc9927ca45ff34c939117ecf7617f85fa6c786066d946133049561179c5e648c9cc9179c5e6184509b2b08c4117fcf7617e85f617f9b25201c7fa8e4880524fc8c624f50932d8853a8799daa11641c70718209422d9f26a0506b21ca0826fd5063300a3ad412c132032908940ac28676ca009409ca0a4b54867019886524fc07e24f4277016a1f1069c9a609d40ff05181a5036c0fe036501f01fa0a5406c99a7a5500b26a9d693bdc9123bd500317c94893fcc99a788407b2ac807913ac4ea85b414f053a3a111dc14e11d4feb1549dce29da1a13cfca1e7794f0b132a25d3bdc9868af4ee32809ff13b0ca1a8e740d30f380d23b04e232c2842e6f3a21136dcc662c286812e0ca6229e8c662cf8a8b6e68c4528ada3a270c50603e4953020817d252c822778493f2aea11a0d548f71ff829a20348cf15ba1a9115cb621468e2211543fb12c80f90fdc3f60fe99ae106841666d43fb0fd99b2710841e71443f70fd83fa0fa83ee67343fb0fd99be0fe9c950fdc3e60fd83f267043e323383e270083e60fd9c0d233c8ce6e483fe1039c45233dbe66f8841a6fa43e30f583e22e048572db9e35214ca660078479158c56286c47471d1859a1eb82ae08b86c290f9a0a27089510bbc1961e982ed1ecc36275942f726588fe287888623d42c324e864a24f42bf8d98206252428b8188ef63b88a1222d8a1e2179e7e43582c223342572668a0a3768b324afa3fd00ec03a40241ef1e2a09d00ec2f600e903d011c8b6446403b406803a8ab80460ad901a92289e20c8902a40690623fc88b6446901d011d01a8ab90d246d91be0aa899e1d58c028ea901a8ab91be4348a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x5ff82960b182664e642b3627800e611833a2f482b262f9872059852676e42b3243890a0ac437b627926e10598a509ad89e62a97b612e8262003984609a83724a7835320998a509ac906244826a082826a62798aa5ed84ba098800e61197fe0b198a6209929e4ea836209994b25e183e6040987109ad8aa5ed826a5ff82c662784ba098800e611833a243890a62988264a784fe0d894b210683e662d832b61c82b32c28f9d09ad7b6328800e611826262798aa12e98a6209929e0d897861059611098c90e24485c20ac826262997b662898aa0039846260898617386ae09a978602284260de426362898aa00398462608986025826262986ae173832a10aa4710cac00e61180960d483290acc2b25ed98aa00398467c684af33c98b90d4d786627800e6119f1a62e84be62d811e593836690e8cf6630426362798aa00398467c698ba12f80960ce929a47198b65f182626298826106832a10998722bc852219aa1bd0cad89e62d841a00398468bd85bd0acc90e24485c262898aa003984605582b25e1808a0de842661c98a619a85ce62a8c865ff82c654042b3243891217098a262a826209ac0de62a800e611898625c98a609a97fe0a582c609993a109ac906244a3e9098c5ce629416f2bca44d059c5268f641272bf8269047c90605b407724888c65a8400f629834a05998720cf832a00398aa627882612b83fe01d8b0a0478dfa37c8e8238e858214282625f1853262f812609ac90e2428abe82c42632c298aa62788262419e2e773866210b87025e1825a09997fe60c91b613c8dcd097c082873411f62783fe00398aa12b832a0d383520478aae62e4077627800e62a84ae0d28076049c4f603e411f241807e01b98b289597b501dc0765e1989e00398aa12b98b60d2811e13c80f9047c16661c80c262783fe0ca800e62a84ae2a9835237e8e82020810603cc25a18e407762d989e0ff800e62a84ae0d28906037844649b80f213c88a289598b1003d832627800e047a1460ac97fe01d832a0ff834e37e8e8205998720308082042810610b825a1e1411f003989e0d289065e1812604798b611180f205bc8a281b98b103cc0620ca83fe0d38dfe35d816661c8b2a03c98be23397c5049c4b604998b9047d78601883fe0ca816661c834e37f8ec635d811e03c97c624289120cf80ca04c805202497fe2c2812662e8aae852904a62c9c1e21a8ac224898c103cc0ae03c411f131811e5ff8646630812633a98b9047d786261897207382660a599fe04798b1049c4ee060411f24182b621791f1003d89e0ff84c60ca816661c89065ed806e12c834e37b8dfe37c8dba35d8e3a05b825e5e1826a0039d7262c400f01b832a0d38dfe35d8ec63628dfa3688dee36e84c6003826603b8006002816a21781e9003c7365d988fa5ff8126191862a63098a20038f4e2f798b9003c89a227891a217816a001800e04780ee92b82d209886724cd426b91780f603c97c6099800a5ff864618a98c2628a4ae19886ce78b850a160425f2c2989e5ed84b20cf834a243890a10b926e074cf9e13e416f5ed806e0ca989e0ff84b20d38dfa3a098b618e98b662783fe131834a24189122608972096816e5e1844609997fe191820a6308cbe0288c9e62c88a258b416f5ed816e24182b505bc2b25ff825e09a825a2a9806e0ca83fe12c834e37c8e3a3808f3a37f8d8a37b8dba131873605998725d988fa07681d277c97c6151808e62c8922630862e628856e62f8aee2ca8b26225885e1b786fe324816e16785a61618d4e0478cda14b8e921cc456f26089860b7856e1aa83028b4454701b832a0ff84b20d38dfe3629df280597c5131c32a0599872241898225c84c65ff85465e1870e62783fe20a98b618198c232f8c9e5c681da543460713197fe1c3989e0ff832a0d2816661c85465e1882a181825a43498ba12d88c2020a03d230d0d2140482b241842e57e81da529470f151978613197fe01d832a0599872243890662783fe20a842e6fca21257e98b21988aba248835a6308dfa2b08e821c38c4120ac4c662783fe5ff80760ca98b69288dfa3a0989e1e1d8b618ecca620c8711181d89e0ff832a05998721519786030834a16f90d262e84b649b84fa17dc08204245bf62d898225c98c232f8c9e57f454713197fe0ca89062618972037840a09982964f8944615198c2248a35662c45470ca8972131898603782965ff826610293e201d816661c834a43498ba8fb8dfe35d85465ed85be87c97c516fc0de0cf89ea279904a2e1890e2428906111a386426454743498ba0d28156133850313e80f9131c90624484c608480a215190d214098c1151d8b20ca97b60d298ba13388c613e9651140c32a241820e096891208480865e1840a02898b22ae84c65ed806e0d68dfa3a0854637f8d7636285021e145472048c9a1c44503241848203b80f6001816a0f6c85e0ad432b172860218185d25ff98c2628832a62d840e13197b62449dee18e98b20f69785131c092) (ReplayFast.packedGroup 6 0x24280e209a980a646809e18c8b620ac838209898dd09ac05e000848e0ce81260388352048838a09a863260384c6608426b017833a0498002038848e0d4838a49b8ab2212812213a882609a44eb2b2833a243890a2608986138993663d871e2f984ea2d58a922c286ae625866a58044eb1388332117958a86b8e26142850e5fa8f566258aea77344e3146a1b5131c51a2d88826562438b0ce8aca243890a10583e65dd97820278b0a3e783810d4c63e139980a5dd841649b40e31238bfa01c884a0488906261897207389220a5835218984e6505926e03884161be8dce5de40e30cc9792637991a03881ba92f82b10d4c97226181ce0a5848e04885ca24186560d482c620594be4ec838a64683df0ac83a335fa4510e2c90610591ae0f986d65e0868e548435325c89860a58906640979646284164fd41f3248807200081220b1a4523618d9e07c825a043432b1598151017cbde01742b3146a1c909ac33a04984822ac884a0cc890e242980e634993618c851a2d898e211682632f981e73898f562ba8f9d017c05e88b815613f405f10ca22e241863e18984e61dd81e601798de63c980661e98c623189220f99631017c98226181e61ab84320178922602980260788c65fe83e619a9609079c4322b2833a26089862c2a1fe8849c1e15a86a9017e22e120843201c8002048890601796325d3800e600981e15f8f85017c432241898226188c6635991601786ae62483e619a960d017c4322b2833a243890a2c2a1fe2a48bb6707400f2ac890658c9dd65d38eb63508e1e633991615fa20d000c9060039846000805e079a22e4a69bf213884e6190863e18998b25ed98ba63098a65ff98a22ac8ef9079c00e61180020ca98c207998b20ac826a09842b30039846000832a63098b66298c9e627841a25c898232f82b25ed81e662c8ad662e84c223196360d996a5098c00e6118002017832a63098b66298c9e25c898232f82b25ed81e662c808a0e284e662e826223198a217697110cac90e241898225c8ade1908cc231042b3003984600084e2060426b241863e0f797fd079c00e611811f241887d017d8a65e180020039846261897209a97fe0a5826601798b607982b25ed8096138811e814943e18298c10acc00e611890621f989e5e181e601798b60039846000826a5ff826625c89860a5841662c886622888c650f98ba18290d263041e701798b65e1800e611800209a97fe09989722618296241898219098c232f8c9e0ca948d017d7860039846000826a5ff826625c89860a5989e105890601797b6079842a4fd82b219098c20cac92221f98b10acd7b6000800e6119f0238384e662c98ba23193f109ac906244809e18f8211079d87202c805a627841609980ee35a81e609898a21758d79098c90e24485c1079d89e10580020039846172862635e98a1017c00e6118aca5e1989e105800202584e2890838a774842a17286265ff9872628805e0998d7a02c8d6a03b40030039846098800219281e503cc66a597400362a989e0d498aa000800e61182620ca83624a787525ff898625c98a603c98b688b97860a5826651840f3629826a00082b20ca83d2627800e611833a09a91c65f1842661c816e3848e82098836217280f27ff42b362997fe26189725e18296099811e51c40030039846098800218d81e76308cee62a40035ff98a20ca80020f498a6204826a09885ca627800e611833a0999786471842610c97c661c98b619a816e3848e823298705000c32a0f482b25ff98a206e98a6204826217284c661c866a1c08e7639e9dc236e8d9a16981e629380020e844c70ca83d20ac98a25ff98a609885ca627800e611842610a978662d805e0798d5a3a186390cad8aa00398460ca826912bc6661c58e9a3d242b309a98aa00398460ac832b13a84ad0acc00e61182620d897fe62a98a2629826a261897203e874e0ac866a61c842610a97860a598b6099811e51942b3003984609883620f498a620485ca62a989e3d28dba39d87067548ca609998b688b978509ac4c600398460ac989e62a97b612e833a243890a62984ee13f854609a83e60ca426b0ac89061519bf262c98a6131826a5ed826262a800e6118982261859e5ff82c652f8922630863662894ae1c5856e62b459f00398460ac808a28e456f38898721aba1ed151c00e61182b202289062448ee262798a662d841a13197b662a898225c97fe0b18cc232994c113bd89e003984688b926e10698b5131c2b262798aa5ed84ba098800e611898225c8362109843262998b613197fe0b184ee18d98c232f8c9e53a44ef61c98a6260898662886ae19a94d1131d8b661c98a60039846260898625c864a18c98c232f98a21ab8c9e19a96710acd89e62a97b612e826200398460ac837b0d880f90acd7b65e1989e09a881262a84ba098800e611898225c837a13f98a610584c619298c20ac98b632f8c9e4a142b362784160ac44c75e1989e629841662a97b612e826200398462618972)) (q (ReplayFast.packedGroup 6 0x12382b238b8e262d8890621f845513bc12212382b23878e361468832079432b0ce8122112833205589ee279890a241891270784e6894980e649992a01a81ba2128d5602a83c60ca8051117c232048848e0ac8e2e3898b62112926e761841a105845688b97965e8864201797b1115c1220cc85ca606992e652806a06e8642115996108cc3d286640bb12381220cc85ca02e985208c8b620ac8e2638b980a640806a06e8642648837a241819a115cbe6393884a2ac8d563d58aea3e8423308c80121c8848e0488332172980a640990a646806a06e86422c4856a648837a0f183c202a866292b8e563948d5638a83bf295845908cc33e123890e24289061468516602990264697d21908b1223399220db83621098a9289297922da8262066c87e643418f2d882b22bb8e323a88bad02ed8520048722165848e048898226199021ab987e642850e02ea20e138991502ec50e640848e0488e2e38c8d923a8983a20e80ba1fe880233f818e6468b62786418f0ce890e2428bca039c37603e40bb0b883025f480b60664013123812200480ba0399852602990261f864214399224008f9a11440e7004848e04885ca01b80e606e980902ec012123812217280ba602985201a81ba039dcda4e7845d02ec012602834a0048596123812201a81ba02e8e5238a82b213b991902ec1ba01a848e048844a0cc8156172900216a8f4a2968a52315845e3898d4602a845602e83620da9902814992102ec18e055844a19880aa0e282320cf848e27a890a24489820ef83ca1598a6234a80ba0e0819e4cf80e61e89909039c77664040bb0e388fa241837249b96825a2967a28880e6264888e02e896d115c33e27b89e6242891205480520dc80f90e2c33e27b89e624289122c482de0f281528114013165848e048844a0cc815617289ee279890a24480120e28dee0d4845601a81ba13b900216a8f4a2968a52198866a199845e3898d4602a826a0cf8b120b783ce0f2815215a80520da985913bc3323958e5238a9ad611784522d58a56142850e35580aa131988261084eb62484e313980f9131c90e242833e2c483c62a4836e1968ace6194457172848e04880120e28dee0d4890e242980e5fd833a19084563948e2a6b5845e114981e2d5850e2b597fa2c48a91115d8262f985ca12381220e28dee0d497f638d898225c9a32168a1da5fe866260482de6df856a5ee83d210a8362145858232f86d2592438b3878dba11784525968a5214385a216a866206e97ba0b797f9004c0121238122172982264d81ba0e2986a0d48dee3878dba1178a5216a438b1238122243890a0ce864265b90023968e523ce8e2a6b5845e11499662d58a3e292850e2b58a926258b0a65782bb1068c9e2c94013123812211285ca241851a0ac8e263878df638d883200482ba60383525fd8642609800e21f98150d4c06e0ff834d0aece4e37d848e0488332172806a06e90023d285aa198866a2908a5a0d78d4602a85820f4a21a09ad88262686426104013123851a04882b23878e3620c81e63898e4e37d8b620cc85ca004981a64b996201a81ba19085aa6188a420ff9d15079c41a16140132f9900216a981a004841a2bb8a9e3278f3501cc82626189720a580725eb97761468f8d01cc48e10593ea1158266608405f2b280022608986017800e01c842a0d881e67749da218c98d26319876128871e59741e76338906260898625c82960ae980245b862624898761ab945901cc00e01780020488aca0cc81e61208382027897226182962ac807221285ca241978a63382ba600826618989224fd98c606e8d4292c807a36580e634f41e7003805e0008aca09a81e60e0809e25c89860a58906633980245b9d81079c33a0498ab221281220cc890e24284e663498da2d882ba18c98c61c78be6079845d0aed8ce634890626189720a5980245b89220b193b109ac05e0038906261897209a829660098ce635916e2d4426b017800e09a81560ae426b2b2898625c838202782960389802098c90624894165a882662319915038c9065ea80765dd400f0178aca000890612380e2098826a5ea88c600383825a8809e2489775003d7aa231815601c800204884fe0ae86261dd9776003978d09ac156000848e2ac8906261897209a84fe0ae86261dd82960d484160e2981e24882664fd438b123807204888c62d79d8d0d4c072048991660298de231800f248800d09ac9060e0926e027841660280766454263000836203cc48e03e40e3000848e0178ab221281220ce8906261897204980e20f4842a0d8826203c81ce2488296505826645d97ae5de850e2bd82b23738e261b38d4a0e640f310a83d2000848e04880f218f98225dd90925fe40f310a83d2000848e04880f22d882b238c826a5dd978218c8f5a2f9978d09ac48e048826903cc36210a8002260898660899366259da218c98f61c780f109ad092138882662042635e4991a424987d038c33a0498002123805e2ac884a0488aca0cc890e) (ReplayFast.packedGroup 6 0x165801660283aa195848e048808e2ba8afe2c4981a5fe841a143866a91e408f036807b13f80f9005c7361238122112815617282c653584f20d894ae005857e9148e9e1dc401712381220e88451004c012005834a165848e048844a05585ca602865a0d48dee7708e1e0ac982201e97fa0cf80f501ec50e1514013005806e12381220cc85ca06e807a00482b23898e2e37d8e4e0d3835e0f484060f58a4229185a6355866202a987e8869911004c07a005801202e991a1c8859626089860549902642983a5f486ae0234153054818f0f5987d054c48e172853661f40bb01e80121c8990a0cf807a005834a165848e172991a2c4818e869815237b8e1e1238122196983a5f480da64580ba883418f15a8b120f4840287f9791054c51612395ee869407b06e801601b834a0048722165848e0488332172890e242890626089720ff8352193865a37b8df23878dba38e82b201e833e054a20e1168b562958a5234f85a602a866206382326598ace30d8a922c28cc108ccb1215a83cd063c33e65199422c480d9054c0121c880160ff834a165864e172848e0d48dee3878df238e812201e82b2260898614581521aa859d054c0121c880160ff834a165864e19685ca123835237b8e1e37c8e3a048807a0cf82b2112815605480f660f415314580121c880160ff834a165864e19685ca123835237b8e1e37c8e3a048807a0cf82b2112815602e97ea03dcb1214080db243890a82d40bb1428a8101ec59626089861ab807a142850e14584e9023c5720e5407b1238589005c5ca02e80165fd81ba01e9842143866a15b8e521698a52293a19276a832901ec0165fd806a02e859619680121c8985a1238122172890601e986a0ac8e2638b8d723678d8a023977e105826603d816a92c885e820985d023c06a12381220ac8e2e362833e2fe81ba1c8985a5d887261ca844a05589ee279890a23e891203080da15981525ef805277c808e05a82ca61788c622fa0e9036c722616844a172890e24180fa13e8ace30d8c820369bde61840db0ac8e263d98e4e146841a0638aee2c98cfe29088f619885a501ec33e123844a055856a01e80da03085022e28b6a13140db618841a5fd898625c977e0a5844609988ce4f785165ef407b0498501005c0ba0048722165848e1128156243890a26189720ce8232036836a005865664999362b7856a2c48a920ef8b6a0a5918a13f93fd005c0ba08c80da0da80121c8859617289822618972190801601e8b120e286aa15a83be0a583b10efc42687f43b317280120da864201e859626089861c8838a1aa856a1988b1212383b20ef84e209997f220e883203e836257d44e312381225ec97762f9806a06e85a63958e5a36e8e523628cc638d8e2a77c858211681da1bf8a3e30543bf19081220cc85ca0f4841a10586fa0f197b25dd97a600680aa2f9806a06e8aca0e085a61dd8e564578d550ecd3fe1dd883250b438b12381221128332055898625c838a02a80c20a583b2604979e46b806a06e841609d8d6a38783be34f43b3260897215a9b7e10a836232f93fe59086de592407b1c9848e048833223e89065da982265b806a06e8be60ec845a3898e4e3af8f9692b866e21f99522128ab201e89223d5888a21b43b32d784e2659401719080ba08c80da0da80121c887261ca848e04888fa2418016173976a608994665b81ba15985a21989a023948e2a883845a60f99662d9883a0c084e64a7956a591a41e247a38d005c6421c8859612381220cc97ba5fa97de5fb806a06e8b1215a84ee1989a023948e2a005a20e11683b22d584c50dac33a00487221238122112833205589ee279890a244850a14585a219885be190860605497ba5fa97ee01a81ba2c49a0239480160daa2f1005d7ba26189720f1a1fe02a82965dc801610582664164607165898226186aa14289ea173983e20e830220145cf123837a23345bf64d97da2338362109a24a46291d5168c59e13b99360b797d9167d7de0b7994513bc4ee0b7839660f44ef5fa837a88140db0048722165898226186ae036850a143851662084eb62197c260b839720e9e15036c0ba165898226186ae08c85ca13a83e619a84ee036856e394a4ae00281ba0e5981e3829da6323456f3848e2a151c32a292a191036c4ee19a83e60ce80121c88726123844a05585ca27b89e62428906244897e151856e190992613f94d249b964259b8faa0da85725018152036805115bc66a609996a06e8c8e3898e4e35285a6293832913bc66a0ce859612385ca243890a2b584ee1518b6a2a48aea0ca8e0a3929da68648a5216981ba6038642609454764d864265b44ef0ce8bfa19584e613b812688b982289297ae099940513bcbfa260897232f9672327a46913ac48e62084ea24184ed08cc0ba1238122241851a0ac8e2635282321159882138989213bcf86117c87e62244570f9866a2bd83990cac3e619a839908cc12212382b238b8ba6004872208c845e0dd83720ca8b0a13b8122))) (q (q (ReplayFast.packedGroup 6 0xd089ee243890a244898226186b20c485c600483628548bca07c987a6209886199871659741f3243891217181f219d90e907cd8e6649981219a82c6534401326089861ac8116002800249b837207c80125f79db664f401349b8342242891219d851e57c80121189de907cc90e244898226186b2171987a6209886199871658041170f9841a62340130e78e0a7708d8238d9dae649981277e97dd003c00a0008912004a15a0038115066c51e875411700280020d08b7a004865e01c819a05585060368b120f8843a2ba848201b85ca24485628568662045835237b8dfe7708d8a07ca44e77c98820b197f907cd7da5f888263e9411761597f65ef98420b18522528401300280022438912004865a171800e04583d20f984160ff9842877977d003c982261800d045c00a000819a1208776004865a045890e2de834224282b210e8afe07c42b30028002004865a2de8b120b289ea2608d1e2f341f32d18a91045c1162c485560f1802e74f4117243891217185621728906260898625c86b21578cba04582b2260897232e890607c97ed0acc52262681f320c9625045c83257a4013002800206685621dd84de120806e2de8342172862e01c801210e83e204597be6109db6618411726089861ab80020d08b7a01c85620d48dee37f9dc236281f2046816a04582b261e816e63b42b3241866a199989262188c6157988a74f8ada007888107cc98226186ae5f297c219a811720c9605004c00a00083422de862e06684de120806e172890e2428b121558a9274f8a962b6802e04583c60f383d2198801207c423360788c660540130008b7a0d0890a2438a922a5801107cc06e5fd9866612985e06e88c605a8d863638e4e3e085a62948b95066c00a0008b7a0d0957203c80161969f5601c818e10e83e212c911a06697be1489841066d842243890a260898618b8ace61286ae2ef866a57c40f30028002005864d01cc90e242a0c5005c90e2448982261a152171800f155855e1ac400b055800e002844a01c80f1003c00e0058009063c43a0f8926d005c626123844a005408f25c898232f841a5308c9e43240732f584fd01bc06e01a97f5017c41a614401320c9fe1003c012601800a003848e11281562f58079003c44a123800e005c1562f58501003c906260897219098de63e811e63a805e2488cbe63b841a327963e0d896b1002c01212381221728906005808e003862619098f6601987a63798fa1468b620ac806a2bd83e63898f523528d9e5f2a1d686e98e6002983620e83020c9825a07a892221f98e9003c016004848e048800e63d98e261e851a0ac8e1e38d98de20983e6161400f0238016123812211285ca241863603c836208c800e602991a61f99220ac8e2635281665e481f2066400f005808e08c80f20d885ca2438912209800e608989620582c614383e665194a206394b1003c016023823220986361238122112890614682b23878e360798072626988e003845d01cc48e14681220ac8e26352890e2448af60f9807108cc63612381221128906620993664e99020f98232424992e5e5800e6fc9929063c7d217140f76488922643408f0058012172808e123812263d987a61282b20f5a23d023c48e04885ca2438912023986a614984214682b20f98af63898d4a01c408f123806e0238dee0d4818e0d3408f123812224389127708e1e0ac991a62583fe143a19229280736668399005c0121238122172801601c980e601982260286260ac82ba5fd4073004801603d848e04885ca01c808e0cc862e65b99220ca986d0ccc48e048993664098560cac2b20aede0a0d4408f18d862664e4073004801603d844a24182ba01c862664b800e21f992901cc01200582ba01a80f6123812217280720ac8e2637d8e7e0ca808e614432b0b2833e123844a05585ca24389120d4982a6188b0a616881a03e84fa6668c9a243890a241870a0968f9e37342cb24389128c340730cf848e048890e242991a61a995e0d48b0a37b8e1e01c8b562d78a922af99650aec06a03d848e04885ca08c86260ae991a61a841a0d48dee3808e1e3ce9e4e2928073116851201c42bb2a782b23898df63d9835e02e985108cca9e64d99020aca0e202e40f7123812211285ca63d98e20ac8e2637d8f666378352612864263e80f663b81532bb8a9e0ae40f719098fa0cf8b0a10a8aca0039c1e63a84e676140bb2bb82b9005c016209980a209991a12381220f7408f2ad835d01cc90e244808d005c01201c8015023d8f68c3994501cc48e04880720f798f501cc5ca205848e048890e24485c61a383de6514017004890e244980617180161a3871a6044017048848e60882b23878e363898df61468012601844a1728906602835207997f6606863610a982601c800e6fc9815004c48e048844a172890e242859600487361c78016602864e19583aa2098ade023982214682b23898e1e3528e3611581e65fe981a2c2842a70780723e7a22d023c0121c781561cd844a) (ReplayFast.packedGroup 4 0x38012642980a002800212e82c648383422de80b6644890e24283620dd8a922c4987e0fb851e2ef94a1004c00a00083422de80b60039912602890e242801264082c600583620dd8a922c4987e0fb9209004c55e135a151003c00a0008012120800e005c55e854400f00280020d0800e0048482243890a0058ade04540b7243890a2bf8aca2a4401726089860028002003801212084ba13080160e386b20f9897220c8cba02d993a649883e32686765cb40b755c890e6a481f2260897232e89860e386b20cb99425f9981e65a98f219d854204680b601a8c9a06e918e7bf41f30d0890e2428ad6045cbbe854401755c834a0d0890e242898226189720059a927d586aa09a987a621989232e8c9a1998ad65f0852a2ef96d1005c0161954013003800a000801213580f9004c00e00280022de8342243890a0048b121558a920dda151004c00e00280022de8342243890a0048a920db83762b2811649b40132bf8116003800a00089822618562004855e854836207c82ba0b282c652885225f8808e18d86ae0ac42cb5f69db664b42bb5ee9db660642b352a94a219a85225f241f304598825fe97c2209806a0b19df27728591004c00a00085622bf8aea298800e)) (q (ReplayFast.packedGroup 3 0x4806e00385ca5f49df23618df6869985100bc00e004806e12e800a000834200b83d6172834e37c8e3a04597d102dc4ba03e402f12e81565ef9df23618d4a00b98620fb816d00bc73604989c1005c01201b800e172801602d802d045c52216240b712098525f483d614895ee0d3402f0058482004806e003800a00085ca241990213798525f4987e645811a2c485563d19d3e37f802e36283c605a88c68d5990d005c01200383fa614401300280020d08b7a02d800e172890e6029912004990a00599021359a9219095727d598de64897d261f81ba19e83ee05b9d9a92b4017) (ReplayFast.packedGroup 1 0xf004800e6024013002800215880161cd82c600b8116004800a0008156036850603c40db0d0812619780da2c49842101988d045c4ba)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,7436360613123597),(3,8423589071053325),(14,195),(17,2996110820144671),(23,7435186610655780),(27,14521860102661),(28,8636626584839842),(29,1958457472428073298445),(30,16243074078764),(35,2254689552908255781404),(41,44646445),(45,23101465101),(46,6489307676928930353),(49,33468268697),(51,17548074106521),(52,4439649310553496743),(53,15832234676391),(56,571610995276904908081601032),(57,30783392300),(61,8599512928251925),(62,88108),(63,13148413566601),(64,11567326368388),(67,44118153),(68,34290105519),(71,55413413),(74,7009926146103710212),(77,17209452206731),(79,19670830431773),(80,13357122403993),(83,104107),(84,12674429056479793),(89,20218437193225),(95,23130348164),(96,88205),(97,29153897),(98,25682597543),(99,15966047651884),(102,10351223251427879),(103,3500961729889246852),(104,65399977),(105,19257708261908),(108,45694095),(109,211743),(112,21247109770),(113,14592593963652),(116,2236206182255551399052),(121,5480075911661640748),(123,19679414073878),(131,28501422229),(133,161565),(140,4258835439650351117),(143,34288004767),(145,25543392915),(149,10115471698573849),(151,31316581001),(152,571610995348290697153485321),(154,3807417879866919972),(155,19248976242696),(156,1533797151966245384),(157,9291426235685385),(159,211791),(162,2201632750865519133),(163,7755220623109253),(166,25954172462),(167,5660817893913029149),(173,108628),(175,1173179873576224009823364),(176,7755433906367141),(179,19524392069132),(183,32125832847),(185,33476931241),(186,4258022341267708428),(187,10068167992557082),(188,28597921791502),(189,1118157802722487996950),(197,65897113),(211,10277415978813956),(213,20075359784997),(214,10280715587439108),(215,10280715588487684),(222,24337795628),(223,16860476166309),(224,15691170269828),(225,15692244011652),(229,6733227523392143),(233,12599196731528),(234,25280464532),(237,8389854532038313),(239,15828877396617),(240,15829952975015),(241,15828877659782),(242,15829951401606),(246,28474380869),(248,31182112809),(253,31182098473),(272,2272252536000769239688),(277,5300142550957710375),(283,23399061130),(284,31452649643),(285,27291900075),(286,31452124810),(287,31452649098),(289,8315216172442157),(293,3392981442373903405),(299,302813628229377701459989),(320,16240656586796),(361,10774259140945426),(362,10774259677816338),(366,32528492723),(368,32527967890),(369,32528492178),(375,8597929985124405),(376,44111497),(377,16792832002101),(379,16791486146613),(381,22585610886),(382,16792828323893),(383,34156376129),(387,7471479781663887),(388,8740308943923740),(391,4263158111562269),(392,548607702689322720577556),(415,576701642920025920130074),(416,33484820633),(417,4472477100292633),(418,2127673134846066202),(424,49901219),(425,4263158245243418),(433,1173027688467325008409),(434,11263473901919785),(444,6415121025102389),(459,4258022341263768076),(465,1064788298824954388),(492,2291601092023177007764),(494,13449173369910831),(497,2292126543291641391),(501,6626573282257546),(513,8812474077633694),(532,30781036165),(533,32945559723),(540,59877573),(541,55675524),(542,59869828),(543,55675557),(548,60395142),(555,33476144821),(556,2093335735417737736),(558,61445770),(563,32122162831),(564,1127200186143159366668),(565,5984586549878076940),(566,4088820294521356),(567,4491225258200963657),(569,1173570162493812407343),(570,22962927864846),(571,2356472129819651091470),(572,1015996634262360830998),(585,11970670340647492),(586,850138489812765391385),(587,11970670340647444),(588,11970670339852308),(590,16797136956100),(592,16797136153241),(593,17139789556377),(594,10703685445507112),(596,23130348169),(598,19526677969434),(599,7444245549809153047),(624,16243072505900),(625,5118802502559740948),(626,5378642594998538279),(627,15692245060235),(628,1533938094001367048),(629,7786519121491432474),(650,31724750988),(653,65367721),(663,31871027757),(672,25681281679),(673,60904099),(674,4494257453208291508),(704,16042699105430),(705,33074284182),(709,15903245291158),(710,33484826837),(715,2165426927223706116),(716,213845),(717,65392344),(720,17136699139222),(722,33484294825),(732,4530250859294327970),(733,1178133293932367349105818),(736,17144093698217),(751,8531072653024930),(753,4602483407068946082),(754,4602202692570930850),(762,34157226730),(763,2263949553398381890722),(764,33201940107),(765,33735927442),(783,33350330548),(786,6854248728659277884),(787,31989778078),(797,65398997),(799,34273584287),(802,65383093),(805,8600951756747309),(810,4473632996450397740),(811,3665026476184084),(813,65399016),(825,16310719302276),(835,13449173917031486),(847,7009925527627107332),(852,31869458603),(855,1485445906084637892441629),(856,15240887951174664),(857,7588219999861902358),(860,203529),(861,207625),(862,3588920376148969138697),(866,207629),(873,101029),(876,215833),(877,33480855193),(878,199475),(880,213789),(882,4403012946757696012),(883,7470928281763884),(884,221981),(885,147229),(889,8322989976095),(890,221983),(892,201509),(893,203557),(897,4476100595728869524),(899,26488164517),(903,199467),(904,16037592256137),(911,1024948944796731330063),(913,31871060013),(914,201523),(919,215861),(920,2290928897293041177),(921,2182737021973579805),(922,5552520190062520852),(923,9998210895723034),(924,8812202962793610),(927,203577),(930,211771),(931,213819),(933,5678693757856812054),(938,10032021148561456),(939,222017),(940,3211774283601949204),(942,20412903437),(943,203589),(944,55912589),(945,207685),(946,3592179123506703),(949,8740318624148032),(953,217933),(954,34276210863),(956,219989),(959,217935),(960,21586252686365),(962,12933906061861),(963,215893),(965,16317309628629),(967,7444104811786046486),(968,7786378383466204182),(969,7516303143849202714),(970,7444245549811274778),(971,5678834495882040346),(972,6415535634976902),(973,567737355584182770225186),(974,208745),(975,7444246649322117658),(976,1025761566907089049640),(977,10281334063778325),(979,22279762250253),(980,1913118077396995599),(984,4476100042206569620),(987,12530075127439),(989,11970670339856969),(992,208749),(994,19523452548121),(996,11052161374640666),(999,8530935482505890),(1002,4087236378506265),(1003,1659510221278818836),(1004,2995696216324634),(1006,213885),(1007,8989152118129817),(1010,157513807641708847110612085277),(1011,15147331823753),(1012,6696735056362541),(1014,6803526063559817),(1018,11842745355919),(1020,23380213643801),(1021,11967535798797),(1022,4422058570851910818),(1026,55912585),(1030,11969020128410137),(1031,2960444330364965),(1033,2994939356789273),(1034,11083871228548),(1035,34290876057),(1036,19597013317151),(1040,8774334757775424),(1048,23380884757065),(1050,17144224000197),(1058,4402419562538360844),(1060,2001149307240846345),(1063,34273574542),(1065,28639844517),(1066,4421283068725254309),(1067,17471670336013),(1077,7755433899018901),(1078,4402422312391178288),(1081,7425175206881432644),(1083,61984879),(1093,1737205717281556687380),(1094,8318033647131149),(1097,1948339903883655706),(1098,4205110286611468453),(1099,8322178365977),(1100,435132105419754561876500),(1101,16934037442198),(1102,4088545417140809),(1103,25953659436),(1104,4263158239476249),(1105,16309646347919),(1106,8316453928329261),(1107,17281662946454),(1109,13080097221678),(1112,2180107440857894114828),(1119,33341663349),(1122,3807662936205324825),(1136,3068225480511735821),(1150,2995146326294045),(1164,6626916061968437),(1176,4402138076816632371),(1184,32528492165),(1187,17140191948447),(1188,33476150977),(1189,50690201),(1190,31320001161),(1196,33476150936),(1200,4602438377784226841),(1214,8316453934626861),(1235,12530340102719),(1240,5660817893910927901),(1244,4475042307978357278),(1247,8740314044197406),(1250,4475042307978095134),(1251,45696655),(1273,61180553),(1337,7471479485641237),(1371,3100011436192793),(1373,38133316108),(1379,8738247345995295),(1380,8988944343007807),(1441,4263160801694220),(1446,4087236379032089),(1454,11422951961),(1458,1533938095213525529),(1475,8775501788309145),(1628,33317476877),(1659,2165429059816541711),(1663,61180557),(1665,28638788760),(1667,10033602097852948),(1668,3100080156195353),(1669,1755833661215256374837),(1670,1755832605477933693465),(1672,2994940296313369),(1678,16243072505901),(1685,8319617449155236),(1700,16655527532197),(1729,28635645592),(1730,6058736369181),(1733,32927468181),(1758,4267729238553),(1760,14591117535241),(1761,316277776752000998208802414121),(1762,8989158027117721),(1763,4602448570858699938),(1765,4602449466096714914),(1767,8670225161075864),(1770,1533514919464677910),(1771,3391497018976260633),(1773,24199113353),(1774,4440069732687752338),(1775,25953398431),(1776,25949978783),(1788,31328406153),(1793,2356454091250584870562),(1797,28606516204617),(1798,4494181231324600905),(1806,16034633436815),(1815,4294052929422257715),(1822,37558921),(1853,28389473532438),(1860,39131786),(1861,10280714513697284),(1862,4474338760936452153),(1864,850137785505229845014),(1865,19662508932637),(1866,4848197706489269252),(1867,25543124622),(1869,55935647),(1870,5848685621782),(1872,1206236493492571726492822),(1873,11687544348772364),(1874,174877),(1875,2827652094680976352807),(1877,917894696594267584400516),(1878,65386656),(1879,33073499286),(1880,31855302287),(1883,12674635214932008),(1884,61188293),(1885,32930355365),(1887,3842391033268749),(1889,26486067365),(1890,32930621074),(1892,33484824280),(1893,1533938094002418198),(1895,59869845),(1899,5478597685923043368),(1900,37031556),(1903,62754447),(1904,199463),(1905,9998691797842457),(1906,156429),(1907,15828877659791),(1909,22280833894933),(1910,20280848440360),(1911,25944206484),(1916,9432439138818564),(1917,8811239545853579),(1919,23376050819604),(1920,34291184344),(1921,151333),(1923,26488166565),(1924,64072340),(1927,17548074373785),(1929,64317077),(1930,6561083451713542157),(1932,17131724417160),(1934,156453),(1935,17075365308565),(1936,34290916542),(1937,2236207379967984883362),(1938,23124581002),(1940,34291155639),(1941,33484810933),(1942,34290903733),(1943,61180548),(1944,1659615777616837140),(1945,17549015999641),(1946,14868010840724),(1947,8989158574228642),(1948,8989158971638946),(1949,12004201134830612),(1950,2092772301059929108),(1952,174873),(1953,2092913038010362900),(1954,510976471267943546915908),(1956,577200282387005836646937),(1958,7933291039),(1959,109216),(1960,389390747736080220227266423816),(1961,17135753573012),(1962,15212553781407),(1963,13287462878874),(1965,4602202693385159842),(1966,8988677133927586),(1967,4087237056412185),(1968,16868813678772),(1969,34291155631),(1970,6147068119103343638),(1971,4494221511301360290),(1972,45656336921),(1976,9893138809500692),(1977,9998692604721684),(1978,16797136956052),(1979,8989294401258658),(1980,66945695),(1981,66974452),(1986,33484288183),(1987,17212541867162),(1988,12528158519831),(1989,9857680237408788),(1990,31856872077),(1991,9857472864203286),(1992,8989020060222626),(1993,57753753),(1997,4263158238950425),(1998,23380884732441),(2000,1587241039702798870),(2002,65398935),(2003,33468270233),(2004,1587452352362197524),(2006,57753241),(2007,9857679023157780),(2008,4367839247170372770),(2009,5532744849849584644),(2010,34290919640),(2011,65399013),(2012,8777844702422166),(2013,33484826777),(2014,4087235848452633),(2015,15147326323864),(2016,34276204192),(2018,34291150495),(2019,11056628142729757),(2020,33481125529),(2021,1533514919464677896),(2022,1533796807164049945),(2023,9998211568384537),(2024,19662099985433),(2025,14864787778708),(2026,849633063622406318088),(2027,6058736368154),(2028,45118477),(2029,8989155074337442),(2030,14868009003144),(2031,38133316116),(2032,34290913496),(2033,34290884255),(2034,5174429134292276250),(2035,20143409485864),(2036,17553176739999),(2038,19662106279450),(2040,1803695023932328452),(2042,2995146320525849),(2043,8671190059658374),(2045,55675529),(2046,22962928652814),(2048,17075374246100),(2049,12389946037892),(2050,20440224390),(2055,65398953),(2056,32928516757),(2057,23123008132),(2058,4187095888099100805),(2060,6415946472304277),(2061,19670831480345),(2062,17548070436506),(2063,15965644468356),(2064,38401764895),(2066,14864923570824),(2069,4494115958587740834),(2070,34291184366),(2071,33484788377),(2074,760023899278853398003217946),(2076,3811453721503374023194),(2077,14868010840712),(2079,17488500878004),(2080,64334021),(2081,33350340276),(2082,6903672856501586966),(2083,2291221944675339627037),(2084,2356472129819114222606),(2085,14537478889829919),(2086,12942121703469),(2087,19662099986966),(2088,62229124),(2091,50691225),(2094,15967526408868),(2095,15692245060237),(2096,19661701529102),(2100,32805055129),(2102,4602484650471949474),(2103,25953398447),(2105,8316453904472613),(2108,8210557758951063),(2109,58131757588),(2110,1681793568410036616728),(2111,4402138084333611540),(2112,65398967),(2113,19662099986969),(2114,17475179919384),(2115,1533409089457764889),(2116,4473986771714353718),(2117,6415946446025239),(2119,4473986776815396382),(2120,23391443590),(2121,4602061611485199522),(2122,15147331820165),(2123,3898511326529268870),(2124,4601179248298640532),(2125,4403268670215762066),(2126,4475326264253695640),(2127,15147331832453),(2128,44898948),(2129,72237),(2130,51715725),(2131,8989296682960034),(2132,32123738283),(2133,12514204334605),(2134,6627193233942674),(2136,13288402138265),(2137,6626360531646506),(2138,6624298947344396),(2140,16309645560457),(2142,28494080647),(2143,28494080651),(2144,10281059185872421),(2145,2291221236652795252757),(2146,8601642183781028),(2147,6626916070092853),(2149,17556937735330),(2151,31198382761),(2158,10351839440555526),(2160,3500680253165605508),(2161,20218434833935),(2164,8178604277584548),(2170,3447376826435717260),(2173,16035036089990),(2175,15828877659785),(2176,22587708038),(2178,10280715588487693),(2180,31320526473),(2181,4402246051384084628),(2183,4150115183787855494),(2184,14252422698634244),(2186,15691170269833),(2187,31317904009),(2188,19662107328025),(2193,23399061133),(2194,28360124552),(2195,34139045407),(2198,55937172),(2200,34290919577),(2201,15967257449096),(2202,16930540702879),(2203,9998691797842452),(2204,17132666303124),(2205,33471426201),(2206,17140733544596),(2207,4087236386372121),(2211,25951558304),(2212,64072388),(2215,17556937978518),(2216,4475607460997318804),(2217,14537477813728799),(2218,8989225404431522),(2219,55935641),(2221,16937125227663),(2224,33065617046),(2225,4258024414541537325),(2226,8989294794986146),(2227,19733112458254),(2230,4582036948401543208),(2231,17075377105061),(2232,22592426628),(2233,8175235813945476),(2234,34276210871),(2235,19661701529113),(2237,16860475116164),(2239,31855302827),(2240,34288008375),(2242,8672011196655782),(2244,33350342356),(2245,33350342324),(2246,6627123442307724),(2247,25278367372),(2248,31854777994),(2249,8037184168102537),(2251,55912580),(2252,7614279934628007),(2253,64072357),(2254,32527967893),(2255,16310720350869),(2256,31859758735),(2258,295536007888346133676176406),(2260,34291182829),(2261,55675561),(2262,34290107055),(2263,8175923277681316),(2267,16860475116173),(2268,16867053098124),(2269,8069201660024970),(2270,33350314147),(2271,2183831177381321289),(2274,7516303142908893722),(2277,66940591),(2278,34291150511),(2281,62236869),(2284,15147331820170),(2285,10281059185871364),(2286,9997661137811994),(2288,34276208288),(2289,7443189192268740127),(2290,8989227819822238),(2293,11546531981461512),(2295,16930540701334),(2296,15147331823748),(2297,17209450116243),(2300,16797136145044),(2301,9997661003594266),(2302,24201998485),(2304,34288009911),(2305,4494115958596666530),(2307,33481150168),(2308,34291184303),(2309,8740308943926325),(2310,34290893487),(2313,34290881177),(2315,16310720088708),(2316,4422057950488651924),(2320,4367803924678794914),(2321,33734351019),(2323,10351221367918095),(2325,8989158037357730),(2326,33733826186),(2328,19661703626254),(2329,32931145907),(2335,31452649103),(2336,45688463),(2337,64326285),(2338,57770649),(2339,23391443593),(2341,17274131786894),(2345,4151345467640072843),(2346,20081801185813),(2347,10774465299375634),(2348,4974933056136686084),(2349,34290919656),(2352,66974440)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25714,get4 s25714 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25714 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32089062438c3601782c652f8c02049808e64840b7016836202d80da03e40e314c9df27728589036c4ba130993102ed80a64699025f482c612e853253240b70d8805a001800e002800225f8982261897203c8b1e0ed84260a580ba02d990102ec90602e84ba329992d02ecc82036929e3738845017d92e6408c9e64e405b001800e002800225f8982135864201680ba0178b6e03c80e2039405f0179959039c4d603d40bb016897200186422608cbe0028002135801624180ba761963e03980f72b58382007a321039d81e65a892265340bb0168642243800a0009a921358006005800e17280e6656981e65998f265a991606e8be62a780ba3d78f6a7708dba35da4ae75386626248f6e10997e65ea826609d40e700189820028002135800e25f8b6e03c80e32c783ae11c40db1bf8caa501405f65a8c9e645405b241887e1308b8a25c8006190898232f890e00280026a484d61cd8016003805a01788c6654994a63a99566438b5a2bb8a9a0cd8be632791523cd405f49b89722608cbe0d289065a896a603d805e65b996265598fa2d68aee2a68f422e588a23dc97b2770842605a8269017cc9e036405b25c898232f981a08c98266028c9e5a94007005800e0028002172890e26189722f7811e00184d66a4864288b829603884c249b842a01798225dd981608c8b5a016816d017c98226186ae03997a263a990e0179889039c90623196a2503892203d82665ec40e325c89860a5811e241981e5ea994e63c996a645806a248826692c93f6365842a35e9891001cbde04780160038906001843288b84820399932603993664a8aaa00b88c63de80e258c8e7e076811a640416b1498455046c5ca27a8982346a2da20c8d2e1c440e700184322f7811e00580e608c82c605a890652f885e52d40e710c801649e40072f7811e005800e00184ba03997765e897aa0b188c603840e712e8bde047801603982320b1811905accf2653411b03e836248240e712e8bde047801600380e20b19822607805a6058aaa00b405b0168f723df8f827708d8a390816605a858a5fe811a142842a2c29dce5ee40e352e8362537400764c9796603993664a84c20168aaa231802e3de8f7e3af8d723628f4e05a817200181da03b405f099866a5014017002800201780e60388015045c4de03e401700583d60f99851039c0160f583e6614805e00583ee0fa83e6003800a00083422428912039980a64699165e4991201a82c6149808a88b811e6438aaa231802e53f8f7e1188d8a0149df202f97d1039c0160fb83ea0f9800a000979264084d688b9911017c0160f984c2645848200583ea0f583e60f4985285c9791005c016002800201780e613098922db8a5d039c05e241887e00580e6624805e0d297fa01a800e625988a2aa88c600b8f7a3df8ebe3629dd609a82c605c40e7017800a00080e313680f9017c01661083fe61f402f2d69e29005c3d2003800a00085ca241801601a802e0179c3a2c2801244680e20ff84025e49bf26458f460398dfe5fa9952362811a2318169039c9066fc85ca2ab8f462d68e023e08b96231990d038cb0a004911a0f49c3a241986a5ef80e63df98662d681166179bf20384117045816f2aa8b95004c342243890a00440e7046806a0d0890e2428d8a3b180e66178116775816a61b911a2b38b6e2a441172318bde61940e72419d71017c02e039805e61840e70ff840664440e35df8416614407714b94f900bc0160f4800a0008342241802e03c80e603883be030816e15383ca118a4a67618ade045993264e992a1308075045c90e26089866a486a9038c0e6002800200b80f20f4811607c97965ea97b213584c276180e25e841f30398116002800200b80f200583d2261897210599021359d866488296645990e1308261045c6425e5841664040e7002800200b80f200583d2003834217284ba0b1811603986362b7a4a605b97ae5ea978e5e4841a20997a612b9c3a047979e5dc97a2153853223194fd039c4ba03c8342039a4a605b97aa33d97b105bc90a244808a87041276568cf6658411703c83d2105841e04582c612e806a18d98de644833606e9c3a04797d2049990d045c116648412704680ae77c884a74a411733d991503cc342243890a2db8ad62a4402f2c2802e105841e64440db248994900bcb0a00b97a6106979100bc00a000808a24289120d080c201481462c2802e5f8841a5f4402f0f4800a0008a62022838224289120d080c201484621358b0a005800e036995e00b992d036c3d20028002298808a0e0890a2448342030805211884d6005800e106991a640802f14c82c648440170058b0a606841a6024017172800a000801600383d200b9776105980900bc34227b89ea2428912260898602283be0308052154854e118a4a634a83126049d862b5981e08c84c259f957e1ef96a9005c3d20d0890e242890601b97f612c8406100981a5dd9c3a2c29bf25ee98160468aba0d78dfe362816a08c80132db9f61) (ReplayFast.packedGroup 6 0x9dccde1e28c7a08c82422fe827626f8cbe0a582b34a685f909dccde1e28c7a08c89de062831a4df4263337878a0458c7a08c89de1e582760628262301a41509dcc7a090a3de89da195098c796337878a0458c7a08c875e204877a277818a30f9b6609881e209acd3654d426334d974508cc24207ce33a1aa4173045878a1d788121de817208c81f21e98d365b59e1e58586e26f141f31e2811608c817207c42333379ea68ce9e6507cc9f680e81f105cc9f6045a03a1d788121de8cde277879605ca33a7a9818a30f937e6f5418b26c8e0505cc1160908c7a1e286a905acc063049735047d9ca73c9e3e30ea2de2b08ace7389c227399cea22884123c2901d045c116204877a1d78cde16e878a0479a1634d931d045c8121de875e33785ba1e2811e6858792318811605a817204494f505cc75e0aa81723048fb23ea945505ccc6204496cd05bc2aa39b9dc6516416b04589be3188cde3309ec232e41170459ef5049e0563834117204877a1d78cde16e878a0479a16045812605a834241b90ba8fe81d66d087226ca416b27788121de875e33785ba045811e1e29a16049816e050c04e00a884e081a279049cc261e28cde2779d5a0c69e424d390fe43e8bc9047c1161e28cde277816a0499d5a7909ef6309811e0c6934e44191022f2411f05a81267bd811e1e681164ac81424409fc64564143309878a7908cde7ae412705a812604786ba0458cde16e875e204877a27a89de381818a24e884e050a13a84d817217981be2b88b167bb4143277893a21386ba1e2875e05c9cf20cf8c0605095c5062c9de337816a0498e06047811616e875e204877a27da08630ea2de2b0818a07ccd36571418b1e2811a1ae81720628032008a03e0f2418b081801a02184460f24173731867a713416b045924e047879a1ae8cde16e878a1d788121de89f6277816a0c2823a0839d5a30f9262731416b1ae875e204877a0c6820e05a953251a81d66d3416b083875e204877a30496ba4e9942a0789b667f18c3d049c11e1ae8cde16e875e204877a049867a731412725e89f61e281260c488121d7811e1ae877a25d878a34982de713412725d9591047d516204877a1e2811656a811e51481d61b9875e049820e6d3412704991824618cde05a816f3099eba790416b34d971d049c8121de811e51486e646091861d7a1965c78c0673c411f27d811b08e831a0c241171e7879646091861e28d36865958d03dc9de03cc9b67df40e73838ade90c40e32779f25036c8127df40bb26d8cc102dc51a14c9c7e91f9ae9023de6e7f040771ad806f233a30101ac4f2016e09a03e402f0d9817a13c40171d98742541401326f9f09003c59a731400b21d885221c400733482aa3cb8731000c006016815600b89c200b800e1728016001806e01680120d38df238e800a000806a20b882264d99268d0805e5f6406b1728016016800601b80127f3834d00bc05a0028002045802e0038016004800a0008342243890a241806a2f88b462d38b3a30d8a9275c8b5675f88c633a995501ac02e1728016001806e01680120d38e023ce800e65980fa1dd806a6568aa62bb8b26329991501ac05a1728016001806e004834e37c8e3a0039966252994201d806a161407765989ea2608d1a243890614285261ff98928858ac22d38c3500bc00e01680121728016001806e0d38e023e0800a000926e1378be237c8e3a0d0802e164806b20c991500bc90e24289062ab802e01a8b962d58cea65b8ac29018c3501ac9062319d72654402f2ab890600b9d7264388321644013016800e002800200480fa01a84de2f8406b016800603e800e61a80125fd806e005800a000815614198560b180e25ef806a01d81463f6a26501ac06a61085527584077615864e10e985206285522098076616405f14c8589004c0060168012003805e5fd80160028002023982a61980fa02d877627a8982346986a0d0890e242890625c8ac230d98522cd8b4e20c8a9258a96221198d0a076985a4fb831a201408f001805a0049866017801603e877602380b733a986d023c90e2418ac230d98522d3883252c405f05589c1004c00600397f6016801600280020048b0a610811661582c6017806b61a852652889ea2608d1a531882e3428e3e616855a5ef405f2ce8011016c0064468bde0028002001911a12c97f61208016016805e6179862241898225c885661b8cb2861405f2db8ad22e8405b001800a000911a120805e2db8342243890a0168ffa196405f24389128bfa0ba171405b10e83ae8bf4007003800a000897e2608972001805a017806a0d8808e12e80da64d80f22c783ae451842602e97da892918a14c8b3650c408f0de806b0038016001805a017800a000806a49b84da2f8406b25f898212084ba0369d86603992e2b580f264a806a0e08b1e0228fea5e58b2e5f6405f016800a00080b6017848203d80d9017c01602d926e0dd800a00084da320805a001890e2418c36017981a6098c9e602405f)) (q (ReplayFast.packedGroup 6 0x7df92e247789de75689b61e686ce01b80da0c09ae9036c9de26d9d5a31889ea7909af60be9dbe263406f3189cde1428cde16e89ea34582fe01b9c4e1529c5e73540d300d881227780d254394f226d80e1034c0da03440e37f19f7d036c9b627780360369fc64ae40d302e803600588121de96fe746970651296c61e3822a09a9baa1fd9a065c640bb02e803634d92fd02ecc7a33780ba79080d27d3a2767e48b727dd40d30348c7a09389f60c49e4226d9dbe45340d320480f502ec8122778d161fc817203c406f2c580d100dc1223188cde33889ea00d83462fd804e07280ba08c89b62c08a9100dc12208c81f204988121de806e038812200d8c623378ce227a80e6083a3fa26b8b1a2a48cc22e08b026e39b1609287ee081801e024847e01a40e73188cde33889de03985de8638c461b886e626b8cc207ec1fa2d3905507eccde79b40e70ce8a9207e8b8203941fb32d9f4a2c286ad07cc8121de806e038812200d8cde2778a6e013802a213820607e4127204877a01b80e2048803633789de04981f229b802a21381fb90c85de807838507cc8121de806e038812200d81263188cde08c81f20ce85de07e8a8909dcac2330423331880ba2b09ef507cc8121de806e038812200d81263188cde33889de02e89b67bda05607e912a31141273188cde33889ea277820e8fe89ae0508b1a3098a923308b026e382fe80c4037318875e27d89f227a89de26f81f204982827dd86828a79d422c08ac27bb803622441273378d1605c85ba3188ce2277a2621a08ac290c884e07e833a04941fb86386ba1b89e6e2d3911d07cc1f26d681fa73f860a73741fb3378ce227a89be73786021759c2e733833a2b785ba2fba2760908b162a441f3337a33a7339cde17685d273f9c2e9099b15048c06e1d788121de8cde04881f28ce9cce73785da1749cfe8b79c2d07ccd3607c9236048806e1d788121de8cde277818a6d681e20ad41f30488d3601b875e204877a33789de07c823273f811e30f41f304888121de875e01b8d3609a81fa0938c7a33781f109add1a73742333378ce22778bfa3048cea73e8232784a29226a8f168fe884e098deb684942330838612686948d07eda0630f9cfe304861209a937d048cd3601b875e204826208c8cea04881fa6819562579826b6de948d07ecbfa1de8cde1fc85ba74692327319cea2b585f26d3820e027887a8a441230388d3648d823233a82623448d1601b875e204877a3378ce227a89ba07e826a73a812273b426b0988cde277818a0ad41238ce82860a092326728b060ce809e90b9f1a2b5a33e3399c7e6a68a9212083d20488b164249c4d07ec9ba2fe89de1b8860a176811646691965d196167ba81fa8a4a2ca828826908cccde08c8c3a2b08ace09acd162f84233204877a1d78231098c75e204877a2458c1230f823373c883272c41177ef82163c040e3204877a04580e227da03a1d789de34d9f262049d1a6f140e334d88121de806e0458232098875e03893da7a7820e09d426334d9b7a09891fa0389e9e5234263038946d08cc11609a811634d949e7a7955e5539556011956105cdf4e89d9b89045c9de756406f045806e7a7411727d811601ba03a05c875e204877a277820e08c82627568c3d08cc23209d93d61e5946909dc1d66c342631d78c126d981e207793a61e5939501bc11631e878a01b824e8f782621aa8bf6013a195098c78a0458c7a01b824e33781f233789de04781161d788121de8c3e09d8bc209882b909dc78a8c042633018c1290587925bb411f26a8e0501de30209389f60c48c7a8ad820d01bc11601b881228d875e1de811e26a8c3e01d82b9047c81205c89de7df4077301937e1e5a41501bc172045878a1d78812277806e2458c12047826201d80f1098c17220483261d7806e3048bf6072811631e8916047878a74b89b64539dbe8c0411f204877a30f82b901bc2622fd878a045811e0d18cde8ce804e072827674b8c7a01b427731e878a3378ce208c9e128969d5e2b68a922c3a301098c11e05c81161e28812277807608c89aa7df423354c8796526407727d824e01d8311047c172204877a33782621e98796047878a3378ce22778276075907641e946a50a89aa08c9e1109dc75e0ac426333782760b18262047e33a047426320481721d7877a09886e66d3411f05c811631e878a1d78cde277820e8fe89aa04792b2865411f08388121de86aa092820684d80862fe811e1b886ea1b993f90b1c78a27d811609383121d788121de8cde01da33a0acc8226cb407731e807509dc17207381d6098878a27d8116093831231e8cde01bc06e8c242631e28cde33889de41393ca4f590521e489aa78493be08cce063099c0684941730458c7a1e2875e204877a33789de05c823209882760ac818a30f9b660b1831a34d95e50b1c1e20c68d3652742bb73c881a72c42b3337878a0458c7a08c82428f788121de8ce227a89be89da30a79982962c58a920ac8c265c342b30ac8cbd) (ReplayFast.packedGroup 6 0x36f8dc606d8db203d818a072959a06995a1072e0424b8418b4f0a04250d40f703d91ce050de9a47840f77ef8dc636c80f6492859a069849656140f744b87464c740371e08036050802b27780da00a80b633789aa047a13a06280f60ae82b28eca37500ac04e00a884e0af418b2778cde0368c3a84d893a0088879050c03602d878233780ba16e80da09a807633289de318a41a0a0814226b818a023804a0ce8342419a1362fe90f61d582aa285823288c8dda3708fba0b58cfa0558b8a13e418b90687560aa8cde062807e06fe41a07587466de878a1ed9e424559eb9062e41a3188cde3309e6e2d3818a43e407f0729fc100dc0b61e08cde02e85ba036807609a87560aa8a1600d8cca0838112906803a07c807e09d93d64f193be07281e216687aa0a79b463a28d1606f42771d582aa0758eb2092d5b23048fa901fe41a1d5807e07587466de87b609d96cd01fe41a1d582aa072807e1eba0f901fc4823378cb63118a962e78ada2b78be23459e9a51681e26cc9b6e6da9b22101807e7f841fb1019fe1072ccde3329e6e07e905e41b86be16681c907ce41a00e82aa33781f208c824a41994365089e6e094ccb608b8cde3118b9e2f88ba651088f250f424b906823200e8cde0aa8cca88c9a2237691723708e8e79b82d61cc81561128cb68dc8c4508cc7ae1ed96bd07cc03a0aa8cde43d959e4f0816b79b8cb62fe8fa9044cc3e044816a566959e4f095a21b78c020769b5505ac756477816a5bf971a1eb9a2105ac7560aa9f360ad41131d58cde16e8c3e04485ee0d281f205a82323018de641c945a0788e661bc8ca68b29b7505ac7560aa81d644b87465cd816a3ea4233517948e16681e23049b4907ccc3e4df81f24f693d618793c507cc1d66d29b561bda11d044c33a17b811102ec0b61f686a202e4113419917a43d914245c40bb02da4022eea39600e87da31e8cde2779eba044897a094812202e8e0630f81f202da4023379eba1f6883e8b287822e783668d58ae502ec0b69008cde00e9eba31e811225e812209280da277820e02e8206039a2de021844602da402337a39631e81120948bba1f681f30f1a309044c03a02d87da31e8cde6ee8c7a02d87da337a30a9009eba2eea396036803200883c6044883e80f83661e041cb1ea839219f418b4389b8643c40db277a48a02dc2ca06280da09a80362779f5a49490127a6930a89d80b66e28d1679940db00d81ca03696fa459916a50e818a318807609a87560aa89de26d92c25c2828233789de7df9eba08f40db062877a01d826a1d582aa00d8cde33880da0758f8a3718f0e7b481f208c90420b18a920cea3fa6d09b4e1749b1d0b1c9b62cd423308c818907cc3461658bf6045804e07c40db01d826a1d582aa00d80da51f8fb251c40db681803641f908206289de0369d59072c18a01d826a00d82ca47a82aa07586c23e28dc63979ef62fe8e69036ccde33889de26b8c620728a9227a80da0b19f710b2c0364ba42c70bf9e410aec01e80142b38b7a335062c77a01d826a0aa8a1600d8cca06292ea4d193524d0934a47a899e28788b61bd8f8a7d0895e36f418b4ba89de26e9f5a49487560aa8a163328a267a6818a4c2934a8e588b64b181b21ed81965f58f260bc418b33789ea277974a5ca8fb231e82425d39136062a33a1ab426b09a80364c9426b277a48a479826a00e9ef24b980764939b7a40181f10a0c9ae0724277304969909ac0764b9826a4ce912e7bc924d09ac31647940f733889de1f88bc203d41f31e2a195072c0e63098cb106fcfb631241138e5a2ca0f1407701d8112277a48a472411300d922102dcc6233785ba5c380da6e2407700d811201d80b61de952a1d290c64308c620968cde33889b6330953e81594b204386ee6eb411302d8076318825a33789de487874a04485ba06f87e675689b620e9b9e330800e42e9e6d003c6c200341bf01d9e4201d817331889b6764411301d87da1a88cde840a19608c929231140b701d89b642d90b23188cde6e5407748580767bc80b630f825a0839236044812652641131bd822274e82b502dd23648189de337811e07386f62699f5e36a81b64879e9a8bb92128e5921901dc25a00d8cde277877a551952a26986f61d280b604781ce8ce817231e807652582ae06f9f521ed811253e41bf1e29f5105cc00e54640b7096820e02d81de55040771fc8cde277807604741271bd81de3029b55048c2767c240f784980f33c58be2039cac62b08939038c1b683040db27d89de26b8b1a3308afe2dd40d30aa8a123cf8dbe77140bb29889ea277a13600c81be7fb40b730f877a3b59b6501bc022042403700d80b601b8d3600e92ba3ff92fe2f09b8902dc03602e80b6142806e00588121de89ea2778d3626e9f260c687fa4bf850a06c9af6142a4268cc9ca21489c5501bcd3601b40b71e4879a5bd406f02e803600588121de8ce2034850a01b96fe746879a7378d1673b80b6724406f03480ba00d8016204877a27789b6))) (q (q (ReplayFast.packedGroup 6 0x21c40bb076808d005c21e204831a02e877a00584a502ec23a0c69f5a278830604680c626f80ba2cda04a02f9c7a880a01e19184a6115841e156a3190ebd3221e692dd087c066087838b34c9201087c0660878d3228d83ae0e2421f0198d321d983ba2fea01e087838b0e297410eedebe3ea82aa5c8408f02382cd0ebd36a5b29289087d32208793690e8c73e3aaa26d0e2d63a7e69759035c0d61ab433715384350b4c7ea1aa86b216b83ba75540d72638b16035422779d9dfd087c22a1b39d9505bcc6a09083ad05ac00e7e24067019816a0e2816e4ce82aa8e592664dd92da33484624e0416b05b931e05a821e05b92664ce82a27498cd237682f24e0421f05b937505ac06605b831a08e933a0aa8cd27d693824dd89e24d988b60bc9c160c1412f2988b4687441174c7878e4ce40b74b6857e4a1406705b91fe131816e245806605a849e0b48dbe37181b63c38ff202d83a24e240b701984c620480b68e64067131816e8e5806628288fe1d982d236f81b60e895c657782aa3348a1e3ca88b6575406705b84c68e59f8a1fc824e4ce8cca17281da31e8662019881e1aa859604540671d981da2668a0a23f92da4ce82aa7e7892a6ea9f961e48faa36f884a258821e08980660458bfe3a28f2a0cd85a61cc812e7d943a37fa83a25b542d30768a0a7e782d20a895c5131c4c605b91fd131c16e4c781da266822a1b39f166ea8dae5cf973a2cc9dfd12dca0a7c79e8240644b331e87f289a42573498d22262a49505bc16e09544ab02085e205e416f204891640b84aa02da05a2ec8c6205ba3c912ac03a3188fbe1a08042009833a0d084a905bc6827dd89be0909f4e01c816d08dc03208d9fed129c4a66f144af13da36e13f431713d831512ac17a2f784930628501095c25620480b605cc172816425726d8c6220484920b89f7e2778d1e1e284aa095a105124c49212ac03a26d9ef67f09fb62fe8b22425908e44e9085124c4ae12484a912bc03a26d8c6220481a27bd9fb612a8bfa0cc9fc63fc8faa3c682aa3ab912245686ca46044ab00e89b631881a27ed910a43896ca44344a720c9bb1127c81202d9f89005c8121d68015126c9e20c144970a88a0a0b4903279e449326d8c6209387f24a3a3de865448722d8196824896623b44630bb82f2376445f1fd845b7d689e204644571d880f9114cd623b6441f2d38362874440785084f50fecbd666143ef0069db10fac16203e43df0039e510f3c2aa8fd43cb32d8c5e31143bf1b6868900ac02a8aa430f911a059091c246067830d05bd70e05b43b7007847d0a7ce8a0a743b31ea93610ebd70e1aa43a308887a6827439f1f4a0ad0e6ccd2357439326d9fb50e2c31a7f49f590d4c36e0d443871a6869e44d436f36982c10dae13e80a435384f90d68bda3f10d3ca728de80d90ccc33242f876646443331d08756430401700583310d2c6e686343335c08756542432f1668f010cadca66a084a271b431703e830b4be830a0c5848a12f9bfd0c5dc121299bed0c2d2fa83984ca8b142df0b780f90c0c3020c29a7612f9aa10c2c4d212e9c990c0dc926a684c273a41ef0888ff23c1883e06d81ed0beca023dd420b009804a08283a90bcca1e8e242df45282de0bc848e45842f30b79c8a12e9a6d0b7c4be130849269742d738886ad062c48606242cb11c846e29989cd0b1d0aa24e42bf1ef9a21062c18a0af84ce47042bf68b849e694429300f802205d42530949a7d09dc2422d0426b0ab9fca81042632b7a0bd094dac212d9a3d092ca6280042330a4823685641f3318800e34741cb1dd8ee9071e48218341bf0a6a161062c4867049c761269a8905bd1361ab416b05a875a1ce953505ad50e1cf9705044d58e56d878e57140f708381c619440db8a49d9e78440bb0c6a271023dd4a77f407f05181ad01ecaa61049d1501dcc327ba40373378ce22f2a12500accde3388261003c0b67bc80b6036807609a8cde02e803600aa41a00e80f626b800e01fa11601e90f6023407b1d582aa2858cca27782328278fae37681ce3708e8e3ee9eea0b587322fe81561128cfa2e284aa01e407f00e8cde419808d003c02a03d89ae02da41a00e80ba036807609a87560aa807e277802a31880b603d828200e803633780ba16e807609a875606f800e26b803a33790fa02340f702d802a906803633780ba16e80da01d826a1d582aa08380f604481d66d0859a0929b7a3e287b637196ce3c39ed1044c75604493d64f181e2445411390687560aa8a167a6945a509816e7eb87b636f895673d40f700a80ba03680b609a807603da41a00e8cde4199e6e4f0823250894360aa818a3768e8e3e4825250040f702d802a906803a00d80ba01d826a1d582aa2858cde33280f608c9a223eb9fa245c96c23769e6e3708e8e0b587323e4815611294e613f8b9e311a4b503dc03a0aa8cde43d816a567402b02e80da09a807600a820e044402b00d8cde02e85ba036807609a89de047802a07382ba0ac81827efa45a) (ReplayFast.packedGroup 6 0x1ab89b632e8bfa3308b2222b8a3604380d687d83ee000828e6e0845351c947644e9479000d76e00097890eccf060be439f2fe91390b5c9a2114a3d50a2c38a13b859202f8646807a201094c1620b541fb0588b9223589c506fce960ec418712b818611687364dd939228481be0ad9e9e8ab831e47f92660a881fa03e85fe4e041fb1cd87764ce86c64bf41bf061939233388fe288845a4dd8a1212b936626481fa47fa48a278938222d88860a28d022ea92da06f92660e782a24c7822e8d241fb4dd93662178cce2458a12005873609681da07d8f0e3f085ee30f917e094820e33e9b722e3887e75c88766ce9b266dd805607e45ef1cd87764ce80fa0aa85ed182c2aa17c46071078ede751418712b845a1cd8d2e4de81860ad9e9e8ab831e480938649a82a244b93021dd80fa17fcb9244941871168d2e285937a300936a418885e3c48ee64e188b644ea37e06188c9049c20e30f812517cc85e17bc1da07d9d4a27145671079349116c56648d42534dd91fe4bf917e0ad8a023339e9108ecfd20948f1635441c7116838a08e87de0719ddd0a1c2863f345e70aa841d176d2465ae9249175df0a22b8bfa5a682b5174c1da0b38dc63c39f39173ccd61cc45c75ca86d658745c3468801643345bf4c9801648745bb494801648145b34d0801648945af54493ba0838125168c2220a88a0a0769ee27c7459f16c86a9164c31a26ea049162ca6229d8ba10eac3aa7b3458726b8c1a32c458367d9aaa2489ab915fc5267768165139d2c60059211108da4e6a683f265f44132e484e5103c0ca01f440b1029c3266a8422708440b104840a10399d9104dce610499c915ce446348455726a835112bc55634d85fd0ede2f60ed84ad15bcc1a2c6453714d9221159cd2e48e44731208471158c1de6c345574d58d2e4d4410302281010e2c31a0e2454b20c9275151d27e47d80ea4d742df13f82dd150c6da6ba453f38789c914dcd3248e40ff03f9bd114cc52686e405f78e805d14bd22a0f6c3da489452b484922e2ea92390e2c23a0e24523476819647d451f49492c60659349145e10a4ed451348b8196484450f2179255140c64218fa3f113dd47e300948113bc9ba08e9fa513ac01649444e70589ab1138cd2e49944df1208781136c01605893450b5cb922364113241811105bc24231aa07605b970e0b59f91135c1e277f44cf1b795990a3d27603a9341091c7ea08e9eaa0a3824510fc36210f44cb0d980f9131c00e8e644a785a9aad126cbda346445782885050f3ca0a0ad406707680650ebcb9e0dd9a550e2c49a7d6424708e87ea09142ef6ed900909fc9aa286a12a05e82ba3b042570209029089c09a05e412331a812101ec06201e41f7282901907ac52238f41371da8fb104acc824dc411728689aa14184f604ea3b1044c1368ec40b778390a5005cd360f382267a780b60c687664ce8a1a0bb8112087825a26a80164c7903a49993764d99382285838a7a68cd22899d2622188b68a981ce09a8dda3788f263b3a25a8f88efe253890221680567fe88aa07a812a36540371fd803502dc2261d98a1a26a82ee20485fe681931e40d903e4ce811647f93764e093662858cd20aa86ce268956e4bf836e06792da09581ce8f88fce00680b620d8ea63a2827e3cf81f61cc40b73cc80b5095da0e7b9419f1fd8bc284c819e09543a318a862e78442ef0bba39608985fd0bbc0160ad82264b682ee34c83a10c4c24e0c443a3089824e4e4831331e87f27e2823e27da2b60c442ef089937608992664d993820a8888606582ee22da2cd08dcb9a7c8a35107dc8b6221853e23a419f08081f6067403700d8bc5089c01608989b611582b624182d231d83a231a824244d86ae2cd823676243a334c83a213182d226d81b2204849e20283ae12944c70b484624c893027a6933d129d3224c092de4e186ba0659aed125e05e2d38c763098c1a00e8a1a0b49e9e26da19e2a1849689643a300e82d231d8c1a30983a1127c00e78043a30e88fee318800e83644972ef82862f884460c190a9118c00e90444572049a060ad438b1d983890e8cd3249a438b2859e610b4cc2e7d283a1089c016089831a7a782b5089c3ce0898a16115838a28d88ae34c933e4b792024a293021e486fa15f82d1115ca1a4ac89b63189e5a0a0800e7da9b06306a0d9089c3ce11592b2286890626d838a31a824e1fa82260a0913603686b63069e2617080228f8438b0e28d3228587664cf93224da82aa1b3822a2689d224c08c2e784a01e07391324a2422731a824e1faa3de30b82260809e11115cc621fd9e5607c43cf00582b50e8cc2e07f894678c93e632d42d307583a1089c24e31a82d1085d36208583cd019ca0a0894017005806617f441f287a071087c2a20aa95c5037c8e2343401734c821e019801626f876649a841e09080122fe9f922c8933e12581ce0a580de4de936a28288b1107d33e0a88cd24c89d26376937a0bc93850eecbde28a43073198c5e3e7411b8209f6e)) (q (ReplayFast.packedGroup 6 0x26d8cce1cd806601191f64bd933205b81e21ef93160489dfd011c2a223f8a12011841e4b98f0613541230a78f05037c24e03482a20299e9e0ad873602e80c623f8a124bb81e23048cce4d7841e36f8f063ed81c60b640d3002824e02e80a64959e9e0ad88fe0318a1228892460789dfe3c1925e22d827249340a7093873602e80c6061800226d832220e80de03482a207591de3f881360ad82ee09f80a6479812205041d7093873602e8cce03480de000883a0c880c6284818626d80660ad92b20bb827e02981f607581228938fae64182665e64123286890626d8b367c28c6a04886a20b98c1a33085562f78a928c284fa44d846683c41f74bd86c64cc41d708889a20a88a1228888b6221a34a2758d0637aa105029ca1a0a880fa02d81622e485fe08e87ca1f38d0a4c592d202983a615140d3037800220e832209380ba0318a12288800a06189b649191ce0758cce07d82b60bb925e22d924e034868689b8d0a4928dbe0b9827248f80ea5e641f74739246245885e176820e04682e66d486ee48f40df000832202e824e0318a12002873649591ee4bb86c64ca40bb09380c600087760fa824e03180021dd818632282b623f80de0a8873602e81f62178cce0198a120a9860647d40670a8806507dc2a228480fa058935e333813f2e488d1037c736061800a09380c6000877632282b602e925603782a647340df21781da07d8f123c68ee63748a1207e924102ec0020618c8a0ad811a1dd80c6093800a20489b61cd832220e8182373816202e82a28ee8dbe06d813e037885e17c9abe1ef91e5037d1ee175930d02ed25602e91cd031c24e0028186000935a49682a203192f20379e9e04d82b5037c2a226d832247c89a2684956e1bb93120b99279031c0020618cce0938a16002925a0a8935a2888736322932e0ad82be1ef88fe26491f20c880c64c4936e316822e2218f22359a34a37a8fd6037a4610a9c0020619e9e0ad824e1dd80fa094c8de094424f288800a0618002489922a481824e472a2ae0c880c60ad921a23f899248b8c5a08b9c1a2218f1e2fe83b1093c00a481922a489824e7a782b60a2d22e011921d093c1860029206088922626889b6333824e485921e1ef82ae398a0364868dda37782e63a38db248280ea7a8424f000883a061800a481922a48987361dd8c8a487818248382b604687be0aba0362178dda72d9abe3a3848e17341c733e88c624c400b093800a000831e7a7828a07192010a2c24e00281860a2920109cccd20b3424f00081860c79e9e0ad82a60768736002824e2669d5a2789eae2048c820fe8d3a4c8936a4e193023f7885e2218cae30486c237d8272094807a18843fb000831e0a9824e0029e9e0ad87361dd936a4cf860a4ad42a70029239093c00a000831e0619d5a2789eae5cc955a7a782b61cd96ba5c587765d081825aa82aa42b8faa0938bfa2f78cb5002c002061831e7a782b675689e27ab800a0a983fa0ff8cce28888fe27f81c647d91e24798fca47743ff0fe82a6000831e7a781c647c43fb3338186000831e7a782b675689e27ab82a600283fa26681da28888fe27f83fe77f8f0610b8c5a08a8f1e22192f61a1933110bd31617993050ffd2ee4c386864ca43fb2668a2223f935a4bc93127b48c5a08a8f063c788864db42a706180020c7873600287760a983fa3339d5a2789eae0a29bc247b91f647887c647643fb1cd8186000800a1dd82a60a291f10a9c31e75689e27ab9e9e0ad88fe076899a0a98a220c79d5a7a782b623f89fe210878a0a683fa2179dfe3c48f1a3b98dd207e80f90fed2a24ca83fa4d742a74cb935a4c48c5a08a8a220c79bc24db82a64b343fb22d844e00142cf0aa8f29093c1da0b39a1e3718cea093400b0028a22000831e0619d5a2789eae7a782b623f81c6485922e48692264729ed22218c5a08a89927b240a70fe9981002c0020c79e9e0ff87760ad9bc2489885e03e80a6002a15214a9bd90ffc186000831e75689e27ab954a547952e316828a0ff822a4eb43ff0c79e9e0ad899228888fe6f0955253f82a7221a08a1ee400314d80160009355093cf0e3fc40031de8536061800209382a60b482b60fb84ea33382a200583fe04f8dda0bc93490ffc0164c243ef00593450a9c28a06142771f29a21093c00214d801606191ea32282b60938bfa09bc7363ea82aa16f424f0768c8a17280161cda01e043828e32d9d7209b862a18f80160a381da09385b227492761b59309093c1da28580165ca85c67de99c66698bfe303824d09bd98e66485c621797261b59619093dfaa09b82a60aa8dae16a8dc236e82ce37b84da882400306189b631a8cc232e8c1e18b864219180020909f4e89d9fba09d86ae10b80c236d83c6153877e3e784aa13e4003061853600089b631a8cba190864631a89b632e8bfa3308b2222b801628d824e114947d093c10e0c980160a38016668998a665999e07683fe58840030618c6a26d8cba191862e14d801631a824e1aa87ea) (ReplayFast.packedGroup 6 0x82415f000a2e9056c0022114143000883d04fc55210341373178585040c426040412f317856d04ac0021954127000865d048c002194411f000864d03cde6a08c40e700087b1037c0023d840d3000a2a1032ca1a04740930008372197809213c40c7090a2c1029cc72167408f30a8b4901fdb3672e892273040471eb8269002e1520c340077b881a5000c0460008736002807e7bc80d2001a2ae0f382b623f808e4998a2602992fe30493824d988b60be80de4ce40a70a897123ec9755023c00601f80468ab82b6000800a0039e521cd80a60a880c61a982b630092f64b8808e4bb40c70a886a64bc40a701f8046001a2ae0ad8002002800e7949ef2491924a187924d001c0d2000800a003807e7b19e52001803a0318046002807e0ad80a603480020039ec67949ef21cd926603291fd034c00a00089b612740a70008046002800e01f9ec6794800600e873632080c60039e527bc82b626580a64509b0a47740a73208c3e083812a4738c8207680a61339b55031de9e26a8a1a04482ee0d3883a00a8a6229a80e604782b211182ba0f0a376063407f1de800b001913e0008046005800a9309e5a0318b22170919e46491a646a888621789920aa8cd20bc8ed2229400b01180164d4804600580064a78a16000803a1cd800a0b882a201f89ba03482b67a78a1a14081fe250828601da32e3b08bfa0a59fba009821a262802a8f2878a332a09e3768e8e3ee8cfa81a9325034c04600280160348a164d288fe00588b64c993428258f06418407f0b88a160059a060ad88fe265807e450947a5188c0222d8cd282580e101fc2a20059f3651d400b0118016001929e01f800a13a407f0348046005807e0ad9a0647a8046005934a0118a161cd80f23728646896885a7518eee374957616f40f322d8a1e000804600580060e88c7e2698a1a1409e9e28585ca00e815a05793264049016403930a4d082aa334819e31486de08a88864b1a34a1ea890261399060e597ce0648d3e37b835e8ed88622e39e8901fc0d20118016285873623f8916265807e51e84f65188a1e22d8cd209c80e336f8f063ed892633e88c655d40df09c8f0501fc046300826d002c00a01f40d30fb8045032c5a25a69a2284487c21b096c5001c00613740a70968916049400700080de03280d20ad80e200189b693080a60319f6a2c88322421839e425400701180f200180d20ad88fe03781622e493820a88a122348cd24ce40f303880020329ef203c80a6031832241340f300180ca01180d20ad88fe0009ef2037816228495c608795de334813d038c00601180d20ad88fe0378a12000873607680e20a8969a01989c62fe8dbe7bd973a8f1975d038c0ca03482b60009ef203780e226da4c20319f6a2c8910a0e79111038c006032804603482b60009ef2037873608785f25744007032804603482b623f80de05880021cd80062e48c02236935e0a88a122348cd24ca40070ad80e223f9ef20588a1203c83228f09f822e48c0223695ce56f95ae5658a1e22d844e1ea800503cd3d25a193cd038c16217440df037937640880c5037c0ca01180d20ad88fe000899603780e24cb8cd228991f24db83228f09f824c4935a4b38c5208b888606f40e303280027bc9259034c0ca0009ef2120803a7a789aa2868502060883a0348bc27b1a35a03c8c4e85340df0009ef201187363009f3a076969a3c6a0f657040cb120877d031c00202ec03a0e4408f314822e0bd40470118002003808e05c9235023c046000800e0239ef2794921e48592063799219023c77a011d22a011808e7a782b60a29225029c0ba0004047000803a01189b602940470238002031851248a80461dd832220e81824898a2e28c80ca140920e034c0d2348857203c8ce22e88189034cbd68548189032c8120ad8dce2e4923630090622368f067ec80e23fd40c7000803a02382e22f080c69308c4e91540c70008bc200e808e0b8922a1cd8a2e28c804620487760c8883a7b18c4e00a8cca03c82b63738a022e492363008cfa3f18ef24189225011c04648840bb3189d5a93089de126407f000803a117838a7d685924e380be2779c7a01f81ae178836204b823613e408f023800226d803a029cfe67ed408f01192060009ef2488404734d9235002c00200e84b27e2823e427a3960cf8b12032840e7738cde848836207440031cd80a60618002002804602380ba03180d27a782b6037806626d930248081e205b9dfe4c88f063a2933e893832d037c00a01180a602380ba03180d27a782b623f83ce56981e277f8f065728cd20aa841e57840d37a782b626495da6c29715031c0021dd818602e808e7a782b602980460028736031926a01992b60949201023c0a6011800a061800226d832202e808e49a92024c082a22689a1255b86ee4c882e64a2408f02e80020c880a6011818620487361dd8c8a37382b642b80c602381da48040c7011937902ec0464da40a748e804709380ba031800206180a67a782b603480de)))) (q (q (q (ReplayFast.packedGroup 6 0x12f9ac66b4892267e407f01f84d242240e7486859a48740d3770853d032d0da16084c26d89d022489d0d00ec03a07d40c700e824500dc03a00d40a300e9e7100ac03a00a409300e9b89023c03a910408700e8fbd019c03a7ed405300e8051013c54e0f1404b008804e03e404300e8b363e74027009804a0218206000833a0d1804201980a2005834a411408702880160248042019808e0c690a202190ba7a690bd028c0424044093010901234c8091023de9e000833a01280260d1821202385dd024c04246c8016437405b0d0833a8c78059023ca8e29c8c45010c00200880fa0d0833a009804205da099021cc7a0314067459801642c404f68ea2460c2404778382c500fc8e62ea896a23c40337248ca672a402f84fa12a1414023011800200b89aa28680220d8a2ae00f81162f78369008c0460088a3600ba2ae0118002008a0de0f7824a286890606980ca03682ba8c5a07e0708e7100bc022000804600b8362056883e28d832283780328c481ae034a17e11f87d500cc12604880f61a586921a38086110402f0ad80220008046056815e20f8a360c8831e1e2802e08b821e4c081e208c402f0838c3e04a812e1458d2e30481de83f9535008c046028836200b8032008820200fc36200081162f7a2e5008ca1a26a8362062a25a01d80227978186899403326a80020c8806500bc0460288362000a28e20f83220c7816e00b803285ea17e00f880e802836210d854e744817100fc0023ba80f100cc9b6072808e8a3831e0c8800220f8362047818a16d803e008804e2a48032203846605e817100cc02200c80023ba81063cc402f011800220f878a028a28e0c783220ad810e3ba802e07380922fe80e607e81ee3fc8f1a3749fbe09440e728185167c482360829e863c181b688c949e1b79491024c36203d8092021833500bc36206280d2039803e008a35e00b410f0118362063a28e0c8a1d2039a17a03ce00a3cc40a30008046211883e0c8831e02881564ac80f2203810e06840f303c8045055c0a226d804600088460c7883e055880e2d381a206f8a6e043415701180a203ccc6206840a30118002211831e0c880f20558906286827e03282ba07080a28a4a31681f8e71032c002032a25a29a8da608ea19d055c002211831e20f80f21e283220ad8c3e055821a04b4157000815503cc04600380f228681da07480ca8968d1a29a8bda86741db286890600380023ba8046211831e0c882ba07089fa06980da8c588b903cc00220f878a211831e0c882b607680f2086d1de0789245076c22e03c41cb2cfa40d06fc3ca330415730f82b608b812a1458d2e5ae952504bc12a34b950d04ac5ae55941130009295043cc5e2d38a860c1a4422f8836615a843903cc1be486406707f80f1011c15a01183220c78066474923e000883e1e2a1060788dda0ad8dc23a381820e69271019d20a011c002011815e04382b620f878a056831e088806607681e2086a1022fe8ff23c68dd27ef924d043c00220f890626a8a1a0d4838608e83e1019c046056822205780020c881fa043811247991f247b8756019411326d8c6a330800208f8a1a22b812e44a827e14140670ad811a2179ca673884166754047056831e000822220f878a0118066000883e056831e072880e0c889aa286835204381162e78b9a2f780da2fa83f6044a1e9011c00220f815a0c781ca1e2832208891ce07e91e226d8b3600082a27f68dda3a38dc23f892024798cce7e387567ef95763c091de01181ce055859604a83aa1128b9a0b741cb000883e1e2815a0c78322088824e07280670ad800201941cb072800224189aa8cc810e060823a0fd424f072815a000883e2a0831e0c88222072803a000823e09a89b67bd9fc22fe9e722c8824e0ad426b00091e247391e647f85221d58541078c1ee33b9a21019c26e4c4930e49281e201941cb07281c5088c15a09a82720c8831e09e800220f878a8408bfa472920648e922a489921e0888cce03a89a20aba0363768dde3a38b3236c82fa7a882b622b921509ec15a0c7832209c827904bc9b62cd92b204b8f9d09ed1ca481923a48692267c486d603a89a209e8daa06da0364874273057826a31889b63309ef6056831e0c880023ba9b9e08f9e6e2f79fb629f83b6695426b116815e0008eea056831e09a426f08a86d684384b6143925909ad21e481921a48492360ab8c520ef41a7299836606942535718d2e572424f47b91f644e91f1092c0026ef423f010802605ea31d08ecbde045423754d8d2e54e41bf48192364878de648540a302881bd08ccd2e568421f087822f0ad820e823421f5138d2e512421b1389269082c99a24b41fb4808d2e47f406f7899d8a01b829507dc50613f8376791406f00c806d078ccee07b41d71018505063ca7a092818d074c97631b8e05071c00e7b141bf369845506bc00229983ad069cb9e695419f2858271064c9b20a1418f000a189062c00285641878c99ff5060ca1a1554173000a31905bc002) (ReplayFast.packedGroup 6 0x1ccd24888a160aa804200182b623f8c023fc8f061599345001c0421b7822a2698662334922228582aa404890628689aa6819e9e001956e07392ea784a25a01d885a01280364b1802a1ea934692181864d0836e8cb934a0bf82160ee801a0b5a12e06b8059019c9b24c98cd24888a1601a9e9e0c692528108de637692ea3ee81fe8348bfa33e8b8a075405b035804216c801603a9209015dc5a7229afa67b9d05012c02e4d5402700b93560059239004c01e00980120008049009c0023ba40130008eea00980228518c6e0028002056832220f82de041818e0168bf20044027008a1467bca35a06c800a00c811e0078022000997200899ea67984be678401385f80dd002c0020158462002802601581960198c6226d800241a82b6004816a40b9f6a010820e91981de6d09b5e039801601c4013015846207c80661fe801206580020109a060c9820e15882b5019c06601b876a065406f01980ba1db80220cc406b1d585bd019d21e1d087520089221002c022007800a85182dd015c02626d800201580867f0833a0d08bde0c5405705b8065009cc62286828279580da00980a1010c06e47a8016472403f4d4801648d402f0118d324888d32011802e0aa932500bc04634c803e47a806a4d0934a4d18a0e333805600b84e61f18baa4c28f3e22b8dbe3e2819500bd34a4d181da40489b600b8136010808e04584ca060402f28689b60008b4e2f7818200b81d100fcd32011806a4d0934a7a78a1a333934601580027d682d206485ba06582a21da81da00f92c61259276060840a2f7811500fc7ce00f406b0ad88fe34c80464d18a224d2934201c88b6264922201a819e4c9406b28390e5015c04633f84ad011c02201f806a015800200c801e8519972011407f044806f00891ca1db8002007a1463ae82ea47c406b01a831e056406b01a80020088196007a14601b8c8a0ad811a01f922a2e483da7409ac612e9cb901fc0221db82a23ea82762fe8cea840a1566ac406b008801e01a800201b831e211406f85192060278412496406b00085ca008817a007a14600085ca008883e28a83021e280b61b082b64099219015c03248d40471cb9375007c01e03d815a049800201a8022050878a0c783223ae8da606982b601181620789259011c06a3698046069852d011c32a12384ba720401f008814e0078b6a391401f000815a007812603d80220528a2e28c8da601180561db852d015c32a1229a65007c12603d802200783d205288126979a7a6ad851a00c8bde0158da66aa8aa275b8f3a390858d015da6a01f9aad007c12603d814a008806e053810e06f81ca0008056007801a887850a15d857a0a681a9015c02203c801a0f1817602c8056692848a693405700880f201584220fc80c902cc1726a34057015802214e94a21db9a7a67d997e059826602ca222385417769c9a5e694997669183f2149876e52841731229ab5053cad6052c0f6049800201a40f7008815a0c88b6e3918ace2b4a2922b5800203da17e0714127851802103dc12617e8195027c76e481406f2b5809e043405b2418a1a05c403305680228518c82000805a01b8bde00c40f36969a761229a9901bcc8201680228518bde01b8ad62b38c9501bcc82016806e008403300c80f612e84a203c8ca6718403300c84a6123a16672140f703d9a761229a5903dc176329807f1229a85016c00220f802285182de0168be22de855e11c405b0c7802285180020b7814e28a883e0c88da62b281a60ad81ee1f88a2e01680f6052a17e01f8c362fa9f0d016c00228a81a60b7805a11a8b7e8c4807e85e809e070a3e601441ef0c88022851800228a8da606982b60b781ee8c4807e85f810507bc47200841773299a6905cc17205d9df604141c72db80f505ecc6a0088a3626da1028518cc205e83b9065c1ee00092ea00881964919d364bc921685182b605892ee2178b921db9ab28e99aa9065c1ee4ba800206581c683792e1071c1ee4ba8196071930248592f20a880221f28112477a1063758959065d2f207b92ea0089216851876e05892ba0b880024bd81b206599e507bc016485416f05b802503dc0f600841170008115076c76e17f411f4e0926606592d9024c1fe0248a1a26e836e064a32e0479fba4a041d728680028968ec28cb8da668e802d03ecc025a6a27e56e40d70a391e9024cc2283440730ad9342217934501bcb6e391401331e8242009a42626f80928e59fc22ec801201c806e03540471208045010c04203e402f00b80f9074c1d603e402300880f9072c482162400b120800906fc48288a41b71209e4902dc48202d41af10f80f9045c11603e41a712090a5068c482098418f12082c9062c4820a4417f120895105ec4820df4177120a44505cc48211d415f120817d055c48288b412f120a02504ac48280841231209d75043c4820e04107120846d03dc48211e403b00e80f9011c2c201140cb03284ba122997503cda861289c71032d97a12899b901fc0ca01f84ba)) (q (ReplayFast.packedGroup 5 0x73a854a000802a6779cae00e801a2e980722f8842a15f9c5900ac0020069cae00e804e72282de146802a04c805a7168af600d84327419cea0899d022a88042034837a38d8f5e06581e61ba8b2500dc03600ac002013801a022802a0149c5900ac0026be9cae7228b6200e801a0e38af69138f523828e1a0558e4a3ce9d0673a8152743812a00a81226d885ca734866a06e85a62908ca6015404f000805a0139c59016c01a0228053109a2e1013c0020109cae00e8af60138eca6be404f00080420139dc238d9cae1499cea00e805276b9cf9014c00203f404f0009cae2bd9cea00e819a8719cfa03f9af9010c01a05590ed00ec00273a8002006803a0259cae0f484160f999de8b89c5900ec00272b83d2006833a0b780426779cea10683e67419c5a4a6815603081028848b0a013a1fe09080a600e40430009cae000807500dc01a02f808a042401b0009c36006803601099de02f8a2a0f485f5010c0021009cad00dc0020069c3672b831628a805a7168af6017855a73e8036677817e8529d020d58dee770819a73a4037000805a716801a00d8a2a72b9c3601881660148e0a01081b637c9d026d8a4aa2ae9d0e0d685ca17a9cd20629d89017c0020169c5a0068a2a017a146014405f000a48e677405b000801a04f8315014c00228a9cae70d81667818051010c09a04b401b0009afa72b801a6779c36100806202b80660c5813a010825a03b8d6e37c805201b9d0273a8aba0d6860201740430009afa00699de70d80660c5813a010805a73a8002099805f06d9b61016c00272b84020178053000807a0d59d0667f9d01006c00272b806670d801a02a80c271683d614c8e0a37c80520d59d026f499fe92182567419d0e6d8805a860405300080820578315006c00201980820c5813a6be9cae0068ba60148be200085f609783d27169cea062883207a40771059ce901cc00272b883273a402f0008012008a1466ac807200b923901cc02200b90ad005c016001935203e804101bc09a05740670008a29016c6161869c3500dc14604c849100ac00206882dd006c33a0d08315001c04a4c980060ad800a4d48996488806a006400700b935600183124c2400700280064d4400f4c99222001930a00a80364948c820aa800e0249e9d003d34612b800e1318c7a4b184864d2403732090120c680c603384ad00ad22201a802a4c940074c98002488806a001806600ac2b6265801b30082b623f8cd228582aa4d1934a10780e1) (ReplayFast.packedGroup 2 0x60028012000804648e4003001800a008876e007801200080222e480464de400b009800a00f400734d80323208006488800e01a9a0600582b5000c0020069d0a00b80720128bc2000800606c851e6be401b000802e72b803a))) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  intro h8 h16 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u103 := (R u120 (R u112 (R u104 (zu 39 1 [38,47,55] (by decide)) 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 (zu 39 1 [37,47,55] (by decide)) 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 (zu 39 1 [35,47,55] (by decide)) 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 (zu 39 1 [47,55,7] (by decide)) 104) 112) 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25714 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1001,(zp true [11,21,25] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R Z1621 u93 93),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u62 Z2958 62),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z188 u72 72),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1146,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u64 Z3216 64),(zp false [29,33,53] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z505,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z505,Z505⟩,⟨Z1321,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1321,Z1321⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z758,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u72 72),Z758,Z758⟩,⟨Z1434,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1434,Z1434⟩,⟨bk113.2.1.2.2.1,(zp false [6,30,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [11,25,38] [] 0 0 (by decide)) u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp false [17,18] [40] 1 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2996,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2996,Z2996⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [21,38] [16] 1 0 (by decide)) u103 103),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1165,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z2204,(zp false [30,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,(m.conC 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1351,(zp true [21,22,26] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 23 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72) u100 100),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u62 Z1523 62),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u93 93) u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u120 Z2665 120),(zp false [9,24,29] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1095,(zp true [11,31,59] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R Z1782 u102 102),(zp false [18,29] [40] 1 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z3052,(zp false [20,29,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1222 u8 8),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨Z592,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z592,Z592⟩,⟨Z1382,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1382,Z1382⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨Z932,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z932,Z932⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(zp false [3,18] [40] 1 0 (by decide)),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1111,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1961,(zp false [20,57] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [41,59] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1305 u93 93),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u93 93) u102 102),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z676,(R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),Z676,Z676⟩,⟨Z1416,(zp true [22,25,41] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨Z984,(zp true [11,14,25] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1589,(zp false [6,18] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨(R u120 Z2822 120),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(zb 61 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1005,(R (zp true [11,21,38] [] 0 0 (by decide)) u103 103),Z1005,Z1005⟩,⟨Z1625,(zp false [9,30] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨(R u62 Z2965 62),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (zp true [14,38] [16] 1 0 (by decide)) u103 103),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1150,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1325,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1325,Z1325⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1439,(R (zp true [25,37,59] [] 0 0 (by decide)) u102 102),Z1439,Z1439⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [11,14] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z244,(zp true [21,59] [32] 0 0 (by decide)),Z244,Z244⟩,⟨Z1186,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102) u103 103),Z1186,Z1186⟩,⟨bk43.2.1.1.1.1,(zp false [33,54] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.conC 3 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1355 u92 92),(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 24 3 (by decide))⟩,⟨⟨Z905,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),Z905,Z905⟩,⟨(R u62 Z1528 62),(zp true [31,41,59] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2678 u100 100),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R Z2678 u100 100),(R Z2678 u100 100)⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1099,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨(R (R Z1833 u100 100) u103 103),(zp false [18,53] [40] 1 0 (by decide)),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨Z3061,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z3061,Z3061⟩⟩,⟨⟨Z319,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),Z319,Z319⟩,⟨(R (R Z1227 u8 8) u56 56),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1398,(R (R (zp true [21,35,38] [] 0 0 (by decide)) u100 100) u103 103),Z1398,Z1398⟩,⟨(R u113 Z2521 113),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 28 4 (by decide))⟩,⟨⟨Z941,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨Z1574,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1574,Z1574⟩,⟨(R u62 Z2754 62),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1115,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨(R Z1967 u40 40),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [24,29,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z463,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Z463,Z463⟩,⟨Z1309,(R (zp true [14,35,59] [] 0 0 (by decide)) u100 100),Z1309,Z1309⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1420,(zp true [22,26,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk113.1.2.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z989,(R (zp true [11,14,38] [] 0 0 (by decide)) u103 103),Z989,Z989⟩,⟨Z1603,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1603,Z1603⟩,⟨(R u120 Z2867 120),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72) u102 102),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1009,(zp true [11,22,25] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u64 Z1634 64),(zp false [9,54] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2982,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2982,Z2982⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1154,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z2175,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2175,Z2175⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u128 128)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1333,(zp true [19,31,41] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u112 Z822 112),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1477,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1477,Z1477⟩,⟨Z2628,(zp false [9,17,30] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1071,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1071,Z1071⟩,⟨Z1743,(zp false [17,51] [40] 1 0 (by decide)),Z1743,Z1743⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z267,(zp true [22,41] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1190,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨bk43.2.1.1.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z573,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z573,Z573⟩,⟨Z1360,(R (zp true [21,26,35] [] 0 0 (by decide)) u100 100),Z1360,Z1360⟩,⟨bk113.1.1.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨Z920,(R (R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72) u100 100),Z920,Z920⟩,⟨Z1533,(zp false [17] [40,46] 1 0 (by decide)),Z1533,Z1533⟩,⟨bk49.2.2.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1103,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1853,(zp false [20,24] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z3068,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z343,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z343,Z343⟩,⟨Z1276,(zp true [14,25,59] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72) u100 100),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1407 u92 92),(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z960,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1579,(zp false [3,33] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R (R Z2785 u102 102) u126 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z149,(zp true [14,19] [16] 1 0 (by decide)),Z149,Z149⟩,⟨Z1138,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u103 103),Z1138,Z1138⟩,⟨Z2012,(zp false [24,29] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z478,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z478,Z478⟩,⟨Z1313,(R (zp true [14,38,62] [] 0 0 (by decide)) u103 103),Z1313,Z1313⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 14 3 (by decide))⟩,⟨⟨Z724,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨Z1424,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),Z1424,Z1424⟩,⟨bk113.1.2.1.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 1 (by decide))⟩,⟨⟨Z993,(zp true [11,19,25] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1607,(zp false [6,51] [40] 1 0 (by decide)),Z1607,Z1607⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1031,(zp true [11,22,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u64 Z1643 64),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2992,(zp false [17,29,51] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [21,35] [16] 1 0 (by decide)) u100 100),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1158,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1158,Z1158⟩,⟨Z2180,(zp false [29,53] [40] 1 0 (by decide)),Z2180,Z2180⟩,(R u64 (R u62 (zu 63 0 [62,61,31] (by decide)) 62) 64)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [7,13,41] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1341,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1341,Z1341⟩,⟨(R u112 (R u104 Z2479 104) 112),(zp false [5,17,24] [] 0 0 (by decide)),(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72) u93 93) u103 103),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1490,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨(R Z2654 u56 56),(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1090 u93 93),(R (zp true [11,31,35] [] 0 0 (by decide)) u100 100),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R (R Z1778 u100 100) u102 102),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z273 u8 8),(zp true [25,41] [16] 1 0 (by decide)),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1194,(zp true [14,21,26] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1364,(zp true [21,26,59] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 26 4 (by decide))⟩,⟨⟨Z926,(R (R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z926,Z926⟩,⟨Z1540,(zp false [3,6] [40] 1 0 (by decide)),Z1540,Z1540⟩,⟨bk113.2.2.2.1.1,(zp false [9,33,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1107,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨(R Z1863 u40 40),(zp false [20,33] [40] 1 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z3099 u128 128),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(zp true [31,62] [16] 1 0 (by decide)),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1284,(zp true [14,26,41] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R Z1411 u92 92),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z970,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1585,(zp false [3,57] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨(R u120 Z2815 120),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [14,22] [16] 1 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1142 u88 88),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2021 u40 40),(zp false [24,53] [40] 1 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z485,(R (R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z485,Z485⟩,⟨Z1317,(zp true [19,22,26] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1428,(zp true [22,41,62] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 38 0 (by decide))⟩,⟨⟨Z997,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z997,Z997⟩,⟨Z1617,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1617,Z1617⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72) u93 93),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1002,(zp true [11,21,26] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R Z1622 u93 93),(zp false [9,24] [40] 1 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u62 Z2959 62),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3218 64),(zp false [29,51,53] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [7,13,14] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1322,(zp true [19,26,31] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z772 u111 111),(R (R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1435,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z1435,Z1435⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [11,25,41] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp false [17,20] [40] 1 0 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2997 u126 126),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [21,38] [32] 0 1 (by decide)) u103 103),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1166,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨Z2205,(zp false [30,54] [40] 1 0 (by decide)),Z2205,Z2205⟩,(zb 0 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1352,(zp true [21,22,41] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1525,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z1525,Z1525⟩,⟨(R u120 Z2667 120),(zp false [9,24,30] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [11,35] [16] 1 0 (by decide)) u100 100),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1096,(R (zp true [11,35,41] [] 0 0 (by decide)) u100 100),Z1096,Z1096⟩,⟨bk43.1.1.2.1.2.2,(zp false [18,30] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z3056,(zp false [20,29,51] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1223 u56 56),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk107.1.2.2.1.1,(zp false [3,5,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z602,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72),Z602,Z602⟩,⟨Z1383,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z1383,Z1383⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 27 4 (by decide))⟩,⟨⟨Z933,(R (R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z933,Z933⟩,⟨(R (R Z1571 u78 78) u126 126),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨Z2731,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z2731,Z2731⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1112,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z1962,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z1962,Z1962⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1306 u93 93),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨Z688,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z688,Z688⟩,⟨Z1417,(zp true [22,25,59] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨Z985,(zp true [11,14,26] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1590,(zp false [6,20] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨Z2828,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z2828,Z2828⟩,(zb 61 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,(zp true [11,21,41] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1627,(zp false [9,33] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨Z2970,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z194,(zp true [14,41] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1151,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1151,Z1151⟩,⟨Z2155,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2155,Z2155⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1326,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),Z1326,Z1326⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 18 4 (by decide))⟩,⟨⟨Z809,(R (R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z809,Z809⟩,⟨Z1467,(R (zp true [25,37,62] [] 0 0 (by decide)) u102 102),Z1467,Z1467⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [11,19] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z1064,(R (zp true [11,26,35] [] 0 0 (by decide)) u100 100),Z1064,Z1064⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,29] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk43.2.2.1.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z247,(zp true [22,26] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1187,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1187,Z1187⟩,⟨bk43.1.2.2.2.1.1,(zp false [33,57] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z559,(R (R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72) u100 100),Z559,Z559⟩,⟨(R Z1356 u92 92),(zp true [21,25,41] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 24 4 (by decide))⟩,⟨⟨Z906,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),Z906,Z906⟩,⟨(R u62 Z1529 62),(R (R (zp true [35,37,59] [] 0 0 (by decide)) u100 100) u102 102),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨Z2681,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [11,38] [16] 1 0 (by decide)) u103 103),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1100,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1840,(zp false [18,54] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R u64 Z3063 64),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z320,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),Z320,Z320⟩,⟨Z1254,(R (zp true [14,22,35] [] 0 0 (by decide)) u100 100),Z1254,Z1254⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1399,(R (zp true [21,35,41] [] 0 0 (by decide)) u100 100),Z1399,Z1399⟩,⟨Z2522,(zp false [5,24,29] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 28 5 (by decide))⟩,⟨⟨Z957,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1575,(zp false [3,29] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2757 u56 56),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1126,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z1126,Z1126⟩,⟨Z1968,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1968,Z1968⟩,⟨bk45.2.2.2.2.1.2,(zp false [24,29,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z471,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),Z471,Z471⟩,⟨Z1310,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1310,Z1310⟩,⟨(R u45 Z2312 45),(zp false [3,29,33] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1421,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1421,Z1421⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 35 3 (by decide))⟩,⟨⟨Z990,(zp true [11,14,41] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1604,(zp false [6,29] [40] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72) u102 102),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1018,(zp true [11,22,26] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1636,(zp false [9,57] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨Z2986,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zp true [19,41] [32] 0 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1155,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z2176,(zp false [29,30] [40] 1 0 (by decide)),Z2176,Z2176⟩,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) u128 128)⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u100 100),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1338,(zp true [19,31,59] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 20 2 (by decide))⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1483,(R (zp true [26,31,35] [] 0 0 (by decide)) u100 100),Z1483,Z1483⟩,⟨(R Z2650 u56 56),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [11,25] [16] 1 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1072,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z1072,Z1072⟩,⟨Z1754,(zp false [17,53] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z268 u8 8),(zp true [25,31] [16] 1 0 (by decide)),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1191,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨bk43.1.2.1.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 2 3 (by decide))⟩,⟨⟨Z579,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),Z579,Z579⟩,⟨Z1361,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1361,Z1361⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨Z922,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u100 100),Z922,Z922⟩,⟨(R u62 Z1535 62),(zp false [20] [40,46] 1 0 (by decide)),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨bk49.2.1.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1104,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨(R Z1858 u40 40),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u64 Z3070 64),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [31,38] [16] 1 0 (by decide)) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1278,(zp true [14,25,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 9 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R Z1408 u92 92),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨Z967,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z967,Z967⟩,⟨Z1580,(zp false [3,51] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨Z2787,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z151,(zp true [14,19] [32] 0 1 (by decide)),Z151,Z151⟩,⟨Z1139,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨(R Z2017 u40 40),(zp false [24,30] [40] 1 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z480,(R (R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),Z480,Z480⟩,⟨Z1314,(zp true [14,41,59] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1425,Z1425⟩,⟨Z2574,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),Z2574,Z2574⟩,(zb 37 3 (by decide))⟩,⟨⟨Z994,(zp true [11,19,26] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1608,(zp false [6,53] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (R (R (zp true [7,13] [16] 1 0 (by decide)) u8 8) u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,25,26] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1646 u16 16),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2993 u126 126),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [21,35] [32] 0 1 (by decide)) u100 100),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1160,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1160,Z1160⟩,⟨Z2201,(zp false [29,54] [40] 1 0 (by decide)),Z2201,Z2201⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1342,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1342,Z1342⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,(zb 23 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1519,(zp true [26,41,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u120 Z2659 120),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1091,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1091,Z1091⟩,⟨(R (R Z1779 u100 100) u102 102),(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zp true [25,41] [32] 0 1 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1196 u88 88),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk107.2.1.1.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1365,(zp true [21,26,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 27 0 (by decide))⟩,⟨⟨Z927,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z927,Z927⟩,⟨Z1556,(zp false [3,9] [40] 1 0 (by decide)),Z1556,Z1556⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,51,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1108,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u100 100),Z1108,Z1108⟩,⟨bk45.1.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (zp true [35,37] [32] 0 1 (by decide)) u100 100) u102 102),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1290,(zp true [14,26,59] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [3,18,51] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(zb 11 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1412,(zp true [21,41,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z971,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1586,(zp false [5,20] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨(R u120 Z2817 120),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [14,25] [16] 1 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1143 u88 88),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2022,(zp false [24,54] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u62 Z3176 62),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z495,(R (R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z495,Z495⟩,⟨Z1318,(zp true [19,22,31] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk109.2.1.2.1.1,(zp false [5,9,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 17 2 (by decide))⟩,⟨⟨Z750,(R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z750,Z750⟩,⟨Z1429,(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),Z1429,Z1429⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 38 1 (by decide))⟩,⟨⟨Z998,(zp true [11,19,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1618,(zp false [9,17] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72) u93 93),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1003,(R (zp true [11,21,35] [] 0 0 (by decide)) u100 100),Z1003,Z1003⟩,⟨Z1623,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1623,Z1623⟩,⟨Z2962,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (zp true [14,35] [16] 1 0 (by decide)) u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1148,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z3220 64),(zp false [29,53,54] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1323,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1323,Z1323⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1436,(zp true [25,31,41] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1042,(zp true [11,25,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,24] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2998 u126 126),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [21,41] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1167,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u100 100) u102 102),Z1167,Z1167⟩,⟨Z2206,(zp false [33,51] [40] 1 0 (by decide)),Z2206,Z2206⟩,(m.conC 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1353,(zp true [21,22,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z883,Z883⟩,⟨(R u62 Z1526 62),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u100 100) u102 102),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨Z2669,(zp false [9,24,57] [] 0 0 (by decide)),Z2669,Z2669⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,35] [32] 0 1 (by decide)) u100 100),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1097,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1097,Z1097⟩,⟨bk43.1.1.2.2.1.2,(zp false [18,33] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u64 Z3057 64),(zp false [20,29,53] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),(zp true [14,21,62] [] 0 0 (by decide)),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1385,(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),Z1385,Z1385⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 28 0 (by decide))⟩,⟨⟨Z934,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),Z934,Z934⟩,⟨Z1572,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1572,Z1572⟩,⟨Z2734,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [13,35] [32] 0 1 (by decide)) u78 78) u100 100),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1113,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨(R Z1964 u40 40),(R (R (zp false [23,27] [40] 0 0 (by decide)) u88 88) u92 92),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z3105,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1307,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1307,Z1307⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z689,(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72) u100 100),Z689,Z689⟩,⟨Z1418,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1418,Z1418⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,33,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z986,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z986,Z986⟩,⟨Z1591,(zp false [6,24] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨Z2831,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z2831,Z2831⟩,(zb 61 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1007,(zp true [11,21,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1630,(zp false [9,51] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨Z2975,(zp false [17,24,29] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,62] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1152,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2172,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z2172,Z2172⟩,(R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u128 128)⟩,⟨⟨Z512,(R (R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z512,Z512⟩,⟨Z1327,(R (zp true [19,31,35] [] 0 0 (by decide)) u100 100),Z1327,Z1327⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u112 Z810 112),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1468,(zp true [25,41,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [11,19] [32] 0 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1065,(zp true [11,26,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1731,(zp false [17,30] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z256,(R (zp true [22,28] [16] 1 0 (by decide)) u93 93),Z256,Z256⟩,⟨Z1188,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1188,Z1188⟩,⟨bk43.1.2.2.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z565,(R (R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z565,Z565⟩,⟨(R Z1357 u92 92),(zp true [21,25,62] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 24 5 (by decide))⟩,⟨⟨Z907,(R (R (R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72) u100 100) u102 102),Z907,Z907⟩,⟨Z1531,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u100 100) u102 102),Z1531,Z1531⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,29,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1101,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1841,(zp false [18,57] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨(R u64 Z3065 64),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z321 u8 8),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1255,(zp true [14,25,26] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 9 1 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1403,(R (zp true [21,35,62] [] 0 0 (by decide)) u100 100),Z1403,Z1403⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 29 0 (by decide))⟩,⟨⟨Z958,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1577,(zp false [3,30] [40] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u120 Z2764 120),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z139,Z139⟩,⟨Z1128,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u100 100),Z1128,Z1128⟩,⟨(R Z1969 u40 40),(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨bk45.2.2.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z472,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z472,Z472⟩,⟨Z1311,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1311,Z1311⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z696,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72),Z696,Z696⟩,⟨Z1422,(R (zp true [22,35,59] [] 0 0 (by decide)) u100 100),Z1422,Z1422⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 35 5 (by decide))⟩,⟨⟨Z991,(zp true [11,14,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1605,(zp false [6,29] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72) u103 103),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1019,(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),Z1019,Z1019⟩,⟨(R u64 Z1638 64),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2987,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [21,25] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1156,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1156,Z1156⟩,⟨Z2177,(zp false [29,33] [40] 1 0 (by decide)),Z2177,Z2177⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1339,(zp true [19,31,62] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨(R u112 Z2474 112),(zp false [5,17,20] [] 0 0 (by decide)),(R u112 Z2474 112),(R u112 Z2474 112)⟩,(zb 20 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72) u93 93) u100 100),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1484,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1484,Z1484⟩,⟨(R Z2651 u56 56),(zp false [9,20,29] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [11,25] [32] 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1084,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1084,Z1084⟩,⟨Z1755,(zp false [17,54] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z270 u8 8),(zp true [25,31] [32] 0 1 (by decide)),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1192,(zp true [14,21,22] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk43.2.1.1.2.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z581,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z581,Z581⟩,⟨Z1362,(R (zp true [21,26,38] [] 0 0 (by decide)) u103 103),Z1362,Z1362⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨Z923,(R (R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72) u100 100),Z923,Z923⟩,⟨(R u62 Z1538 62),(zp false [54] [40,46] 1 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk113.2.2.1.2.1,(zp false [9,30,33] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z88,Z88⟩,⟨Z1105,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨(R Z1859 u40 40),(zp false [20,29] [40] 1 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u64 Z3071 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(zp true [31,41] [16] 1 0 (by decide)),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1279,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1279,Z1279⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [3,17,29] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(zb 11 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1409 u92 92),(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 31 1 (by decide))⟩,⟨⟨Z968,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1583,(zp false [3,53] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨Z2807,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z2807,Z2807⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [14,21] [16] 1 0 (by decide)),Z161,Z161⟩,⟨Z1140,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨(R Z2018 u40 40),(zp false [24,33] [40] 1 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z483,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z483,Z483⟩,⟨Z1315,(zp true [19,21,22] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk109.1.2.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1426,(R (zp true [22,38,59] [] 0 0 (by decide)) u103 103),Z1426,Z1426⟩,⟨Z2575,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩,(zb 37 4 (by decide))⟩,⟨⟨Z995,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z995,Z995⟩,⟨Z1615,(zp false [6,54] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (R (R (zp true [7,13] [32] 0 1 (by decide)) u8 8) u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [11,25,31] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1654,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z1654,Z1654⟩,⟨(R Z2994 u126 126),(zp false [17,29,57] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1161,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),Z1161,Z1161⟩,⟨Z2202,(zp false [29,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,(R u64 (R (R (zl 63 0 [62,59,55,47,31] (by decide)) u48 48) u56 56) 64)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [7,13,62] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1343,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1343,Z1343⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1520,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u93 93) u100 100),Z1520,Z1520⟩,⟨(R u120 Z2661 120),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1093 u93 93),(R (zp true [11,31,38] [] 0 0 (by decide)) u103 103),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R Z1780 u100 100) u102 102),(zp false [18,24] [40] 1 0 (by decide)),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zp true [25,59] [16] 1 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1197 u88 88),(R (zp true [14,21,35] [] 0 0 (by decide)) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1371,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z1371,Z1371⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨Z930,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72) u102 102),Z930,Z930⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z113,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z113,Z113⟩,⟨Z1109,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1109,Z1109⟩,⟨(R (R Z1939 u102 102) u103 103),(zp false [20,53] [40] 1 0 (by decide)),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1302 u93 93),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 11 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1414,(zp true [21,59,62] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨Z979,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1587,(zp false [6,9] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨(R u120 Z2818 120),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [14,26] [16] 1 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1144 u88 88),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2102,(zp false [24,57] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨(R u62 Z3183 62),(zp false [29,30,53] [] 0 0 (by decide)),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z500,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z500,Z500⟩,⟨Z1319,(zp true [19,25,41] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [5,9,53] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 17 3 (by decide))⟩,⟨⟨Z755,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u72 72),Z755,Z755⟩,⟨Z1430,(zp true [25,26,31] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk49.2.1.1.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 38 2 (by decide))⟩,⟨⟨Z999,(zp true [11,19,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R Z1619 u93 93),(zp false [9,18] [40] 1 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2946,(zp false [17,20,30] [] 0 0 (by decide)),Z2946,Z2946⟩,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1004,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1004,Z1004⟩,⟨(R Z1624 u93 93),(zp false [9,29] [40] 1 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u62 Z2963 62),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (zp true [14,37] [16] 1 0 (by decide)) u102 102),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1149,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3237,(zp false [29,53,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1324,(zp true [19,26,41] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z775 u111 111),(R (R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72) u100 100),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1437,(zp true [25,31,59] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1044,(zp true [11,25,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [17,27] [40] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2999,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [21,41] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1185,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u100 100),Z1185,Z1185⟩,⟨bk43.1.2.2.2.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zb 0 3 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72) u93 93),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1354 u92 92),(R (zp true [21,25,35] [] 0 0 (by decide)) u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 24 2 (by decide))⟩,⟨⟨Z904,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z904,Z904⟩,⟨Z1527,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z1527,Z1527⟩,⟨(R u120 Z2672 120),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1098,(zp true [11,41,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk43.1.1.2.2.1.1,(zp false [18,51] [40] 1 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u64 Z3059 64),(zp false [20,30,51] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z300,(zp true [26,59] [32] 0 0 (by decide)),Z300,Z300⟩,⟨(R (R Z1226 u8 8) u56 56),(zp true [14,22,26] [] 0 0 (by decide)),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zb 5 5 (by decide))⟩,⟨⟨Z613,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z613,Z613⟩,⟨Z1397,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u100 100) u102 102),Z1397,Z1397⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z936,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨Z1573,(zp false [3,24] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨(R u62 Z2751 62),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1114,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨(R Z1965 u40 40),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(zp false [24,29,30] [] 0 0 (by decide)),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z459,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨Z1308,(R (R (zp true [14,35,38] [] 0 0 (by decide)) u100 100) u103 103),Z1308,Z1308⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 4 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1419,(zp true [22,26,41] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨Z988,(R (zp true [11,14,35] [] 0 0 (by decide)) u100 100),Z988,Z988⟩,⟨Z1592,(R (zp false [6,27] [40] 0 0 (by decide)) u92 92),Z1592,Z1592⟩,⟨(R Z2839 u103 103),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72) u100 100),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1008,(zp true [11,21,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u64 Z1632 64),(zp false [9,53] [40] 1 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2976,(zp false [17,24,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zp true [19,26] [16] 1 0 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1153,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1153,Z1153⟩,⟨Z2174,(R (zp false [27,57] [40] 0 0 (by decide)) u92 92),Z2174,Z2174⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u128 128)⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u93 93),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1330,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1330,Z1330⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u112 Z813 112),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1471,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨Z2626,(zp false [9,17,29] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [11,22] [16] 1 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1067,(zp true [11,26,59] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1742,(zp false [17,33] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z265,(zp true [22,31] [32] 0 0 (by decide)),Z265,Z265⟩,⟨Z1189,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u103 103),Z1189,Z1189⟩,⟨bk43.1.2.2.1.1,(zp false [51,54] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z568,(R (R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z568,Z568⟩,⟨(R Z1359 u92 92),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2505 49),(zp false [5,20,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 25 2 (by decide))⟩,⟨⟨Z908,(R (R (R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72) u100 100) u103 103),Z908,Z908⟩,⟨(R u62 Z1532 62),(R (R (zp true [35,38,59] [] 0 0 (by decide)) u100 100) u103 103),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1102,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1852,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1852,Z1852⟩,⟨Z3067,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z340,(R (zp true [31,35] [16] 1 0 (by decide)) u100 100),Z340,Z340⟩,⟨Z1275,(zp true [14,25,41] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 9 2 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1404,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u102 102) u103 103),Z1404,Z1404⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 29 4 (by decide))⟩,⟨⟨Z959,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1578,(zp false [3,30] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R u120 Z2773 120),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(zb 57 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z141,Z141⟩,⟨Z1130,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1130,Z1130⟩,⟨Z2008,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2008,Z2008⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z475,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u72 72),Z475,Z475⟩,⟨Z1312,(R (zp true [14,38,59] [] 0 0 (by decide)) u103 103),Z1312,Z1312⟩,⟨bk109.2.1.1.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1423,(R (zp true [22,35,62] [] 0 0 (by decide)) u100 100),Z1423,Z1423⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 37 0 (by decide))⟩,⟨⟨Z992,(zp true [11,19,22] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1606,(zp false [6,30] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(zb 63 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1025,(zp true [11,22,31] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u64 Z1640 64),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2988,(zp false [17,29,30] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [21,25] [32] 0 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1157,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93) u102 102),Z1157,Z1157⟩,⟨Z2178,(zp false [29,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (R (zp true [7,13,38] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u103 103),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1340,(R (zp true [19,35,59] [] 0 0 (by decide)) u100 100),Z1340,Z1340⟩,⟨(R u112 (R u104 Z2476 104) 112),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,(zb 20 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72) u93 93) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1489,(zp true [26,31,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R Z2653 u56 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,26] [16] 1 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1089 u93 93),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1756,(zp false [17,57] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk107.2.2.2.1.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z272,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),Z272,Z272⟩,⟨Z1193,(zp true [14,21,25] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u43 Z2225 43),(zp false [54,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 3 1 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1363,(zp true [21,26,41] [] 0 0 (by decide)),Z1363,Z1363⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨Z924,(R (R (R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72) u102 102) u103 103),Z924,Z924⟩,⟨(R u62 Z1539 62),(zp false [3,5] [40] 1 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk113.2.2.1.1.1,(zp false [9,30,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1106,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1106,Z1106⟩,⟨(R Z1862 u40 40),(zp false [20,30] [40] 1 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z3076,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3076,Z3076⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1283,(R (zp true [14,26,35] [] 0 0 (by decide)) u100 100),Z1283,Z1283⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1410 u92 92),(R (zp true [21,38,41] [] 0 0 (by decide)) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 31 5 (by decide))⟩,⟨⟨Z969,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z969,Z969⟩,⟨Z1584,(zp false [3,54] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨(R Z2809 u56 56),(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [14,21] [32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨(R Z2020 u40 40),(zp false [24,51] [40] 1 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z484,(R (R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72) u100 100),Z484,Z484⟩,⟨Z1316,(zp true [19,22,25] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u72 72) u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1427,(zp true [22,41,59] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 37 5 (by decide))⟩,⟨⟨Z996,(zp true [11,19,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1616,(zp false [6,57] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1038 u88 88),(R (zp true [11,25,35] [] 0 0 (by decide)) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R Z2995 u126 126),(zp false [17,51,57] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1164,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u100 100),Z1164,Z1164⟩,⟨Z2203,(zp false [30,51] [40] 1 0 (by decide)),Z2203,Z2203⟩,(zb 0 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1350,(zp true [19,41,59] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk49.1.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72) u93 93),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1522,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u93 93) u102 102),Z1522,Z1522⟩,⟨Z2663,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,31] [16] 1 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1094 u93 93),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R Z1781 u100 100),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(zp true [25,59] [32] 0 1 (by decide)),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1206,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1206,Z1206⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1381,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u93 93) u102 102),Z1381,Z1381⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 27 2 (by decide))⟩,⟨⟨Z931,(R (R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72) u103 103),Z931,Z931⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(zp false [3,17] [40] 1 0 (by decide)),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1110,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨Z1950,(zp false [20,54] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨(R Z3102 u92 92),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1304,(R (R (zp true [14,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z1304,Z1304⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1415,(zp true [22,25,26] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk113.1.2.2.1.1,(zp false [5,30,33] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z983,(zp true [11,14,22] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1588,(zp false [6,17] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨(R u120 Z2820 120),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [14,26] [32] 0 1 (by decide)),Z175,Z175⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3211,(zp false [29,30,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z501,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),Z501,Z501⟩,⟨Z1320,(zp true [19,25,59] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2329,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(zb 17 4 (by decide))⟩,⟨⟨Z756,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u8 8) u72 72),Z756,Z756⟩,⟨Z1432,(zp true [25,26,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,30,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨Z1000,(zp true [11,21,22] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R Z1620 u93 93),(zp false [9,20] [40] 1 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u62 Z2952 62),(zp false [17,20,53] [] 0 0 (by decide)),(R u62 Z2952 62),(R u62 Z2952 62)⟩,(R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
