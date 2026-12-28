import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s25014 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13421544225816) (lf 3589) (lf 3589)) (node (lf 90799) (lf 13767268129836) (lf 90799) (lf 90799)) (node (lf 16934037458070) (lf 6203738553337870) (lf 16934037458070) (lf 16934037458070)) (lf 34021427925)) (node (node (lf 107185) (lf 13425310200886) (lf 107185) (lf 107185)) (node (lf 65368759) (lf 8459665847402542) (lf 65368759) (lf 65368759)) (node (lf 34418833616) (lf 8316178236731428) (lf 34418833616) (lf 34418833616)) (lf 34560400093)) (node (node (lf 25543128214) (lf 10878098357272) (lf 25543128214) (lf 25543128214)) (node (lf 66109) (lf 8880644854684744) (lf 66109) (lf 66109)) (node (lf 63296231) (lf 8319477576945706) (lf 63296231) (lf 63296231)) (lf 210207)) (node (node (lf 5372024291182269986) (lf 8881050729097240) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 6020121941324106766) (lf 14527776202812) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195757161) (lf 8388199470112828) (lf 15195757161) (lf 15195757161)) (lf 203089))) (node (node (node (lf 18098693) (lf 15415080173592) (lf 18098693) (lf 18098693)) (node (lf 49640115) (lf 15418152481836) (lf 49640115) (lf 49640115)) (node (lf 59093705) (lf 8387368662370318) (lf 59093705) (lf 59093705)) (lf 126647)) (node (node (lf 55913107) (lf 17342315427898) (lf 55913107) (lf 55913107)) (node (lf 25685227187) (lf 8739492632498230) (lf 25685227187) (lf 25685227187)) (node (lf 124651) (lf 9023164218658852) (lf 124651) (lf 124651)) (lf 34425400510)) (node (node (lf 91811) (lf 17062862805016) (lf 91811) (lf 91811)) (node (lf 5840189336935760900) (lf 16522768597068) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29152811) (lf 8386823469955120) (lf 29152811) (lf 29152811)) (lf 203051)) (node (node (lf 8200149541) (lf 17063668111390) (lf 8200149541) (lf 8200149541)) (node (lf 15187877449) (lf 8313700577454088) (lf 15187877449) (lf 15187877449)) (node (lf 17343763025) (lf 8319481066606660) (lf 17343763025) (lf 17343763025)) (lf 215393))) (node (node (node (lf 18151607897092) (lf 14590448019486) (lf 18151607897092) (lf 18151607897092)) (node (lf 64322197) (lf 15420836846636) (lf 64322197) (lf 64322197)) (node (lf 113307) (lf 7330463907602452) (lf 113307) (lf 113307)) (lf 9024343486091480)) (node (node (lf 48049799) (lf 30107549772) (lf 48049799) (lf 48049799)) (node (lf 32799291) (lf 7261749530628154) (lf 32799291) (lf 32799291)) (node (lf 26511909) (lf 6486041923969066) (lf 26511909) (lf 26511909)) (lf 67500785)) (node (node (lf 60649127) (lf 8456776676568088) (lf 60649127) (lf 60649127)) (node (lf 10890807817) (lf 8882984538136672) (lf 10890807817) (lf 10890807817)) (node (lf 16806894157) (lf 8390122004863024) (lf 16806894157) (lf 16806894157)) (lf 210235)) (node (node (lf 14910510607) (lf 7894102402167838) (lf 14910510607) (lf 14910510607)) (node (lf 63283913) (lf 8174474916549640) (lf 63283913) (lf 63283913)) (node (lf 34557254377) (lf 9023998516062316) (lf 34557254377) (lf 34557254377)) (lf 203119))) (node (node (node (lf 9505146761122822) (lf 32241649196) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 25684176551) (lf 12530318601262) (lf 25684176551) (lf 25684176551)) (node (lf 66437853) (lf 6907841270010916) (lf 66437853) (lf 66437853)) (lf 65922747)) (node (node (lf 81563) (lf 16522781974624) (lf 81563) (lf 81563)) (node (lf 25684700831) (lf 8459667458015290) (lf 25684700831) (lf 25684700831)) (node (lf 61198023) (lf 7331291494119466) (lf 61198023) (lf 61198023)) (lf 209815)) (node (node (lf 48581257) (lf 8739488605966360) (lf 48581257) (lf 48581257)) (node (lf 104011) (lf 14523476500522) (lf 104011) (lf 104011)) (node (lf 14926257711) (lf 8317005554812984) (lf 14926257711) (lf 14926257711)) (lf 213321)) (node (node (lf 32128196267) (lf 7895476791712798) (lf 32128196267) (lf 32128196267)) (node (lf 8600134121530516) (lf 8316449356544008) (lf 8600134121530516) (lf 8600134121530516)) (lf 8813030826419378) (lf 214393)))) (node (node (node (node (lf 9735) (lf 13423691717656) (lf 9735) (lf 9735)) (node (lf 15450533427) (lf 15416541862956) (lf 15450533427) (lf 15450533427)) (node (lf 31765077) (lf 6626088460504078) (lf 31765077) (lf 31765077)) (lf 8883537143515348)) (node (node (lf 39660179) (lf 14182432414774) (lf 39660179) (lf 39660179)) (node (lf 94873) (lf 8882977827250222) (lf 94873) (lf 94873)) (node (lf 54887) (lf 8316453114640420) (lf 54887) (lf 54887)) (lf 9024618900863164)) (node (node (lf 15897) (lf 8455127409114136) (lf 15897) (lf 15897)) (node (lf 66097) (lf 8741144315871304) (lf 66097) (lf 66097)) (node (lf 63296229) (lf 6626917657633840) (lf 63296229) (lf 63296229)) (lf 198949)) (node (node (lf 31590276779) (lf 8742237385056280) (lf 31590276779) (lf 31590276779)) (node (lf 32132931215) (lf 17620555333692) (lf 32132931215) (lf 32132931215)) (node (lf 17343766121) (lf 8389848737566780) (lf 17343766121) (lf 17343766121)) (lf 217429))) (node (node (node (lf 10228231) (lf 17068642594840) (lf 10228231) (lf 10228231)) (node (lf 49637013) (lf 14183076237356) (lf 49637013) (lf 49637013)) (node (lf 56988313) (lf 9021511998414862) (lf 56988313) (lf 56988313)) (lf 16271069753)) (node (node (lf 109205) (lf 14183106911304) (lf 109205) (lf 109205)) (node (lf 25684694683) (lf 17066889353270) (lf 25684694683) (lf 25684694683)) (node (lf 124579) (lf 6907841538446374) (lf 124579) (lf 124579)) (lf 131713)) (node (node (lf 20079518696452) (lf 7048852026711064) (lf 20079518696452) (lf 20079518696452)) (node (lf 30657317570) (lf 17349552955468) (lf 30657317570) (lf 30657317570)) (node (lf 65919723) (lf 7331842055243824) (lf 65919723) (lf 65919723)) (lf 198961)) (node (node (lf 10562741395806762) (lf 7048852832017438) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 15192072781) (lf 6907425195051016) (lf 15192072781) (lf 15192072781)) (node (lf 6633810031209914416) (lf 8319482677219408) (lf 6633810031209914416) (lf 6633810031209914416)) (lf 197987))) (node (node (node (lf 40178311) (lf 16518888349726) (lf 40178311) (lf 40178311)) (node (lf 16792833582228) (lf 15421642156076) (lf 16792833582228) (lf 16792833582228)) (node (lf 128715) (lf 8316176089247764) (lf 128715) (lf 128715)) (lf 9024343482937528)) (node (node (lf 6564361) (lf 33865660492) (lf 6564361) (lf 6564361)) (node (lf 66419387) (lf 8739493169369146) (lf 66419387) (lf 66419387)) (node (lf 61196965) (lf 7330466860392490) (lf 61196965) (lf 61196965)) (lf 67494625)) (node (node (lf 48582309) (lf 12802243720216) (lf 48582309) (lf 48582309)) (node (lf 5912387943877872708) (lf 14525078206472) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6561611630829422636) (lf 9021516830253106) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 213313)) (node (node (lf 5444222897855681574) (lf 13765121708062) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 109267) (lf 6626774849970184) (lf 109267) (lf 109267)) (lf 34557254321) (lf 213361))) (node (node (node (lf 54337159) (lf 33865660460) (lf 54337159) (lf 54337159)) (node (lf 8668436978558118) (lf 7471892081439790) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 129757) (lf 8385584908751908) (lf 129757) (lf 129757)) (lf 17346914877)) (node (node (lf 49102491) (lf 17347405463587) (lf 49102491) (lf 49102491)) (node (lf 50165407) (lf 8882979437862970) (lf 50165407) (lf 50165407)) (node (lf 60657319) (lf 8597928898754602) (lf 60657319) (lf 60657319)) (lf 198921)) (node (node (lf 61174449) (lf 15413589088280) (lf 61174449) (lf 61174449)) (node (lf 14651005509) (lf 14525355555882) (lf 14651005509) (lf 14651005509)) (node (lf 12885122300288046) (lf 8390123078604856) (lf 12885122300288046) (lf 12885122300288046)) (lf 211277)) (node (node (lf 32123997839) (lf 7895889108576286) (lf 32123997839) (lf 32123997839)) (node (lf 60999) (lf 7331424369671176) (lf 60999) (lf 60999)) (lf 13096848487663700) (lf 221561)))) (node (node (node (node (lf 75399) (lf 13765812719640) (lf 75399) (lf 75399)) (node (lf 10774259677545490) (lf 12806265531436) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 25473561) (lf 6626775655276558) (lf 25473561) (lf 25473561)) (lf 31780407)) (node (node (lf 76309) (lf 16518894641206) (lf 76309) (lf 76309)) (node (lf 95803) (lf 7894105623393334) (lf 95803) (lf 95803)) (node (lf 118501) (lf 7331840444631076) (lf 118501) (lf 118501)) (lf 67499759)) (node (node (lf 38679886872) (lf 12527360038936) (lf 38679886872) (lf 38679886872)) (node (lf 102083) (lf 8883531072729160) (lf 102083) (lf 102083)) (node (lf 33483510473) (lf 8316179847344176) (lf 33483510473) (lf 33483510473)) (lf 208165)) (node (node (lf 31455794850) (lf 12528165345310) (lf 31455794850) (lf 31455794850)) (node (lf 16383207117966) (lf 17623895038035) (lf 16383207117966) (lf 16383207117966)) (node (lf 17343766065) (lf 9023442317793340) (lf 17343766065) (lf 17343766065)) (lf 214359))) (node (node (node (lf 39657095) (lf 12528863702046) (lf 39657095) (lf 39657095)) (node (lf 49640101) (lf 17069305270316) (lf 49640101) (lf 49640101)) (node (lf 63069) (lf 6625951826855956) (lf 63069) (lf 63069)) (lf 6777925770117427256)) (node (node (lf 40185491) (lf 15420057501768) (lf 40185491) (lf 40185491)) (node (lf 6697975103968410) (lf 8458842287417398) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 30724709) (lf 6908253855309862) (lf 30724709) (lf 30724709)) (lf 17346912865)) (node (node (lf 10347922430116870) (lf 8456226920750104) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 60658375) (lf 8881882610581582) (lf 60658375) (lf 60658375)) (node (lf 62772939) (lf 8177091625394224) (lf 62772939) (lf 62772939)) (lf 199987)) (node (node (lf 14911036971) (lf 7049402587835422) (lf 14911036971) (lf 14911036971)) (node (lf 30253883081) (lf 6203875186985992) (lf 30253883081) (lf 30253883081)) (node (lf 34557255405) (lf 9023445002147920) (lf 34557255405) (lf 34557255405)) (lf 202089))) (node (node (node (lf 52761223) (lf 26886311980) (lf 52761223) (lf 52761223)) (node (lf 7664854567) (lf 16522768597036) (lf 7664854567) (lf 7664854567)) (node (lf 113245) (lf 8317000722974740) (lf 113245) (lf 113245)) (lf 32298555)) (node (node (lf 23360025) (lf 15420862808142) (lf 23360025) (lf 23360025)) (node (lf 16545335) (lf 16517668313146) (lf 16545335) (lf 16545335)) (node (lf 64342725) (lf 9019316733239338) (lf 64342725) (lf 64342725)) (lf 34559353569)) (node (node (lf 46485129) (lf 8457051554477080) (lf 46485129) (lf 46485129)) (node (lf 28104297097) (lf 14522663851022) (lf 28104297097) (lf 28104297097)) (node (lf 17349582640356) (lf 7331293373167672) (lf 17349582640356) (lf 17349582640356)) (lf 220481)) (node (node (lf 32124526251) (lf 8458014432464926) (lf 32124526251) (lf 32124526251)) (node (lf 109141) (lf 8385993467518984) (lf 109141) (lf 109141)) (lf 34557239985) (lf 219505))) (node (node (node (lf 27829018247) (lf 26218108974) (lf 27829018247) (lf 27829018247)) (node (lf 94777) (lf 7895066622332974) (lf 94777) (lf 94777)) (node (lf 115297) (lf 6626778608066596) (lf 115297) (lf 115297)) (lf 6849983639570135100)) (node (node (lf 96917) (lf 17074693664880) (lf 96917) (lf 96917)) (node (lf 13150432353438) (lf 15420031539272) (lf 13150432353438) (lf 13150432353438)) (node (lf 6489413298765219912) (lf 8176266186360874) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 206089)) (node (node (lf 15967660887204) (lf 7473263518194712) (lf 15967660887204) (lf 15967660887204)) (node (lf 11688643994620996) (lf 16246161070122) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 63299247) (lf 9020281221839932) (lf 63299247) (lf 63299247)) (lf 218445)) (node (node (lf 8385998717799566) (lf 8459663699918878) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 126681) (lf 8387367857063944) (lf 126681) (lf 126681)) (lf 33484564181) (lf 212349)))) (node (node (node (node (lf 5509637) (lf 20421051928) (lf 5509637) (lf 5509637)) (node (lf 49112723) (lf 17341768297516) (lf 49112723) (lf 49112723)) (node (lf 59093717) (lf 8175712672446478) (lf 59093717) (lf 59093717)) (lf 65400503)) (node (node (lf 18977856170500) (lf 15418170064954) (lf 18977856170500) (lf 18977856170500)) (node (lf 5658706694147429402) (lf 7261748993757238) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 117411) (lf 8317827504185380) (lf 117411) (lf 117411)) (lf 67493567)) (node (node (lf 26147) (lf 14176633772056) (lf 26147) (lf 26147)) (node (lf 13578310213) (lf 15421642156108) (lf 13578310213) (lf 13578310213)) (node (lf 8742248285587656) (lf 6909079831214128) (lf 8742248285587656) (lf 8742248285587656)) (lf 207143)) (node (node (lf 14642600491) (lf 14177439078430) (lf 14642600491) (lf 14642600491)) (node (lf 10892384841) (lf 5991532002289672) (lf 10892384841) (lf 10892384841)) (node (lf 15195230769) (lf 8177093504442430) (lf 15195230769) (lf 15195230769)) (lf 218459))) (node (node (node (lf 6977933276680327) (lf 13770109259806) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 64320165) (lf 32241653804) (lf 64320165) (lf 64320165)) (node (lf 6237280849675981850) (lf 7330051590738964) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34559355625)) (node (node (lf 41758355) (lf 17344202864712) (lf 41758355) (lf 41758355)) (node (lf 8809037429298330) (lf 8881879389356086) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 28625477) (lf 8316453383075878) (lf 28625477) (lf 28625477)) (lf 33878641)) (node (node (lf 48062119) (lf 7049401782529048) (lf 48062119) (lf 48062119)) (node (lf 102985) (lf 8881883415887956) (lf 102985) (lf 102985)) (node (lf 8812479994762410) (lf 9021516561817648) (lf 8812479994762410) (lf 8812479994762410)) (lf 219447)) (node (node (lf 14911036943) (lf 8878989950086174) (lf 14911036943) (lf 14911036943)) (node (lf 59089615) (lf 6485625043702792) (lf 59089615) (lf 59089615)) (node (lf 32409244369) (lf 8601235755161704) (lf 32409244369) (lf 32409244369)) (lf 212331))) (node (node (node (lf 52769417) (lf 28505319468) (lf 52769417) (lf 52769417)) (node (lf 15986880039) (lf 17349552955436) (lf 15986880039) (lf 15986880039)) (node (lf 24422989) (lf 6204153822991396) (lf 24422989) (lf 24422989)) (lf 66451131)) (node (node (lf 7612489329617032) (lf 15421668114516) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16543263) (lf 8739905486232634) (lf 16543263) (lf 16543263)) (node (lf 27577895) (lf 8597654020845610) (lf 27577895) (lf 27577895)) (lf 201607)) (node (node (lf 61165193) (lf 7261744967225368) (lf 61165193) (lf 61165193)) (node (lf 8177095005538440) (lf 14525085546532) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33885115620) (lf 8597930777802808) (lf 33885115620) (lf 33885115620)) (lf 202053)) (node (node (lf 25681548967) (lf 15414394394654) (lf 25681548967) (lf 25681548967)) (node (lf 6128983214411523092) (lf 8316174478635016) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 9023792653377712) (lf 207221))) (node (node (node (lf 107151) (lf 16518892544046) (lf 107151) (lf 107151)) (node (lf 31748633) (lf 7895478939196462) (lf 31748633) (lf 31748633)) (node (lf 34553049809) (lf 8174890991509540) (lf 34553049809) (lf 34553049809)) (lf 34560407285)) (node (node (lf 81439) (lf 10878089968664) (lf 81439) (lf 81439)) (node (lf 32305) (lf 7473269960645704) (lf 32305) (lf 32305)) (node (lf 12674635349150792) (lf 8317828309491754) (lf 12674635349150792) (lf 12674635349150792)) (lf 198933)) (node (node (lf 15967660886152) (lf 8880638412233752) (lf 15967660886152) (lf 15967660886152)) (node (lf 10892383759) (lf 14527773057072) (lf 10892383759) (lf 10892383759)) (node (lf 62770863) (lf 8387374836385852) (lf 62770863) (lf 62770863)) (lf 216399)) (node (node (lf 12869165) (lf 8882975679766558) (lf 12869165) (lf 12869165)) (node (lf 108183) (lf 8599298724896776) (lf 108183) (lf 108183)) (lf 34022484709) (lf 219517))))) (node (node (node (node (node (lf 9733) (lf 21917358104) (lf 9733) (lf 9733)) (node (lf 63267503) (lf 23373831212) (lf 63267503) (lf 63267503)) (node (lf 111193) (lf 6625951021549582) (lf 111193) (lf 111193)) (lf 66448101)) (node (node (lf 54878857) (lf 13768365740086) (lf 54878857) (lf 54878857)) (node (lf 48590489) (lf 8741140826210350) (lf 48590489) (lf 48590489)) (node (lf 34418831568) (lf 6909078220601380) (lf 34418831568) (lf 34418831568)) (lf 34560400061)) (node (node (lf 25543128206) (lf 7258858749180952) (lf 25543128206) (lf 25543128206)) (node (lf 29233) (lf 7895894745720904) (lf 29233) (lf 29233)) (node (lf 33481412297) (lf 8390121199556650) (lf 33481412297) (lf 33481412297)) (lf 217375)) (node (node (lf 5372023466279846922) (lf 8459662894612504) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 6020685853485732878) (lf 15971287879740) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17343766125) (lf 8599305704218684) (lf 17343766125) (lf 17343766125)) (lf 211285))) (node (node (node (lf 18106885) (lf 15419375140888) (lf 18106885) (lf 18106885)) (node (lf 48588453) (lf 16517668303916) (lf 48588453) (lf 48588453)) (node (lf 65389273) (lf 8177087061991438) (lf 65389273) (lf 65389273)) (lf 127609)) (node (node (lf 78485) (lf 17343529416762) (lf 78485) (lf 78485)) (node (lf 25685227179) (lf 8880230121902134) (lf 25685227179) (lf 25685227179)) (node (lf 120515) (lf 8390120394250276) (lf 120515) (lf 120515)) (lf 34425396414)) (node (node (lf 84517) (lf 17337741760536) (lf 84517) (lf 84517)) (node (lf 28506688194) (lf 17072526508108) (lf 28506688194) (lf 28506688194)) (node (lf 28087851) (lf 8597929704060976) (lf 28087851) (lf 28087851)) (lf 212269)) (node (node (lf 14642600485) (lf 17338547066910) (lf 14642600485) (lf 14642600485)) (node (lf 15192072783) (lf 5992631513925640) (lf 15192072783) (lf 15192072783)) (node (lf 17343762993) (lf 9023168513626180) (lf 17343762993) (lf 17343762993)) (lf 217441))) (node (node (node (lf 9293625257364484) (lf 14594742986782) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 64309909) (lf 16520352668716) (lf 64309909) (lf 64309909)) (node (lf 108235) (lf 8174888844025876) (lf 108235) (lf 108235)) (lf 9024343486091448)) (node (node (lf 6414433838244998) (lf 30115938380) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16793237037) (lf 7472855764734010) (lf 16793237037) (lf 16793237037)) (node (lf 62247653) (lf 6626779413372970) (lf 62247653) (lf 62247653)) (lf 67500769)) (node (node (lf 60640903) (lf 8738251655375896) (lf 60640903) (lf 60640903)) (node (lf 14116229701) (lf 8883534293954656) (lf 14116229701) (lf 14116229701)) (node (lf 16806894125) (lf 8601228238968880) (lf 16806894125) (lf 16806894125)) (lf 220475)) (node (node (lf 8468057615) (lf 8457052359783454) (lf 8468057615) (lf 8468057615)) (node (lf 63292113) (lf 8315212405953544) (lf 63292113) (lf 63292113)) (node (lf 32408720081) (lf 9023998784497774) (lf 32408720081) (lf 32408720081)) (lf 205711))) (node (node (node (lf 9505146765057542) (lf 32263430188) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 25683644055) (lf 7893829671742510) (lf 25683644055) (lf 25683644055)) (node (lf 115421) (lf 7330053738222628) (lf 115421) (lf 115421)) (lf 65918651)) (node (node (lf 79507) (lf 16522790363232) (lf 79507) (lf 79507)) (node (lf 50165431) (lf 8741142436823098) (lf 50165431) (lf 50165431)) (node (lf 61197991) (lf 8175716430542890) (lf 61197991) (lf 61197991)) (lf 215971)) (node (node (lf 61174437) (lf 8880226095370264) (lf 61174437) (lf 61174437)) (node (lf 20748875) (lf 14523744937002) (lf 20748875) (lf 20748875)) (node (lf 12885191691914318) (lf 8317830188539960) (lf 12885191691914318) (lf 12885191691914318)) (lf 214345)) (node (node (lf 32123999887) (lf 8458426749328414) (lf 32123999887) (lf 32123999887)) (node (lf 8599858840176788) (lf 8386818101245960) (lf 8599858840176788) (lf 8599858840176788)) (lf 125557) (lf 215971)))) (node (node (node (node (lf 34311) (lf 12528862129176) (lf 34311) (lf 34311)) (node (lf 10770410849977362) (lf 16516057685036) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 23374361) (lf 6626363338413070) (lf 23374361) (lf 23374361)) (lf 126583)) (node (node (lf 47000211) (lf 14594749278262) (lf 47000211) (lf 47000211)) (node (lf 127673) (lf 8883527583068206) (lf 127673) (lf 127673)) (node (lf 58983) (lf 8386821859342372) (lf 58983) (lf 58983)) (lf 9024618898766012)) (node (node (lf 25443865) (lf 8736602387921944) (lf 25443865) (lf 25443865)) (node (lf 11267803498704944) (lf 8881881805275208) (lf 11267803498704944) (lf 11267803498704944)) (node (lf 33481411273) (lf 8175030041076784) (lf 33481411273) (lf 33481411273)) (lf 199973)) (node (node (lf 25010198178) (lf 8882974874460184) (lf 25010198178) (lf 25010198178)) (node (lf 32132404879) (lf 16246171031632) (lf 32132404879) (lf 32132404879)) (node (lf 15195755089) (lf 9023167439884348) (lf 15195755089) (lf 15195755089)) (lf 218453))) (node (node (node (lf 10231303) (lf 17343520503832) (lf 10231303) (lf 10231303)) (node (lf 64322227) (lf 14595394670636) (lf 64322227) (lf 64322227)) (node (lf 65385113) (lf 8389842563551246) (lf 65385113) (lf 65385113)) (lf 17345860153)) (node (node (lf 77335) (lf 14595415386184) (lf 77335) (lf 77335)) (node (lf 33738815147) (lf 17341768308790) (lf 33738815147) (lf 33738815147)) (node (lf 100003) (lf 9018903879504934) (lf 100003) (lf 100003)) (lf 17346916977)) (node (node (lf 117413) (lf 11977609993240) (lf 117413) (lf 117413)) (node (lf 101959) (lf 17350626701388) (lf 101959) (lf 101959)) (node (lf 62248651) (lf 8176266991667248) (lf 62248651) (lf 62248651)) (lf 201009)) (node (node (lf 89647) (lf 7893277768440862) (lf 89647) (lf 89647)) (node (lf 15192072777) (lf 7329637663262728) (lf 15192072777) (lf 15192072777)) (node (lf 6633810031208865840) (lf 8389851421921360) (lf 6633810031208865840) (lf 6633810031208865840)) (lf 204131))) (node (node (node (lf 70279) (lf 17068644167710) (lf 70279) (lf 70279)) (node (lf 16792832002196) (lf 16521157978156) (lf 16792832002196) (lf 16792832002196)) (node (lf 104091) (lf 7331288541329428) (lf 104091) (lf 104091)) (lf 9024343214502072)) (node (node (lf 14955029) (lf 33874049100) (lf 14955029) (lf 14955029)) (node (lf 66419387) (lf 8880230658773050) (lf 66419387) (lf 66419387)) (node (lf 64346853) (lf 8174891796815914) (lf 64346853) (lf 64346853)) (lf 34560406257)) (node (node (lf 43862665) (lf 7260782894543896) (lf 43862665) (lf 43862665)) (node (lf 5911824443228325896) (lf 14311926571016) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6561611630827837484) (lf 9023166097707058) (lf 6561611630827837484) (lf 6561611630827837484)) (lf 215361)) (node (node (lf 23802500775) (lf 7261745772531742) (lf 23802500775) (lf 23802500775)) (node (lf 108227) (lf 7330462296989704) (lf 108227) (lf 108227)) (lf 32408707761) (lf 215409))) (node (node (node (lf 45956751) (lf 33874049068) (lf 45956751) (lf 45956751)) (node (lf 8668436978558102) (lf 7894104549651502) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 49759) (lf 9018903611069476) (lf 49759) (lf 49759)) (lf 16807942717)) (node (node (lf 49100435) (lf 17347415701600) (lf 49100435) (lf 49100435)) (node (lf 50163375) (lf 8883529193680954) (lf 50163375) (lf 50163375)) (node (lf 8671741968485542) (lf 9020141366966314) (lf 8671741968485542) (lf 8671741968485542)) (lf 200969)) (node (node (lf 61170313) (lf 16513104910360) (lf 61170313) (lf 61170313)) (node (lf 14654151237) (lf 14526160865322) (lf 14654151237) (lf 14654151237)) (node (lf 63299307) (lf 9023441780922424) (lf 63299307) (lf 63299307)) (lf 212301)) (node (node (lf 32128196239) (lf 8458839066191902) (lf 32128196239) (lf 32128196239)) (node (lf 6165082517612825622) (lf 8175849306094600) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 13097123365570644) (lf 199555)))) (node (node (node (node (lf 99975) (lf 13770107686936) (lf 99975) (lf 99975)) (node (lf 49114803) (lf 24447577132) (lf 49114803) (lf 49114803)) (node (lf 31765065) (lf 8385994272825358) (lf 31765065) (lf 31765065)) (lf 65400563)) (node (node (lf 18969802318852) (lf 13770116599866) (lf 18969802318852) (lf 18969802318852)) (node (lf 8471737907) (lf 8457055581008950) (lf 8471737907) (lf 8471737907)) (node (lf 120549) (lf 8176265381054500) (lf 120549) (lf 120549)) (lf 67499711)) (node (node (lf 18979) (lf 12802238994456) (lf 18979) (lf 18979)) (node (lf 104131) (lf 14596199980108) (lf 104131) (lf 104131)) (node (lf 65397481) (lf 8386548592046128) (lf 65397481) (lf 65397481)) (lf 197927)) (node (node (lf 16105367754402) (lf 12803044300830) (lf 16105367754402) (lf 16105367754402)) (node (lf 16383207115918) (lf 6624438387743752) (lf 16383207115918) (lf 16383207115918)) (node (lf 15195742769) (lf 9023579756747836) (lf 15195742769) (lf 15195742769)) (lf 218455))) (node (node (node (lf 43851399) (lf 13424767036446) (lf 43851399) (lf 43851399)) (node (lf 49640085) (lf 17344184225836) (lf 49640085) (lf 49640085)) (node (lf 47643) (lf 6204151675507732) (lf 47643) (lf 47643)) (lf 6777925770114281528)) (node (node (lf 41759383) (lf 16519560749128) (lf 41759383) (lf 41759383)) (node (lf 8809175004832938) (lf 8740317266225206) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 27576901) (lf 6909078489036838) (lf 27576901) (lf 27576901)) (lf 33880689)) (node (node (lf 10351222040579618) (lf 8737701899557912) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 52792967) (lf 8882982122217550) (lf 52792967) (lf 52792967)) (node (lf 62772907) (lf 8317829114798128) (lf 62772907) (lf 62772907)) (lf 202035)) (node (node (lf 8468586023) (lf 7471615056047134) (lf 8468586023) (lf 8468586023)) (node (lf 32401366729) (lf 6626087655197704) (lf 32401366729) (lf 32401366729)) (node (lf 32409246417) (lf 9023582441102416) (lf 32409246417) (lf 32409246417)) (lf 204137))) (node (node (node (lf 78473) (lf 26894700588) (lf 78473) (lf 78473)) (node (lf 15986880051) (lf 17072526508076) (lf 15986880051) (lf 15986880051)) (node (lf 25475669) (lf 9023162071175188) (lf 25475669) (lf 25475669)) (lf 129787)) (node (node (lf 12664958429320) (lf 17070130262094) (lf 12664958429320) (lf 12664958429320)) (node (lf 16545327) (lf 17067426224186) (lf 16545327) (lf 16545327)) (node (lf 64342693) (lf 6627329169190954) (lf 64342693) (lf 64342693)) (lf 17694793523424)) (node (node (lf 61170343) (lf 8738526533284888) (lf 61170343) (lf 61170343)) (node (lf 31325522569) (lf 14522665423892) (lf 31325522569) (lf 31325522569)) (node (lf 17349582640356) (lf 8175718309591096) (lf 17349582640356) (lf 17349582640356)) (lf 222127)) (node (node (lf 25682075303) (lf 8739489411272734) (lf 25682075303) (lf 25682075303)) (node (lf 15725791765) (lf 7330599735944200) (lf 15725791765) (lf 15725791765)) (lf 9023792654438576) (lf 199029))) (node (node (node (lf 14179607584390) (lf 14594747181102) (lf 14179607584390) (lf 14179607584390)) (node (lf 14970393) (lf 8880229048160302) (lf 14970393) (lf 14970393)) (node (lf 33866321) (lf 6697147352768548) (lf 33866321) (lf 33866321)) (lf 6849983639568037948)) (node (node (lf 113301) (lf 17349563185264) (lf 113301) (lf 113301)) (node (lf 32317) (lf 16519547361352) (lf 32317) (lf 32317)) (node (lf 12674635349150820) (lf 8317003675764778) (lf 12674635349150820) (lf 12674635349150820)) (lf 208137)) (node (node (lf 15966584522888) (lf 7895475986406424) (lf 15966584522888) (lf 15966584522888)) (node (lf 11688645606021706) (lf 16795916888106) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32409231023) (lf 7331843665856572) (lf 32409231023) (lf 32409231023)) (lf 210255)) (node (node (lf 8386960926004366) (lf 8741138678726686) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 111255) (lf 8177086256685064) (lf 111255) (lf 111255)) (lf 65399539) (lf 213919)))) (node (node (node (node (lf 9703941) (lf 26212341784) (lf 9703941) (lf 9703941)) (node (lf 63796915) (lf 13768878748716) (lf 63796915) (lf 63796915)) (node (lf 56994505) (lf 8316450161850382) (lf 56994505) (lf 56994505)) (lf 126707)) (node (node (lf 40184467) (lf 15419384053818) (lf 40184467) (lf 40184467)) (node (lf 5660817894048293930) (lf 7472855227863094) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 120551) (lf 9021514951204900) (lf 120551) (lf 120551)) (lf 65920703)) (node (node (lf 84643) (lf 14588952205336) (lf 84643) (lf 84643)) (node (lf 11427678725) (lf 16521157978188) (lf 11427678725) (lf 11427678725)) (node (lf 120427) (lf 7331292299425840) (lf 120427) (lf 120427)) (lf 208167)) (node (node (lf 8199099941) (lf 14589757511710) (lf 8199099941) (lf 8199099941)) (node (lf 13040393805) (lf 6202638236395528) (lf 13040393805) (lf 13040393805)) (node (lf 17343765073) (lf 8317830993846334) (lf 17343765073) (lf 17343765073)) (lf 207763))) (node (node (node (lf 70153) (lf 21918947358) (lf 70153) (lf 70153)) (node (lf 64320149) (lf 33317492780) (lf 64320149) (lf 64320149)) (node (lf 113363) (lf 9018901463585812) (lf 113363) (lf 113363)) (lf 33484559065)) (node (node (lf 48049811) (lf 27700010060) (lf 48049811) (lf 48049811)) (node (lf 8809174868251802) (lf 8742241411588150) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 28625445) (lf 8386822127777830) (lf 28625445) (lf 28625445)) (lf 33878625)) (node (node (lf 45960839) (lf 12527365811224) (lf 45960839) (lf 45960839)) (node (lf 14112034373) (lf 8882982927523924) (lf 14112034373) (lf 14112034373)) (node (lf 121453) (lf 8319478382252080) (lf 121453) (lf 121453)) (lf 198969)) (node (node (lf 8468059687) (lf 7049677465744414) (lf 8468059687) (lf 8468059687)) (node (lf 63283919) (lf 6626362533106696) (lf 63283919) (lf 63283919)) (node (lf 32409244337) (lf 8601373194116200) (lf 32409244337) (lf 32409244337)) (lf 199021))) (node (node (node (lf 11279883) (lf 30107549740) (lf 11279883) (lf 11279883)) (node (lf 8470160935) (lf 17350626701356) (lf 8470160935) (lf 8470160935)) (node (lf 32815701) (lf 6485628801799204) (lf 32815701) (lf 32815701)) (lf 128755)) (node (node (lf 14868143221896) (lf 16521179750484) (lf 14868143221896) (lf 14868143221896)) (node (lf 16539167) (lf 7895892866672698) (lf 16539167) (lf 16539167)) (node (lf 29150759) (lf 9019866489057322) (lf 29150759) (lf 29150759)) (lf 203659)) (node (node (lf 48587429) (lf 7472851201331224) (lf 48587429) (lf 48587429)) (node (lf 8177644761352328) (lf 14527769911332) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33885903588) (lf 9020143246014520) (lf 33885903588) (lf 33885903588)) (lf 204101)) (node (node (lf 23533014671) (lf 16513910216734) (lf 23533014671) (lf 23533014671)) (node (lf 32939281045) (lf 6909074462504968) (lf 32939281045) (lf 32939281045)) (lf 9023792384942256) (lf 203659))) (node (node (node (lf 46472841) (lf 17065826906158) (lf 46472841) (lf 46472841)) (node (lf 21456597838872) (lf 7895891256059950) (lf 21456597838872) (lf 21456597838872)) (node (lf 17622442815696) (lf 8315628480913444) (lf 17622442815696) (lf 17622442815696)) (lf 34560407277)) (node (node (lf 5155429569463331854) (lf 6132958833949720) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16020017) (lf 7895482428857416) (lf 16020017) (lf 16020017)) (node (lf 12674635349149768) (lf 8388197054193706) (lf 12674635349149768) (lf 12674635349149768)) (lf 199957)) (node (node (lf 87595) (lf 7895888303269912) (lf 87595) (lf 87595)) (node (lf 14919441935) (lf 16246162642992) (lf 14919441935) (lf 14919441935)) (node (lf 62758575) (lf 9020693538703420) (lf 62758575) (lf 62758575)) (lf 218447)) (node (node (lf 29647407) (lf 8883525435584542) (lf 29647407) (lf 29647407)) (node (lf 126663) (lf 9021511193108488) (lf 126663) (lf 126663)) (lf 66450165) (lf 221565))))) (node (node (node (node (node (lf 17925) (lf 26212325400) (lf 17925) (lf 17925)) (node (lf 123569) (lf 14179586563116) (lf 123569) (lf 123569)) (node (lf 25473621) (lf 8174063404992526) (lf 25473621) (lf 25473621)) (lf 66448085)) (node (node (lf 27963497608) (lf 13770115551286) (lf 27963497608) (lf 27963497608)) (node (lf 65368759) (lf 8881878315614254) (lf 65368759) (lf 65368759)) (node (lf 52837) (lf 7331290688813092) (lf 52837) (lf 52837)) (lf 9024618900871388)) (node (node (lf 25543126158) (lf 7469964983286808) (lf 25543126158) (lf 25543126158)) (node (lf 33845809) (lf 8458844703336520) (lf 33845809) (lf 33845809)) (node (lf 65393383) (lf 8601227433662506) (lf 65393383) (lf 65393383)) (lf 220447)) (node (node (lf 5372024290913567754) (lf 8741137873420312) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 6020685853485730830) (lf 16246165788732) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195757137) (lf 9021518172430396) (lf 15195757137) (lf 15195757137)) (lf 212309))) (node (node (node (lf 69127) (lf 16514591809560) (lf 69127) (lf 69127)) (node (lf 64320179) (lf 17067426214956) (lf 64320179) (lf 64320179)) (node (lf 59093657) (lf 8317824551395342) (lf 59093657) (lf 59093657)) (lf 16271600233)) (node (node (lf 55915157) (lf 26894702664) (lf 55915157) (lf 55915157)) (node (lf 25416263339) (lf 15417615620150) (lf 25416263339) (lf 25416263339)) (node (lf 120483) (lf 9023439096567844) (lf 120483) (lf 120483)) (lf 34424347838)) (node (node (lf 20079520533026) (lf 6415533324393496) (lf 20079520533026) (lf 20079520533026)) (node (lf 30654171842) (lf 17347405463628) (lf 30654171842) (lf 30654171842)) (node (lf 6525512327493358634) (lf 9020142172272688) (lf 6525512327493358634) (lf 6525512327493358634)) (lf 216365)) (node (node (lf 14645748269) (lf 6415534129699870) (lf 14645748269) (lf 14645748269)) (node (lf 13040392777) (lf 6203737748031496) (lf 13040392777) (lf 13040392777)) (node (lf 15194169905) (lf 9023443391535172) (lf 15194169905) (lf 15194169905)) (lf 218465))) (node (node (node (lf 18151611830790) (lf 15415081746462) (lf 18151611830790) (lf 18151611830790)) (node (lf 12944004434068) (lf 17070110579756) (lf 12944004434068) (lf 12944004434068)) (node (lf 128723) (lf 8315626333429780) (lf 128723) (lf 128723)) (lf 9024343486083256)) (node (node (lf 78361) (lf 32263430220) (lf 78361) (lf 78361)) (node (lf 32799277) (lf 7895068232945722) (lf 32799277) (lf 32799277)) (node (lf 64344805) (lf 6697148158074922) (lf 64344805) (lf 64344805)) (lf 67498737)) (node (node (lf 8104935922943110) (lf 8878989144779800) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 14112033289) (lf 8883536441438320) (lf 14112033289) (lf 14112033289)) (node (lf 15195216429) (lf 9023440707180592) (lf 15195216429) (lf 15195216429)) (lf 209815)) (node (node (lf 14914706983) (lf 8738527338591262) (lf 14914706983) (lf 14914706983)) (node (lf 16522794081480) (lf 9018899852973064) (lf 16522794081480) (lf 16522794081480)) (lf 32408720049) (lf 209263))) (node (node (node (lf 41754247) (lf 33328787500) (lf 41754247) (lf 41754247)) (node (lf 33201942183) (lf 8738254608165934) (lf 33201942183) (lf 33201942183)) (node (lf 66435797) (lf 8174478674646052) (lf 66435797) (lf 66435797)) (lf 129661)) (node (node (lf 95899) (lf 17072537792608) (lf 95899) (lf 95899)) (node (lf 25684696735) (lf 8881879926227002) (lf 25684696735) (lf 25684696735)) (node (lf 62770855) (lf 8316453919946794) (lf 62770855) (lf 62770855)) (lf 220075)) (node (node (lf 61164169) (lf 14176633788440) (lf 61164169) (lf 61164169)) (node (lf 61710027) (lf 14524550246442) (lf 61710027) (lf 61710027)) (node (lf 12885191691914286) (lf 9021517635559480) (lf 12885191691914286) (lf 12885191691914286)) (lf 216393)) (node (node (lf 25681546895) (lf 8739901728136222) (lf 25681546895) (lf 25681546895)) (node (lf 8600133718083732) (lf 9020136803563528) (lf 8600133718083732) (lf 8600133718083732)) (lf 16808995413) (lf 217465)))) (node (node (node (node (lf 9739) (lf 13424765463576) (lf 9739) (lf 9739)) (node (lf 10774259678340642) (lf 17065815596076) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 25473609) (lf 8315213211259918) (lf 25473609) (lf 25473609)) (lf 31780467)) (node (node (lf 47001235) (lf 15419383005238) (lf 47001235) (lf 47001235)) (node (lf 65368729) (lf 7049680686969910) (lf 65368729) (lf 65368729)) (node (lf 58987) (lf 8597928093448228) (lf 58987) (lf 58987)) (lf 8918858818762940)) (node (node (lf 49695) (lf 8877339877325848) (lf 49695) (lf 49695)) (node (lf 35395) (lf 8742243827507272) (lf 35395) (lf 35395)) (node (lf 65393381) (lf 6627329974497328) (lf 65393381) (lf 65393381)) (lf 204069)) (node (node (lf 16105367754402) (lf 8883524630278168) (lf 16105367754402) (lf 16105367754402)) (node (lf 16383207118022) (lf 17620560576592) (lf 16383207118022) (lf 16383207118022)) (node (lf 15195755057) (lf 8390123615475772) (lf 15195755057) (lf 15195755057)) (lf 210263))) (node (node (node (lf 37556871) (lf 26213898270) (lf 37556871) (lf 37556871)) (node (lf 47008405) (lf 15420031537196) (lf 47008405) (lf 47008405)) (node (lf 8741146621743256) (lf 5992633124538388) (lf 8741146621743256) (lf 8741146621743256)) (lf 6777925770117435480)) (node (node (lf 14430743) (lf 14595423774792) (lf 14430743) (lf 14430743)) (node (lf 25145726619) (lf 8880642438765622) (lf 25145726619) (lf 25145726619)) (node (lf 8530729332999330) (lf 6486041387098150) (lf 8530729332999330) (lf 8530729332999330)) (lf 17346916961)) (node (node (lf 85543) (lf 7471064494922776) (lf 85543) (lf 85543)) (node (lf 20746823) (lf 8459670142369870) (lf 20746823) (lf 20746823)) (node (lf 62248619) (lf 8317004481071152) (lf 62248619) (lf 62248619)) (lf 203057)) (node (node (lf 6589011495) (lf 8878440194268190) (lf 6589011495) (lf 6589011495)) (node (lf 11829656495364168) (lf 8174062599686152) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 6633810030940430384) (lf 9023170124238928) (lf 6633810030940430384) (lf 6633810030940430384)) (lf 199017))) (node (node (node (lf 52761223) (lf 17339227109406) (lf 52761223) (lf 52761223)) (node (lf 16792833575060) (lf 17070915889196) (lf 16792833575060) (lf 16792833575060)) (node (lf 128667) (lf 8316450967156756) (lf 128667) (lf 128667)) (lf 128635)) (node (node (lf 7656974857) (lf 14596229081166) (lf 7656974857) (lf 7656974857)) (node (lf 129725) (lf 14593515624506) (lf 129725) (lf 129725)) (node (lf 62245573) (lf 8315629286219818) (lf 62245573) (lf 62245573)) (lf 34560406241)) (node (node (lf 61165221) (lf 7471889128649752) (lf 61165221) (lf 61165221)) (node (lf 5912387943877871624) (lf 14527762571272) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 34020383467) (lf 6697974670850104) (lf 34020383467) (lf 34020383467)) (lf 217409)) (node (node (lf 25682075307) (lf 7472852006637598) (lf 25682075307) (lf 25682075307)) (node (lf 124627) (lf 8174887233413128) (lf 124627) (lf 124627)) (lf 34557252305) (lf 216433))) (node (node (node (lf 54345359) (lf 13767291998254) (lf 54345359) (lf 54345359)) (node (lf 8668024526163094) (lf 8738529486074926) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 48719) (lf 6274934884556836) (lf 48719) (lf 48719)) (lf 6849983639570143324)) (node (node (lf 79509) (lf 17347405463619) (lf 79509) (lf 79509)) (node (lf 50163359) (lf 14183076239432) (lf 50163359) (lf 50163359)) (node (lf 119401) (lf 8316591358901290) (lf 119401) (lf 119401)) (lf 201993)) (node (node (lf 61174409) (lf 17062862821400) (lf 61174409) (lf 61174409)) (node (lf 5984586550283113540) (lf 14527771484202) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 63299303) (lf 6909218880781372) (lf 63299303) (lf 63299303)) (lf 215373)) (node (node (lf 6697148857535630) (lf 8740314044999710) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 111315) (lf 7331836686534664) (lf 111315) (lf 111315)) (lf 13097123769010260) (lf 201607)))) (node (node (node (node (lf 99987) (lf 20421035544) (lf 99987) (lf 99987)) (node (lf 48064147) (lf 15417615608876) (lf 48064147) (lf 48064147)) (node (lf 23368217) (lf 6909075267811342) (lf 23368217) (lf 23368217)) (lf 127735)) (node (node (lf 9716662359303172) (lf 14182433463354) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8471737899) (lf 8738530559816758) (lf 8471737899) (lf 8471737899)) (node (lf 124645) (lf 8317002870458404) (lf 124645) (lf 124645)) (lf 67497711)) (node (node (lf 20003) (lf 13764315338776) (lf 20003) (lf 20003)) (node (lf 100933) (lf 15420836846668) (lf 100933) (lf 100933)) (node (lf 63296201) (lf 9019867294363696) (lf 63296201) (lf 63296201)) (lf 200999)) (node (node (lf 6588487205) (lf 13765120645150) (lf 6588487205) (lf 6588487205)) (node (lf 16383071587470) (lf 7328125834763272) (lf 16383071587470) (lf 16383071587470)) (node (lf 17343765097) (lf 9023992073611324) (lf 17343765097) (lf 17343765097)) (lf 210267))) (node (node (node (lf 52240007) (lf 13425303909406) (lf 52240007) (lf 52240007)) (node (lf 64322233) (lf 27669338156) (lf 64322233) (lf 64322233)) (node (lf 63051) (lf 6485626654315540) (lf 63051) (lf 63051)) (lf 6777925769845846072)) (node (node (lf 40185479) (lf 16519569137736) (lf 40185479) (lf 40185479)) (node (lf 8809175004832922) (lf 8459666921144374) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 27576869) (lf 7331290957248550) (lf 27576869) (lf 27576869)) (lf 33880673)) (node (node (lf 10351220965000198) (lf 8878439388961816) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 54365831) (lf 8883531878035534) (lf 54365831) (lf 54365831)) (node (lf 65918635) (lf 8388197859500080) (lf 65918635) (lf 65918635)) (lf 205107)) (node (node (lf 6589009423) (lf 7893827524258846) (lf 6589009423) (lf 6589009423)) (node (lf 54894281) (lf 7329775102217224) (lf 54894281) (lf 54894281)) (node (lf 32409246385) (lf 9023994757965904) (lf 32409246385) (lf 32409246385)) (lf 207209))) (node (node (node (lf 52769417) (lf 51157036) (lf 52769417) (lf 52769417)) (node (lf 8470687271) (lf 17347405463596) (lf 8470687271) (lf 8470687271)) (node (lf 25475661) (lf 6203878945082404) (lf 25475661) (lf 25475661)) (lf 66451187)) (node (node (lf 14863981684872) (lf 17345008171086) (lf 14863981684872) (lf 14863981684872)) (node (lf 16545311) (lf 17342305179706) (lf 16545311) (lf 16545311)) (node (lf 60132005) (lf 8175441552633898) (lf 60132005) (lf 60132005)) (lf 197891)) (node (node (lf 48582281) (lf 8879264022688792) (lf 48582281) (lf 48582281)) (node (lf 8177645701663940) (lf 14522669618212) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32274502884) (lf 8316455798995000) (lf 32274502884) (lf 32274502884)) (lf 198981)) (node (node (lf 32124526247) (lf 8880226900676638) (lf 32124526247) (lf 32124526247)) (node (lf 6128983214411523140) (lf 6627324605788168) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 8495820645179568) (lf 200053))) (node (node (node (lf 73353) (lf 15416559452206) (lf 73353) (lf 73353)) (node (lf 31748663) (lf 14591905011758) (lf 31748663) (lf 31748663)) (node (lf 6345578553394901072) (lf 6908253586874404) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 6849877879488034876)) (node (node (lf 113341) (lf 17349571573872) (lf 113341) (lf 113341)) (node (lf 16544305) (lf 17069305272392) (lf 16544305) (lf 16544305)) (node (lf 12674084653025352) (lf 9020691122784298) (lf 12674084653025352) (lf 12674084653025352)) (lf 203023)) (node (node (lf 15967658264712) (lf 8458425944022040) (lf 15967658264712) (lf 15967658264712)) (node (lf 11688645606021700) (lf 17620550615082) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62772943) (lf 8176268602279996) (lf 62772943) (lf 62772943)) (lf 213327)) (node (node (lf 8386960926002318) (lf 8881876168130590) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 108231) (lf 8317823746088968) (lf 108231) (lf 108231)) (lf 34021435093) (lf 215421)))) (node (node (node (node (lf 18092549) (lf 14182424550424) (lf 18092549) (lf 18092549)) (node (lf 63792787) (lf 24984450092) (lf 63792787) (lf 63792787)) (node (lf 65385173) (lf 8386818906552334) (lf 65385173) (lf 65385173)) (lf 64874167)) (node (node (lf 40184467) (lf 16518895689786) (lf 40184467) (lf 40184467)) (node (lf 5660817894048293914) (lf 7895067696074806) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 124647) (lf 8319476771639332) (lf 124647) (lf 124647)) (lf 64872127)) (node (node (lf 85667) (lf 15413589071896) (lf 85667) (lf 85667)) (node (lf 5840188786643076100) (lf 17070915889228) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29153899) (lf 8175717235849264) (lf 29153899) (lf 29153899)) (lf 197931)) (node (node (lf 14641550885) (lf 15414394378270) (lf 14641550885) (lf 14641550885)) (node (lf 15187877453) (lf 6624850704607240) (lf 15187877453) (lf 15187877453)) (node (lf 17343765041) (lf 8177094309748804) (lf 17343765041) (lf 17343765041)) (lf 211297))) (node (node (node (lf 18145165446148) (lf 26213914654) (lf 18145165446148) (lf 18145165446148)) (node (lf 49629845) (lf 33855412268) (lf 49629845) (lf 49629845)) (node (lf 113355) (lf 6486038971179028) (lf 113355) (lf 113355)) (lf 33484559033)) (node (node (lf 41758343) (lf 28496930892) (lf 41758343) (lf 41758343)) (node (lf 96829) (lf 8882978900992054) (lf 96829) (lf 96829)) (node (lf 30722629) (lf 9020140830095398) (lf 30722629) (lf 30722629)) (lf 33874529)) (node (node (lf 60645031) (lf 7471614250740760) (lf 60645031) (lf 60645031)) (node (lf 14114132551) (lf 8883532683341908) (lf 14114132551) (lf 14114132551)) (node (lf 14657821229) (lf 8389847126954032) (lf 14657821229) (lf 14657821229)) (lf 201017)) (node (node (lf 6319525391) (lf 12803049026590) (lf 6319525391) (lf 6319525391)) (node (lf 32405562057) (lf 6907837511914504) (lf 32405562057) (lf 32405562057)) (node (lf 34557255377) (lf 9023997979191400) (lf 34557255377) (lf 34557255377)) (lf 209261))) (node (node (node (lf 73231) (lf 30115938348) (lf 73231) (lf 73231)) (node (lf 5588619561984091158) (lf 6556823522405422) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32815693) (lf 6626366291203108) (lf 32815693) (lf 32815693)) (lf 128747)) (node (node (lf 14868143220872) (lf 17070935568468) (lf 14868143220872) (lf 14868143220872)) (node (lf 8471211551) (lf 8458842824288314) (lf 8471211551) (lf 8471211551)) (node (lf 62771943) (lf 6697972791801898) (lf 62771943) (lf 62771943)) (lf 205711)) (node (node (lf 46484105) (lf 7895063669542936) (lf 46484105) (lf 46484105)) (node (lf 8177645701663880) (lf 16246159497252) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 122479) (lf 8316593237949496) (lf 122479) (lf 122479)) (lf 209221)) (node (node (lf 32123999911) (lf 17063668127774) (lf 32123999911) (lf 32123999911)) (node (lf 8600134121530564) (lf 7331286930716680) (lf 8600134121530564) (lf 8600134121530564)) (lf 30729779) (lf 211321))) (node (node (node (lf 90761) (lf 17068648362030) (lf 90761) (lf 90761)) (node (lf 94903) (lf 8458841213675566) (lf 94903) (lf 94903)) (node (lf 30256771280) (lf 9019315927932964) (lf 30256771280) (lf 30256771280)) (lf 34560404205)) (node (node (lf 25677344399) (lf 6555171302161432) (lf 25677344399) (lf 25677344399)) (node (lf 31289) (lf 8458432386473032) (lf 31289) (lf 31289)) (node (lf 33483510503) (lf 8599303288299562) (lf 33483510503) (lf 33483510503)) (lf 205077)) (node (node (lf 7931189803) (lf 8458838260885528) (lf 7931189803) (lf 7931189803)) (node (lf 14918915599) (lf 16795918460976) (lf 14918915599) (lf 14918915599)) (node (lf 8460704723606702) (lf 8177093236006972) (lf 8460704723606702) (lf 8460704723606702)) (lf 221519)) (node (node (lf 29647405) (lf 12530312829996) (lf 29647405) (lf 29647405)) (node (lf 102039) (lf 8319473013542920) (lf 102039) (lf 102039)) (lf 65399525) (lf 211867))))) (node (node (node (node (node (lf 5639) (lf 11979106311192) (lf 5639) (lf 5639)) (node (lf 91699) (lf 14591904996396) (lf 91699) (lf 91699)) (node (lf 23374409) (lf 8314800894396430) (lf 23374409) (lf 23374409)) (lf 64342741)) (node (node (lf 13380115) (lf 26220206134) (lf 13380115) (lf 13380115)) (node (lf 33468804761) (lf 8742240337846318) (lf 33468804761) (lf 33468804761)) (node (lf 51779) (lf 8175715625236516) (lf 51779) (lf 51779)) (lf 9024618900871356)) (node (node (lf 13078081645710) (lf 7892177451498520) (lf 13078081645710) (lf 13078081645710)) (node (lf 66105) (lf 8459669337063496) (lf 66105) (lf 66105)) (node (lf 33483510501) (lf 9023439901874218) (lf 33483510501) (lf 33483510501)) (lf 203041)) (node (node (lf 5372024291182003210) (lf 8881875362824216) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 32132931275) (lf 16795921606716) (lf 32132931275) (lf 32132931275)) (node (lf 15195757105) (lf 8319479992864828) (lf 15195757105) (lf 15195757105)) (lf 214357))) (node (node (node (lf 3936775) (lf 16518886776856) (lf 3936775) (lf 3936775)) (node (lf 49637029) (lf 26863505452) (lf 49637029) (lf 49637029)) (node (lf 65385161) (lf 8388193296097294) (lf 65385161) (lf 65385161)) (lf 17345866345)) (node (node (lf 55915157) (lf 14183098522696) (lf 55915157) (lf 55915157)) (node (lf 25684698795) (lf 16517131442230) (lf 25684698795) (lf 25684698795)) (node (lf 124611) (lf 6626366559638566) (lf 124611) (lf 124611)) (lf 33619041470)) (node (node (lf 10280714512909316) (lf 6556270813797400) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 15696547384002) (lf 17074673999948) (lf 15696547384002) (lf 15696547384002)) (node (lf 62773995) (lf 8316592164207664) (lf 62773995) (lf 62773995)) (lf 210223)) (node (node (lf 14645746213) (lf 6556271619103774) (lf 14645746213) (lf 14645746213)) (node (lf 15187876425) (lf 6625950216243208) (lf 15187876425) (lf 15187876425)) (node (lf 6633810031209926736) (lf 9023993147353156) (lf 6633810031209926736) (lf 6633810031209926736)) (lf 220075))) (node (node (node (lf 18151611830788) (lf 15419376713758) (lf 18151611830788) (lf 18151611830788)) (node (lf 16792833582244) (lf 17344989535276) (lf 16792833582244) (lf 16792833582244)) (node (lf 108187) (lf 6627326216400916) (lf 108187) (lf 108187)) (lf 8777846451450040)) (node (node (lf 3361483273) (lf 33337176140) (lf 3361483273) (lf 3361483273)) (node (lf 96955) (lf 8458018190561338) (lf 96955) (lf 96955)) (node (lf 61196997) (lf 6908254392180778) (lf 61196997) (lf 61196997)) (lf 67498721)) (node (node (lf 46485157) (lf 7049676660438040) (lf 46485157) (lf 46485157)) (node (lf 14114132489) (lf 14522662278152) (lf 14114132489) (lf 14114132489)) (node (lf 16805829165) (lf 8316454993688626) (lf 16805829165) (lf 16805829165)) (lf 211265)) (node (node (lf 14910508559) (lf 8879264827995166) (lf 14910508559) (lf 14910508559)) (node (lf 43603) (lf 6486037360566280) (lf 43603) (lf 43603)) (lf 34557254353) (lf 211313))) (node (node (node (lf 45948551) (lf 33337176108) (lf 45948551) (lf 45948551)) (node (lf 6697699689188502) (lf 8878992097569838) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 113365) (lf 8315216164049956) (lf 113365) (lf 113365)) (lf 17346914925)) (node (node (lf 41760403) (lf 17072546181216) (lf 41760403) (lf 41760403)) (node (lf 50165423) (lf 8742241948459066) (lf 50165423) (lf 50165423)) (node (lf 64868007) (lf 8386822664648746) (lf 64868007) (lf 64868007)) (lf 211867)) (node (node (lf 48587401) (lf 14588952221720) (lf 48587401) (lf 48587401)) (node (lf 31461054146) (lf 14525087119402) (lf 31461054146) (lf 31461054146)) (node (lf 6597218146260130862) (lf 9023166903013432) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 218441)) (node (node (lf 32128196263) (lf 8880639217540126) (lf 32128196263) (lf 32128196263)) (node (lf 61017) (lf 6909211901459464) (lf 61017) (lf 61017)) (lf 13097123769017444) (lf 219513)))) (node (node (node (node (lf 4650039322884967428) (lf 13425302336536) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10774259140674578) (lf 17340694551596) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 31769177) (lf 6486038165872654) (lf 31769177) (lf 31769177)) (lf 31780455)) (node (node (lf 7400970914441363) (lf 16517144830006) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 65368729) (lf 12806270252086) (lf 65368729) (lf 65368729)) (node (lf 6381115388755739682) (lf 9020140561659940) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 9024618093459644)) (node (node (lf 49689) (lf 11977602127896) (lf 49689) (lf 49689)) (node (lf 101059) (lf 8882981316911176) (lf 101059) (lf 101059)) (node (lf 61197001) (lf 6697698719199280) (lf 61197001) (lf 61197001)) (lf 207141)) (node (node (lf 31452649122) (lf 11978407434270) (lf 31452649122) (lf 31452649122)) (node (lf 14321487285390) (lf 16799283079276) (lf 14321487285390) (lf 14321487285390)) (node (lf 17343766097) (lf 8601229849581628) (lf 17343766097) (lf 17343766097)) (lf 213335))) (node (node (node (lf 43848327) (lf 13423693290526) (lf 43848327) (lf 43848327)) (node (lf 64317093) (lf 16519547359276) (lf 64317093) (lf 64317093)) (node (lf 47691) (lf 6203739358644244) (lf 47691) (lf 47691)) (lf 6777925770117435448)) (node (node (lf 14433815) (lf 15420049113160) (lf 14433815) (lf 14433815)) (node (lf 33737762475) (lf 7895892329801782) (lf 33737762475) (lf 33737762475)) (node (lf 28627557) (lf 6626778876502054) (lf 28627557) (lf 28627557)) (lf 33880697)) (node (node (lf 13838868007) (lf 7893276963134488) (lf 13838868007) (lf 13838868007)) (node (lf 54366919) (lf 8741145121177678) (lf 54366919) (lf 54366919)) (node (lf 65920747) (lf 8387373225773104) (lf 65920747) (lf 65920747)) (lf 197939)) (node (node (lf 6589011471) (lf 6556821374921758) (lf 6589011471) (lf 6589011471)) (node (lf 11829658509416520) (lf 8314800089090056) (lf 11829658509416520) (lf 11829658509416520)) (node (lf 32409246441) (lf 8390126299830352) (lf 32409246441) (lf 32409246441)) (lf 201065))) (node (node (node (lf 27017941639) (lf 17343522076702) (lf 27017941639) (lf 27017941639)) (node (lf 93751) (lf 17345794844716) (lf 93751) (lf 93751)) (node (lf 17209452237978) (lf 9020138414176276) (lf 17209452237978) (lf 17209452237978)) (lf 32831035)) (node (node (lf 14955017) (lf 15420854419534) (lf 14955017) (lf 14955017)) (node (lf 97855) (lf 15418152491066) (lf 97855) (lf 97855)) (node (lf 62245541) (lf 8597104265027626) (lf 62245541) (lf 62245541)) (lf 34560402145)) (node (node (lf 48587431) (lf 7894101596861464) (lf 48587431) (lf 48587431)) (node (lf 31327621829) (lf 14311929716744) (lf 31327621829) (lf 31327621829)) (node (lf 34020383461) (lf 6909080904955960) (lf 34020383461) (lf 34020383461)) (lf 219457)) (node (node (lf 23802500751) (lf 7895064474849310) (lf 23802500751) (lf 23802500751)) (node (lf 108179) (lf 8315624722817032) (lf 108179) (lf 108179)) (lf 34557252273) (lf 218023))) (node (node (node (lf 54353551) (lf 13770113454126) (lf 54353551) (lf 54353551)) (node (lf 8668436978551958) (lf 8879266975478830) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 48671) (lf 6486041118662692) (lf 48671) (lf 48671)) (lf 6849983639570143292)) (node (node (lf 96923) (lf 17347424090208) (lf 96923) (lf 96923)) (node (lf 50159263) (lf 14595394672712) (lf 50159263) (lf 50159263)) (node (lf 16270021193) (lf 7331841249937450) (lf 16270021193) (lf 16270021193)) (lf 204041)) (node (node (lf 12668049639560) (lf 17337741776920) (lf 12668049639560) (lf 12668049639560)) (node (lf 11687544482993220) (lf 15971283161130) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 63299279) (lf 8316593774820412) (lf 63299279) (lf 63299279)) (lf 216397)) (node (node (lf 8386960926004390) (lf 8881051534403614) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 111303) (lf 8316999112361992) (lf 111303) (lf 111303)) (lf 34022484723) (lf 211325)))) (node (node (node (node (lf 26080781446) (lf 21917374488) (lf 26080781446) (lf 26080781446)) (node (lf 63794867) (lf 17066889341996) (lf 63794867) (lf 63794867)) (node (lf 31765017) (lf 7331287736023054) (lf 31765017) (lf 31765017)) (lf 65400551)) (node (node (lf 18977855382532) (lf 14594750326842) (lf 18977855382532) (lf 18977855382532)) (node (lf 8202774059) (lf 13768342933558) (lf 8202774059) (lf 8202774059)) (node (lf 117443) (lf 8177090014781476) (lf 117443) (lf 117443)) (lf 67497663)) (node (node (lf 22051) (lf 20421040152) (lf 22051) (lf 22051)) (node (lf 11428729413) (lf 16520352668748) (lf 11428729413) (lf 11428729413)) (node (lf 65393353) (lf 6697973597108272) (lf 65393353) (lf 65393353)) (lf 202023)) (node (node (lf 8200149547) (lf 21226346526) (lf 8200149547) (lf 8200149547)) (node (lf 107089) (lf 8383657005292552) (lf 107089) (lf 107089)) (node (lf 15195230801) (lf 8176268870715454) (lf 15195230801) (lf 15195230801)) (lf 212315))) (node (node (node (lf 52252295) (lf 13765814292510) (lf 52252295) (lf 52252295)) (node (lf 48581269) (lf 30089975852) (lf 48581269) (lf 48581269)) (node (lf 63003) (lf 6626364143719444) (lf 63003) (lf 63003)) (lf 33485083321)) (node (node (lf 48050839) (lf 17069324955720) (lf 48050839) (lf 48050839)) (node (lf 8809175004828826) (lf 8741141899952182) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 30726757) (lf 8175715893671974) (lf 30726757) (lf 30726757)) (lf 17345864289)) (node (node (lf 10351222038742022) (lf 6556820569615384) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8106588688450694) (lf 8741145926484052) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61707947) (lf 8599304093605936) (lf 61707947) (lf 61707947)) (lf 210231)) (node (node (lf 14911036967) (lf 8456777481874462) (lf 14911036967) (lf 14911036967)) (node (lf 32405562063) (lf 6204150064894984) (lf 32405562063) (lf 32405562063)) (node (lf 34557255401) (lf 8390129521055848) (lf 34557255401) (lf 34557255401)) (lf 209257))) (node (node (node (lf 103049) (lf 28496930860) (lf 103049) (lf 103049)) (node (lf 7664848407) (lf 17074673999916) (lf 7664848407) (lf 7664848407)) (node (lf 32817757) (lf 6626091413294116) (lf 32817757) (lf 32817757)) (lf 66451179)) (node (node (lf 14868143221908) (lf 15421659725908) (lf 14868143221908) (lf 14868143221908)) (node (lf 16543279) (lf 7473268081597498) (lf 16543279) (lf 16543279)) (node (lf 29151847) (lf 8316179042037802) (lf 29151847) (lf 29151847)) (lf 199555)) (node (node (lf 61174439) (lf 13764316401688) (lf 61174439) (lf 61174439)) (node (lf 7614145052117128) (lf 14523474927652) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33885903594) (lf 8386824543696952) (lf 33885903594) (lf 33885903594)) (lf 200005)) (node (node (lf 25682075279) (lf 14589757528094) (lf 25682075279) (lf 25682075279)) (node (lf 6128138514200037396) (lf 7331012052807688) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 9023792654426288) (lf 205173))) (node (node (node (lf 90767) (lf 15419380908078) (lf 90767) (lf 90767)) (node (lf 16255315481) (lf 15416541878318) (lf 16255315481) (lf 16255315481)) (node (lf 34553051857) (lf 7330466055086116) (lf 34553051857) (lf 34553051857)) (lf 6849983638762731580)) (node (node (lf 29577262228) (lf 17350645315704) (lf 29577262228) (lf 29577262228)) (node (lf 32313) (lf 17344184227912) (lf 32313) (lf 32313)) (node (lf 12674634408839240) (lf 8177090820087850) (lf 12674634408839240) (lf 12674634408839240)) (lf 206095)) (node (node (lf 15967660887176) (lf 8739900922829848) (lf 15967660887176) (lf 15967660887176)) (node (lf 106063) (lf 14525088692272) (lf 106063) (lf 106063)) (node (lf 62772911) (lf 8317006091683900) (lf 62772911) (lf 62772911)) (lf 215375)) (node (node (lf 90673) (lf 8742238190362654) (lf 90673) (lf 90673)) (node (lf 126675) (lf 8388192490790920) (lf 126675) (lf 126675)) (lf 66448115) (lf 217469)))) (node (node (node (node (lf 9710085) (lf 14594741413912) (lf 9710085) (lf 9710085)) (node (lf 8527424342803602) (lf 14593515615276) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 56994457) (lf 9020137608869902) (lf 56994457) (lf 56994457)) (lf 126695)) (node (node (lf 76435) (lf 17068651507770) (lf 76435) (lf 76435)) (node (lf 5660817894048289818) (lf 8458017653690422) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 118467) (lf 8389845516341284) (lf 118467) (lf 118467)) (lf 34425400558)) (node (node (lf 87715) (lf 16513104893976) (lf 87715) (lf 87715)) (node (lf 5840189336398889988) (lf 17345794844748) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28628523) (lf 8316454725253168) (lf 28628523) (lf 28628523)) (lf 199979)) (node (node (lf 14645746219) (lf 16513910200350) (lf 14645746219) (lf 14645746219)) (node (lf 13040393801) (lf 7328538151626760) (lf 13040393801) (lf 13040393801)) (node (lf 15195218481) (lf 8317831799152708) (lf 15195218481) (lf 15195218481)) (lf 213345))) (node (node (node (lf 9293625257364484) (lf 14182426123294) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 64322213) (lf 14596199980076) (lf 64322213) (lf 64322213)) (node (lf 128733) (lf 6626776460582932) (lf 128733) (lf 128733)) (lf 34559349433)) (node (node (lf 48053911) (lf 28505319500) (lf 48053911) (lf 48053911)) (node (lf 16021037) (lf 8883528656810038) (lf 16021037) (lf 16021037)) (node (lf 30722597) (lf 8388196517322790) (lf 30722597) (lf 30722597)) (lf 67500793)) (node (node (lf 48057991) (lf 7893826718952472) (lf 48057991) (lf 48057991)) (node (lf 14114132549) (lf 8742247048732768) (lf 14114132549) (lf 14114132549)) (node (lf 15195228717) (lf 8600953361059888) (lf 15195228717) (lf 15195228717)) (lf 205113)) (node (node (lf 14910510631) (lf 7471889933956126) (lf 14910510631) (lf 14910510631)) (node (lf 59089609) (lf 7330049980126216) (lf 59089609) (lf 59089609)) (node (lf 34557255345) (lf 8601373730987116) (lf 34557255345) (lf 34557255345)) (lf 197999))) (node (node (node (lf 10615537167) (lf 32255041580) (lf 10615537167) (lf 10615537167)) (node (lf 5588619561984085014) (lf 7049404735319086) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59095765) (lf 6696735035905060) (lf 59095765) (lf 59095765)) (lf 128699)) (node (node (lf 15482395) (lf 17345813477460) (lf 15482395) (lf 15482395)) (node (lf 25684700847) (lf 8740317803096122) (lf 25684700847) (lf 25684700847)) (node (lf 64869095) (lf 6909079025907754) (lf 64869095) (lf 64869095)) (lf 207763)) (node (node (lf 61170341) (lf 8458013627158552) (lf 61170341) (lf 61170341)) (node (lf 8177645701662856) (lf 14522670142502) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 15195741743) (lf 7331843128985656) (lf 15195741743) (lf 15195741743)) (lf 211273)) (node (node (lf 25681548943) (lf 17338547083294) (lf 25681548943) (lf 25681548943)) (node (lf 7755433910044820) (lf 8175711867140104) (lf 7755433910044820) (lf 7755433910044820)) (lf 64349875) (lf 213369))) (node (node (node (lf 107145) (lf 17343526271022) (lf 107145) (lf 107145)) (node (lf 48590489) (lf 8740316192483374) (lf 48590489) (lf 48590489)) (node (lf 34418833624) (lf 6627328363884580) (lf 34418833624) (lf 34418833624)) (lf 34560404189)) (node (node (lf 21381065870) (lf 7047752515075096) (lf 21381065870) (lf 21381065870)) (node (lf 31281) (lf 8739907365280840) (lf 31281) (lf 31281)) (node (lf 32407670473) (lf 9021515756511274) (lf 32407670473) (lf 32407670473)) (lf 206101)) (node (node (lf 5370334616419582986) (lf 8740313239693336) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 6020685853485732934) (lf 14526165583932) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 123505) (lf 8317830725410876) (lf 123505) (lf 123505)) (lf 201041)) (node (node (lf 20905766181932) (lf 12805191785516) (lf 20905766181932) (lf 20905766181932)) (node (lf 126615) (lf 5992632319232014) (lf 126615) (lf 126615)) (lf 65399509) (lf 11222520970264))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1800a010973e121845a11b97f25e997ae25e8bba1088e5e3988dae36c8f5a3e98e2a2d88bce31497e60a6976a12882612d8ccca3348aa65fd8afe2d88b825fb97e63149bf9194c61e1948ab20548c0a3d94f7b07e979608d969a3de97ea0cc977e07ac58e07a81de701832229a889d3ded69a16681ea07784b22ac4f7711f97f13d9c61e1948ab21a188ca20d87c13c8cbba043812e1088df239dcfd63974dff11197a536fcdbe3ec4dcf28e89ae2a4891e3dd8fd63d44d0f343887e3474dc7187865101bc06e2004dc332d8bc12f6ceb62b4cf863eb496f0d581fa5e582360db875e5fb46d73708f791afcfd6389454b0cc834a152977d14acaa212cca52295889d12bce263f58e510ddc182137430f39483fd0c2cfda38f41fb0a3830e5fc86d607e97d20c397f20c2852612b430b0c283765df438b07285690ddd76a0ad97ae07e97d212a830e5fc822a25b973e08d82be11797e65e989b204384163988db238a82660d5838a700430b0ad97ae07e97d25da84aa0c397f208a896e5cf837614a82be11797e65e989b2043826670a841507ec30e5fc84b211f97ba5fa81fa5df833e28f976a08a896e5cf82b65eb845e5e9810e128852e1058e6636d8e42704830907ec30e5fc976a25b82b65eb82360e682be11797e65e984a25cf97a604389b208a969a0c783162518a6e299852215497ee1058e6236c8e2a09986be0e3804a5ca802e04787fa07e871a03944b30c397f212c86d711f97b912cc30e5fc976a08a896e5cf82b65eb823612c977e0af845e5f997a626c810e128852e1058e6236c8e2a6df9c0d19dce5e3f58e7512cca5a0e6831d12bc45e5e9430f5da8dfe0c382be5f9430f70997a611397ba08a89b212b8cca3358cd25fa97f62678b922a98a362938a5a5fb977e0df80ee5ca80b66df8e2a36c8e3e0c385860c144af0ad97ae26c8c52258896e5cf8f6627b86726e38bda3e98dae38982b65eb8c52258896e5cf89b23d989ee19c9b8e2f68fae36e8eb627984b212b84aa1a186765f6468718789aa192467725b973e19c9b8e0ad97ae31489625f48bc65a796965a6861a18a80421a1867619087d63c68f223738dc63ce8eee70d94fe2b497ea1b58a8a2ca88ea52797f636694912b4cf7e2bf89b25a7899e2aa8a362938a5a5fb977e5f89b7e2b486c61c054ff2bf89b252682562a297ea2aa8a4e296977e5f89b7e53f83ae5ca5b8f1e887a65f68fab18789aa1934f670ad97ae314896225b973e3d78db23ea8bda1e887a65f68eab18789aa1944e7b296832137fd76a25b973e0ad97ae0af97e62588c5226c8dfe1e887a65f6861e26a864e19c89ee3d98dba39f9b8d37fd76a0af97e626c82b65eb8c52258896e5cf8dfe5f6861e26a8e7a27b86721924e7b08a8f5a3d78dae36c8e2637d86be0008e7937fc2be5f989b20ad97ae314896208a896e5cf804237f8afe2798f5a3d78dae36c8e2637d86be39ec01204b4dff25b973e010862a18682be5f989b20ad97ae314896208a8dfe36b8e260999b8e39e8db23ab8faa18f8eaa2f65b8f6e397ad3aadc265e98cca3aa97ea335844e5ee4eab2678aa62938a5a5f84dff18689623aa8f5a3e986422798bda2a08cca2ab97e936fcdbe37f5c3723387c970ccfd638e5c270ad97ae128822a2ee896e5cf810e1078e5e36b8e760af97e63149b8f6e384f525bc2b65eb896e5fa899e0a382be11e845a121976a5f997ba5e997f208a89b212889622ee9c263328cd25fd8b922a98a4e29697ee5df837e14b9c2f099841a70ace2a3f68e6125bc47a11684865ee97a65fc8cd625b9c272ee82320ad97ae0a382be5da97e61288c522f38fa636b8e2639786be708c0121075c1f20d9c1b23387c13accfb63ac5c170e68315704c0b6703c0ee5ca5c0b11c97f1701ca6e0c8454b15297b9700d7ee6ffca660c75bfb26b89e52adc8be20c88f92abcaae2498ab56dfc22e015837a09a4e033fe8e016ddc9ba28c5b736dd9b7e6dc8b066de5b776df9b756fdc74e2779b516fccc4e6fc5b8701489b209a5b7f6df8b2a2c09b856dfdb7e2c49b816fccb2a33396896fbc2ee0b7899228c5beb2ef898a3045be73f08fc63a55be30cb852e4ff5bdf3f28ecb3e78ec96f6d76a5e5835a5df5bd7210877e23e5bd347f92122779215032c0ca6f357e36f4837e5fb867e5f85bd35df867e5de5bcf07081fd6f2ca662be4327153843e25083256f1ca6a0c75bc315c8cc73318cc22565bbf19886660a246bf26c826d1acc6be1f786b11edc61e1ed89a21944a5f2988a5e2275bbb071802d06dc85206d5bb73cf89f73f98f0927cc9f624289f16eccfe63cf4ef71b186dd372cdca3bd5baf32f8d453bfccb2346475f299832506ec3160c781ca29a8a6e22741a706e87e606945671a0863a1d78eae3f68efd158c56622685616eac3d20a25ba72628a316e8c1d20805b9f20b84ee3185b9b2c58b0a6c35b936e493e608493096e5c1c20805b93087821a4855b8f5cf81965eb5b8b089824d) (ReplayFast.packedGroup 6 0x2565cf72209cf32268d193b1cfc63b15ceb2a79ce9732dcca1a45cef2309c3573aca9a2565ce705980aa06a5ce31cc946d737cca61779cb1736c8c236788fd735cade34f8d461fd8c4217880de38257e7197876a5f95cd33088c6538bc5da38b5ccf2b780da34f87f63825ccb3b98ebd1ebc78e1eb5cc72d69cc33f08fc63e55cbf35f8c2a3225cbb2f18c6972dc7fa06a4f173d38f153b9cffa3b954ff08f94fd72ccd822b88d453e6cf9e3e65caf3018d1972acc2a3504e531748e513f8cc62134c4d23f85ca73d98e91728dc7a3185c9f074820d726c8ca3465c972b88da5713c792233815271344d33f98fbd133c4ce1ff84d106bc14a05b883e06b5c9321f888215a5c8f1e38bca1ec5c8b30287c1721c0ce0424e3b1718e39720c42613f849171fc0aa06d5c7b27d8fbd71dc09200b5c730709c6f05f85da0805c1f1e49c1d36acdaa12e4e6f3fe8e6d3ecc8ce3ec5c6b2bb9c5936acdaa39b5c670519c630729c41717c13e00b4f1b3fe8f1a1f55c5b30d8c3e2565c573448d16714ca4e2658aa9706c7927065c4f20f87c13a8cea63a85c4b15e812207b5c470519c43234859a07b4ef33e78ef170fcca63505c3b30288ca3445c371e189016e8c5d26e85c2f3619c2b23088fd709c826708c9de3195c1305181a5703c81a1d588e9702c79a2275c0302481356fec8463de4e0b1dd87252d8c7922d84c2f3a98e09309cc2e30989596f8c14200b5bdb2348cb21658d116eccffa39b84b96e3cade1c657f732e8cb62564dc31e68dc15fcc38269057ef32f85d235357e7036871d5f8c7921f047bb1e487b93d2cf4e3d257db2348d095f4ca4e2d78dcd5ebc5de399cae23524a0f2838e652bccaee2bc89595e9cbe62fe89595e5cc9e1608ce15dac0ea06a573f2348d155cacad62b689595a7c85606b56972159695398c85639840cb05e80c95a6c84e2888c915a5c14606b816205a802d53fca5a0c750c305181ed3ecc14a07b413704d802d3ebc8c63e0c84636388fd3dec8c623f4f7719786b93d9cfe63f84f631a68f0b3c28ec33f98ec13c3cfc63c345c3170817e6e84e5f2118e5d3d5c16606b4f2326e8d3d39adbb23f84e6730a89fa2568cba2b58d3d398c16e06b4bdf2f78bf22564e5f2308d9a23f4e5b3d28f4e3f34e530599ba1390c83a322424f011824d0eec3ba6ff4e3f0208e273898fd637449d327489ce2004e3b32f8e2f3108d4137fc96231389e5373c9862aa4db72968aa9094c2260944db338b8fb63e08ac9325c9c63254daf30a8801325c0660a24c87290838202d83052d8c8be1f0496f2138a2e323454b2318901151c99612dc8d2344439f0e7831d108c6be3844303199802d0bfc61a1e9863d07ec836200400b00282925eb81fa1819795005cc861f88c95003ce5a3ed8f61002c96e11197a60038e4236d8e6625b801607e9bda002854a151400b5da80165df822e07e9bda25b82c65f989b20038e3e36c8e2a09984b65f49b7e5ca8e3a36b8e5200297960f597ee2c683fd003d76a25b82c65f989b200581fa6f6977e002800e14b84625ee400f08b83020bf891a003801a09a9c2a108496f00581fa6f6976a5df822e00297ae25b8b625e984a20998e2a36c8e3e3988dce5ee852e334891a0c04dcf005977e08b847a5cf810e1078bba3dd4b6307e97ae37f979525bc91607e80166f6976a5df822e3978b625ee844e11e97a65cf8dce043800e25b4b6307e8b625eb4e5f07e976a5eb979612897a637fc44e17d97b9152c5221524dcf00581fa6f6976a5df822e002891224589b20c197e638f8e420b18db236d97ae38a8e661289c220984dab3fe8fb925bc41e70a8261007cdaa0074547005977e07e979611884465ee9be25e9401707e979608d80165eb85f617a97ba5f4847a151847e113973e5fc97a60438bba08c8dce5da896e128841e3988db238a826626d97ee0f0875d373c0165eb81fa5e585ea5f485f65ee854608d83b20c54dbb0ed80660c789360a24cd70758569334c22a1288419005ccd22998015334c2925da822a0b197e600281fa5e597ee2c6846211c84465ee97f25e989622ee801629697ea2ea8cd64308dcd005c01614882360c8401737f80161524bcf2348d19152c2925da822a11c846e5fc973e2ee810e10840170a4976a0b197e626c8e6236c8e2a15281fa5e58236005836e700401770282925da8e6236c8e2a08a82c65f989b209a80161528e6a36e8f5608d89622ee891e28d831d152c22a0d5826609a84b601597d20ef9729002c1fa5e582360028926264899e26997e65fa97f20cc834a5df97ba0c783220d5852215285465e997d208c8bba2f397ae0a4976a26c84b670b4bcf07e9796002899e5fa834a5ee83325df892608d832215185ea5f4400b07e97963de97ba00297f211c85f65eb400b3de97ba07e97960d297ea0cb977e29682360c885220c783565a686525f6800a2f397ae0a482c6111846e5da86b25e9973e08a9b8e3c84bcf07e8b6317d9795002c002)) (q (ReplayFast.packedGroup 6 0x7afc32a0d183426725ebb0cd833a68f49c320789c17adc0de04249c3204882e4bd49bf27089be200566f202881620392b9208d2fe208966d08bc22e0ca824d7acc3360d099a17abc62e1eb5eab22d88ba58e4e5b3188e5a2355ea71db89017a8c8127a7cbca22d9ca10c2c30a3955e9b3ef8f66338857a07b476719787661ae41b702c850605b81b579cc1ca79c5e9737186a97a4cbca3184a232138a221aa5d9b2039d997a3c6262275e8b2698c116ebcae26eb5e872828ca97a0ca1a0055e7f5fd8d3d79ec2760b75e772938959109c1ca1099e7332f856979bdb8a3ae8e2179ac84a3de5e672898015798c99a192466f19b8801797c84a70b4cdb3f78cd9765c8b23bd9d961ea4fcf3278f291f5c7d63f34e873a18ff5796c83e05288ce1ef9d065f85e5714481a5794ccbe3535e4f1fd86b9792c65e1c65e473cd8ec63f05d1f2a79d1d790c6c63ca5e3f1f887fe06a5d2f2348bc674b464f268864d78ec65a3e75e372158a261478c91763c8a6202874a18b9d8d78cc0d200b5e2f2349cf1107c0661075cf3710859a73c5e2b215851a186459332c8592346483b3628839186cc2a1865cbf215851e2fd9cbd789c0a60695e230328135787cd7e3299e1b30a8d3d785ca1a2565e130599bcd783c87607b5e0b3bc8f45781c14677b5e0321a86e577fc16a7595dfb1fb889d77dcaba3535df32938aa977bc51a0695deb18a8bc61ee5de71668d153d8c62e22c8f621eb5ca372887b1778c1521ef5ddf7438cd9776ced61ba5dd711d846a07b5dd32f187a9135c17e31085da1355dcf31085da3535dbf072859632c9dbd772c5d2771ccbe3505d930728cbe7645dc31e8862e1919b49381cef23815dbf3458d1222789962958aa976eca761ba5db71fd8c9130ecc3a10b8bc1157c55e22746571958f1976cccbe2274f0b2629ba624ec93a304442b3c287a905dc17610a4a5f29787161b35cd313b9cd176bc65e1c75dab1968701769c9962a94da32118da22415da32319bd53dbc1823db5bb76ed87a974fc0ae2138a2e74f5d9f3b586e5766c62e1eb86da765cede3c45d9334f870e2275d8f1eb89f63cf88d575dc0ca75d5d0322c862e74087ad762c83270b5d871bf8b4e760cdca3e85d7f0548c1175eced63bd4ec31a48ec21b65d7703c9d4975cc17200b5d6f1f99bcd75acfea338442b10a811d741c9a21925c7b71e87a9735c8c23618901733c846708c8c623e5bff05c811d6eacca63514ffb35b9c213f1cd863f14fe726386493f8c2720fa4fdb09c84dd0ddc27e0dd4fc33f08c593f5cd5a2f29b9d3f1cc4270f4fc31f486913edcca634f4beb2fa8d3d3e7c6c61bf4f8b10984cd3e1c2721334f7f28b86b13dcc98e1934f6f05d802d3d4c73a2a08ed31b686fe3b98ed1186cd8a741456718685653d3c8ae3f84ea77339cd506ec23e06e4a0f3628a0d0c9c2420c9424f260824d36ec23e36e48eb08f9bfd098c22a098441f08e9ba908cc232107441b08c8419105c232105426b08a8269099c22a099430708b830518ec61a18e463f186863d190c61a190424b08982491c0c8da1c047b31e387b11eac78e1ea48d723588e907dc8de07d470b23687091bfc8da1bf470723687053a1cea63a148733d388711f5cf4e1f54ecf3d38ecd376cfb63764eaf3f68ead37dcfda37d4e173f68e153b7cf9e3b74e4b3e78e493cdcfc63f04a4b3f98a493c9cfe63c94ed73f98ed5391cfe63914f2b3fe8f293a0cffa3a04e4f3fe8e4d3a2ce8a3e24f333a28f6d3aece8a3ae4def3cd8ded378cf363784e7f3e18e7d37ecf8637e491f3f5891d007cfd60074f2f3f58f7d292cf72292491f3d4891d21ccf3221c4f2b3ca88713c9cf2e21c47d73c987d53c7cf1e1f55cef26c826f08a826d703c8d67035ce707081660805b9f3089b9d72ccd9e73b5bc72149ce5398cca672c450f1438e61325c23a3254c8708b8c850e7c23e0e743bb08f83b96efc23a6ef575708f9bc51d7c23e1d7464f187864d2f0c79a2f0411f1e7811d0a2c23a0a2431708f83151f2c7921f247bf1e487bd1f1c7921f146cf18986cd191c61e191464b187864919bc62219b431b08f83190c8c23e0c8431f08f831d002c00a5d5443f090843d370cc363704e7b08f8e79701c23e7015d6700b813605881a9758c8c670d5d5f2319d5b21088fd755cd526fe5d532318786364890120ecc2a32447c320e88ce1e481521f05d4f03280ea752c02e751c1726f35d431d48a826d85d3f197876a1ae4bff1b186d91f0cbfe1f05d3b2348bf674c5d3703581d217282053c8c15a12f4c0330f8f212facc022fa972974ccca674bc59a3445d2b3479d1e3455d272fb9729748c8ce6f881ed722c8ce1e481527225d1f2a69c59347ca9e3018d1d746c1c20329d177179c41744cff23b8cf4e3b85d0f3c58ff1742c65a3bd86963b0cec23b55d073228c922f98a0d740cf0a1a45cff1de89053f8c81e3568fe233841af13f81ad6f9dbe61855cfb1d58b5532bcea21854cab32b8caa) (ReplayFast.packedGroup 6 0x6a50c3072858e43060ff21288c603f88f978bc0b27955dbb76e9e2d1a6c74e1a65daf23381ca1638fcb05481ed1ebc6c21b192e6037876a76b469b22c862e20b9c262778fbe3f289f63b287ae064869983ec57e0fe861583dc73a1b18a82277a0e577dca8277d8cdd7a8d2fa4ad92e22a089de1d386c61969d85712c8127be9c4a7a860f3210876223e60ef2a08a8e4cf60eb02686661ac86b61da87da7b45ddb22c9c2618b9dda3ef5df7209874e3fa8fee3cd8f9a77d60e720988ba2f2862e7918eda1b65df72a089de31a86062d64f2b19686c61e388b218b86923af8ee63ca86fe3269df5836c8c683660e322e8bca18b9796743dd0e1ea60df1dc9bde1f788f96f7c0de2bd87255f8d7e221b8bc618a8c6a6f78691836c83205497e1835c73a2d45f071e09f05834c77223e87de1f9871e22581fd833c8b27ab60cb05e811200b60c70fe8a8a15f9a2e3419a4d7b5c8ba7b54ffb2068ff9297c87a2974f632038f61740c80e74041eb08f81e9194c99a194562f1d5962d7e8c7467e85ebb0ca9eb9208c9c22085cd320b9cd17b8c8c67b85e172299e150e8ca660e85edf20b9edd109c5c6109424f089824d705c23e705486f20c886d830c72619a802d82fcf9a2d660bb30f8c365fd972a35141fb1e481f9109c58e10960b7297889d3b4c6c63b44f531b188ba3d460b31879de32339de17e9c6c67e960af35a8d7647b4daf1e586222158dad82ac5827b55ee70709ee5829c72a1e260a32fd8d0d827d9f2699832e6bf50c742a90d64658a8a47a50ab42a8a822a390c542ad18a2a190a9143c146143609b2f29b817e0c8ce7e0609720c88be1ee6093187a08f20c88be778608b1878622210877e02b86ad821cbca6de60831879f8181fcbca7775cf323481523029cf181ec0b281660776d49a622c39b5581cc8d281bcd1681ac94624b8aa9819cca6345606341489de4095f6322a9f617dbdf6e471605f1e0a049816c61e18888521ad4553154889d815c8d2189879645dc1ca32c889d454d1761cd874a454517745d873e4525f8320f9f81814cca61898796234a04f070889d812c61e18880aa21486ad811c7766e3c6261889b8d288c61e1888a2174ecd7a74e44b716684b51efc8ce1ef604321587961888c3205b880180fc2164145d3b2568d724738d523599d3a477603b084908d80dcd8a7865f9b7e68aa22948d3d785c80a2355ddf22d9dde1ec486f22f87bd14dc5ce771453314d886e14c4cef2829e15337ccde2188ced80cca862d45fb32999fb180bc99a371456b116856980ac3ce0bb6027090823e15c60234829b8708692f512bc05612b422b08a9b85807c27601c601b7fe8251805c21e47c60130849339803c21208692393bdc8263bd600b3cb8f59801ce1e3788079800c07a0498df63755fff0209ffb3788e1d70cc9362aa4c8711c8d1128fce1270c8c850c1ca3e0c144231089fe57fdc0527f74e5739583fd7fcc05209b5fef2c69feb26b89e97f9c0560e39fdd7f8c19e01e5fdf26d82697edc0b67ed5fdb13e8fd97f5c9b209a5fd311c84d97f3c26a27a9fcb3cc8e357f1c8563245fc30ed831d7efc32a7eec0366e2439f296839d7edca420d883fe0c283057ebc0567eb5fb30f1831d7ebc9b212bc36a0ff84ae09a5fab0208ebb3ae8de57e9c65a1cf87017e7d17e45e802d58bdf9e579873e58b47571d487557e8c73a1d095e11d5c7461d595d97e7c7361d295f97e6ca4e2a85d433589d417e5c62e1d39b3d1a9c6a63dc5f93206873e2355f8f20688ae2355f8b05288ce20f87be5f889a219280aa77f81a97e1c99e2aa43a30e8831d7e0c14a1ef5f7f3e68f453bdc74a3bd5f7b19f95e5665d996671990e0ca9a39665d9960cb8342632599763c83366655f77126811610f5f7303b81021c75f6320787527d8573f329973d7dbd1ce2779161639d98a639833668b5f6b7da9f6e45a87524525f6f1d5874a4625f6b47191621d091a17d9d0924259f6335b8e597d7c2fa66e441f272841d7d6c8be20c88fd1d9ca2a1d95f5722a88d57d4c8aa1d488d57d3c8aa1d288d57d2c23a08d82e57d1c93e2518af97d0c8ce1ee4beb3458bea3445f3f29586cd7cec8361ae5f370c78a662968bad7ccc93628c5f2f3cd8c65619d76e06498652facca67478be97cac9860b943db09d83d9748dbba7485f277168d497c8c0ce00b41cf6e581ce05e802d7c7c1c67c6c09600b5f173278ce17c4d7f671acd4271a8d457c3c0da7c2dd4e0425f0702b8109765cf323884ef718b865a2299d963bd8eda3b58ec63cf869231388d57c0c10a1e086457bfc1d20815ec31f987fa1ad420302b9ec1073c1ce05c82016ffc1ce6ff5efb31884d233b5ef707081ed7bcc9ea7bbc0827bacde23da47071b1870575cc17a75c5ee703582057b8c7722405edf20488264ad47d71f58c657b6cae22e95ed73278a823395cff2109cfd7b4c6ce227487321c8ff17b3cc227a85ecb0c583220f18cba3535ec72a38ce57b0ca2a1e086b1))) (q (q (ReplayFast.packedGroup 6 0x2a089de1d3a0e22d683f64965cd375482124af9cd221092f9734c82622e862e2f287aa3c38fea3ee923d318c8c63185ca37438cdd1b9c6c61d38ff23b886e5709cd866f68cbe231859634589962aa9dbe2939baf1fb8d3d5f8c9de734571f2488af95c3c5ce6eb56fb5c396fa0d2971d0c0c6220c04fbb162a1593c9c1ca07b486f53f857116fc4fa09c85bd210c15221b437713e83751d8c76219788427a54edf3618ca612d8c06231859a3459d523de87e28794c6b3cd8ec631a9dea1a44e7331085d63534e6731085d63994dcb19697e1318cd927a94b933108d3d218ca2a2ea47af1dc8ab519ec32a64740d303482121eb930e32c88d216381ca41090462379c6276b9d1604889c24bd88b2109927e30884ea16c815e7288bc674b859229da02e19e930677692ba0268862173856e0c4a209218c15e308925e53f857210384ba39c8e6e3728fba7318c6684092e519eca7622c878e2a68b922e0a0ea4ae862e7aba10e3c18f123c68ede19e86e11ebc21248e8a8e084858a0349dae27092f62f28cde1098fea49f8f3612fcc2213a8c61034c2124a781be87c904241188de07c923a12f930e1668ca634793062a280d249f8c2213a815e83e8e8e3a48e963808ed63cd81f670980ba4ae9c8a4bd878e22c80ae7d784021eb810a3c9872e2185f5f4a7923a15f925e17883167d740d3084923a4a7a1f212f930e41190423298d1e831a1f248e929e49782fa41190423298d1e4c183fa166857e0c599d666e8d326738abe4b9a21203444bf15f81be327a17e85e925e3f78ff63808e6e3a08ea214f853a0bd840e861927e30884ea05784be83e861607d825a4c183ee02e8ae20f86187175a1861388f85861c5d615fa0fa18593060fb8ae2861617b22ea179886e21a0fd83fa504621b54083f25284d1f16688d23608d167478d1d6ecc40e6ec62172f28ce1884c13e7cbdf2e00b620f09d82e5882caaa261a0e9881c0ce09d840239e83e174acca63609d2a14b6103276876a1ac5d2709fa101034c176710889600b80d219a872a7dc8d326684d1f329859a2348d823479d2612d62033018bee2bc4c0f3039c19725cd427258d4d85fcc9e22ea17d87fca8e0fca12187ec9de1d38b55831d3063108ca61758d42100a0c648e4e631758e61731c73a02f9cc57cbcf6e09f8096034866a01c4b4f2d39d863e587d27cb4ef33bc8f11730c7ce7308b4d87dc2124a761f316a929d87bc2124c161eb24b893e28c49bf26f8a31325c2de32582f1879ddf234f4f63065819e3d861e32d98d3d877c62e4a661db2a28b5976ec1222f19db97dddf761235e7b26182f1624c8ce1f29c1e62486495ecc9322528aa91a8c6a21924b63076889d21bc8322d89d0621b485f0d099491bac09679e46e31b8885e1ba57435d097b1136c7e21f984d9875c2f20b789c66e960bf82f8fed1a7c69e3f95c8f2049c8d863c1ca32f856d6b4da226b48b266b161071f987e2136a10686361d319980a21ad61cf24989423045743065819e5d061cb0be8351871c9a237161c33108d49336cc9e3f38cd9701dc06227a1bf32e8321624c99626687c95ecd89206497b13f3c8de3f361bb204882658161b719986b986cca5a0c6476720d876586bc1524f461ab4bca1a71cd9f55749dd2634f61a3233a153707a151867c996304619b67599a20d098d5865c66a1ca61930be925d863c27e00b40e3038802d862c8ce1f2618709c83dd860c2fa675617f85e85860bea17d85ecc9e85e4177071817585fce8614f617b1619ec585ddb0a67f833e6d861732b78ca674a8d3d85bde226f1616b032802d832e0ca6e561670369bcd858c0ba1ca615f722a02e1ac5e5b0519e596edc74a18b9bb62355e5b20f9e5a3ec809e6ee615b2a38cdd855c14641961531a187c9853c236122614b2f19c4d851c66681f61436ee9d15722c836722613f0be853d84ec27e0bb613713487cd84cc3f61698abe1858b563e68e99776c74e2779dda1f49d0184bc0be780612b2f29c79849c3f60fe921d848c6167298cdd780cabe7319d822d45cc72af87053e2dcc631948632189e0116fc5be3e2611f2a28a8e5744fc71758fc570fcd8670f5e2f2808a125fd599b63d9eba666581b0519e2d603d8366038336606611b188879620061172a28b5177fc7e677f611310c8162047610f69585fe6ba610b68c98ea0d39a59807c0ce199a01d841c24208e84d972dda3269187a661f5a9b1f79cb568ada2a17e86066925a2b68a85fe6ad5a1f68785fa17b860668b5a1f8419a1e17f9a99841c5f21799a19840c66601c607f1ae86ae6a4c98e37151af05291ae46c8135317c5ce14d9c96794452f3298ae23608d3d10ad9fe6a4852e6c2408f20988ba18b8bca10a8691022c08a000808d1f3cc5e1f38c693d8c74e2778f6171ec8b22049c79712cc2213a8bca7125c7b277862e71e8c693f3c1be3f34fdb204a07d05bc5d6310816e1418fd9419c5127895063418906600b416b426909e00b409f05a809e) (ReplayFast.packedGroup 6 0x3558bca20484be74b93fa06d9401281ca1628197f584ac8ae3588a45807c0ae80760ab359a0a9297c8962976113207a1b9833c80e833409f214809d770c6727705dbf2349dbd742c732742456700e856582ac8ba82a5db71f79db5794c5ce794610f2b8a035767c746767610309e82ed1bac4021ba567b22b88a659e5bdf1da9bdd83fccbe072856e06e88ea1fb9e517a3c7967a35e8b7a2848983ddb1e674833269160eb2e3a1e1839c24285360e313c926d3adcdfa3ad4a473278a8629160df1fd80717b6ceae3d7417704f8175702deca0f74cc72568cc670258931019ed9302c59a30281526248d0d82ec65e37c60277829f91721c4027215df778288d5704cdc25ca4eef13f9c11307ceee3b18c1d3f0cca63f04f6313e9df51a6cf621a64d4382e8d4176ec62e76e5caf371a02e72b4ea73608ca6234a0463a9a1727c1c1ca8095ea700d89760944a7718b91851eac4ea13c927d075e1567a981d61ea8a7617e821a08481d61ea80d24b589de19c8c467c18d864b45f071668ca612d9b163009ba529dc21a0848a75306c27e01c4a7703492d627792d2329859a2348d8670b890212d8d161f8872e2f18a763068d3d52ee12649883f248f45b316c94b97a9e1561ea9cb28374e8b3a28e3573ec9de73e5e938779291075dea61ea9e5e7a4413b04e81d57a9de92606821a7a5c0d25785e93084a0de1ea88c26f588e2791c0d24ab5c3f70b87e270f5d6b6f89c1d73cc40a7c15bdf1979bdd730c24208f8561726c4c235050333029c9940ac2124ae4fd30548c0a6249cf137cc0de2b98e09316c84a75a4c1f19687321a54c1b2ae9cc11eec99a26587b9301cd4234f8ae21784b9f24d8aa51f3c9de1f34a471618ce51eccb9e36947ab855821a034853e08492dd016c05a00b46e72049e9118dc5822f29de914fe15614fa0de1b9a0de768821208692764ab9e9613a85b22099d5212f92d63f48ea28388616162922d18ccbca12f453f301a0de1b9a0e6084821a1099d52768929240a90324ab9ea606f85aa1608c9e20989de7a59e464b3878e22d97963f78ff23fa8e823f38f163cd853e14e8a461ea87b2316863218d810e3078c1a2478df1791dda24ab89de2098ab6823872e18a9e4648b8f962a18b597a5cbc62f2a0da7a560e78398c070518c05839e0de08486e67549ea6838c3fa48b60df084821a831c0d24b45f5f00d8251075c1d68445ec72f297957abcc421759c9552ec5b652e5ea708492d537ccdf20495ea323190c17a5c0d24b35e3b2318f253bcc62e3bc9e271cc9e3977dc27231085d61375c8f22d9c8d77adbe61f35dd322d9795396c81e3965d9f0fea03121ac8ba339886a1b65d871e08bb575ac786364890574bc74e3035cc72b79c253bccef27315d0f18b9cc5734e0fe0694c0f22c862e2778c0d731c81222c87a972ecca63475c4b712889d720dc822b78ae253c5c835968af65405c7b051858e7204f271638f251b0ce0205781be16e8fce07d86c28585c2731085c67944c0f2098c0d5f6df821879f893f0cd823a94f2b3298d8214b85e23504ed372986153afcc227be40d385580d1383c65e1daa07d301c5067894bef22e858a7b14b4f0228dda38346a33018bee25640d30348ebe1a882122319da272c8ca63619c2e7d689021f888061cb8d3e2ae8b4e4af8ed24ac4f1372c9c253b4d0224098ca616684b634589962fb8a762bc92520fda12d2d3ced22778b4e3c486c61969d8629d9de53c4d2e218b859a19185fa6bd4b4f2778f121b1865a2d386fe29d8eee5f68f3672e4f134b89d2e71e4ed34ba92fa1b1865a22c862e1bf8ed23ba8a7627d9dd25f64ecb0fea115367cd9e7a94ebf1a88dcb3619ee11a8c6e60849da24b186a22f19d524c5a0da4c08dca13a928a10982121b99da24b19d524c586a22f1a0da4c08dca13a928a18b874e277882623792aa06f8c423b292f21968f2a1a485d63af926a3b99cc53b2dda24b193161d388c61dca0de23e87da49a93164918aae06e8a8a0be99f1372c62e1d389de20992462a283fa3e28b5a1f48fa23b386911a8c6e60849da24b188267549316277874e1a8930222c862e303c7aa3c489f63b28fbe3f046a34c58dca1389da24b1874e277882631188322ada0da8238152303862a1a186a2791a1d64918f960fba1d9372dda24b1874e27788262319c7a4c088321eb815237292f1712ccbe15b8cdb29b86cd1b9dda222e82122319d527348a822109d0e1b992b64ac878e2f286c63369c491b9dede2a088ba277874e2ab86e683d862e2f2a0e648c9e4621a858a75a46e77b786e67678a8232f92e27a892362ae8abe162925a1738e72163927a16c9add767d29a83d92951b9ca8222ea0aa83886e64b85d0f2109cd22a088ba08488c61dca0de7439d9e4ad9c4b4a381ca712842649c5d9f23188fa1f68a8222e89de1d39dda496929a0fd81ca32f8b5a2278f921b09d9d776e12a2f285fa77d5d0f7b781be16a9d0e494a17e48a5d0f22ea0aa3fb8f9a)) (q (ReplayFast.packedGroup 6 0x4904beb145945a5078bea738d4a642e90b635c9cba5284beb516941e35d8d7a43290ce72e94ad232c8ca3298be9516cd6a35794a5507d4aa35d94b5506d41a1cf9ce1506d45a1cd944d347c516347890635d9419347cd1e5075d130869341507c5121779b9235d90bf8049239347d41e34790be177934142fcd5235c9d127f34d1f5079eda35c85127f290be3475fcb084900942fdd5242f4d1f3298d1e084923d7b6c5127b65d132309d1214b5edb0849241507d41e8559fca7b68d5235a9bfa48e85de8045fcf177933d7f2deda35792421779f5f08493417b6d2461779ea30849345507d41e35a89057a1c9862d78aa537bc04e1a280827ba89f1278cdee38c463b259867e2c5863a7b689e1795ca4e2da8aa9773d50235d8d6a5439e1e5444eb72cb8c521a389f104ac7a625c810e04a8a8e3ad5cd3043a12d711c9b20159fcd706c98e5dfc64a7078dc5373cb8a373557b26c977d55dc9b27fc556b27b9eea021554f2508ab1500d40283e553f35c81d5157c55e833536f71b889a773528335c80d13cacc421374f070699e3e1418f29157cf063b99e25156c55a157511f28b99f5366cc2a25b413b366956a4a0813a55e911e796936d4a0c21e4a055272fd859a34384b637f9e8600551232fd8ca635f84b5447cd9a0869569366c13a55e88d21668d9a2fd9576447928279a81463549ef6075936d447c13a4479579366c13a55e859a23888d2448889a0708d124db8d523669576034954d448c13a55e9c464a0911f44791220849d1a4db4a630549c191b3ca621b3413b795956a734928254f95264479122086936e032813a00b5e5754f95267349ea24a05cd354f9526084936e7349cdb17489d1734c2124db953e54981ca32f9ba21fc87fe5fba0d2795553f54f9576736936e086821255a9282051851a7345cdb44791225a79282087956a2318846558dd7623e553f54fa1564a0553f7369f5e5588bca7748ff23c5821e55a88c66f5953e743954d7d7ccca14f936e447912273f9e57087956973fdd762ad5cdb35a8d5e55a8fae55d5ca735d81d570dc7f61ab59f721386b965fc24208e84cd285c96628559230748cbe174856d615c91609b5833671996e0de9831610d9f60de997d5dfc26a7f289e55cbd856610868a5cb544b677868a5df54131a29921503ccca14f540b2fd94071459e651b8c62e1b85367160858a5124c0f4d993624dc936e2f28c0d500dca6291535f47a909214f91e14d3d4b252b853e4cf534b43390d614f905919dc4a219d4d9f0519e5516cc5b2367935e1699349367c5a216b934d16cc5aa16c4b9f2488b9d342c97e7d7490750488bf22f8d9222f89063689419241df5a503940622f9cfe5008d0a5078bca7438f063b98d9e21f878624187e234f8aba2b79e265024d9f70d88bd342c8be73f94027d6940e50188c27368d9e32989021f8940a34fa0ea2ae8d0a2f18ef122fcfae22f9419884ce3a732875e34f5b9b8849b9a6be8b026bf62136c09b122cb9b19858c0ee07f5ebb8589ebe7ae9985858d8e2644833262e467713d8676858620b00c89621a287a618fa1f37b689ed70bcca623481c270b8d861f687e21f98d3e82d9bcd879ca8e2a09495744c7e223f4ceb7448ce984fc81a1d2a17a39ace6a7d54587327858684f603738b889a71b4a0f2838cb680d61e32129c215a7c166051851a5a761df6c8991e0ce99d5813cca62348fb635187ee310a04e1784dff2fe89860054bdb2ca8dfd2f4cc2a35241271b4868218e401b00681250bfc7a60bf8bda2f4475b2c286f61d661db35a94a1875e0ae86ed1de35791cd861e18635a8d5e54161875458d765424423108825114fcd5e14f61733868dfa04b61632ee8231093c03a0938081856c96a094612f128a12d083c89a0834ea73a985963f05e5b0709c451b7ced61b748831dc888136fdc4e11a9e5904ac10e1e98bba04a8dbe2f54eb704a8eb6190614f0438125852d7ca1a29af57fec8d22948a5622781de34446cb1b2872921cc6c61e38871093dffa093405f0bc82e2017828984bc6be39d9ff224582311b7c62e1b760d3231a0b5825c1be05785ba07d5c4b32f9c4915ac47a15a5f630709e8d322c8563225e8b015836a09a49d3070820519bc9d219b5e3732988c23618d11732ca6a0c654172348cb21658d153e5cc423534883036a0d221e88821c78ec31fe81fd31accbe34f4a171a2863922fd41650188be5078d867979c2e32988c27d69d5e7b787e2240940e5008d3e1cb8772277862e2ae940a789865a73248bf505940622e8a823559e365038ab620c88be1cb87721df940a5008a1619686c620989de4878ec213c862a31aa0963e58fea2f18b5a17f8cdd78dcd565018bca74b9da25004da31e18da14ffcc2a3629e354feca6e0c7531f7a28491285cd56332853e4c7940622e93fa5038bca2858fbe3d9979639493fd4fed40606b93fa8528c2213a8a8222e8d56332853e4c79f6250488be39493fe1609efa2099bd65004a17) (ReplayFast.packedGroup 6 0x47381d642381563d9a0524778c9e2fb90b9055c1c21cc86c6473882619688da3ba9e261c08aba02e936e07f911a1f9815682c8c223c791b1141c1f614186de35da05286e450707d8a2240e81f61488d7686e9162423840a209865a46186c61cc850602f90ee398852e4468c16057918642388da00982123c7904646b80a63c145074238d5240e80261c08efa30ba0960848612183911a4118e6614180e66074a23473877b08690951b7d1ce814a0ad176c83682c420f1768e2e05f820d02cc0b228ba05907dc1f628886de85591a507dca2221191aa41f86de40ea15607d8c2a06141f740d85aa06f81f6332894624b86c622e8da24138aa282a8a823f78d8e5c88fcd07dd4660558d52359904e1de8e6640d902640486c6196873202f870238181f5288d1aa41f8a221b7903a411948e1b19cbe477949e4ff91c5527c8ba187a0aa3f79f823f3878e46c548f288918546aca221b7969e3eb9045469ce5e415507f1b7a1564004a238558a221b7821a4004a231b7903a41f8dae288912b8149055288c8ae36b8c2a148861e25187c240f8a223ce8f3e3b98f6644a904e36297ae46990120c6902640d9e267e9862e0e099e944ae0aa40d4a237e49e16409872e1d18a22413507f35a86de814905636bc16636b46df087907e75586de1f091b11b7d07e44a9d561b7a0524774c1f2fd851600546df253895624b907e251893e40e912a7559d3a4718d52148861e00988b630a97ae0c69c7243b828a46186de46691611b7c6c6196873218b8c1e1b78eea1c083820e39951307c62e205855e789819230751a714596991dec77a288512b41f8d5244a8d6a0849bfa423512b084912a42751a3084909e4239cb2424519b1e08a2144ace5e44a507f084907e0878fae423512b087908d41fd07e3eb821e44a511330a911144adc72446507f3eb84e6168907e08790ba1608c2a461a17a3fd8ea2185a0fa0fc91c643b911336297ad41fcfae814821e477503b468903a3eb91a540ed1a2523a15640e861e13c949e41f94b244aa05246a9c724448c22823919952cd1a252accbe23181ca7a3546730c9465527e1560849039468e1564689039523e15640e948e468c21e468548f855903a3eb91a635791aa814821241f519b46686e62f28fbe51ecf66774483f0749e8d053c83e0535467211a119516c17e84654371cba04a45454332969fc13b6c62e76686da3b68ec606486953d4c65a18b8f51355cd56776542711c8c814d1c8da3c7c732196878e22c862e75e8f1d4cfc73253b5333059a165491d246623819e5ce524706581925ea50d706497c9434c0ca752457732f85753f1dd1a1f54f9313984ea490469b1a69c2e1f5469b1f58e5e3e488e219b869a4c8942e03494251a6c7d6397869a3f1821279792413f1c66e075469b39793423089cb24cf886e19b9e5e47c8d867d693361a6932d3e4c7d63618ca638b8f922388fc6241866e7549ee221b81d64cb933e34793313e7c9de84c4f9371ca1563979ed93d5c8b27424ebf7c1802d1f5c7d650c8ebe71c93453afe156491866e3af47d7855924619b87d64d18ebf08594aa3eb94b603494791f5e156491815a3af94aa3eb94b630884ee3eb94b621b882619b888252388da1968f56527878e1f589de75494b13d5d0d64349cfd3afe1567f347c720f9c4e05288ce0709dd63d5414f05387c5347c65a1cc83f62afa1fa7608f9d21be156768886e754945d21bdda25139da2238866e34794662a08ebe4ca8882514873a51689062af83f621b8b523e48f6682a9cda50d545b7688ebe4ca922b1779ee53afdda20849229347dda23979462238866e034932a42890a67464beb2048bca3af486f1ce866e02e80d6780890519bc86e354866e3479d622fa541f293971e77c4d1f329886e2308d523de9d621f88fb61669c5519bdd5621b406f01b866d322c60e6864c7721f8a7121bcc76738886e3548d7635e8d1e52b8c2a5078c8a087923d507cd7a35d8bf652b4d1f7388c76347912231d4d1f35d90ce7a84c775168d1e5078c76354886e7994c77516941e21b8d1e43490d67f18c761865fc75169ce25078d5230a886e7f19fcd84bc21e4904a1700e8a15738d45a52a91225169ce252a545b5168d6a84b4187009802a061a11984bc86e354a12e0058cca2898d1d281cc2a2138a06324612f84b89362488cca3548d1e27e8ada1028ab22e9612f42e90b63328d523478bfa5fd9e1a2b597a583ac28a0bb60d365798220de99857f3c21e4915fcb2d79df17a8d0ca72e5d0b18b9d092facbea52c8d7252d4beb3578d6652b486f21b9d562fa486f2fa8d5221b9ea23578d7275894b17a8c86e52d8d6652b8bea3549d6121bcbea21b9c3d347cd1e52a8d7a52c4d1f359a1d921bc5163478bea14484fa7f28d5e0d58d527f385e221b9ea2491486f1638cbe78d9416112886d7f3cd723578d527589c2e52c5fcb0d59fc921bc1ca21b5fcb43390ca3549d623de94ae1f68d6652d9d1a76f85e17b6df5e)))) (q (q (q (ReplayFast.packedGroup 6 0x338821a41e907222a9e263b98f3a7e4a05629d4ce30869069312cc2a3628c6930bd07a2a0909d305c94624f8c2a35f9e1e14d8af92fbcc2a14d4a7735a909d25ecc2a23c9f465fb48f330a8d8a7724827855903a023913e2098c1647348731e99899209d05246386c68159da247ba092433916e7aa91ba2a3865a1cc882a3b647a303491851a5d1b62f291e9176c73641e450767099920d098c502fd09235b881e22b88d63d08f361879f663fe86e62f190721a59085023c08e02f8506176887282287a24238d7271c88264468ff613a85a23a8a0fa42e48731e892828229185209e08a461a05282a91dd1e8e08a47145db02f881e35d8506023903a075981a17687a2869874646247a32078d767d586df0879035176c6de1768bed1b7cf3e3d98d762299ec608786dd055c1567b14507141808d1b7d12a400469720d9f41141c61e08041f70599c7d055c4d21b940bf07d80be473903a0238c1617691ba055a05e47841574738946253895624f892e74e87467858f3e3d9821a425a05214191ed02fdda2023c1561879f8202380be1a59046084a0524234697087821a8149001063c946253895624f892e74e8696478415702f808e05586de0638d721a5cd76471418f02381567da878a02f86de84481f687a903a236861e1e8916a47191b6462865a1e39e162299d8e18b9bb63ce8f426ce8c4a3148ec63c69abe1a5818e144904d1e8c08e0559f6a1e280be1b7a11207da1ea40e8ca62098aba2af87a218789de6ce897a23c9f5218b8f424398f3639c887244548f300a80267e790e27858e723d0910e3cd887330884ea3fe482707d88267da878a844a1ea40e861e21c89de6ce9b5634c9f4634a9b3216a85a225e8a7641e88f24434a777d49e0a789497b29d91b121cdf6a458915a4529e163d18f9a21c48f3516816e21648277da878a87a9b5a7db89de456914a7858f463e6882621cceca42948276d6894624b8b022aa9b611e8e05207590711b7c1f6473a0521de40bf02381f6055903a251894e255893e24b8da602f86de74e87a2473916e59e91ee1d19f8e3cf8f6629190cd1e8c94e255892e023894624f903a07d815636980be1b79d3a304a1ea1e89f6e477a08646c47a3253895624b808e251893e40e81f60558da602f86de74e8c1287a861e1e8917246f89de6d19b7a1e998a60518a211e8d03a07d81560238da602f86de1d1a112253895624b894624f9d3a22b88d63cf8f665e58a462f290b11b7d16a47891c647a91b61cf8d767858bca51e8f3d02fc1f640e861e02f916a47891c647a873e35d88ae7e38f3e3d997962f1814e18dc21e41340bf07d903a251894e255893e24b9d3a02f91ce45b91ee1d19f8e3cf8f66141e0aa46340bf23380be253895624b894624f9d3a07da1ea40ea0824119026818873e1e29b5902fc94e255892e251893e74e87a207da1ea18784f223381521f2850602f9acd141c21e7db40bf02f861e6d1894e24b9d7e112846a11c98a66a59b166508042043857e85c9b8902fc61e6d1897a2609b7a11c9941023c15607da156023916e45a902635c80be814821241c40bf855902645b882e824917245682122f29dd241c8fea71c8f3612f9109023c1f6055903a19686de02f9c3e824935e1d0850654f89de42790860239079141c8da47b909646e918e32788ba82a81be21c40bf231863602f8d8603f890102fc026855863605581f687a86de148903a251893e4d7874223c831a2be80e620983f62af8c2e141810669e982627780be4254507141984e0a8984130bc94624b8aa123cd35e855a1ea175840230b8d2e34c818623ca06a141e07681889de1414c2f4d78c2e4d2892e2518aa20fe90c66a2463705581f687a86de18d8da2338935e175a15623186261e58e063498d2e227818623ca06a077934a15f9b99381cce2231890224b89462a8935e30b8102431934a0fe9a89368cce24d78c2e2318626251879624b8d3234d889e2a881de431934a15f9b21338c8c618987963298d86227a06a0778d1518dc59e05581f687a86de855852240e8626251893e0098afa0398636361a04d18dc61e824935e20983f62af972e02f8c2e4009096427908613c89de18d4c2f3598d7247b482743e953e41746df2319f621b7882634980f224048276e587e603c9c211b7dbce27487e63498f79141c212425415775481f6141815645b9162075907207d916e187a05245c88ae0879c72409910a7e08c2213a915a50d8bca396415705586de40e8506206a1a63ce8ee67e980ba07d88261de9e12305c21e4144827206a1a63ce8ee67e980ba3cf8f6622a88266f39e121f9a05282c8a2232785823388bca2fbc21e40f4a230879055209c81a8698f3a3b99fa602e821e08690023bd861e7e09e1207590851b7d03a07d85061b781551c0d9d669283326c846df1cf86de465a05208690791b7cc9e16088ae7e38f3e3d98ce22f1861e4638bca45f852f054a189055d18607d903a14181550fac2b20fa4157) (ReplayFast.packedGroup 6 0x80b96d6016897e08980025b282523868dfa11084665b196a604387a604b403f5b0800225f824a3878de209896a600f80865b296de0ab96be0b6968e06481e1021c97e5b0824a3888f321b58e1a2b4866e5ba822608c87d634196e21e48b322a48a96244891a27a8bd619c862e0214263089800211996c908cc22608c897e00096ca0928e1a37e84665a9803e09884425b142635b284665a9879621d87da043a14e04b82120878bca4d094a6432956108cc00214596c9089c5fe5b341e3014807903dc79a1e5898679d405b1e4804680b96d5000c002016401f2229bad006c68e5b6400307880f600096be5a9803e06582a25a380ee5a8804e01e8dd60078df6006401f0898dd23758e160948d0a24396e6007845612096c604396a503dc6065b0408719196d5004c04e02040031e48386000801212896c61e6849e1e7843e150805b17e96cd004c0f602196d60118e1e3788e1239d86be10580125a3805209882325a8836a5b0810201642335a396d603c805b02086825b640130b596c2004836a0d940130998262245801201582325a896c60908059105d6de26c9cee7fc805610540873888f323878de21e484525b6841a5b786a63dc968e19c8036014819e02144531e4869e5b7a1c619189b25b9867231489ed106c79280b96e226c8b2e27a89e619c8c5219396e503dc79203d87920e140031e480020e1c98225d96d680b96e1000c00238a8e161e480f7094824a011803e5b596a680b8ec607896cd000d6d212a879203d8e76384800273b826e5b7890a094804600d96d61a9968d000c7920008052094a15a5a389825b786a65b540f75b484aa03d82667fc8386105d68e0d9c0ea5a840f710596ce5b484aa24580f65b182323348012169826103dc90a5b484aa09084525a9841a09883660e196c25a880f63a2968d106c05601496a2016968d105d6d212a87ee13887f209684de223888a1e6879e15e856e10f96c614984161068012615405b1e5879e0164ec70d383365b84eb31f6889d3a2c0360668e638018251077c1e200b81de047475b1b4875938bc9b67f98acf3a28acd381ce2601e4dcb7348dd136bd62235a9611368cb921784d2f19c9e61155cc42178455315585511d6c1261a08eb23c08759305c08e30587762288c1530bcbca7434c174388c160238dca30590f202390fe30b90fa231a09283c90e635590dd30bcfae305d0ee023821e08690124cc905d29dc68a5fa463f1a2863d297cb8a2ab497b310a211049c97204943070cc830522cca4e7a1470b0608709221c88629748a36e3808d212e046023483f22c9d99209c096721470b0289d251c1c9360a24633066808517bc8ce37145c32128856369453f80b9f3a79843070d780b60c143c70358315074c9767ee40bf064988102cc3c61d7408f07485c202f80b2023853e477408f52a808d170e05602341871f88fb5023c08e35480be07580b1023c08e07480be44d9e6a06141d308680bf02ca15602385c2407882e074913602f81c22319f6232684f23299c6e451a0924408d5e44b8c227a788b62f286e60489e99170d4aa07480be81591de02ca1564118c4686e84f2170911a30885ee46c8bca1b98fbe3d991863ee90b917bc8ce32f883d170c5c202f45db17685ee1819a4d176da2217c9ab9074c0be02381d229d808e02f81d217680b2207903a18781c27e0912e229981a4499f923d08f368149c6e451863244041d307485da23880b2311861e18885d232f883e228a0526e882061f987fe02e9dca5fb8da62ae8b7a2db86aa02c881e1c1915277d414f05397ed1c1d03a45487061c2865a45245db35d80b106bddca053c7fe6e840bf02c88264238d76023906a25e903a209908e02f85da305802a00981ae41880b220788ae2358f423cd8c2218784ea12f86e62f1814d305c73e817907106bc5da023906a02c9c7a8158c46253892e06b8c11176c0b2209808e41a903a00a80264239002815909e176842641845db22b8d5a20785da2358f423cd861e3f59b9e4218bc614b40bf02f808e815906902fcc2e4008c1640e882642390921d180b2023906a311802a009909e38e80be4184c2f305909202c8d72023906a4248c461878946253892e7e0a0564218aa230b909e304a09902fcc2213b80bd305c82602c808e41a8c468158da5053c14e421497b815909d209c08e52a906902cc97a02380b2305906902cc82602380b28108c16061c21240740b302c897a209884630a8d8e79a8185305d4aa02cc97a02c908e084a156411497b02c8826023897a3eb913525ec97a20940b320980b225e808e36b8a77087901d25edd3625e40b32098a760869092023906a40e8d2e30a80b27948abe41740b334b903a41e8736424808e41a88e2251892e3058aa230b9b5e1e2821e02c900134bc94e255892e238894624f909274e903a41e8736023906a1878aba305909e08790027e090864169e167df9d9d338c21e4004a77023882629d8c4a3384a77466808e40e8aba)) (q (ReplayFast.packedGroup 6 0x6c9510f59083f653b510b5f8939d0e1db260e1983d319cc2213a8c65440d79268d868268c4ffb02e80de3fe93c1290ca4201489b60df826b36c826943fc5a216b94d543ed4ee0be959d04ac04204a50f335c8d5e5a050ef13aa0e1439cc2205550e313a9be612f50df30884ea055c8b605550cf8159cb9418c71a8304f1b1028f191d6c03a1d6463f259863d330c8b6418424b0929ec9061cd8606144373308435049c03a049509f2b68ad62b7808e256415735781552fac8b62fa507f145952541ac21e46850633579ec5417c96a7114d1f35c8d1d414c6f638bc38e38b504f1758f850f9df220f9503f8098ffb1b18ff940ed31a139957d232cd822325027188862631644531149c69407c2fa529501302387761c64ffb1cc9da93f5c5d639c997e2bc4e27389a1e61f54fbb5e99405365cd965024dc33708af13e7cc321408c8d1eec7921ee85290c6c31a1274f933e48d7a35a96513e4d64235996493dcc71e0234b532a08b513d0c08e7c84f3b18b9af5236c8da7904f1f27c9eea0224f1b28a9d853c1cabe8354f033fb8e4a0d44efb18b93a53bdc65a1cc9d01352cd4a54a85ae5364eeb26686b1352c5a616894c9321cd4a3218d4d3b6d8225fc99853b1ddca17487fe727463b26b86393b0c23a08d840a0b84af32bd808e2bc4e8b5fd9e193a1c4a26554e7735e8d6a4c54e0f35e8d6a5744b531d48b51321cca636944630b982ee1188c850bdc2f60d440ab21480aa3834e6b2a287d5389e1e62a29675350c87a2248d11113c44e3504e1b7329e19384c81e35e88ae32785821858e923a58e9e3d98f363d28ce63198b2e2354e0b2918e861614dfb53f8679316c72a02344cb132a1564b344cb132821e58c44cb3828d8e58e8d9258d8d5213293ae316963e8558dee4b3959a13c85822209da248a96265778dfa53a4e0b15284ca4eb917e45e9d75316cc5a70b93ad37ec7423e74def1748cbe07088c66e5814e27487f282d4c5b132821a58c44cb3eb963a0869632132953e58d44cb0848c5a4b344c7336855101bc4c6132806d331ccda3314dcb21d840a7c681092a4cade03687761c88e0a2258ec127ec32a67445071418a920cd89f92a4ca926424d0702a885275997da8514cd700d8bc1334c3366634bc301489b27bc4bbb5e483365db4ad361f832a61b4acb67383726054a9700e8ded21dc62621d4a93141832e63b49fb670832a68d467b86689fa19e9a4927edeb20cb98f91c6c622189871a02349ef7ae89ee27e832e0d298cd27ed8f60cf98b127bdeba7af834e666443310c8cd5270c622189808e1dd893925fce7a86f8d1524ec71a7ec8ae64fe871d246de924a3491786c9cca345491324498fe669832a686491324499820d098b5244c3360cb98dd243d41a520946a1d2945121dc62221d808d223c36a65348771dd871d1b8c74e1b8483f20f8192065977120fd73206798691c1c7060c6482327e8bdd205c6c620f47ef2488939061c18670a47972248d361ca443710d8bc11b5cca635f8d15066c19a3e4942d1a9d9b266d8c4e66a4593234859112dc6a232a84b5193c07a3899ff518cc92270c45f708693a1150c5425408d72541456f3599509150cd7a35d950d149c84e1ab43ff35a8d7a544430b0239f122be43070cc835e0c1830a0ff44df20889c220288164c2441b3588419127deba19b445332d8cba2bc9f25113ccb632e972a7c9441b1d48e6a7b544172578a3a279a00a2b243cf26997f50e1c41e65e43670de838265d42ff2679f2909be0ee4cb42672a0a0be82a42631dc9eb5092c3be0c542270ed831506cc3720ff419b13c8f9248840f727283ce0a2400300096aa06682ca00096aa06680f611f96e65b781b25b58966118847a11396ca5a996c631480422ee82260bf41b300096aa066879202b8fa9066c0f600096aa06684625b2419b09296de5a380025aa80f6138847a5a9819a1f687f206c87921fb847e5b98c8e31492fe1e996d60988fa9092c0025aa968e03d847a0a6844e5a996be5b180320669cd20148dd201e40f75b380025aa80f609296c211b85f65b242631e487ea1f68eaa1ad424b092968e00096aa09884865a980320a382b60af96be5b296de01489b209996d61a2863237486be09b84a211796c5099c05200096aa12196a600c87923ea8672117863237296c5098c24a00096aa1e496e6098828e0ad82be5af96ca5b789623148eaa5b789b25a3805200096aa5b5868a27b8f5a1af826e128845a5b1426300096aa09882b65b24263092968e5a9803200096aa1e4819a0a382be5af96de01489b22588c5288296d63ea867255a424b00082ba5aa423326c9e89089c67e03f96d9078c96a04bc9b227a40f72239e0d021c21e022405b0db9ff500fc9ba03d401b385a159000c0025b2803e0a796be0b496de021968e016897e00d82523878de201481020068081021c03e00082ce5b2405b5b980025b2888e21d9dd500fc0025b296c2089803e11a96e500fd6c200f83465b88792) (ReplayFast.packedGroup 6 0x139a4a00d9af685280120938dd2379867a1af8f3208c9fee65e83ba6c940876479a4a2618b861a78aaa77c9af62969b2626099d619e8a3e7ef400f00380fa00380866929b2203f9b0a2cf82ca6c58bb602b86866bd86d27de40876c89a4a647834600380f603f9b0a02b8b3e0218bb6517874a51c40870b69a29003c1d200382be08d97ca6c8808604086b21878eaa20da1b6748408704080ee6c2983e0138845003c1d203d97ca6c8800e1c081e26c5895e224890219c9a4a0219b2623a83c217c9ae1021dfee3da8de202149036c89b162579a4a2cc87025f286866bda14a00e8bc265e83ba2e995e62a3961d224c8d2505897d211c68609b9af600e83077ea8125003da4a5f29b220789b162cc800e6c28bb621186b23aa88363dd81b351c8736521400f6c89b162579a4a2cc889219c80f260f9fae0c1997a67583ba6c99fee00381b1224da4a6c89b162cc868685280f260f9fae0c1997a67583ba2e9945d211c68609b9af61b4944d078c2c668a41d35f29b2203d991e0789a4a21183460748e1e378867202148475f281e2211408b0678089211c0f66479a4a6c883460748e1e378884669283460748e1e378803603d80f260f804e0878079211db0a09b8085078db2264781e20ce99d65f2884619c833a67583a26c9897600d80ee60f804e0208dd237986be3cc9fe612a997a0a99b15211c89221148f73859ea5224c3a208f872e1c688926bd864a19189260c78826748489309b9b266c88b0a1b4840a57941e307888470409b0912acb027fa41e364784aa6bd97ca00d81d23878e223788f32211898e2689b166ca868e2cb8eb60789ab5211d7ca1928672020804e03b983d12ad91e25d97ca00d9e6e04943c73cc9fee6c9426f1a386826c58fe66bd417f12a9ced03dc0f65c4817e2319e6a7588f7a7b889021f99dbe04080f26f38aae6929b2217c88466b884c61c0826e1a641b732f8d46771870e1f888f506bc4c247f417f03d81ae03d817e5c381b50c3c80e4d141b72128cbe7c181b631282232b58ada3ee41b706d81d61029a4a54183f252941b74d5840a69283f24ce417f03d971276f912d03dc22275880f505ec6be0c340f706d922a06d80f605e84fa68a417b05f836903dc1b608880ca21280f603b9a4a22483c6675838605e48930808f1a02b8a2a7d29d2280b436b070a16103dc84a03289d21029cf269280f605ed0ea74886462249af503dd83e6f3817a0dc836a6c980f665e489353b94e218b94f51e5cc3e0a246d78529b15088c1b608881ff0708f7a1f981fe03c8549088c1b61b588926c2922a27896425968732583822203b8795278d22a6c2897a08880ee69283f6443873a53c422307c822125edfa257d874e58a4223088983d224c1b648a81021e5e21a692422319c80ae5f2804e088819e0649ab6627847611b9b2a64780367ff8d09088cb4e08846d706d80ca85980da1fe81721e586d61c7479721e8626224802e44b97b234546d706d80da07082061b5a165031c9e203146d71ff87fa5c4879634f870e22788d244b451313a84e659f969e4c141e30b482ce0ad829e6c597ca647997a25a9fba76581e106dc1b61b544c379192c106ddd6206d84c2144a10e21f889a07b840686f81468039a2a11b8679144c4c206d913e4ffa1f625e99d6084a19280344c306d908e42284c22b8a10e283887e22681ee04f802e8819891130d38244f9356466933906dc1b60759b9213084061449a29130d1a616a81be59195063be8c0906dd3e6423908a4e081b639984064da9a2a30884ea13093ea05593d2233815236f81ee627920e7c790d5130c8d274a41b74e093e644f93561699ae206d920e13c9ab6130997a102911669241b74ec908a4239f8a4f481b64e786463ce4efb234915224580d243e99d5302d68685f94a5211c2122114bf34ee8efa4f646d7449917e2fc86d5211c1d62114bf32308ca63459e362659df206146d730288d23299e1e1b58d122938bf22aa4c0b4688c09469d59e03495c5468c1d66e44c0b2348ca63458d122658c0a77c8b91302d3822348ca63448bc64da85a230243870d6835e0d8838545fd17e449519b25ea18145fcca65c488d23458d1226597b22aa9df225184b23ed81c671d814678f4c0b4f893e64ce936a0fe8c0a43888124f45153245901e67550fb43e946d407d5c6407950544fc5e216c9ae1449d12679a912f2ab8e6a6c8512744f91524fa912644b517b3f6a1ad454df5a75786464549af645ad202482862e47f51537579f5a23186463e09af64548aae6c8a0ee456d3aa18b93dd454d3b64de93be13293924ee8cc227784f2452cbca84d513f075821221192d24c393062a0912f2ab9b21211dd5e7d68f7a19188466bd92c24b6862e4bf51274f88a824ec4e6b449968239a964944ac2124f8512744994a22a0946d11ec47e11ea1513bfcefe346a1be27b51272a18a8e590492b24a954d446d11a4c58a8e4b5511b2a18a8a4b751170da835a0db983e67580b2))) (q (q (ReplayFast.packedGroup 6 0x6dc9ba0c6849e299853606d431b2648639010c22201087862ed424f127831a07284c671240430068042088c222105800e00680b6093865268e8af630a973e68f8b2a0d586ee1e59a3a311867221389f23248f5a0a482c21af995e08a97911e5c78a68d962e39a46530888416003801a02d824e1bb9a3e22389925cf8c2a2bd8af228b82c6211878a3ea9a3668c8b3619446632a59791194cf92389862e1e54417093800e00680b61bb82225cf9a3e23a99861989a3a2ca865219b8e6a0be8e0e0728cbe15c845e1054223003801a088824d23fc05655e424f02d800e0939a3e208973e35e8e69093c01a2b880b65bb800e223801a2b5973e2b78ada87589022ed88fe2439a46269845e71697f61139d8623a824e75d80fe30184720bb8176841806d25dd66a35a965d243da3a68f8c4e3339a3a76196221a19a32183868a68682c25e449035cf9a3e2dc8a2a68d88fe0b297921a19a321b4868257895ea35695ed23fc8ea12748f703f82e5223c23608f849d0c6c49e2998319211cbe239047975878d6a58346ef1278a6623a8bee0c846530ff950114dcf7a1f885360c841b7231849e29989ba6f2831a07281b634e854a23f87da76441b732f81b677e9dc518edd5e28c422318e82362b7808e088463b1278ae223a435f1118472704435b0d798160d698110d7c35e223405f0b889ca01740432dc8549006c00e00680b619487966fe9a3e8289a422c19e1a2118041105cc2a6918c8233388565a083c70879315010ccb632e8cbe3118a3a08d8cee68e895e26b89e61058f5a0d58f2e2b186ee01082c20a497926578a427329985010da3a311823628183c61a1878a61f9a3268d80421b48639211d1ea35a91c51e5c65202d800e006879668e9a3e2118d0e11c8c89211da422c19bf2691884631584726864847593968a2a3866d208d73e0a0c28259f8d6a5a2479702d801a00386630b18c89194c01a02d800e2e98bae68f82ca5e4829a65780526908a3a2c1826a0e380f2608426b26d82690a0cd7643c427b32f8cba5fd9f260a0827a17843c712180150f0c5d687043631f787e22759e7d09bca3a414424f0729bc108ccaca0d8835e60e422f0d19b0d006c00e00680b65e49a3e127889203f8bae68d88e61528e69078c36e7f741b326b89b665b40c31e58d3d021c622316401b003808618498e268f9a4268e803625d801a26b84aa2f686721a280c2691401b0068f5d031c68a06c40c37419a3102dc6120034087003849e0318bae02d808668d9a3e5bb9a422c28a3a224822e06e88c62398e69021c00e03180b619b805207882320168e3237880866bf991200d808219c86823f99aed02dc00e031807612780b6657824e04240b7003866e02d82ae030424f36e8e3a08942336c6834664540c7031800e18498e268f9a4200d897603c8422608422f26d835636c9ff503dc9b62b39ff5021ca3a02140c7003866e02d82ae03c80c263880c660840c303080f502dc0b662b41e32ce8b226c640f718298fd031da3e686804e00d819e01e88f637540c319b83461829aa902dd95e0d19971021c05a26d836e36c407f70e8ea9003c0f6003808603e807d021c07e02182c268a408701f80ae01f80ea60f80fe6c2991e69288e27989af602d97d26c58b4a19f80c2675867a0d78085030d4fe0ee8356417997902dc0ea60f9b0a69297126c98b2602d8bb22ab80c276f8e7902dc9866c29a4a6c98b2603a983e0308a5a02d8aa9030da4a675867a7ed40b72619b0a03a983e6c986f669283721c6823e2968e7a7c28ab26f69c622089c020ac91a265e9fe601580c5021c22e3858e5501fd7ca021807e0af899e0a382b66c59e5665e9ab66c981026c28b1603ba156102840260f819e0e3926101fc0865f2991e00d81e26c2807e6c5868e25a80ee60f804e806808101fc1e26c297ca647803602197122e289862979fca37397b236d88d26c9871a29584b267581c6076989e06480ee00b983e1c8804a1bd838202d962e030867237a8dda01f41e30408085074df7e7d440875c4808607481e208c86b285786522ab8a4e2ec42330749b0a5f281e26c5868e6928b4a1a19af600e89662f0997a0a49a29074c99e69280f260f81e26c581d26c982321a18eaa1e09c8a2ab42335f29af685281b1074cb6677c41b300e8966004c0127ba9fed021da4a5f2971264780360219b0a06c9b162d2868e25a8bc265e823a07486b2187a02e266853e17b87fa19886660c09bba6f89d6a12c811e2ef8959074c1b26c597ca64780360219b0a1a39a4a25a8b4a2f0997a79881d208c983e50c867906cc086692898609381b219e823e53f8a5a39e8aaa2ac81ca27f89c282e88d233141b32619b0a28a8aaa77c8a566c99e4a2c981b1093c98602197ca5c4823219e94fe2968e7a2ac81ca2348cb22279eb633642336c2826e23890a6428890e7c3821a4ca40875f29a4a647803603c983e0219b1625a81d22669e6219c87820049df20f18de5074d91e25a97ca) (ReplayFast.packedGroup 5 0xa08ca623484610c6cb222d19b1101fc3aa06d824e0d6828232982c63009bee03c8fb61fd87e2329807e1ab424f0c68afe06d80ea184824e657431b06d90260c643ab00681b60ff88220d680ea0b982de0bf8c7a31b9f9a006866e2aa83aa7fe482328988f62ec43ff06d801a208835a0a080f203a801e3298fb60b982fe1f887fe1fd83fe26f482306d90120c680f203a856f2ec8a2a0069e6215b8612440879515bd0120068fb6747866e1418ea6239919e4578732460431b00682220f8831a86143ff1ab9c3a80b424f6619a42290979106dc40a100824e06d437f2f49baa0a0c37e0a043ab5ac96ee0ca80010e9dd1e3ed424f03b824d0d6c2220f881b50c6cfb674790ea35d90f506dddce1509e1e06d423308c8ed90b5c36e28e873e03d42a31ffa0dd088c35a83441b70ff856d021c94e1898af2021401b06d82220af801a00382ba0ad8102240882200584862fd8d9e4918e764c141b70888102003801a2088c460b582220e982a60a782a221189020059d0603b866e223831a06d83662a585350e9c00e00688220b582220ea83a62f448ff6699aaa0ce98fd0b5c22204082d5208c8225cf837f35e8d7235996850b5c222006890e00382d6240882231180ee03e866e0df888f0e884c75d59e190dfc4c602d437b65a99c20df9b010b5c222006800e0b5837a2828a2e2868fe619b973e22383a202d853606d88e61a09616359960d223c01a003871a22388fd0dec90e006800e0888822150888e0e880ee19b804202d831a2cd837a672490f1008221240c9026bf8b2a6be49032cd8b426c348ff3a291e635a91c1223c88e6c08b066bf488f2c78b366c6484776d911d0f3c2360f3479736b8d7635796151bbd9160ce99cd06dc1b66bb46531949aea1a397b5194c67e1a097bd18ecbe642744c7010836618e831a13188fd18ec95e25a99110d9c3666c344c7010831a60c84c60de896a5dd868e33545375d397c20ce9775131d8ba62b837a60140b702d9afd127c7e270d43cf30a9e1a0059db627583cd105cc4a386404301099710d9d90e0ce99c50c6c30a60d401b10280190c2d8060ce9815093c24e65d994e0e09811093c24e0d9837e60e424f673838e60541b7641833a66f40b7670833a642404362b833a653401b088801a230a065006c04208880b6003801a2318f8268f81b668e824e6fc9a462239ee215289a67d6a1ce1fb80fe11c8afa80a8309093c49e29988c65bb831a14d824d0c6c49e2bd88e9)) (q (ReplayFast.packedGroup 2 0xea807e006899e08d8c2a4048a0e06d435b786887e007889a14a424f01f8c1e09383ce0d6807e0ea823603c871a41f43cf289807d093c07e0ea801a26782360079e1e30a9e1a21f889a14a8b8a2e5871a06dc36250983cd01fc07e09381b603a83590ffda422c49a3901fc07e06d824e) (ReplayFast.packedGroup 1 0x30a8c6a39e43cf006807e0ead4fe5c38e790d6ce7a2968aaa2659bd90c6c8d245d424f1848c8906dc31a0ff407f01f801a0ea899e093835a))))) (ReplayFast.packedGroup 0 0x1fc3ce006807e0d68282))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14311925762056),(3,34409087036),(4,1025689331325967536644),(5,17625670340792),(6,17623920244796),(7,67230931),(15,16455825729186),(16,2180108500390225402406),(22,20218437193225),(23,4313616686948375716),(27,3898512979292679847),(31,4620075317423833660),(33,15694259111054),(34,35452383753),(35,105667),(39,27017947271),(42,28508525209),(44,32126883471),(45,2180469421953995798573),(47,3753197520692457993),(48,4620498491158384262),(49,3912690120793609),(50,81543),(52,8812358572575),(56,7296520131519631),(61,2021525393109437961),(71,12252775786643),(73,22279761463817),(74,2111524470667882517),(75,12674084652486695),(77,13353361943174),(78,32260022326),(83,62486175),(85,4406377427793464),(90,8877339074689054),(91,48062105),(93,93843),(94,20287290891308),(95,10351429409852934),(97,66444513),(99,17074701305473),(102,17066897732140),(105,24736245896),(107,2291004714435236368408),(108,8175715895529020),(109,4295602562499142204),(110,29583039659),(115,26088129695),(116,12991844585877581),(117,33616415),(119,6838780099636358),(120,20218437193222),(122,55147179),(125,27026079385),(126,16933632445590),(127,67224223),(128,63279812),(131,34407792270),(136,3392911073898690607),(137,25009409679),(138,20217631100425),(139,2180901762968771123749),(140,4294053624691587119),(146,33066407567),(147,12944003891772),(148,39217809924),(152,15489711562376),(153,1182847403522725803568),(154,3948291775024646),(155,3948292186852879),(158,2365713245035382523038),(160,17350657163393),(162,15829952974470),(168,16996028190855),(181,529930807365388858576393),(189,10567077168439341),(191,16317298068616),(192,27030013074),(193,1966424328738442244),(194,1737062170685143538190),(195,4157607685427734),(197,48848043),(198,34012239035),(199,61430955),(200,61437099),(201,6732746084406930),(215,4349894799841905314),(216,2365478846751620811938),(217,2180901767518229657645),(218,46481046),(221,33067462279),(222,2198916166027973785647),(223,9023723931794561),(225,2364576360714484342315),(226,17205419931314),(231,31856088719),(232,62743211),(233,4620604257965802658),(234,34423036587),(238,62740135),(240,34422222511),(241,8882974874460257),(246,6697148857523335),(249,2198664035231133680786),(250,4295637884322258057),(261,9024342813400235),(262,2255782325351905339),(263,32125832847),(264,3912342493732356),(265,95927),(266,2364936863241665028155),(268,17205419931283),(269,33081648827),(271,16655125669522),(275,9023791301229730),(276,9022893383573154),(286,29583833765),(295,17001680832648),(298,12674016471205960),(299,3947665648799247),(300,16318114931866),(301,4620603775853364386),(303,13238136269221943),(304,2291004501675435114008),(305,17625668738219),(306,55617612),(307,13081444705446),(308,195449),(309,24744125599),(310,14936870577318),(311,17072550654041),(321,3753621669412905005),(323,65367705),(324,4331347883077956151),(329,8775229331048584),(331,64072388),(332,11052161512006698),(333,2180108500249028352520),(335,8354667072948872),(336,8742247062897198),(337,9024618899032764),(338,67224272),(340,7755020111804075),(341,16999395187870),(342,7755020110751403),(343,3876132708717076),(344,13081982624938),(345,2021137678232226313),(346,8809174864835733),(347,83234237331043432361940810264019516),(349,13081846043802),(353,5660923447027194394),(356,34021169339),(364,12806295993407),(367,49114799),(368,17694791414425),(374,16243346202732),(379,59882181),(381,8458014432477768),(390,8777499085992098),(396,63036135),(397,16518886776929),(398,8777777331161250),(399,11406963394220548),(400,11406619798702596),(401,55677125),(402,59871429),(403,2001219398951767044),(404,4186249528665739836),(405,7446956395999568918),(408,455388501220358335130263567),(411,66092),(413,2165848316537745426),(414,4618312797868064813),(417,52529829),(421,4548087268424084080),(422,59045932),(423,61186757),(424,8918513877615778),(425,2365586930112693301290),(428,15970888681608),(431,199463),(432,999698563033873587408498207),(434,16386830994574),(435,62758091),(437,2365369490963500667452),(439,26212352588),(440,11688991352199753),(441,6777926045398510136),(442,24742021255),(443,2198555244319261095981),(447,11759150178276422),(448,2365441266262491559981),(449,6556823552085638),(450,27025808519),(454,62496963),(469,14183085425233),(470,3912966614556169),(471,32126885035),(472,8178472619974345),(473,16590036636296),(478,17068644167777),(485,8883534313882184),(488,7894716857499679),(490,7893826725527609),(491,59091663),(492,9059734282158257),(493,64326293),(494,4548088989791398554),(495,29046966420),(496,127701),(497,55918233),(498,16797136160916),(499,6777925769848197688),(501,66123820),(507,17350658477780),(517,1948551218833166868),(521,54615687),(526,17143557107896),(527,6485626675287065),(528,59091656),(530,123587),(535,2365440418530687476269),(536,8495820638884528),(538,1797563733255189152696380),(539,59019308),(540,2180107722959275461180),(541,63276686),(544,59088543),(545,62756495),(548,17626205092011),(552,63283395),(556,33885641449),(559,30244625452),(562,8918236171696290),(565,12393708111573072),(566,7444245411029359130),(570,62741675),(572,33483486879),(575,2180108993246312558637),(577,23379074092),(580,3393192961734897709),(581,4620602808132525227),(582,3826102160669832216),(583,7011619336587609122),(586,66184941),(590,8493755160693931),(603,17144231334584),(605,4548369569513009230),(606,7895482433323089),(628,49888910),(635,8316454741559341),(637,213845),(638,2253895473235128244773),(643,8777502049010850),(645,22279223282185),(648,17343520503905),(657,6849983638355867181),(658,7516304245514867754),(664,64073941),(669,2180467588098120782405),(676,63282847),(683,66183405),(685,59091664),(692,1737170468588169218580),(700,16662251265698),(724,3396511158398372583984),(728,17209452237973),(740,34425396407),(743,33885903591),(750,1737170467761924885000),(752,2021313873752887812),(755,17419646130364),(759,4566420599288202402),(762,1182847685273247051831),(764,4475043682367605278),(767,5984586550283639364),(769,4620499048836197534),(771,160021594768887713528857020886046),(773,51207214),(774,6979101507784839),(775,34426188520),(777,8777913827689634),(779,11971292707461705),(782,33618519735),(786,33483513019),(791,8883537272993455),(792,63292111),(793,13238136266076215),(797,8390129952855210),(801,8742661544067262),(805,3321064999489707656),(810,8918925657080994),(811,15243637544742960),(816,26130210138683),(820,1810957439385584294437),(822,54105771),(823,13378874294458428),(824,13421544260126),(826,6003201149542381628),(827,8777570231616674),(833,14320679863449),(835,17626207213756),(839,4265084947042863),(843,62229065),(848,17626207196860),(850,8738530574004287),(853,4406376756714057),(869,66450161),(870,33484280504),(871,78472),(872,4620498492369493150),(874,6795584262119384086),(878,24472538767),(880,8601441393008290),(881,59877573),(882,16589353723022),(883,31871062705),(888,207625),(891,59078303),(892,32400837807),(893,201493),(894,2365459280661547384877),(895,17625668504248),(896,211743),(897,20275469224964),(898,605617870180183776713242),(900,591413968056697370734640),(901,201509),(907,3948291783413263),(910,67204791),(911,20281911675908),(913,213805),(914,217901),(915,211759),(916,49102489),(918,1182775522677467684920),(919,66450145),(920,3520983053110276),(922,17349579168352),(923,211767),(924,33616916143),(926,62223531),(927,204601),(928,211771),(929,2364251538590959167018),(930,4620463313242916002),(936,222017),(937,66446031),(938,55675557),(939,201541),(940,17209454072986),(942,166665),(943,8809449882723462),(944,32407384227),(945,34408840846),(946,6633810031202572845),(947,219977),(948,13414050196123696),(949,213837),(951,129761),(952,219981),(953,211791),(954,8354669894144648),(955,48050824),(956,2183831177381321289),(957,3665026476184084),(959,2337916957215948884013),(960,13412675535002154),(961,3396510735838144127023),(962,4548371017212733640),(963,215893),(964,66437819),(965,219989),(967,4229835343802377),(968,5588619561984085017),(969,57767572),(970,13081444699286),(972,208745),(973,215929),(976,14179742852239),(978,220001),(979,1155123526658519496760),(980,2255783218302982729),(981,3102076522762760),(984,48062102),(985,213885),(987,26086294679),(988,14320815146638),(990,67224280),(991,17139119786120),(992,65389276),(993,13081444705455),(994,310057506563106747073982512),(997,33616919735),(998,217969),(999,17143959761079),(1003,127713),(1004,28637738137),(1005,34426186990),(1008,34020368058),(1009,13353363503148),(1010,29583833242),(1011,7444350964144305695),(1012,129749),(1013,8812753785548463),(1014,2310249455769659924),(1016,8386961865793166),(1017,61182149),(1022,1579339598703426710835742),(1028,63298755),(1031,4475464934907494443),(1033,62490254),(1034,7895063669542943),(1036,17419644021436),(1038,4548366676045918265),(1039,2309262226121593358),(1043,24744125615),(1044,3948291784199695),(1048,8388202033915022),(1049,78484),(1050,13421536927769),(1063,16662522611874),(1066,32263436909),(1071,15414409084972),(1072,57767577),(1073,33885881965),(1075,34020357794),(1076,26080788110),(1079,8606197249591),(1080,1182775450379872136752),(1081,4406372991791159),(1083,6556820586132537),(1087,7894104549654071),(1090,466007999471389801080873040921),(1092,33483480735),(1094,8882974870493720),(1096,129785),(1098,8459663699918873),(1106,6867998037942250040),(1110,2328115853520171993630),(1114,3826100236524469272),(1118,277681294174377073327816588308),(1162,89759),(1169,6627326236325913),(1184,8330248493599),(1223,2328765853329610859668),(1228,54345369),(1231,4041353954829570606),(1233,2128801100641636886),(1235,8883536450347052),(1239,8883536460070000),(1241,17067427557437),(1278,53304491),(1279,65397401),(1280,1182847402695671443501),(1281,34425137393),(1283,32829983),(1284,1921997983236976035849),(1287,16524814687406),(1292,31854513807),(1298,1921998196476869644842),(1326,16516068172312),(1343,62217387),(1359,31777311),(1373,20217633197577),(1419,16520375747153),(1435,15420046226005),(1445,17137236264089),(1447,65355417),(1470,4403831273215289389),(1475,34423010991),(1488,8316176096614425),(1493,65887403),(1498,14863981684879),(1503,32808995476),(1509,13378874294450235),(1513,8777776389260450),(1516,63036067),(1524,62773993),(1526,55919769),(1528,6777925769435049497),(1529,27836125855),(1533,17279518606498),(1539,2180108500249846241806),(1542,103065),(1561,3176525669672703001),(1593,1755833598076016681005),(1608,25282040991),(1631,25549696675),(1637,4185967233640484909),(1661,8776879538801800),(1671,25550745776),(1674,17617467302016),(1700,61188293),(1702,26749511816),(1716,2199421273837104584760),(1756,4620287392188786801),(1757,8742249091680456),(1759,20217227660815),(1761,7895888300097048),(1764,17072536498296),(1765,49888918),(1766,4295746327954907708),(1767,13238136269205017),(1768,49102486),(1769,8742592823282888),(1770,34426182846),(1772,7446252704254422550),(1774,26080786054),(1775,13839371951271),(1777,27019522708),(1779,41757838),(1780,2291726768534783802392),(1781,59095241),(1783,54366895),(1786,8883537141147827),(1789,2180902467831573027401),(1790,67236577),(1791,23932512403),(1793,15146519451290),(1794,2273243645747719392399),(1795,12393710260369481),(1797,25684435627),(1798,32810306196),(1799,32805065364),(1800,59093200),(1801,62486199),(1803,66437791),(1807,66437822),(1808,66401428),(1811,64072345),(1812,32946380525),(1814,17005177570466),(1815,26080782982),(1816,66418324),(1817,66418329),(1819,48053914),(1820,93855),(1821,13353361941641),(1824,8424473149611054),(1826,66431689),(1827,23381431069204),(1828,15212555105970),(1829,4548441592918277295),(1830,9024412190076583),(1832,605617924788394745169980),(1833,31769119),(1834,34425402046),(1835,8918855591234236),(1836,66446049),(1837,2254040225876890908720),(1838,34020361378),(1840,25550747299),(1841,32400832183),(1843,65389264),(1845,66437840),(1847,34020351647),(1849,49888921),(1850,4566174034208326818),(1853,17418838702235),(1854,3396511017660884226608),(1857,64327877),(1860,17063668138540),(1861,17412108399750),(1862,34008024223),(1864,14663336150150),(1867,2310108304884669001),(1868,34426185948),(1870,2236279510273802961521),(1871,65380041),(1872,4620003840698401357),(1873,41756302),(1875,26080788105),(1876,123617),(1878,34418833609),(1879,67224265),(1880,67232481),(1881,7613177733124230),(1883,56966798),(1884,26080788119),(1885,28102444191),(1890,66437845),(1891,4510276845343252),(1896,115401),(1897,17350254516970),(1899,109243),(1900,15146523653786),(1902,1570161296365486223954453),(1903,17626206151867),(1904,4619998340851210825),(1911,1182847721010469317140),(1912,56732356),(1913,17626208786652),(1914,1182775451479383765040),(1915,33460398216),(1916,32275028708),(1919,13353361944200),(1921,65352328),(1924,41759374),(1925,24206461151824),(1926,34425402094),(1927,66450158),(1928,13353363518101),(1929,22967089928777),(1930,17143547118745),(1931,17280996312226),(1932,14251012465807),(1933,34021163708),(1934,59078292),(1938,16383207118025),(1939,8706511870202504),(1940,33080047279),(1941,32140282033),(1942,66403993),(1944,62230725),(1945,17625670345400),(1946,67224217),(1948,25550747314),(1950,8354457687509128),(1952,17625670339256),(1957,4042270952900300831),(1963,8883674980380335),(1968,15969947823752),(1971,2310249382204698132),(1972,8812202962820250),(1974,17063676538924),(1975,14595412521561),(1976,67224271),(1979,24817397140484),(1981,29577264788),(1982,310076423789508079160162360),(1983,25550470798),(1984,8494028689579144),(1985,33603810979),(1989,6849983638758520891),(1990,26080781449),(1991,26080786057),(1995,14251017979026),(1996,8742248554809544),(1997,9023788612148395),(1999,62233803),(2002,31184733832),(2003,12393708110518857),(2004,12393710260367437),(2005,12393708110520397),(2006,67224277),(2007,17063668111385),(2012,27836124337),(2013,4404040798633553060),(2016,55937177),(2017,32274502821),(2021,2180469699504447461961),(2022,9024549643475684),(2028,62740111),(2032,31451860623),(2036,4440174804092930710),(2037,20217631100422),(2038,16930540707478),(2039,20218436406790),(2040,18149594631172),(2041,39489129999),(2048,845870457424900),(2051,30104639519),(2052,15414394378265),(2053,10878103869470),(2055,27023715463),(2056,7895889123256344),(2059,62236869),(2060,3396511158398368112685),(2061,67202719),(2062,15419376713753),(2063,8739145008595487),(2066,27970078361),(2068,66422431),(2073,17626205108412),(2074,63036099),(2075,4620604876705072828),(2076,9024618899801788),(2077,2199422119911302156368),(2078,31191303833),(2079,7614420870335624),(2083,59091652),(2084,59091651),(2085,19661703626254),(2087,2180469422367125315629),(2089,2217904611379285953678),(2090,26130208037435),(2092,56732355),(2097,4040582103040015896),(2098,13357122403989),(2099,23376050819604),(2102,64078549),(2105,25281250964),(2106,2143972110662565957766),(2109,2254760801820231104557),(2110,5769118896299470893),(2111,15143835629230),(2112,8178673266024072),(2114,2180253249584195723309),(2117,3396510735975717298221),(2119,4548085470163399725),(2120,1182847509348299599920),(2121,11977619694104),(2122,13378666520409645),(2123,17062862832172),(2126,8175443316379783),(2127,2310247731867973165),(2128,34008024198),(2131,18973426985476),(2133,153),(2134,39219120644),(2136,23798297750),(2137,54345366),(2138,26080788114),(2139,13838695612057),(2141,2365441970774567067693),(2142,13378874284209709),(2145,8883534307066414),(2147,25550747306),(2149,16383071558791),(2151,8883537143519956),(2152,32805046932),(2153,12393708110519885),(2154,852275716119722388996790808),(2157,8177645701632135),(2159,65893547),(2160,34422226103),(2161,64334021),(2162,5408123596130246189),(2163,17350658479828),(2164,15971962423431),(2165,17350652954241),(2167,2365441265849369393197),(2168,59089049),(2171,8459662894612511),(2172,11443181385730120),(2173,7894101596861471),(2175,605617923695613860404781),(2176,8918514539257506),(2177,16387093913223),(2179,8174892483678343),(2181,3507191623460580272700),(2182,16522784849969)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25014,get4 s25014 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25014 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16985a252f479b85e8ff63a88ff23c583fa35286161398196550a0ce55947170fe84ca22d8a463fa8ff63cd8ea21c584f22f29b9e83e85a6530471735295521398615142c50a1c584f21e68d562fa95191e6d58656b8d1e534471756495be56c94da18fcabe3d4450b13295a6142951d12dca860fea156768858e15e84b6150863e198871654f872b1a491fd1c5e17a3fc8ee22a192c21b892fd099c8ba327a156768872e1dc82666f481d606f92fe4bb878e23646634b6953e480463f8559da2823a0da1eb8ab618a8bc61cb8cde3fc8fee3b88f9a2d69bd207592da4bb88ba2ff44b73328aae2a183fa768858e114863e12d9c221f887e6194a17a0848ff23fd8f163a8866213ca0fa16785a616886924d49fda4d84693277874e09946634f693a6833874e06497e9194c4ca22d8a463fa8f3608493ba4e484f22f287cd12dcc9e2a183fa332872e1dc865222ea17a08482663fc8ff63b88ea219884f2277a0fa4e685a23f68c0e04884b5198d3ca2fc8bfd194ca860fe84ca22d8a463fb8f9a0848b5a4ee89de4e4463f768854615b953e4dd8d564df456f0849389151d37a07595a50ffc2323328d92363a156768858e151923e4d394ae0709c6e13c88420ff8139151c2323648d8e855858e354857a15193124a8835e4b581c271b922a85e813a52e8ff613a85a232b454708c8d923639da2354857a151856e0709c6e48a884204e84e6168863e2a3a17a3fd8ea218583f25438bea53e463f59390e6132456f3548d9208c8d8e33285462ab9da20bf8a8e85e84523fc8f1608493ee4e88c2e4f545473328aae163857a57395a20f384f22a381c271b845204e8bea56e45434a9940e47e450b13c8be912dc4fa5d04453054a0da11a9741107ca822a1932e50394750ffd4ae51190e652543cf573940e4e143cb19c862e19197de0679ac2064846662843ab3b58f6621a43a7490940e47c435f484940e4c442ff4ed8d8e503964d08ce15616682310aac2124fb423316382aa08c8d5215e82fe3639c72575957e40e85a2768888248a962259a95160fd8abe1858e8e3b99e2659542ff08c8d9236396890aac2aa08c8d8e03042f308493f10aac59a08c8d8e4c642331668d92354857a163869a76881d608c83fa083882e13c824e71c888248a82f20aa86163a58e9a3cd8f9a5f895ee58094e62a28f050bcd546555955a34794cd093d3be4ea8a8a277874e2d68f8a3e887d23b3869218aa08e456420f76888e24b7824e083423376888e24c5965208c961e20b9c72220884204e966659d8c2205693450aac5a216b94dd093c88248a92c64bc8d1e49a42334fc80d2594420f4c592de4a0921906de17a13240c308493f501fc8b6885403f2319d6e23e401b1c987221f7887a23e400f003801700680ee005401b00580ea00f823208381b6005807e006943203c856e019824d00fc20e0a081b601f80160198ca600f82aa10780c10aacc42726403f01f820e329801606d801a08c806608e82f232589c62e48a4e2be803e1c5818e0bf424f107a0362b780e508cc07e0a4824d083c5160838a26799801a37f801601f823a03c863a2ec422319484b5083c20e03a8015083c1b601f8016019801a083850a0a289222739f9a01f8016083850a1079e1d083c01a37f81b6005820e32582f230c9f9a5f49e1d083c20e30a801a37f9f99083c07e0a68c1d06dc07e00583ca0f481b60ab80f22ec837d06dc07e00580ea037808e0f2823a00684522679e7901bc92224d8ab1005c07e005810201b8402006840a0d6823a2ab801e0df8ca676f90d2368406f005840a0068aae7958ca6151401701f801a06d8afe21d801609382ae2ec878279882220ea866e0aa82920ab823a08c999601b820e3118c4e86182760d789962ac9d22873435f69189fa646422306d801601f801a21d823a0e9420f1848662608406f64183ce68c401706d807e0068b660888015017c03a18f401700681b62d7807e2b8835e01782f208380a6005866e0ee99962448c566e4401706d801a01f80162938dfe2ac40172b78ae22d789ca293887608e8a9e2329cea005844e1e683fe80b805e0bc820201b80a621643ff2728a4e0ff435f06d801a01f8b660a5810906dc8f60d7801e409807e08e801a7878ca63ed9baa1f887f619b854209d83b221182ae0a482aa06d888e26689961ad8d421ca878a2088505150c54253f8231211c01a01f835e3ed823a4098c363298b926ea801e09d85ce211888f2aa8a560bf484726789967dd435f0068aae21180190bfc75600b42230aa8109005cbde005407f01f888e2b8801a2d98b6a2bf94fe0bf80ea02b82220d7866e14188e6720933e538435f006807e2238b6a0bf82c209342ff2d988a22d78b6a0b982fe7d2835e0bb488f22388f72ab8019223c01a01f884732988d27148d11208d62e58396421cc96591d5c8d2071889d14ad9be61b87a667444b76be97ba1a29ae5118c75625e43ff267823612d43cf0ca99bd0d6c6221898f71) (ReplayFast.packedGroup 6 0x3e989ea0c38bd5083c6c60be8ca22b08a7a29241df0c581de1a941b704180c24c384f2099950a0fc858e57282124fa9c7255c815a30882fa47791d60a08a920c59662592840a06d820e660873259c846a1199c1e1e5420f030840a660830e0834267041826648a82cf35d81d60a2c21e4864267041922a030824f4c381eb08493e9077c46666898760b381925e241b7163922a0c581e9041e156163810603081b6571821e4a941b706d9c721638106030922a032824e07788ae08782662a492ee4b68a8e85e87361b18ff23d28ee27d586da20184de18a9de1099d2660be83f24a18d4a030857a36993120c58a8684a9a0e3f78ff62e78e823a8828a14c8e8618541df1638d4a030857a55b930a54184e60fc81dd093c58e06d9c72041922a03082828758d6a86183162a491ca55b930a40783f225d84e6591840a07a99821cc820f119879602b986507ac40a75d9991077c6163a48f6685e964506dc0c2041a1566e441078558d5e15e858e041820e22b881e07a9c7206d90ee087924e49b83f216b90e21858bc62f28e9e4a68f4a0549c1e235928e1d2929106dc106357820e07a9c7215e821e032824e06d826616983f20be86163a38e923a08f6614ca17a103903640b9d7207742670548c16403925675ca13e07792521159c1d06dc57a099925a16983f21858e923d981b5099cbca0998c224929276169a1fd093c21e327857a13884ea181901a49290160be824e49e88ce753847a43480ee325424f22ba2163fb8e4a49d8a8e0d4420f04181c21638d5e030857a07a9c721ea820e4a794d644c9136548882e0fc90fe308815a43886162f18bca3a395b639b815229884ba1f9840e047a169083c0c271c87aa163820e05482f2093925d0bcc0ca030857a16983f20be86163a38e923a08f6614ca17a10391864609bfe00b424f0328c1643a94c653b802e43f8c22056a17a6ff9bb23f7420f15e820e16983f21858e923d9a17a33084c9083c0c215e94f613094c507ad22a041c58e357810608381ea503857a08791f60fc82fa09392010aac41a480420f041858e35781ea503881e087920284fa17a47f8ff26f78f4a869920507ac21e15041071638d5e030857a041940e4e0920e4d584f216983f21858e923d9a17a4ec41071638d5e030940e4e0920e13c81062b88406083936a1688c2205593d24ec8152308882e030858e4e0857a2a3a17a22e9efa3f78bc639b8ee670781ea0ff939e0968ffa0f8420f030908a423858e7ab8176175887e222889a70183e5041c0c2503920e13c858e4e08c9e357857a36993e20fe8a860bc81064da85a22faa0fa84893d23a58bc63cd9c1e0834107175a1c20418aba4f082aa4ec42f304891790aae17a1ce8fee3e68ec907ac79207a424f2a38f0285e42331758c4209c9c0a3f8420f4429369041caf60f040c308c84d21669f5a6fe9d622ab80c21a6866e21b810652b949a2a09dc1041c86e1a69d626fe9f5a50381fe18f934d030c24e08c859a07f854a7588aae6fe9e6a0308a8e0838d660fe81060f2420f0aa835d030c0c2083424f08c859a16381fe152872e7588aae3de88067b89d5e6fe9f5a79a857a0938a8e35782f212d83fa041c1066a242f350383ce4f593a20bf93c5093c20e13c82f254f83fa35c824d0bfcbca18b8c9e1b182fd134c2327d69e6a231859a163854a3e084d21e185da07c940e4b6964e3598545176d65654f9651134c2322318f82757854a163859a79a9f5a1e1877202384d207f93ba480932e4de93b63578651134d19275d93bd130cc22099441f2038f550bfc8ba33a86d909ec27a0d842672f288b61b984d27c54233363885a163859a08c9da23648d52238a1562ab864608382fe1c586620e9854210783fa85e8fde09985da54f84c27e592fd176c72a48542ff364859a85582321c587d1083d316083931908ccd8e1c5884633282120629da23648232163885a0bf841e2ab85da1919eda2fc83fa1f3810669645db36488463328aae0848716163823221682fe1079da213c80fa03a80fe0d69c221f9809622381de1109ad234c85d9223d07641b8d5642042ff76893ee4e893860bf93d5216dda221042ff3308ff23c58c2e0bf484736382127688d92354859a1a687164fc93f60fe84f220b824d1c5c23203f8715151dda2151865251d47d30d793151f3d3a64ee8bf21d38a8a6cf47af2a18a8e4ed471703a803d01fd14a01f46932499f31142c19261e44537ec9efd0ffcc223c8423308c8d923548d8e0ff83cb142886e332a156768858e15e8aae11481c271b922a210819a22f86920f292411a4c3f62778716169869277a879b2f284c91c5d43e35594390f2d49a51d8a820f2445321b841e0e984527d7953e4cb863f3559335142ca860fea156768858e15e84b60709c6e220922a210850a1e6863e1eb869249c87164ad47af4a38d564a6463f4b092fe4bb863e499479b4b684ca49d871713a8be9142ca860fe850a1c5a17a3fd8ea21e684f21a4a0fa)) (q (ReplayFast.packedGroup 6 0x3081f61f5858e572950a0be83f2041816e0b391d64779e2a4c384e60d8416f07d815e030816e05ce1564c3416f05780c207d81ea71c8106145815e03081f61f5858e572957248a950a0be84e6032816e36680ae28b848211f82ea1c1883d05bc0c207d815e04187c2585967239a964a2ab862e1919ac1057c10607d80c2057816e163913244d9e2a4a78172030858e44d9132362851606d8a260aa861a2f98482115828505bc1f60578106030816e163929e068c0a6781416f05b81f605780c21638173084938105bc15e04181f6030816e163969e4a7416f71c815e07d858e030952207d815e05b80c216395c20fe8d66139857a48a90fe1858e922a1a1222f181061f095b630a851625b958a567874e18b83a905bc0c2099415f041815e05b8522212828105bc1060d7815f04181f605c81a205780c28559305057cd661f08c9e030857a0c3820e16a81be097839222d8a463828fde3fd8e823a8853a18583c205b815e0bc43c3855925d0bce15649f415f1f083921e388b63598a463f784a60bc815e22d878e237a1564b99d3e2bd966e19586c10e4e1564bd420f030a156483416f030816e4119042083430f0fe825f8559239068c17204181f61f080c244a80c215e8d66068830e084825e42293d20fe8a8608388b64d58a460be8f010c3c0c280e41a335980c280482124f4936a22d85a2139940105ccc9e04181f6030857a05c87c25a7923a4bd93062a188b63598ce63fb8e4a068922a49741a3030923a2a183fa15ea1c905cc52204181f6030851605c866e359860e48a95020c582fa39a8aae66b417371c81061f081f6030857a05c94a204e85a2139922a886861639a839105cdc7204185161f08c9e30a81f6030857a48aa21a0c381722a1839218584e606881965579dde22d8bc6291896e3fc953a3c5a0ce552439332780c215e8e8e3a48e823d98ce621988b616194f505cc0c207d9c7248a830e886857a50a84e61858e923d9a0aa05c430f16885a653142ab1458bfa7a0417307d80c251b410707d8172030810652942831458a263b0820907dc1f60c382aa0a0427b08791f9082cd8a30a851608281b628982790aac21a087858e3628c2a14593fe08281b628990023ff827b3018bfa20e844e34d82790a0c2820c3821a087a15648642830c3858e0a0821a087a15647e42830c381f61f0821e086a15615e9212482880a0aa420f0a08a0a28697f6083430f07d835e0c34363145840a660435f362851606d8a262f98bfa12084562128ec220e82874279bfe0d88e8a0a1802d0d4c502135845606d430f07d969e0c383c60c381f65a7858e15e821e4aa922a49a969e1f093022298d7a0d49c0e78592c61d19d3e4bc43531f582fa0fe8f3e391911a0d4430f07d8c2a35a821e71c830e48a969e16392a232787c24be923e22b857a145835e3cf9e161cb83924af896e28b80ae11f99f66ef82e90e4e13e4b5435f3d9911a339430f71c821e35a81f65a7858e15e922a0c3835e2a183925a787c24a688ae0f08f3e7039e164a3874674f92950f0c5165a787c23b58f6633792922f18752366891a21a43935a788ae35a8a463fc8f4a7038ff63a88fde3a08e4e1f08392202841a4958a463fb8e4a2a1a1c90e4d27a49692b616882fa18585321289d3e0e48abe4b8435f087969e1f0858e15e9236489880a106922d0c3c21e849420b289820907dc172041866e0c387d622b9d1278480ba059a16607d948a51d903e518430f041817284b42ff6229a5a1e99a85083c5020838fd50bcca463f78fee3808fce3e6a0961bc86fa80c42cf362875e105428313e8c423d885d60a0420b13e8d8a5018ec220e8be62fe884a42782090a0cf861f98456323420f2f98c39082c27a78641b7362940505ce15631181b608380c205c923a0849c720974173030820e1ea820a31181b642d923a1f590ba50a858e30894420558212524825e05488ce07080ca753802e11e81726ff90d28588442325420f0828c4606d87d6855821e503858e311857a47c921e489900a40181c271c8c9e0669222308820e0558f4e48f92362f18152298852e70781ce1f99c1a7989d768588baa34c8bb507ddbc611981f5083c4ea30885a60fd8e11082cc4606d820a08387d5099c58e510420b31180c203585de081820a22687fe725420f041820e09988ae20782820b3858e4c982f25e58fea3cd84be05b93210bccbc62f29c4e4cd42cf041821a09942830418266503a015099d40e097c0c24ce420f19b810706d810603081df5a1a156087931906de156041826606d81de0fc821e49a41df04181b616381de08792a9077c10609981b60b39c7235d881e15e821e49a928a16984ea1858e9e3d281de2a4a1aa4b741df04181b635d881e4c59f524b741b70998106030857a4c391d2476950a20b84f216383f257285a60be82124fa9c7255c8c2205681b618590e23a38e923a58bc639b8f360ff84ba319825e10489da25881de3698afe2a4964a598820e2478f5a) (ReplayFast.packedGroup 6 0xa8afe1db893a1c68ae62df8b6e30587620fc88828788086036858a2a3816a83d40db02a906a415408700980c202a861e6999a766969a3e19f858a45c402b24b80aa2518ab202e8026030808e189895618890c61dc80861c68c1634c83f27dc88c683f82ea68f40270098c1600a80d905ac4821e6918d036c48202a8da624b89462a880da87580ba42a858a0839b21036c4a612080aa87591be0368da612440db0098c1600ac08e1888df1009c02640480262b7808d009c02a25180262ae848202a8da624b8aa212984b620784aa875894e304808e187940e03691b6126918a4249b4e6e086d22359b6a3cf87123d98ec63309139036d40e207808e0fd821e036907a4cc9035036c1d2097402b0098aba12984b6207848202aa1d647a91967d487520fd8f463e68b560f189da45ca07a288402712d848202aa1d640984ba023802a00980da075816912ed0261c6848202a8da624b89462a884b6875894e304808e24f80da1da8a324d781d66dc8bca42144b7129848202aa1d6023861e251892e46e91ee46384b62a88da64789d422a09b4a18b876a45b44b712984820238876036877912ac0aa22988ae46f44a712080aa87591b24778482473808e18984a646180da5f988764588d56471449b02a84821a591e1124d1ea251892e2a9808e18790c64659b4a1d4862e6d8876a45c441312a84a5056c20e05640ab1268492120808e81484b636084a6104821a4259092421907a207821e1d49f524008f3e02a90723b59d2e76e9d8d12dc20e2128ca681c44ab12a81d633844ab120a03e42544a712091ce1e8908d126c08e3618c622308ca6030a06d124c4923a9808d124c49224f8956253892e251849a74e449312491c6126cd52125dee2023449312088e2063448318986220239f720838482212a069123c49217f86066aa448302ea156145848212383fa124da3e17e9a21120c4821238a8a1b79185123c48221286364714483023847f1dc9ccd103c81a7d343a719f97d50bac58a15f9145066c34e63e415b11f8702668833e6a2414b180824d02ec2ea855820e056821e086900a401924247c83ca71c814a7469226066922202e90e61f542eb05683a65a7814614682ea086905a5a543a705687c202e880a083866e44887d6087821a402900647c83ca489922e160841a48f8d8a2a492321cd9d766c2438732f81ca79c857217381b9052c1c2233814a07b900a401814285a42cf233820e3f2415b05682ce3648d8e0e1a1561a68cca0e9934e7d7886e1a684825038d564cb438785588c61a680c237b81c271c81ee06681220e1936652b90ca030886e1a68cca2208aae02394765229d761d08a826bf43871a6866e1209c8e7b38f0e508836b3fa8cc10b3c15a07f82ce056869a19b836a0e1934212084f210393223089ece055812278e9325103c69a030866e38e932616084fa6ad43873eb81590dac2120b3c15a0b3a156231869a3e083a50b3e156231869a37ba03648992227d68f8202e924206690e5056c49210387d6855923a803933a056836a1239442160820e19b9c7248a8d8a24182ce67583866924493855a00e4ce820e10387d648e836a12394421608e6a2ab9a3e48aa219103e15642d90ba74690bd056c66e529815a1249339056c15a03290b642e9c5d056d0b642e9d72032a15648e90b642e866e6e5859e3f1849600b81766ff942a103815a13b8c2236a9b9d125d0b642e8bca02e820e1224493034946d123e01242d90ba17481cd0aacd8a5018c4a0aa86390dad0b642e9d720da448b0329d21120c0ba21b867221040bb02e949203090b242b88c6120933607081ee04fa169120c0ba52488c61a68f82503949902ec0ba087923502ec21a4cd9e1202e90b242b866e85b80da51584ca104903e51f44670fb846611a447f1c0832e0d29a0d11ee1de11e994a0cf98d511ec3360d39a0d052c14a7bd43cf0f39a6269d8b0a69e43cf0f38b2e2c59a810f3c3ce699446b81d8b262cf9b6d119cb1a2d29b5d115c33e5ff445320f97420cf924508ccaf208c444f27b83160c8a1be2bb8e71110c9926dd40df0378f4110cca0a84044172cb9a39028c0a286d441322a88a613244075719382034959d0ffd30a831920d0f9d3ea59280d25a143db0839cc232f80860f68ebd021c08e037892e02143db08384310d4c24208d83510f3cb0269a42670f3875209943cf4b587464b243cb174814f0538452648423370982310f1cd6e73e43c311888210ebc79e1d543ab25784a9060c182306439308390310d8c20e125435f08384910d6c20e1264353083848d0c3c20e12242f30309e350bac20e839428703f80ea0d690d10a0e04a3414107041931d09ec20e72b42671cd92e9097cd622d440170059a49093cd52005420f166810507dc4020f641eb08493b106fc21a09e41b705da16905bc3ae0f58ba9057c21a4804107041816e057835206d415f03081f6057810647591de05b9e2a09341b703081f60579572041816e444815e))) (q (q (ReplayFast.packedGroup 6 0x16382da07b8baa23180fe02b81b61c883c1151c546042486718e830d216c866216441721b8b3e105486f6be8b3268d486b68f9b0e2c69b19216e0f62169a85219e0f60d2832e682485b0cf999d212cb2e2d29a3d211ccbe86f428b0a293e920fc4ca2a3930120eca8e4ec45477ec8ba906ac54606a482f6ff8635208c05238f957504ac19204a481b0fc80b9205c14e08780d5017c68a259a1f2017480f13e843d201c59e3e585b11c0c23608f80a906dc1b61c0834a0d09931038c0e2865802d120c4820449ba1120c5d26e88482274474b361a0651d1c20e173a18d1c5c7461bb833e0d398d114dccb286f44bb14d874a0d383365e1431308f831212e424309089521c547df15f858a45046ef1bb874516ec87a31d43670838365104c20e5d3412f38d8f3238a8eae1a28a162a2812d0f1c3c610485ba09747d72998a4e02a4017083801515dc1c2234857607b47d30838d191f3c2361e787ea1fc828e00b82ba03b80711aac6aa1e48ea91aac2361fa87da1aa80f203f87120a686b51aac7ea1f686ae0b286a91ebc94a2ac47ab5d683365e044931ca834212447a308383ff1ea87a20ff8192124c4925d247ab1ea87ae0648ad11ebcbba0ca97751ead862064974d1e8c3420cd98650ffd85e0cb9859099c2660ff479b12c80020cb96f11e5cab223384b11e3c78e12c8aa91e3cd022ab477b08380a9085c25e446821639a476f1ff8d4d1d8d7fa5ef833e5e0475f64b834e6d447131fc87ea1e787111d5c7de1f98071115c1ca76c430b603830a0d3845502dc0b61d5833e0d398c51d5d9f20cd99311d2d7460cf975d115c45660347476819b1a0cd9945154c57602144974fe85520c5436712583651d0c34262f44e33369f3e02a443725484350f6c5ce0f6437f354837d0bec03a0be41f703381f504dc732205408f02390cd024c09212a813607b42ab12a889d059c4e2059976a6f3420b0aa82091cdc93208d894a2ac89ed1cacbba5d2471b000871a0cb833e5bd471b5bb83325c2471730483611c4c07200b470f19f868e5de83365d4470723f870662d834e66b47070cd833e64044d313496ae5ae834a5ac44d313483420d396f5134d70a0d196ed10dc4d210d47031c09a6504fc13e00b46fb1c1870e1be97491c3c3460d2974d1c1d79e5d783425f047030d398ed1bec34e5e4469726786951bcc05238f80591b9ca0284046e31c386cd1b7d24e08794d51b6c74a1cd939512ec4ba79446c3482821e4f446a706f93811a8c4b22668ab11a6cd8a72a411f047802d04bc95e04b4653299832111ac46a1949a4e0cb99d9194c34a194446b6b799ba0cc9a2d119c21e05343cf0f384662cc84691a5c9922ea45df0839ef5169c46e1119bfd0bec9661a28bc1053c0ba16992121a5820e169921205385d24a885de49882fa1a68aae4468316672414f1a685a64849c72053813a4a88aae44685a26b7469b02e869a16293151a6c5a6484869741285d9187c5d207345a7169861e07c88c63e087d1187d1224c4861e2ae869672980d51a5d1224c488d236182f27629d5a7b88bc64be92be4ba8ef24b5461f086818603545a708680d5003c20e00345971879061144c24208d8146146830d035c0ba16593e214491c20358629165e1ee59085a659f940e034968216595c215f8617083824d169d1c200a451316996821628512083800e369842604e820e2ab8e6a85585164c184e66aa45a714485a64f89c6687b45a747085d9144d1c21a593e217686964f891c2009813a144a21a54095c2169857e5a0820e09386163a48f6685e96411a5d5c215f91c20849306083824e075802a59f4597165814919bc20e07b402b1468029198c2124e8465700086560cb832a5ac46575bb83365ab452b72d852a0cc88726bb46530cf998918fc24e6c8463b0798b6106ddafe642834668d402700981b518dc02685a448b0098489038c026038420b009820918ac02643446270098c25188c0267c6461f0099e31186c0261a8460f0098a0d176c02674645ab009a201166c026850458f0099f1d161c02672e457b0099f2d15dc02683245470099dfd150c02678b453b0099d1514cc0263db452f0098ced140c02674844ef0099d75138c02678844df0099d65135c02632a44d300997a5130c02671d44bb0099c5912dc0265fd44ab0099bb9129c026256402f009802d126ced61b841370098135125c49664e833668044970d3833e632422f125990e08b9a39125c4960d0834e69d449764e834a63c44930cb9745120c026018802d073c026073425f1eb825d104c13a2a28a8655543c784795a22a195a90bad6b6227425f4fc8a8a4ef41d308399c5063c23e09081ca15d416b0be857e675408f165808d036ccbe7c1403f03b810200f40c33ac88f902ac9ee02e408f32c9f05021c8c60309ef500ad696009c02a009808e1879f8282ca0921f9a166104402b3548496120884a063402702380267b88026030894e120892e02a8c120238626251862202e8ab2) (ReplayFast.packedGroup 6 0x2c9886a0839afe0b182ca6aa97c21a79aee00e9fe108ac20e0b0830208397c202c983668f83926c6837208a427308383920a69b0e02c983668f9b1a09c82965f080c61a19aed09cc29a08386720e4886a6c3804602b829209c97c26aa813a13a84e63c743930839a3e083861217c9b2234c9add0dfc84618e437717c9add0c0c2c612340b303c80b10b8c0520db864d09fcbca22d9ca102cc0b209f9da22ad864509fc20e02c827e01182e236988d23298d1a0e4a1c50b8c20e03b827e6bf80460c0884a0ee9b0d02cc20e03b9afe0b8884a6c383b628b820e6bf80ee68f82e22c99b1a221837e09f8702011970a3698d3234a8d220c685760eb9ade02c802e07d837616c43b7083837e6bf80ee0b8884a6c39a3e2c99b1a09f804608383b60eecc7e12343b726e8da66e98d22223437f0839afe03b82e22129b0e68f8b266c680467689cce1109fb202a42e301182e20dedda20c0435b087a15605342e30839aee01182e20c0e15620542e308380ee09f8d526bf9a3e1c080462ad8fae36182e2582961a58786065038bea4e8802604e42e3083868203a97c109fc20e152863d022c20e6c69afe6c39b9a1a389ae25a8bc227a99723da829e378808a6aa4227083819e0649aaa11b989907ec6863aa888a07e405b03f9afd011c20e102805a09f9b0e28a8a121929aee0c09afe0b897c21a099120118a2602a9a3e1c0970a0429fb26c686f265c82ae0ed80660899fc24fe85020c688a50b8c20e09f83ea6c3427f102805a276827e03f8baa02e820e1f580aa0ee83da0b8427f08389da0d69836102805a02a991268f87025f082e609f83ba1e09b1a0319aee1929f02249850209d831d0d6c20e102805a02a80ea03c85450c0c20e1e18b9a18f42eb083848d016c05a02e42c308382c1016c20e102805a5f082c30b0848d016c20e016840a68f8afe0fc822a65c825b0a4848d08ac20e01d9b0e09689b20be822a0bb9aee38d86863cc867211c89ea2589b1d016c20e1029a3e28a82ca0a682c63f997c265c9aaa6bb805200e860a6c88b6e2e69b1a6bf805a1a08e3d09fc20e00d9afe2bf9b0e2ea868e25a8bc20ee9971099c20e0f2424f08493c5091c0722aa414b08d8585030c20e639832e1d0407303081c60008a4e2a6894a00b80720c0814901cc20e296800203f810202e80c207680720ff894a071802e03c81ca0708a4e2a681ef083a206367818205385b217883fa639407325280c2071802e00080f203f810207281c22938a5201c8a4e2a681ee052c66a05241ef2938a9a1b2814b061878901ce2060c0870a178814a1db8071052c20e0a49a1d030c8d212c820e00080f204088d207b80ba2938a5a2a687ea19586ca1aa84860bc8789000dcd600040bf07680c1002c0ee03e8755000c94a17680026069c8a80b8a5229583ae29380ba2a6894a00b80ae0c088263df86ae1f6831a0d6878e2528a522a68a4e29583ae00b882600080ae722a02e0c086ae1f6831a0d6863a1f88f7e6069e4a2968c8617884fa09f820e6e4924607582660de91f5000c20e2958a4e2a68a5225288d279883ae165800209180be0939b0a6b9970233e84b218e88be6c18622070989641987a6002819280840bf00082462528a9a2938a5229580ba29683ae1659e6223482ea05281c207284aa1888fd24198826002835a02f99fe677987233e819210a99f902fc94a2948a9a293800223480ba2968a560eb859605281c207284aa209835a091862200282ea4198fd279889420cb837e33e80be0af828e0ad80ee1d5835e10f8f9e1e3db92075857e1a940bf6209a5269b80be10ac7a66e191690dfc42a69c435b3548da20df414b296814a12c42eb2958a5a29481da18e814b1f38799000c94a2a68a4e2948a5602e8a5a0eb859623488ca05281da0008639052c20e05288ca2528a9a2938a52295892602e8a5a0eb859625088d222e8cfa0d6878e000c2ea0cd80010d6c35a0d881ca20348cb083894a2a68a4e2948a560eb8596250824e6c2970233e831a18e83622038359165c5960f048bf1e4863a1f246df0eb830110ac20e02e8aae2348d1203b810261499fe5c69b6622e9dbe18e8382117906610a86dd22ec20e64d9b0a0cd99fd21bdfb2042486708388ea11e412700e81263ae9fe1173e17a02e43eb08380fa03f82ca02a83ea7cd8ae22eb43eb289820e02e82ca03e80aa0fa886e08380ba0b280fa13480aa29a8a6e18e80fe1c080ea219835a0838dca02583ae1409be90fac20e0b280fa2db80aa03a831e0c885ce0fa48a729aa1ce18e8359228c7da06e488f0838bcd175c1ca0c545bf0838149113c43e250832110bc9322528aa21c0423310085be13e85d6413997e10b80ba2ab8232095844d222c7e27934883622987e0d3985d21dd41200243a70e997ce1a39b2d0e9c6820e9473708f87350f6c31e0c8820e0f6846e1118f261739c910f6c86e0c7832203f88260f64873209813d21bca6e29a820e03e84d203f80ea18e8a6629b823e)) (q (ReplayFast.packedGroup 6 0x1f939e1d187ef08791fd1d1d06e5f643038558301120d58a54e90de581430301f830271c848112fcda6003448354e821e49c430307084ea308826608c81560b3960608792b508cd58a087928d01fdd5221088320da815213c939a2f2a1567b78c46332807e0bd9362109937616084fa0c083da1fba1ce08c8af90bdc4f22318d5e3089ece05581223c9937501fd3a213c8bca3578abe4d4807e4d88c2212f81563ef937639180ba1d1858a0fe8a860bd407f2ae93a22f284f23578cca7098e724dd8c9a32e858201f8b0213e800676983010dac0860489c7222095364419c8e1208f0e0da9519220c08604884f23579ece455864920ce1567b78d5e4ad91fe2f280860489c8e27d9c723ef84be49c47172a38005054c88257da1564ac8886580871657f84f2357888a4e580860489c7254c9ece05495f11eec00620c87b91c5c88257d914e22287164e5488b85582124ac488722095f64538e5e72c95da57f95fa4a085da4e54883220821a4e5821e79692b1220d602220958208682664e5488335a821a4e5888257f881e453848a57c8cc22f28fea3cd9c7212f9531220c21a4e5969e08792b1217cb822e180b1208c2de0a7868215c47af141867a1a38492083479724a89961e5a19d167c3221de40b316780b21a0817d047c4aa047471713b9ccd1bdc58a02e464b032813d0eac29e0dc80062ea84221e080f21a1819a15c804e00e868a7bb83a9189c646192892676b832114bc30a02d86f61c54437067840a053843618a852e4b485fa2a2800514bc7520574437410875240b443310081b90f2c9321eb40ab8559269017d79e0179a59022c87e226866d005c822005403700d8017005808a02a83c9022c08a2174017005808a6a2422314b84321898435083c20e0884417083841521ac20e22047370838735216c20e216442f083842d08cc20e08c46ef08386ed1c0c20e1c0484b08388911cac20e1ca44930838491134c20e134438b08383891d2c20e1d24847083a0651c6c20e1c64763083876112ec20e12e445308384511c5c20e1c547070838705138c20e13846fb08386f902dc20e02d48230838df9024c20e024465708386551b5c20e1b541b708381b511ac20e11a452b0838529036c20e036422f083822d05ac20e05a43870838385122c20e122447b0838479203c20e72d41b308381b11f8c20e3bf47d70839cf51e9c20e245450708385051e6c20e491478f08396f91dbc20e85d430b08383091d0c20e842470b0839a291bcc20e68746cb083a09d19ec20e6654503083850119dc20e724466b0838fb118fc20e5c14623083996d184c20e60a460b0839a9d17cc20e6b6459f0839af515dc20e66f45730839a31158c20e659454f0839ae512cc20e5bf448f083982d10fc20e6bc442b0839b01108c20e69043ff08397c50fcc20e6c443eb08398390f6c20e6ab43cb083991d0eec20e64543b708399050ecc20e61f439308396910dfc20e68443770839af90dcc20e68e432f0839aa50c0c20e6ac42e3083995d0b7c20e68d42c308399690adc20e5ee42b308397650abc20e6a8429f08397910a5c20e601428f083857109cc20e670425b0839815094c20e5dd424f083972508ac20e686422708397a9066c20e608417f0839b09031c20e6ad40b308397c902ac3460014083020833e0cb9a21022c34a0664083660834a66b405b0839afa67b833664b405701599e60cd9929015c34e0cf98c1011c20e167856216c40430838c7a31f8d0d00dc20e19e8e7a5c38df9006c20e010401308388c61d24007083801203e97c200682be6c380360018032626846e121845a6aa9b1e6a3828e0898c5219d997100dc20e02c983600480fa5f0804e0409afe00682be6c3868e0208dd21af82b60a39aaa65c882226c817e1289b7e6b79a8e672854e705401b08380120069aaa03e97c2644803602c98360139fe23758e1637486be85682526c3890a0a999727f99b7e6c683a2672401b0839912083801203e97c200d80b260d804e0409afe10082d2022829e23a9b0e65c99ca26c868e38f9b7d004c20e02c804668f83926c6822a0049972015991202a801a5f082e60b780361bc867209c820e2c89b2231f86920c7401b08383926c69a3e0168019015c20e0158013083825a083824e5f0822a02c983668f83926c6991202a80360a59b0e031896a6bb801219c864a249831d0a5c29609380b209c4297083839221a82ae123424f08383920ac886a006405b2c9805908ac20e08a99120e4824e21a9b1a68f8b266bf869e6bb898203f97c200d80b260d804e0a5842265c4297083991200d82ae6aa819e398424f08a80b2006824e09cc10a083991200697c200d80aa68f83926c680465c286066aa82ae65c82e20878192035989a1dc84e20df424f083822a00680aa68f82e60ec8375006c20e0e49b1a1c080b260d804602980fe188814e6bf9d461bd8816006824d08ac20e09c805765c820e02c98360159a3e0e49b1a7f98e32378822a) (ReplayFast.packedGroup 6 0x33813d007c0ea03c801602e80e601a8062019801e02281da02f856a0c5804502fd756011c46a116846e1338045022c08a02f838a032c4461bc40bf0c5846a16c8f2a0b185e607e80231ac820e009401f02e8016039806201980ca00880ea03c823607f8cbe1719dae06993fa0c988ea0c7894285582860bb801e04181e6121863a02f86aa1e382660829b920ba8bca2a384c90a1e15603a80f211b82c678e85460f38815007e15602e831e25088ea4fe80ea03c823600582ee04181e618e80be1aa801e354826608283e60868289099c5960859715041c35e0418c7213141a7072828e116844678e8452069820608ed30e0869219081c23a08192d108ec15e081ca8e0ba41ff02e80160188066032806a1558316178871a200806e02e885a01980ea3bb84fa136845a86884523aa808200181cf14a883d020c5fa02040cb234803e15585e22118d26223806f1179fd100fc5921219c61005c1c202e922a099831601b823a08d803e0b380ca00587de1cd83ca0b28006006a16203e810203b80b60c287e61fe820681f8d321c986ee14b846228e8e2d005c0ca01b803e252823624c922a07080ba23481ce1c0801636097b1073cca6099a16204080ee1fc87fa0819ed23f0872677c8d32219406f176806e032cd5207f85bd01bc2f602e922a0998316032850213b828618a80ee0c081ce3498d3218d81c271b813e177882e21e843a16981a601b8a7211482ea44686962ea8a02129430302e877a2ab8b8280b808d01bcaae01b8b8283a42f718a80ee18d80ba48a81fe00585a61c242cb08d823e0f28479090c77a1388cf6227409f19b809e12a4233172855105dc65e00941372a1813505ac57609c868219f825207482ca2e0816703e8779055c72a12484120ca8251054c40a054870215041532ed8d222ea413b04f866d04dc58a00140c704d855e2c08ef5023c7ae1ac8025021c51224c8236090407f1b58b8e083402701fa156009808e4a34027055813a02180c675485be009a15602384c22a492b605492ae2028481023c086754808d055c0867548026855821e408413b02180c675485be01f813a3609cde23480ba16187a605a90d904ec08675485a1031c086031906e04e85864ea413b85580c647f808605d8c620234087031807e059958e4e882f6586823204e8c2213a808605387c65828156796961d021c16603193a245980850bdcfae00981661198166031969e4e84233031816671c93a1031c16603181af855821205340c775483f501fc0c601f41872ab858a1c540c77548166855814e37b866101fc186059802617d8026061807e0c080c5061c5d232f818e1549ce60598186053807e1a692c1061c18e154808d059c0ba06182320bd88d206b8166430937508cc1662bf9ce61749e5a08c9595061c1860da816610682664a3441b0618fae023436b3eb802606b87ed061c16606b81864dd91fe0238f120bdc1ae2bf93aa08cca861628aae00141870598266564928e08c81c20598afe2319c2e565836a2a1858a1ee41671488166106802606ba15647f8fae4e9906e13984fe210939a0bd93aa0bc818670f85aa178441b05981ae85587ed059cafe059803e009821e4089e1279680ee10b403f00f80ba70b8735059c166021c086023416705980860094167176848a2bf88e2106816602e885615f84bd106d2ae4ad92c6202858210644e706b84fe4d89106139802616f848a54b95361d49e163cf8f66187951a82a95460879e5a49c44e713f81ae4d89106021c64a02141af08680268558fae06b8d7213941af0098fae85581f208481ad13fc4fe143940e13f850e71c906e85591fe087802623185ae1099376210939a3308ff23c584fa72381221e6858e19b45af16084264dd450f16b85ce71c93a6009850e1fb45cf3eb9c724e945af0fd8fae85584e513fc5ae3b7802608784fd16bc5a23eb962254f9c724ea45a3023a1564b144ff71c802608693aa41b91fe23480923bb44e708492c1130c026087821a12291fd120e1a63cf8f66173430300993fe086821e23c91fd023c21e009407f09980da311808e0fd85be00993aa01f83024d884824d48c5e1fd8df1120c81a16b881e08791fe5f6939a2f286f643843f70868025031c21a4e94027009939e0319029009c02609995890c0ce3a7318da5031c02656280c6394939d031c0c6584830250396150c0c0c65849e5a4e785be7a540c7009958a45781a24ae861e084939d009c0c658580264489611009c302035802654f939d0c0c0c6585915e16140c7009939e031940e58440c7009939e0689029009d15e0098302585852203187c65a7848258440c754e85a20c096161608616148915e4ae84e6122922a12095e253896120fd80d6362851603143f7160a0aa0fd8ed10c0d15e176417701f93a605d8fae4e7417701f93a606887ed01fcd5e01f83024e788ae1d1939a2f281764d884ea3088e5a1b6939105dc30201f939e08791fe41b817613f814613081a51d1c302)))) (q (q (q (ReplayFast.packedGroup 6 0x76887c2369406b007810274180662ad816e0034067266801e102803d007c01e019a02e1e4899a798803e01a873601e807e28a853d01fc01e0198782798407b26685ee19984aa1a8406b00780667989c8a80b4067007807a00f898601a87da1fa80661ad802501ac01e01e803e267898601f800e0088aae33d97b213b80f205880d6009876a7b09f3e1b7845602c806a18ea01e1e8941e07b40d7007807a00f898626780de02c815605e867a0ca811102cc03e261899e5ec8aae53f80a3883859901fc01e01e803e26582f22ab407b007807a1e19d622e0802101ec01e185807e028403f2aa80722ab401f007807a0358686008803e152800d007c01e0de807a007800602c87020a09da2047841626e8a2e287813212d8da603d86ce0eb863603840f726e87022ba861902cdda200340a30808025007c07a0078862028877a01e886d028c01e01e87021aa82023aa89aa1d9883628a8baa02885ee12a86ce054889d007c07a00980d61a1801e02c9d6218540d700986fa06d80d61a38fe608b407b01e87821e1861603d877a00d862600740f71c084ee01e878618587820018686007815a2128181038c0ea2a2881501ec70213b8d9e001807a0388a8a00480eb04e821e05740d71be8006041882101ec70213b80d500fc01e00f80061c0807a13ba156035c0e6038407b0a682c6007803e03580f20018a7e2a283fa15c819a0b8822a00e804e067807a3748dd637786be3ab8e7e7f9864210884423118c7213d880e128845a0df40d70a7811a1be403f00980062088346069800600988220d1803e03a81b500fc02600188220cc80f600787020b1899200f80d6047403f26482c60098006208833203d801e1c0803e035c44223a8a66088865100fc01e855829a0098006208803e03581c2153843e0b5856103dc5761a0827100fc0060058012038401f00980062bf803e1e18c6200888222db834603d81c20ed801e04240f700184120a6801e053403f2bf8026001803e2e68b6e20883460cc816a06c81c2153843e0ed8a3a0b1829a18285620db80f617a90521cc873e17c86120ef94ed070c68206d82c618182ad06cc346069c412046c2c606c403f0098006037803e0d1811a0a481a606cc60608941a700981a6181832d069c68a1818609065ce6a087911905bc7c204c41632308d02003406b23482a9019c39212c868a18f4047756800d00fcafe0588ba22de80f21e080260b98686019806a06c803e05b829e12b824d00fcba203c8b7a1e082e61a180261dd87862e380061c0804613b803d011c0060ea833205e825100fc7020b98712336804600fa1be18e8d9e710805d00fc03e060e15601740df0a780de0dc417b074868a15d416f014816e0dc82fa15c416f0db817a078416310282e600886863aa88360289f4a140414f0ac83fe0ad826e093413b07a92d104ccda604bcca6223411f0478b3e2c28421047c11e0b7412b15d875a096411f2c38429046c6fa08b81131a283b5041c1b60d180eb1a083b5039cede20540e3446821209740df1a28571000c99a2ab80022aa40cb18282ae19f832d02fc2de0dc867e15c407f217807d022c006020c58a01bc28a0848239017c05e084821e20e8289017c23a2a3815e4b4404b1c085d612a8046012869e209404b07681ca01182c6175870212a82760128356194805e020806e61e85fa0ec406f01b803202285fa656864e689408b0b884227f78e2a37da14e04c837e117880d020c29e17e978d01bc06e5cd81965e3406f0678509017c0460b18d9e017802628a806e5d0834a1e6406f0fe814d017c1ca0c8892601185d61c084aa24d88960718652038889a19c827603788260a8805e1e28fae28c405f2e68d3d011c1ca0c88926175870212a827628d81c6194804a0d580460bb844e11b8472037977e1d5a1d2009806e17f8082022805e7f597a2697812e6a0405f26b826a2c089de0bf805d022d7621a29961020da7e685979a6219a5604a9a7501bc006019806a09a8b0e2c0837101ac3fe10f868a0fc40670ac85621a28621018c1ca07181c21c0877a0958d9e12a8066011806209d82ee111847237080de0f840671c084aa076877a07182c60a68452019853215e808200780060428756060869e1ef87f601b885a1f581cd019c70212a81ca07181c2018877a0a6870203781f61d583e234c8f7a16f8159018c5e216c8469011c4fa84e401f08d801e03780ce071813a00780460f583be08d80ce1408eaa03780ea03c801602e88d223181e616e8066047806a16f80620568f7e369406316f83c2018876e17084dd01ac3d608d869610e84461b984a5019c87e0ef83d608d80de03a80f21f987fa1ff81621ab8d3e354806205b860e0b19b9211481d60819219018c3c208586c9011c23600780ce1408eaa03781c603a80f200580ba01187e61fe87fe14c81120469c221ab866e19d887e234806209283de11a8ae20f083c61b240630f48d4d011c23600780ce01180ca047404708d801e) (ReplayFast.packedGroup 6 0x23c08e0248016084938d023c0920848afe332808d024e156024809a027dd5200f409b026801647e409b01c809a4aa8d6623892920348fae4a9409b2388fae70b92a647e92824a4407301ca15600581bd024c0160064073005801a068801601c408f023801602e81864de408f005938d022c0120108176009408308c85ca063403f005803d01fc1761c7405f000805d01ec81209f407316f840501ac002097404f000804d019c0021cd40630008aad016c00222c405719c8645009c6ba009404b1da8025011c0ae0094043213802500fc1ae00293f24ed818602e400f162800d00dcafe369401f6f58025004ca2e009400b02e80030028002004877a234801e1218065007c00a00080121c088d219b84aa0258061004c00200288d2004866e00d804a007403700488d219b800a00087021634013234800a14d87d20008486007400b000801200d80b2002403700497b20028e7a53f80fe21c9c61002c0720048aaa265899a26197b20028002234867a00f803603f809214180e62d28042009809a1664043141867a19f80be33498e900fc8d274c4037002800201c80122aa89865ec80a200d403b1b0821a08492f500dcede002800201c80122aa899a261808e19e865600588d200d80e600e81da090876a00989de35f9b9100ec00e0059c6215f801900dc00a00080720048aaa2668986023800e19597b200580361b88d320c680c23bb85b100dc0f2234814619b809e6a688968294013002800272c85be3608035002c0720529f85000c00200284020c5400b04088d2000853600e87d2022800a005840a21280fa00383a208f9c621ed807e31c898a0118282768849e0389716004403b03e81020008e7a14d94fe0e6838a0e58a5a0e783a208f88d2072871271881164189ed1000c00a040840a03e803a01c8dce0918002267804100ec0fa040800a02d802200f8039010c00e01686b2009944a0cd887500fc082009868601e800d00ed9ee6d4833e0dd40230af80b5002c0421cb840a00897b200e8a5a0e885360c783220e5839a718838a045802e165800a708403b00e8022010802600f898626680fa003805601a86826498336678406b1ea800d015c70e003403f102803e008403b1008022102899e2aa8a565ec86321359e5601082be0ae87ce1a180261cb80160c688060e98da236183ae1654023010802601a803a1a1802100ec026059800e12e86821a383663f98055008c2be0ae800e008876200e86820cf99e101ac06a234808b1f3843101ac04200988d203e80ee0e8800e14d87d2741806a011c40a23485367798c721a48045014c57e00340431cb840a03e804201c8051010dda216f872e03e808203380ee1029c8a0229a92010813233c80d612ea15610d82d21c140d703e849e234823e0e8859a35386660e688a21ab40cf2128479010cbf614980421f586660d48539022dc8a23486b23298279020c2be1ac9c8a3aa40532aa8dce3ba404f03687dd00cc85200940130048fb60c48c8633f8495007c4d21dea156005801e02580320139da223181ba209a20e1ba82621e185163368692167855a0e1403300784d21de88d21f881ba1ba84761128031013c082003401f005a1561c084aa04f859a19b88c6007808900ce15600587020c384fa0338032025858e166866e231805d00cc77a00386fa0d2834e636886a00c80f6014804e62a8dba60040cf1de84d20c38516037836285580d604180ce209a20e09d869e1d587be04287863de877e23b874a3c2410b0018016162857e01b9c62006410700180161c084aa166866e2318081035c0061c080fe02580ae0b681b61408026191822e19f80d503dc192043a001037d3fa17583165d5831e0b3831a18ea1ce0d840d71d0834264a407b512833e01e407f1ac80261d7807a0d3887501eca766cf406b01a868e19f97520d397dd01ac03a0d3992664f975a1d6980900ed7fa1a09b41008c68e19f97de0cf9779007c05e02e401b1a981be87d400f007800e00682be008401b003801e00682a6008401b007806a0e8807e2dd80de035801e01a83a201f8b7603784ba003800601e803a00680521a08305037c98677c407b0ed833a15d406b003801e008801e102801e03b810201a84020a994fe001807a05383fe2c282b501ec06a0078102100831e28d94fe00182a603b800e01e80de15386121588b0a41440df00e800603b81020b482a603d82c212380520e380dd03dc9721b48b0a0d6856501ec01e03b8102003843e10a83ea01384020b494fe0f68126001406b01a8079037c2c20ab9fde0678e0501ec07a00786ee04080060ce801e00384ba09c80ee04a407b003801e10483b60ee806a01e80d704080b501ec0061d6807901fc00e008801d01ac00e007806a01f8023040802101fc98600f407b03b829501ac00e0078b962e28021003c01e102800d019cca61f44047100831d003c066011800e37189a204b400f01186460198006768800e36981a206540472338fd201a8046)) (q (ReplayFast.packedGroup 5 0x8400f03580160048082003802302e8062026806a699400f03580820038022100805a02e402300b80d6020801600480ba000806201a800602793f614580d9003c07203580ee1c880820058012008800e00b840202e800201a93fa4d699f20e09b5d008c0d603b8722020840202e93fa008401301180720358092354802627680460fb801202080b62ae803e3e88f4a10380ca00280ce00ba15611f8089033c02e0358046009809202d800a354801227683ee0208aba00f8fa23d2840e34c8af654285b66cd809602e40b70358012020802601182be03b80fa02e80b61c9872201493fa1fd80cd004c0260078092011800a00487b1024c04601c80d600b854a16f80de01e81f202e8002025806e0f9851a02440df0118033035807202e80966d84027035802602080de07c854a16f821a05f85fa6b2800a00b85be0f9851e01b402700b81f20078176038802600c800a01b40e303e8045037c0d600b80de238a15611f8d860328089037c21a084800a00b8171011c0d600b804623880ba855847e0328002022c2124c6404700b80d607c85be037804602280e200283e602e807a0269a71038c046022800a00d40df035808202e8062026809669940db17e9ac5035c016036802e03540db084a15600b800a4b740d700293bd024dad617e800500bc02e02e400f024800d031c0c60034063018800d01ac06a00340d3126800d032d28200340bf845800d02bcf8a00340a7703800d027dbf6003409b0fe800d025ca8a003408f1ce800d020c74e003407b1d4800d019c9de003403700d800d017cabe003403f2d5800d00ecd72003402f003806204d400f0038d5200f85bd003c09e026801600b803a02e800e16280fe029805e00180ae0118d2e02f860614580c900ec02e020809a019801600a806d00bc0ba00b803a00380160299b9100ec002077802f00580ba000802e0038d9e01b402f02e8002005802e029806d00bc0ba0268066005858a02980ea01780060118d2e025807a12a802e00e879e233814202387c901eca8e18b8079019c06602e403f758803d020cd9600f401b0208019018cafe018406b2bf8069033de5200640c3430801902cc42600640af289803d028c1ca00640870518085016c8ea0168021026c40a00f409361398462c09849023c0021e54073102806202e401b0068071007c8c6007401b3eb8092005856e0058092062801a0278092084808e01c82f22f18d862348d72005937a7d6801e74b937d) (ReplayFast.packedGroup 4 0x148016036809200397da01c80c200c807e002800e02e8102023809a0188056696403300380c604880ce01d9ded00ac0160868031009c01600985be00e80ba0238062001857e028804219a8086086802a0364043009806d00ec02600cc04602785be00380a63cf809601b97da01280d202380b9009c04200c80261dc800900cc04200c881a003808200e404385588e2032821200d403b02d865a01786fe3b98f8e02f80b900dcfae016403300e8fae00f401f005806d003c0ba007809a02385be018800e6a28036005808a0ba400f003801e01e801616f8062023800604080fa00c803601b80aa013804206a40ab051806d022c51a01b407b01e808a01f402f00b80a9031c0c6035406f00b806d034c0d203540db00b83e5033c41e03540cb03280d502fc0be03540c318b80d502dc6c6035409f22a80d5025c02e426409300b91d5023c096035408b02380d5020c082035407b01e80d501fc02e598407300b967101ac02e486405b00b9319014c02e4c3404b00b93dd011c02e4fa403f00b93f5009c02e4f3402300b9359004c02e4dc400f012800b00b8016003801e00280ee03e80ba01f8002014887a030806d002c00a035802e0038012005801e4fa807a))) (ReplayFast.packedGroup 2 0x2e8002009800a238a15602e808e018800615f800e00b801a01a80ca00d400f02e8062023800615f809a002800e020882a0078212005801a3eb80b200f801201984f230880ad005c2120098016008401f02e80620238602001400b002818a007400b16f802a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  intro h16 h32 h70 h72 h78 h84 h90 h102 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25014 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 (R u72 Z1233 72) 84),(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [6,17,23] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [26,28] [32] 0 1 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u90 Z1443 90),(zp true [22,47,55] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R Z2485 u80 80) u111 111),(zp false [17,27,53] [] 0 0 (by decide)),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp true [35,38,61] [] 0 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u84 Z2661 84),(zp false [20,51,53] [] 0 0 (by decide)),(R u84 Z2661 84),(R u84 Z2661 84)⟩,(zb 14 0 (by decide))⟩,⟨⟨Z1064,(zp true [11,41,61] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z2018,(zp false [29,39] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2841,(zp false [29,39,54] [] 0 0 (by decide)),Z2841,Z2841⟩,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,47] [16] 1 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u90 Z1334 90),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,33,54] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨(R u78 Z492 78),(zp true [28,61] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1493,(zp true [26,35,59] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk113.1.2.1.1.1,(zp false [17,51,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1756,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1756,Z1756⟩,⟨bk49.2.2.1.2.1,(zp false [23,29,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1106,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1106,Z1106⟩,⟨Z2055,(zp false [3,9,53] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2857,(zp false [33,51,53] [] 0 0 (by decide)),Z2857,Z2857⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(zp true [14,41] [16] 1 0 (by decide)),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u90 Z1352 90),(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨bk109.1.2.2.1.2,(zp false [9,23,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u32 Z1523 32),(zp true [28,35,38] [] 0 0 (by decide)),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,23,27] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R u127 (zu 63 1 [62,61,55] (by decide)) 127)⟩,⟨⟨(R u84 Z971 84),(zp true [11,26,55] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1850,(zp true [47,55,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2748,(zp false [23,53,54] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 28 0 (by decide))⟩,⟨⟨Z1164,(zp true [14,28,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u72 Z2094 72),(zp false [3,20,51] [] 0 0 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2877,(zp false [53,57,63] [] 0 0 (by decide)),Z2877,Z2877⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (zp true [21,55] [32] 0 0 (by decide)) u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1391,(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),Z1391,Z1391⟩,⟨bk109.2.2.1.1.2,(zp false [17,20,33] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [47,55] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(zp true [28,47,55] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u84 Z1029 84),(zp true [11,35,59] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1890,(zp false [20,23] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2803,(zp false [27,33,53] [] 0 0 (by decide)),Z2803,Z2803⟩,(zb 35 1 (by decide))⟩,⟨⟨Z1189,(zp true [14,38,47] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2204,(zp false [3,29,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 56 1 [57,58,60,40,24] (by decide)),(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1267,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1267,Z1267⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp true [22,55,61] [] 0 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zp true [11,14,55] [] 0 0 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 (R u16 Z1645 16) 32),(zp true [35,47,59] [] 0 0 (by decide)),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u84 Z2667 84),(zp false [23,24,29] [] 0 0 (by decide)),(R u84 Z2667 84),(R u84 Z2667 84)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z1083,(zp true [11,55,59] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z2032,(zp false [29,63] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2845,(zp false [29,51,54] [] 0 0 (by decide)),Z2845,Z2845⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u90 Z1339 90),(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,39,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [35,38] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1506,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z1506,Z1506⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,20,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R (R Z907 u20 20) u26 26),(zp true [11,22,35] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z1782 u66 66) u102 102),(R (zp true [37,55,61] [] 0 0 (by decide)) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨bk113.2.2.1.1.2.2,(zp false [23,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨(R Z1119 u6 6),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2063,(zp false [3,17,33] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2864,(zp false [39,51,53] [] 0 0 (by decide)),Z2864,Z2864⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [14,55] [32] 0 1 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u90 Z1356 90),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨bk109.1.2.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (zp true [37,61] [16] 1 0 (by decide)) u102 102),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1552 90),(zp true [28,35,59] [] 0 0 (by decide)),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R u127 (zu 63 1 [62,55,47] (by decide)) 127)⟩,⟨⟨(R u84 Z1017 84),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1858,(zp false [3,29] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2756,(zp false [24,39,63] [] 0 0 (by decide)),Z2756,Z2756⟩,(zb 31 1 (by decide))⟩,⟨⟨Z1170,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1170,Z1170⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,23,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [53,63,23] (by decide)),(zb 55 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(R (zp true [21,61] [16] 1 0 (by decide)) u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1408,(zp true [22,28,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [17,20,54] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [47,61] [16] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u127 Z1614 127),(zp true [28,55,61] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u84 Z1033 84),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1955,(zp false [20,30] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2813 u63 63),(zp false [27,53,54] [] 0 0 (by decide)),(R Z2813 u63 63),(R Z2813 u63 63)⟩,(zb 37 0 (by decide))⟩,⟨⟨Z1193,(zp true [14,41,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26),(zb 59 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,35] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1279 u26 26),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,23,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z459,(zp true [26,55] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1466,(zp true [26,28,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.1.1.1.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u127 (zu 62 1 [63,60,54] (by decide)) 127)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [35,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2671,(zp false [23,27,53] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 17 5 (by decide))⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R Z2046 u111 111),(zp false [53,63] [40] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2849,(zp false [29,53,63] [] 0 0 (by decide)),Z2849,Z2849⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u90 Z1344 90),(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨bk45.2.1.1.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1513,(zp true [26,41,55] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk49.1.2.2.1.1,(zp false [18,23,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨(R Z957 u20 20),(zp true [11,22,55] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨bk107.1.1.2.2.1.2,(zp true [38,47,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [23,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨Z1152,(zp true [14,26,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2080,(zp false [3,18,23] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2868,(zp false [39,53,63] [] 0 0 (by decide)),Z2868,Z2868⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1362,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z1362,Z1362⟩,⟨Z2329,(zp false [9,33,53] [] 0 0 (by decide)),Z2329,Z2329⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R u16 Z584 16),(zp true [38,47] [32] 0 1 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u32 Z1573 32),(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk113.2.1.1.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨(R u84 Z1021 84),(zp true [11,28,55] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1876,(zp false [6,20] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2781 u102 102),(zp false [27,29,39] [] 0 0 (by decide)),(R Z2781 u102 102),(R Z2781 u102 102)⟩,(zb 31 5 (by decide))⟩,⟨⟨Z1178,(zp true [14,35,55] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2155,(zp false [3,23,54] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 55 1 [63,39,23] (by decide)),(zb 55 4 (by decide))⟩⟩,⟨⟨⟨Z345,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),Z345,Z345⟩,⟨Z1413,(zp true [22,35,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2435,(zp false [17,23,29] [] 0 0 (by decide)),Z2435,Z2435⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [55,59] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R Z1619 u96 96),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2649,(zp false [20,33,51] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u84 Z1037 84),(zp true [11,38,41] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1966 u6 6),(zp false [20,53] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u127 Z2822 127),(zp false [29,30,63] [] 0 0 (by decide)),(R u127 Z2822 127),(R u127 Z2822 127)⟩,(zb 37 4 (by decide))⟩,⟨⟨Z1197,(zp true [14,47,55] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk107.2.1.1.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 1 [56,59,41] (by decide)),(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [11,37] [32] 0 0 (by decide)) u102 102),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u90 Z1286 90),(R (zp true [21,26,61] [] 0 0 (by decide)) u86 86),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.2.1.2.1.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [28,47] [16] 1 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1487,(zp true [26,35,38] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R u127 (zu 62 1 [63,54,30] (by decide)) 127)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1745,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1745,Z1745⟩,⟨Z2675,(zp false [23,29,33] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 18 4 (by decide))⟩,⟨⟨Z1099,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1099,Z1099⟩,⟨Z2050,(zp false [3,9,20] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2853,(zp false [30,39,51] [] 0 0 (by decide)),Z2853,Z2853⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [14,35] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u90 Z1348 90),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2312 45),(zp false [9,20,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,61] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1517,(zp true [26,47,61] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(R u32 (zu 63 0 [59,55,31] (by decide)) 32)⟩,⟨⟨(R u84 Z967 84),(zp true [11,26,35] [] 0 0 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1837,(zp true [41,47,61] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2731,(zp false [23,39,63] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 26 4 (by decide))⟩,⟨⟨Z1158,(zp true [14,26,61] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u72 Z2084 72),(zp false [3,20,27] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2872,(zp false [51,53,57] [] 0 0 (by decide)),Z2872,Z2872⟩,(zb 52 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1369,(R (zp true [21,55,61] [] 0 0 (by decide)) u86 86),Z1369,Z1369⟩,⟨bk45.2.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨Z615,(zp true [41,47] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R u32 Z1578 32),(zp true [28,38,59] [] 0 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,27,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u84 Z1025 84),(zp true [11,35,38] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1886,(zp false [17,29] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2785 u86 86) u102 102),(zp false [27,29,57] [] 0 0 (by decide)),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1185,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1185,Z1185⟩,⟨Z2178,(zp false [3,27,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(zl 55 1 [54,51,63,39,23] (by decide)),(zb 57 4 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(zp true [22,55] [32] 0 1 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u32 Z1432 32),(zp true [22,38,47] [] 0 0 (by decide)),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2478,(zp false [17,23,51] [] 0 0 (by decide)),Z2478,Z2478⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨Z724,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z724,Z724⟩,⟨(R u32 (R u16 Z1633 16) 32),(zp true [35,38,41] [] 0 0 (by decide)),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R Z2653 u20 20),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u84 Z1041 84),(zp true [11,38,61] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2000,(zp false [23,39] [40] 1 0 (by decide)),Z2000,Z2000⟩,⟨(R u127 Z2831 127),(zp false [29,33,54] [] 0 0 (by decide)),(R u127 Z2831 127),(R u127 Z2831 127)⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u32 Z1203 32),(zp true [14,55,61] [] 0 0 (by decide)),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨bk107.1.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 57 1 [59,61,49] (by decide)),(zb 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u72 Z1237 72),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2242,(zp false [6,17,29] [] 0 0 (by decide)),Z2242,Z2242⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨(R u72 Z398 72),(zp true [26,35] [16] 1 0 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u84 Z1447 84),(zp true [22,47,59] [] 0 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2486 u80 80) u111 111),(zp false [17,29,33] [] 0 0 (by decide)),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [11,14,38] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1642 16) 32),(zp true [35,41,47] [] 0 0 (by decide)),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨Z2662,(zp false [20,53,54] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 14 3 (by decide))⟩,⟨⟨Z1065,(zp true [11,47,55] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z2020,(zp false [29,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2842,(zp false [29,39,57] [] 0 0 (by decide)),Z2842,Z2842⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u90 Z1335 90),(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.2.1.2.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [28,61] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1494,(zp true [26,35,61] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨Z883,(R (zp true [11,21,61] [] 0 0 (by decide)) u86 86),Z883,Z883⟩,⟨(R (R Z1779 u66 66) u102 102),(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨bk49.2.1.2.2.1,(zp false [23,29,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 21 1 (by decide))⟩,⟨⟨Z1108,(R (zp true [14,21,61] [] 0 0 (by decide)) u86 86),Z1108,Z1108⟩,⟨Z2057,(zp false [3,17,20] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2858,(zp false [33,51,63] [] 0 0 (by decide)),Z2858,Z2858⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zp true [14,41] [32] 0 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1353 90),(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨Z559,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z559,Z559⟩,⟨Z1528,(zp true [28,35,41] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.2.2.1.1,(zp false [20,23,29] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R u127 (zu 63 1 [62,61,47] (by decide)) 127)⟩,⟨⟨(R u84 Z972 84),(zp true [11,26,59] [] 0 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1851,(zp true [47,59,61] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨Z2749,(zp false [23,53,57] [] 0 0 (by decide)),Z2749,Z2749⟩,(zb 28 5 (by decide))⟩,⟨⟨Z1165,(zp true [14,28,55] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R u72 Z2095 72),(zp false [3,20,53] [] 0 0 (by decide)),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2878,(zp false [54,57,63] [] 0 0 (by decide)),Z2878,Z2878⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R Z325 u8 8),(R (zp true [21,55] [32] 0 1 (by decide)) u86 86),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1403,(zp true [22,26,47] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,20,39] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [47,55] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 Z1611 127),(zp true [28,47,59] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.2.1.2.1.1,(zp false [20,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 8 (by decide))⟩,⟨⟨(R u84 Z1030 84),(zp true [11,35,61] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨bk45.1.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2808 u63 63),(zp false [27,39,53] [] 0 0 (by decide)),(R Z2808 u63 63),(R Z2808 u63 63)⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1190,(zp true [14,38,55] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2205,(zp false [3,29,54] [] 0 0 (by decide)),Z2205,Z2205⟩,(m.sepC 57 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R Z1275 u26 26),(R (zp true [21,22,55] [] 0 0 (by decide)) u86 86),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 (R u84 Z1454 84) 90),(zp true [22,59,61] [] 0 0 (by decide)),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u16 Z784 16),(zp true [11,14,59] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 Z1647 32),(zp true [35,47,61] [] 0 0 (by decide)),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨Z2668,(zp false [23,24,51] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 17 1 (by decide))⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(zp true [11,55,61] [] 0 0 (by decide)),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z2038,(zp false [39,53] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2846,(zp false [29,51,63] [] 0 0 (by decide)),Z2846,Z2846⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,61] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u90 Z1340 90),(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨bk107.2.2.1.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨Z512,(zp true [35,41] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1507,(R (zp true [26,37,61] [] 0 0 (by decide)) u102 102),Z1507,Z1507⟩,⟨bk113.1.1.1.1.1,(zp false [18,20,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1784,(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨bk113.2.2.1.1.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1148,(zp true [14,22,47] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z2066,(zp false [3,17,39] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2865,(zp false [39,51,54] [] 0 0 (by decide)),Z2865,Z2865⟩,(zb 48 3 (by decide))⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(zp true [14,59] [32] 0 1 (by decide)),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u90 Z1358 90),(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨bk109.1.2.1.1.2,(zp false [9,29,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (zp true [37,61] [32] 0 1 (by decide)) u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u78 Z1555 78),(zp true [28,35,61] [] 0 0 (by decide)),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨(R u84 Z1018 84),(zp true [11,28,38] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1859,(zp false [3,39] [40] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2760,(zp false [24,51,63] [] 0 0 (by decide)),Z2760,Z2760⟩,(zb 31 2 (by decide))⟩,⟨⟨Z1175,(zp true [14,35,38] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,23,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 1 [53,39,23] (by decide)),(zb 55 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (zp true [21,61] [32] 0 1 (by decide)) u86 86),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1409,(zp true [22,28,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,20,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [47,61] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u127 Z1616 127),(zp true [28,59,61] [] 0 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨Z2626,(zp false [20,29,63] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u84 Z1034 84),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1960,(zp false [20,33] [40] 1 0 (by decide)),Z1960,Z1960⟩,⟨(R u127 Z2815 127),(zp false [27,53,63] [] 0 0 (by decide)),(R u127 Z2815 127),(R u127 Z2815 127)⟩,(zb 37 1 (by decide))⟩,⟨⟨Z1194,(zp true [14,41,55] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R u43 Z2225 43),(zp false [3,30,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u90 Z1281 90),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,23,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [28,35] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1467,(zp true [26,28,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u127 (zu 62 1 [63,60,30] (by decide)) 127)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u84 Z2672 84),(zp false [23,27,54] [] 0 0 (by decide)),(R u84 Z2672 84),(R u84 Z2672 84)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z1094 u69 69),(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z2047 u111 111),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2850,(zp false [29,54,63] [] 0 0 (by decide)),Z2850,Z2850⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u90 Z1345 90),(R (zp true [21,35,61] [] 0 0 (by decide)) u86 86),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [35,55] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1514,(zp true [26,41,59] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R u32 (zu 63 0 [61,55,31] (by decide)) 32)⟩,⟨⟨(R Z958 u20 20),(zp true [11,22,59] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨bk107.1.1.2.2.1.1,(zp true [38,55,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z1153,(zp true [14,26,41] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2081,(zp false [3,18,29] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2869,(zp false [39,54,63] [] 0 0 (by decide)),Z2869,Z2869⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1364,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z1364,Z1364⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩,⟨⟨(R Z612 u80 80),(zp true [38,59] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u32 Z1574 32),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,27,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96)⟩,⟨⟨(R u84 Z1022 84),(zp true [11,28,59] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1879,(zp false [9,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2782 u86 86),(zp false [27,29,51] [] 0 0 (by decide)),(R Z2782 u86 86),(R Z2782 u86 86)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1179,(zp true [14,35,59] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z2175,(zp false [3,24,39] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 55 1 [54,53,51,63,23] (by decide)),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨(R Z352 u69 69),(zp true [22,41] [32] 0 1 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1419 32),(zp true [22,35,61] [] 0 0 (by decide)),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u16 Z2455 16),(zp false [17,23,30] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [55,61] [16] 1 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R Z2650 u20 20),(zp false [20,33,53] [] 0 0 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u84 Z1038 84),(zp true [11,38,47] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1967 u6 6),(zp false [20,57] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2823,(zp false [29,33,39] [] 0 0 (by decide)),Z2823,Z2823⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1198,(zp true [14,47,59] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u90 Z1287 90),(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨(R u78 Z486 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1488,(zp true [26,35,41] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1746,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),Z1746,Z1746⟩,⟨Z2681,(zp false [23,29,39] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1100,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1100,Z1100⟩,⟨Z2051,(zp false [3,9,23] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2854,(zp false [30,39,53] [] 0 0 (by decide)),Z2854,Z2854⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [14,37] [16] 1 0 (by decide)) u102 102),Z141,Z141⟩,⟨(R u90 Z1349 90),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1518,(zp true [26,55,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(R u32 (zu 63 0 [59,47,31] (by decide)) 32)⟩,⟨⟨(R u84 Z968 84),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1840,(zp true [41,55,61] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2734,(zp false [23,51,53] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 27 0 (by decide))⟩,⟨⟨Z1159,(zp true [14,28,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u72 Z2085 72),(zp false [3,20,29] [] 0 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2873,(zp false [51,54,57] [] 0 0 (by decide)),Z2873,Z2873⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1371,(R (zp true [21,59,61] [] 0 0 (by decide)) u86 86),Z1371,Z1371⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩,⟨⟨(R Z616 u80 80),(zp true [41,55] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1580 32),(zp true [28,41,47] [] 0 0 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,27,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u84 Z1026 84),(zp true [11,35,41] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1887,(zp false [17,39] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2786 u86 86) u102 102),(zp false [27,29,63] [] 0 0 (by decide)),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,(zb 33 3 (by decide))⟩,⟨⟨Z1186,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Z1186,Z1186⟩,⟨Z2201,(zp false [3,29,33] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 55 1 [53,51,63,39,23] (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z385 72),(zp true [22,59] [16] 1 0 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1437 u20 20) u26 26),(zp true [22,41,47] [] 0 0 (by decide)),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R Z2482 u111 111),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2482 u111 111),(R Z2482 u111 111)⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨Z750,(zp true [11,14,22] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u32 Z1636 32),(zp true [35,38,47] [] 0 0 (by decide)),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2654 u20 20),(zp false [20,39,54] [] 0 0 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩,(zb 9 1 (by decide))⟩,⟨⟨Z1042,(zp true [11,41,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z2006,(zp false [23,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u127 Z2833 127),(zp false [29,33,63] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩,(zb 38 4 (by decide))⟩,⟨⟨(R u32 Z1210 32),(zp true [14,59,61] [] 0 0 (by decide)),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90),(zb 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨(R u84 (R u72 Z1246 72) 84),(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,17,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zp true [26,35] [32] 0 1 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u84 Z1448 84),(zp true [22,47,61] [] 0 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u32 Z1643 32),(zp true [35,41,55] [] 0 0 (by decide)),(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨(R u84 Z2663 84),(zp false [20,53,57] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z1067,(zp true [11,47,59] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z2021,(zp false [29,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2843,(zp false [29,39,63] [] 0 0 (by decide)),Z2843,Z2843⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [11,55] [16] 1 0 (by decide)),Z88,Z88⟩,⟨(R u90 Z1337 90),(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,39,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 59 0 [58,57,51] (by decide))⟩,⟨⟨(R u78 Z498 78),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1497,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1497,Z1497⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(zp true [11,22,26] [] 0 0 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (zp true [37,47,61] [] 0 0 (by decide)) u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2705,(zp false [23,29,63] [] 0 0 (by decide)),Z2705,Z2705⟩,(zb 21 3 (by decide))⟩,⟨⟨Z1110,(zp true [14,22,26] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2060,(zp false [3,17,23] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2859,(zp false [33,53,63] [] 0 0 (by decide)),Z2859,Z2859⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(zp true [14,47] [16] 1 0 (by decide)),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u90 Z1354 90),(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨bk109.1.2.2.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z565,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z565,Z565⟩,⟨(R u32 Z1534 32),(zp true [28,35,47] [] 0 0 (by decide)),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(R u127 (zu 63 1 [62,59,55] (by decide)) 127)⟩,⟨⟨Z988,(zp true [11,26,61] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1853,(zp true [55,59,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2750,(zp false [23,53,63] [] 0 0 (by decide)),Z2750,Z2750⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1166,(zp true [14,28,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R Z2096 u102 102),(zp false [3,20,63] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(zu 55 1 [53,51,23] (by decide)),(zb 54 5 (by decide))⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1404,(zp true [22,26,59] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [47,59] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1612,(zp true [28,47,61] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u84 Z1031 84),(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,27] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2809 u63 63),(zp false [27,39,63] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩,(zb 35 3 (by decide))⟩,⟨⟨Z1191,(zp true [14,38,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2206,(zp false [3,29,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(zu 57 0 [59,61,41] (by decide)),(zb 59 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z1276 u26 26),(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk43.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1455 90),(zp true [26,28,35] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(zp true [11,14,61] [] 0 0 (by decide)),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [35,55,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u84 Z2669 84),(zp false [23,27,29] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R Z1090 u86 86),(zp true [11,59,61] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R Z2043 u111 111),(zp false [39,63] [40] 1 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2847,(zp false [29,53,54] [] 0 0 (by decide)),Z2847,Z2847⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u90 Z1341 90),(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2294,(zp false [9,17,20] [] 0 0 (by decide)),Z2294,Z2294⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1509,(zp true [26,38,61] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u113 Z2521 113),(zp false [18,23,27] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z936,(zp true [11,22,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨bk43.1.1.2.1.2.2,(zp true [38,47,55] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z1149,(zp true [14,22,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R Z2072 u8 8),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2866,(zp false [39,51,63] [] 0 0 (by decide)),Z2866,Z2866⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z174 72),(zp true [14,61] [16] 1 0 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u90 Z1359 90),(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨bk109.2.1.2.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z579,(zp true [38,41] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨bk113.1.2.2.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨(R u84 Z1019 84),(zp true [11,28,41] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1863,(zp false [3,39] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨Z2762,(zp false [27,29,30] [] 0 0 (by decide)),Z2762,Z2762⟩,(zb 31 3 (by decide))⟩,⟨⟨Z1176,(zp true [14,35,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [51,63,39] (by decide)),(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z335 72),(zp true [22,35] [16] 1 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1410,(zp true [22,28,59] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,23,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [47,61] [32] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u127 Z1617 127),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2628,(zp false [20,30,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u84 Z1035 84),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1964,(zp false [20,39] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R u127 Z2818 127),(zp false [29,30,33] [] 0 0 (by decide)),(R u127 Z2818 127),(R u127 Z2818 127)⟩,(zb 37 2 (by decide))⟩,⟨⟨Z1195,(zp true [14,41,59] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [11,37] [16] 0 0 (by decide)) u102 102),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u90 Z1283 90),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨(R Z483 u26 26),(zp true [28,38] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1468,(zp true [26,28,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u127 (zu 62 1 [63,58,54] (by decide)) 127)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1731,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1731,Z1731⟩,⟨(R u84 Z2673 84),(zp false [23,27,63] [] 0 0 (by decide)),(R u84 Z2673 84),(R u84 Z2673 84)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1096,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1096,Z1096⟩,⟨(R Z2048 u111 111),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2851,(zp false [29,57,63] [] 0 0 (by decide)),Z2851,Z2851⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u90 Z1346 90),(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [35,55] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1515,(zp true [26,47,55] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk49.1.2.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R u32 (zu 63 0 [61,47,31] (by decide)) 32)⟩,⟨⟨(R Z959 u20 20),(zp true [11,22,61] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨bk107.1.1.2.2.2.1,(zp true [38,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,39,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 24 3 (by decide))⟩,⟨⟨Z1154,(zp true [14,26,47] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u72 Z2082 72),(zp false [3,18,39] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2870,(zp false [39,57,63] [] 0 0 (by decide)),Z2870,Z2870⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1365,(R (zp true [21,47,61] [] 0 0 (by decide)) u86 86),Z1365,Z1365⟩,⟨bk45.2.2.1.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z613 u80 80),(zp true [38,61] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1575 32),(R (zp true [28,37,61] [] 0 0 (by decide)) u102 102),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk113.1.2.1.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u84 Z1023 84),(zp true [11,28,61] [] 0 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1884,(zp false [17,20] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [27,29,53] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1181,(zp true [14,35,61] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2176,(zp false [3,27,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(zl 55 1 [54,53,51,39,23] (by decide)),(zb 57 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [22,47] [16] 1 0 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u32 Z1420 32),(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2456,(zp false [17,23,33] [] 0 0 (by decide)),Z2456,Z2456⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [55,61] [32] 0 1 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u32 Z1630 32),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2651 u20 20),(zp false [20,33,63] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(zb 6 2 (by decide))⟩,⟨⟨(R u84 Z1039 84),(zp true [11,38,55] [] 0 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1969 u6 6),(zp false [20,63] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u127 Z2827 127),(zp false [29,33,51] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩,(zb 38 1 (by decide))⟩,⟨⟨Z1199,(zp true [14,47,61] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 57 1 [56,61,41] (by decide)),(zb 61 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u90 Z1290 90),(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u90 Z488 90),(zp true [28,55] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1489,(zp true [26,35,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk113.1.1.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1754,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1754,Z1754⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1102,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1102,Z1102⟩,⟨Z2052,(zp false [3,9,29] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2855,(zp false [33,39,51] [] 0 0 (by decide)),Z2855,Z2855⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u90 Z1350 90),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨bk109.1.2.2.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1519,(zp true [26,55,61] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,29,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R u32 (zu 63 0 [55,47,31] (by decide)) 32)⟩,⟨⟨(R u84 Z969 84),(zp true [11,26,41] [] 0 0 (by decide)),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1843,(zp true [41,59,61] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨Z2744,(zp false [23,51,54] [] 0 0 (by decide)),Z2744,Z2744⟩,(zb 27 1 (by decide))⟩,⟨⟨Z1160,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1160,Z1160⟩,⟨Z2092,(zp false [3,20,33] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2874,(zp false [51,57,63] [] 0 0 (by decide)),Z2874,Z2874⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z300,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z300,Z300⟩,⟨Z1383,(zp true [22,26,28] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩,⟨⟨(R Z617 u80 80),(zp true [41,59] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1584,(zp true [28,41,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u84 Z1027 84),(zp true [11,35,47] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1888,(zp false [17,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2787,(zp false [27,30,53] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1187,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1187,Z1187⟩,⟨Z2202,(zp false [3,29,39] [] 0 0 (by decide)),Z2202,Z2202⟩,bk49.2.2.2.1.1,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(zp true [22,59] [32] 0 1 (by decide)),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [22,41,55] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R Z2483 u80 80) u111 111),(zp false [17,23,63] [] 0 0 (by decide)),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z767,(zp true [11,14,28] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R u32 (R u16 Z1637 16) 32),(zp true [35,38,55] [] 0 0 (by decide)),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨Z2659,(zp false [20,39,57] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 9 3 (by decide))⟩,⟨⟨Z1044,(zp true [11,41,55] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z2012,(zp false [23,57] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨Z2836,(zp false [29,39,51] [] 0 0 (by decide)),Z2836,Z2836⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u32 Z1216 32),(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,22] [16] 1 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1254,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1254,Z1254⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1449,(zp true [22,55,59] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk49.1.1.1.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [11,14,47] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u32 (R u16 Z1644 16) 32),(zp true [35,47,55] [] 0 0 (by decide)),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨Z2665,(zp false [20,53,63] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 15 2 (by decide))⟩,⟨⟨Z1068,(zp true [11,47,61] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z2025,(zp false [29,57] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2844,(zp false [29,51,53] [] 0 0 (by decide)),Z2844,Z2844⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u90 Z1338 90),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,39,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R u90 Z501 90),(zp true [35,38] [16] 1 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1503,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R Z906 u20 20),(zp true [11,22,28] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1781 u66 66),(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨bk113.2.2.1.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 22 0 (by decide))⟩,⟨⟨Z1113,(zp true [14,22,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2061,(zp false [3,17,29] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2861,(zp false [33,57,63] [] 0 0 (by decide)),Z2861,Z2861⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(zp true [14,47] [32] 0 1 (by decide)),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u90 Z1355 90),(R (zp true [21,38,61] [] 0 0 (by decide)) u86 86),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,27,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z567,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z567,Z567⟩,⟨(R u90 (R u78 Z1551 78) 90),(zp true [28,35,55] [] 0 0 (by decide)),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R u127 (zu 63 1 [62,59,47] (by decide)) 127)⟩,⟨⟨(R u84 Z1016 84),(zp true [11,28,35] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,(zp false [3,20] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2754,(zp false [24,29,53] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1167,(zp true [14,28,61] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,23,27] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [53,63,39] (by decide)),(zb 55 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z332 72),(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1407,(zp true [22,26,61] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u127 Z1613 127),(zp true [28,55,59] [] 0 0 (by decide)),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(m.conC 6 (by decide))⟩,⟨⟨(R u84 Z1032 84),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1939 u69 69) u102 102),(zp false [20,29] [40] 1 0 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2810,(zp false [27,51,63] [] 0 0 (by decide)),Z2810,Z2810⟩,(zb 35 4 (by decide))⟩,⟨⟨Z1192,(zp true [14,38,61] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk43.2.1.1.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26),(zb 59 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,28] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1278 u26 26),(R (zp true [21,22,61] [] 0 0 (by decide)) u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,23,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk43.2.2.2.1.2.2⟩,⟨⟨Z455,(zp true [26,55] [16] 1 0 (by decide)),Z455,Z455⟩,⟨(R u84 Z1459 84),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u49 Z2505 49),(zp false [17,29,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [35,55,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u84 Z2670 84),(zp false [23,27,30] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R Z2044 u111 111),(zp false [53,57] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2848,(zp false [29,53,57] [] 0 0 (by decide)),Z2848,Z2848⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u90 Z1342 90),(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk45.1.2.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,47] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1510,(zp true [26,41,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R u32 (zu 63 0 [61,59,31] (by decide)) 32)⟩,⟨⟨Z954,(zp true [11,22,47] [] 0 0 (by decide)),Z954,Z954⟩,⟨bk107.1.1.2.1.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.2.1.1,(zp false [23,33,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z1151,(zp true [14,26,28] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z2075 u8 8),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2867,(zp false [39,53,54] [] 0 0 (by decide)),Z2867,Z2867⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [14,61] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1360,(R (zp true [21,41,61] [] 0 0 (by decide)) u86 86),Z1360,Z1360⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [9,29,63] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z582 16),(zp true [38,47] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1572,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1572,Z1572⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zu 63 1 [61,55,47] (by decide))⟩,⟨⟨(R u84 Z1020 84),(zp true [11,28,47] [] 0 0 (by decide)),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1875,(zp false [3,39] [46] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2771,(zp false [27,29,33] [] 0 0 (by decide)),Z2771,Z2771⟩,(zb 31 4 (by decide))⟩,⟨⟨Z1177,(zp true [14,35,47] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,23,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [51,63,23] (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R u72 Z336 72),(zp true [22,35] [32] 0 1 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1411,(zp true [22,28,61] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,23,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [47,61] [32] 0 1 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u127 Z1618 127),(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2645,(zp false [20,33,39] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 3 3 (by decide))⟩,⟨⟨(R u84 Z1036 84),(R (zp true [11,37,61] [] 0 0 (by decide)) u102 102),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1965 u6 6),(zp false [20,51] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u127 Z2821 127),(zp false [29,30,53] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩,(zb 37 3 (by decide))⟩,⟨⟨Z1196,(zp true [14,41,61] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,33,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 57 1 [56,59,61] (by decide)),(zb 61 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u90 Z1284 90),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.2.1.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [28,41] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1471,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1471,Z1471⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R u127 (zu 62 1 [63,58,30] (by decide)) 127)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1742,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z1742,Z1742⟩,⟨(R u84 Z2674 84),(zp false [23,29,30] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(zb 18 2 (by decide))⟩,⟨⟨Z1097,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1097,Z1097⟩,⟨Z2049,(zp false [3,6,54] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2852,(zp false [30,33,51] [] 0 0 (by decide)),Z2852,Z2852⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,35] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u90 Z1347 90),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1516,(zp true [26,47,59] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk49.1.2.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 63 0 [59,55,47] (by decide))⟩,⟨⟨(R Z960 u20 20),(zp true [11,26,28] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,(zp true [41,47,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z1155,(zp true [14,26,55] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2083,(zp false [3,20,23] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2871,(zp false [51,53,54] [] 0 0 (by decide)),Z2871,Z2871⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1368,(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),Z1368,Z1368⟩,⟨bk45.2.2.1.1.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R Z614 u80 80),(zp true [41,47] [16] 1 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 Z1577 32),(zp true [28,38,41] [] 0 0 (by decide)),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,27,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u84 Z1024 84),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1885,(zp false [17,23] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R (R Z2784 u86 86) u102 102),(zp false [27,29,54] [] 0 0 (by decide)),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1182,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1182,Z1182⟩,⟨Z2177,(zp false [3,27,39] [] 0 0 (by decide)),Z2177,Z2177⟩,(zl 55 1 [54,53,63,39,23] (by decide)),(zb 57 3 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [22,47] [32] 0 1 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1423,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1423,Z1423⟩,⟨Z2475,(zp false [17,23,39] [] 0 0 (by decide)),Z2475,Z2475⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [59,61] [32] 0 1 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (zp true [35,37,61] [] 0 0 (by decide)) u102 102),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R Z2652 u20 20),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 6 4 (by decide))⟩,⟨⟨(R u84 Z1040 84),(zp true [11,38,59] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1996,(zp false [23,29] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u127 Z2828 127),(zp false [29,33,53] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩,(zb 38 2 (by decide))⟩,⟨⟨Z1201,(zp true [14,55,59] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90),(zb 61 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1306,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1306,Z1306⟩,⟨bk107.2.1.2.1.1,(zp false [6,29,63] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [28,59] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1490,(zp true [26,35,55] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1755,(R (zp true [37,41,61] [] 0 0 (by decide)) u102 102),Z1755,Z1755⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1104,(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),Z1104,Z1104⟩,⟨Z2054,(zp false [3,9,39] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2856,(zp false [33,39,53] [] 0 0 (by decide)),Z2856,Z2856⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [14,38] [32] 0 1 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1351 90),(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk109.2.1.1.1.1,(zp false [9,23,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 59 1 [63,51,27] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u32 Z1521 32),(zp true [26,59,61] [] 0 0 (by decide)),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,39,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R u127 (zu 63 1 [62,61,59] (by decide)) 127)⟩,⟨⟨(R u84 Z970 84),(zp true [11,26,47] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1849,(zp true [47,55,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2747,(zp false [23,51,57] [] 0 0 (by decide)),Z2747,Z2747⟩,(zb 27 3 (by decide))⟩,⟨⟨Z1161,(zp true [14,28,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u72 Z2093 72),(zp false [3,20,39] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2875,(zp false [53,54,57] [] 0 0 (by decide)),Z2875,Z2875⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨Z320,(R (zp true [21,55] [16] 1 0 (by decide)) u86 86),Z320,Z320⟩,⟨Z1385,(zp true [22,26,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.2.2.1.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R u127 bk109.2.2.2.2.1 127)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [41,61] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1609,(zp true [28,41,59] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.2.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u84 Z1028 84),(zp true [11,35,55] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1889,(zp false [18,20] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨Z2797,(zp false [27,33,39] [] 0 0 (by decide)),Z2797,Z2797⟩,(zb 35 0 (by decide))⟩,⟨⟨Z1188,(R (zp true [14,37,61] [] 0 0 (by decide)) u102 102),Z1188,Z1188⟩,⟨Z2203,(zp false [3,29,51] [] 0 0 (by decide)),Z2203,Z2203⟩,bk113.2.2.2.1.2.1,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [22,61] [32] 0 1 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u90 Z1442 90),(zp true [22,41,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R (R Z2484 u80 80) u111 111),(zp false [17,27,29] [] 0 0 (by decide)),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1639 16) 32),(zp true [35,38,59] [] 0 0 (by decide)),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨Z2660,(zp false [20,39,63] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 9 4 (by decide))⟩,⟨⟨Z1063,(zp true [11,41,59] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z2017,(zp false [29,33] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2840,(zp false [29,39,53] [] 0 0 (by decide)),Z2840,Z2840⟩,(zb 39 1 (by decide))⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,17,20] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90),(zp true [11,14] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
