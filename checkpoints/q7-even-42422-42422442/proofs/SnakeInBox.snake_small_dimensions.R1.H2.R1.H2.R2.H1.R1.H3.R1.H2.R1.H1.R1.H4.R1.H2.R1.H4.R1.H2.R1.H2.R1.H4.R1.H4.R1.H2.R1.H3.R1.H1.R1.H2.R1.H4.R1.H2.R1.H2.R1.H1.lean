import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s33221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 107763951239228) (lf 57349)) (node (lf 1384489) (lf 109961766567966) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 130856044986478) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 8707908114877520871436) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3539297) (lf 1153052359242137662) (lf 110512261111943)) (node (lf 11142328850567594852366) (lf 13422362670) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062963875027648652) (lf 130856045117550) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129722712141) (lf 1153049057888632852) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46730922074117) (lf 927843788759089210) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524816023607) (lf 112163071557696) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098997070630109332) (lf 765699906710355976) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880243) (lf 936856485370658884) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 100065759117336) (lf 12550627467) (lf 12550627467)) (node (lf 106115691372703) (lf 950373879711924232) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 6272532573176966791180) (lf 6510321749) (lf 6510321749)) (node (lf 17181917420) (lf 855775192826740774) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 1597587) (lf 3195197) (lf 1071971072335528016) (lf 1597587)) (node (lf 97318121824393) (lf 1008898681950552104) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 1062972118612672548) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 8707601871202370748430) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3309935) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 7822284278442500816950) (lf 12550824083) (lf 12550824083)) (node (lf 44535523156041) (lf 127557509644348) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143666798638) (lf 936839992696242214) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 112163608428616) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023635) (lf 8707610875103090622472) (lf 2023635) (lf 2023635)) (node (lf 16712114405) (lf 765702100633337892) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357582479) (lf 8265042148516679974936) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691389105) (lf 1062965519932293132) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622460577) (lf 1044923083876270092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 882802295396925482) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 7231979461982978293816) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 8265042157312772997160) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 1004403883382341674) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 7674674275065304383502) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154370575) (lf 3473785) (lf 3154370575) (lf 3154370575)) (node (lf 134152768077972) (lf 136351656640566) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510223433) (lf 140751649931332) (lf 6510223433) (lf 6510223433)) (node (lf 1657386792662171728) (lf 101166882226232) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 31337759285257) (lf 15033720928) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399019) (lf 8855446073854818779212) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 936845488643768328) (lf 6510288921) (lf 6510288921)) (node (lf 66528440393833) (lf 828752495416639524) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15101075617) (lf 9150666008041444212760) (lf 15101075617) (lf 15101075617)) (node (lf 581699) (lf 1004417075643023374) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 792727002301153292) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 855777391849996330) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 140751447654460) (lf 10134610055)) (node (lf 7315218445) (lf 1008906378532012078) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114947084) (lf 140752455024682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 1153012774004375572) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435924489) (lf 900827138461597726) (lf 5435924489) (lf 5435924489)) (node (lf 101717107859607) (lf 8855392020763685584954) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898670280) (lf 792710509358055432) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347153) (lf 1062950677867495480) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7969822190145161576596) (lf 7084306412609045069848) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 131955623329876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 7674701293364533772296) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812229816) (lf 8707908128071660404772) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1368103) (lf 10603577374) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 116009886548010) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 140749300662284) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 1153049059365027882) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 130853695766588) (lf 1106053)) (node (lf 31338833174537) (lf 7822347315643144585246) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 950352990869733412) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 747685508603494414) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 3178857) (lf 1153049061109858372) (lf 110512261243017)) (node (lf 16107577512) (lf 1117005965339246638) (lf 16107577512) (lf 16107577512)) (node (lf 100949364644900102929465358) (lf 116010422599730) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 96768030408740) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243039678253408260) (lf 1080966176089964602) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35737953443865) (lf 9150512907644345892928) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 855771899257929736) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 140751448309840) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805747853) (lf 8264979098121896673304) (lf 10805747853) (lf 10805747853)) (node (lf 864796144299327646) (lf 140751649439752) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778319) (lf 8781289767206029213708) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 1062940778772791334) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1071984266475061352) (lf 1409359877)) (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595131529) (lf 140752454975524) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 792727002435371022) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 12416606373) (lf 105565330604086) (lf 12416606373) (lf 12416606373)) (node (lf 53331750412361) (lf 130856849883196) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 801734202898137130) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080563207) (lf 1008918479804039244) (lf 2080563207) (lf 2080563207)) (node (lf 12953526441) (lf 116561655005256) (lf 12953526441) (lf 12953526441)) (node (lf 1826967) (lf 6789167505832317108232) (lf 1826967) (lf 1826967)) (node (lf 16443547861) (lf 8560054952304818077732) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 7600977376260437671960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744817) (lf 140752454778892) (lf 141300197744817) (lf 141300197744817)) (node (lf 1013431976446263456) (lf 140748226920460) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3285391) (lf 1071953479746830378) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 1153051259327840312) (lf 11074183301)) (node (lf 3959808043) (lf 112161460944936) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 1004407181917274154) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 1071934784022216718) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34638441930803) (lf 9150449853951027707962) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573325) (lf 140751650029648) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363565) (lf 127555161292904) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988168) (lf 16644595832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550600218) (lf 136353133035596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 7674647250169005228040) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 936838887815741476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 6862945487022662680606) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 140752454795278) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 8560054939110678544396) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 1071950177185005610) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 1071986461069115452) (lf 13356032135)) (node (lf 7315365901) (lf 900822184887795758) (lf 7315365901) (lf 7315365901)) (node (lf 114912724082829) (lf 14161412156) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 7010528441314304147476) (lf 7449960491) (lf 7449960491))) (node (node (lf 149538950201356) (lf 13087522846) (lf 149538950201356) (lf 149538950201356)) (node (lf 135802505322675) (lf 123157785346106) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728707) (lf 7010393326728413020168) (lf 1728707) (lf 1728707)) (node (lf 141303419314353) (lf 107762877497404) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269787) (lf 92369177608216) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 136355548954736) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 8707745983091911983112) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 7010528451209908797478) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952419553314) (lf 8264961087021922041886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 116010826072120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 8707691942095406694412) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1153055656434892842) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 1044939578966605886) (lf 1597573)) (node (lf 57728185999397) (lf 8855392005370522796062) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 116009483075620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 882793497424855054) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294652502150) (lf 3309929) (lf 1153049061915164752) (lf 900812294652502150)) (node (lf 1466419) (lf 14227767342) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 122607895019576) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177933) (lf 1044925284241702948) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268876933) (lf 13087752250) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 116561118134336) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974871) (lf 140748226887688) (lf 974871) (lf 974871)) (node (lf 1675403390463279188) (lf 140753327358060) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10335977612) (lf 7379562404179991855128) (lf 10335977612) (lf 10335977612)) (node (lf 1581121) (lf 116010289037324) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1153002877862707212) (lf 1826975) (lf 1826975)) (node (lf 17248821441) (lf 1153035864956862502) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 140753327489132) (lf 2483134469)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 116009617293350) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 828759097989333006) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 630797) (lf 3228021) (lf 630797) (lf 630797)) (node (lf 16443138213) (lf 112162400469046) (lf 16443138213) (lf 16443138213)) (node (lf 6510223439) (lf 1044957721847988286) (lf 6510223439) (lf 6510223439)) (node (lf 131957436268750) (lf 882798996190953514) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10268893319) (lf 1008919579315667022) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 9150666034429723279432) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147447) (lf 828759099465728036) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829785) (lf 112160387203096) (lf 10805829785) (lf 10805829785)) (node (lf 141300197695649) (lf 950352989393338382) (lf 141300197695649) (lf 141300197695649)) (node (lf 876647) (lf 738667308729532428) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 7010564482205951082538) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3440973) (lf 936856480001851452) (lf 1105927)) (node (lf 128654337392778) (lf 9150539916047970631720) (lf 128654337392778) (lf 128654337392778)) (node (lf 8634004080183119200394) (lf 1044951123436044330) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803241) (lf 7674728318260832927758) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927828394254614662) (lf 918841536568459288) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 65424767508519) (lf 8855337977568157040698) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353743) (lf 1071986468652433516) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 17181311136) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954912905) (lf 7084261376612771282968) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610987) (lf 8855446074954330406990) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 1153022668803866632) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 1098968476816998436) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368227) (lf 92369580261406) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 116008409333780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 828759097855115276) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 7674728333653995716650) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795333) (lf 3391835) (lf 140753863868476) (lf 1677795333)) (node (lf 25841409253391) (lf 1116994970222805038) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 116011631509572) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1062946279015677972) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 1335342) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 7600959383852160712768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 1152998479547695112) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 130852622024764) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302683) (lf 1008889885857529880) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 950352988990685192) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 8707800026287440527368) (lf 1826971) (lf 1826971)) (node (lf 16846315707) (lf 828759099599945766) (lf 16846315707) (lf 16846315707))) (node (node (lf 100616656707719) (lf 9150422816960100646942) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 116011228725310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1044912086343712780) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 855785096081817656) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1062957276011003972) (lf 1597575)) (node (lf 101716168335525) (lf 9150666011339979096094) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 950373881590972452) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1071944681774759950) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3309933) (lf 1153051262549065832) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 16643981358) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297806) (lf 122608297689148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 96768164626470) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295441557) (lf 12886237248) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 7600977402648716738632) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 7674584199774221926408) (lf 1777863) (lf 1777863)) (node (lf 16443662549) (lf 747687702123823140) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399830) (lf 8265006119719660945432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 1004407179904008204) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 96767761809420) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303419248833) (lf 801737502104109098) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 936849882932019256) (lf 4630814725)) (node (lf 128104984289417) (lf 105564391079976) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 116010289283114) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 936845489046421518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 16443187349) (lf 116560447045686) (lf 16443187349) (lf 16443187349)) (node (lf 62128917192781) (lf 950373883738456132) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 1071950180540858410) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 1117009268907638868) (lf 10671546503) (lf 10671546503)) (node (lf 136901614182553) (lf 8855365009061525962828) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901717) (lf 828759097586679816) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 1044931881579905060) (lf 16577880247) (lf 16577880247))) (node (node (lf 123705863954585) (lf 9150539907251877609496) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231119008) (lf 1004403881503293454) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 1153011673955860492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 7231952432688632627242) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 140750642249788) (lf 9597689991)) (node (lf 2885984269) (lf 837769590141796398) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162573) (lf 1071972721200316458) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063144) (lf 87970862825492) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927828394254614662) (lf 107212987285534) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 8265069188806141919290) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353737) (lf 140753864646772) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 140749435043890) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307817394313) (lf 8264852997332330070040) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998078634) (lf 136353267253326) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564270233) (lf 1062924286098374664) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283577) (lf 8707745998485074772004) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10773348921001831055364) (lf 954849988058660894) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907840344261) (lf 140751649538068) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 936845488912203788) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 8560226092389193351210) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 8560226103384309628990) (lf 40134926082057)) (node (lf 61026049810447) (lf 1008911876090232878) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027697860) (lf 127557510234216) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846250155) (lf 140747420958740) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 12214255651) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7600977398250670227520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 6272559592575707807752) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 1044939577892864062) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 7084369463003828371480) (lf 10671579283) (lf 10671579283)) (node (lf 34638576082975) (lf 116007604027400) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 8707908112678497615880) (lf 2056395) (lf 2056395)) (node (lf 16846332141) (lf 1062946280223637542) (lf 16846332141) (lf 16846332141))) (node (node (lf 1035927981128999074) (lf 7822284265248361283614) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503843527) (lf 122609506451536) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 1153029266142167052) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 1062950678941237304) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 114361021104188) (lf 155653)) (node (lf 31338833174565) (lf 7600977379558972555294) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 130856850292846) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1153049057351761932) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001325701) (lf 3162467) (lf 8707800059272789360708) (lf 92919001325701)) (node (lf 132504104607913) (lf 1008918473160097838) (lf 132504104607913) (lf 132504104607913)) (node (lf 1695823) (lf 134154580000884) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 1153051256911921172) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243006692703223812) (lf 927848738104918074) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772715033) (lf 7822347334334842257472) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098995421161226388) (lf 96767761776648) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 140750643003460) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805797013) (lf 7084387477402337886232) (lf 10805797013) (lf 10805797013)) (node (lf 105015911309471) (lf 936823495659749384) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 792711609138135052) (lf 6510321741) (lf 6510321741)) (node (lf 16779215084) (lf 882796790993616934) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 1098992670099800144) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 11274666024) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 1071979317867429924) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642341) (lf 747675607495917582) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3342703) (lf 13624254603) (lf 13624254603)) (node (lf 16308986035) (lf 8265006136212335362102) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412365) (lf 127558314950716) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143398363182) (lf 1044926383753330726) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2080579607) (lf 13423108168) (lf 2080579607) (lf 2080579607)) (node (lf 101717107875993) (lf 8855365006862502707272) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 1153012773199069192) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 7010528450110397169700) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282383) (lf 8855337958876459368472) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389089) (lf 1062972117002059788) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345441441) (lf 1062937482385784844) (lf 141302345441441) (lf 141302345441441)) (node (lf 3219847) (lf 936845490925469738) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 1153025970560024632) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 9150485872852442087464) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7181279307) (lf 116009885728810) (lf 7181279307) (lf 7181279307)) (node (lf 128108608430249) (lf 936826793187835918) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5301854223) (lf 3506553) (lf 5301854223) (lf 5301854223)) (node (lf 134152365310100) (lf 7822284280641524072506) (lf 134152365310100) (lf 134152365310100)) (node (lf 7583965257) (lf 1062965524495695952) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792662138960) (lf 11812470844) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330428896601853558792) (lf 15033983072) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 9150593979034708475980) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 1044931879700856840) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 8707691955289546227748) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 1044957718626762766) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 6789167508031340363788) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 936842186350624810) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 1062977062656868412) (lf 11208351879)) (node (lf 4093943821) (lf 1116992771199516718) (lf 4093943821) (lf 4093943821)) (node (lf 100344827939109294114897932) (lf 116010423550002) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 792727002838024212) (lf 1925227) (lf 1925227))) (node (node (lf 149534520999944) (lf 918841536971112478) (lf 149534520999944) (lf 149534520999944)) (node (lf 135802102669479) (lf 9150539925943575281722) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898653896) (lf 6567671468958578475016) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347121) (lf 1071957877122252856) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7969822186296669536392) (lf 7822176175558769311768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575931) (lf 136353669906516) (lf 4362575931) (lf 4362575931)) (node (lf 761883) (lf 8560145008904202862600) (lf 761883) (lf 761883)) (node (lf 9187586568371679461560) (lf 8781713118765142343716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 30239724216359) (lf 6863008537417445982238) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 122606956314666) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 801717703512834060) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 8781713122063677227050) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 134152230699068) (lf 1138821)) (node (lf 57728185999399) (lf 9150512888952648220702) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 1004396186398179364) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 765699907113009166) (lf 16040927463) (lf 16040927463))) (node (node (lf 756688309476966532) (lf 3211625) (lf 9003074065242245660740) (lf 756688309476966532)) (node (lf 16107700401) (lf 13825065006) (lf 16107700401) (lf 16107700401)) (node (lf 100949364644900102929432590) (lf 1062965522482430002) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726093) (lf 828752502127525924) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268876947) (lf 1080971125435793466) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023593) (lf 113262583201856) (lf 66524816023593) (lf 66524816023593)) (node (lf 680007) (lf 882793497022201864) (lf 680007) (lf 680007)) (node (lf 66528306045013) (lf 1062977066146562152) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 87971266199692) (lf 8855274908481676066840) (lf 87971266199692) (lf 87971266199692)) (node (lf 105565935583390) (lf 122606285062156) (lf 105565935583390) (lf 105565935583390)) (node (lf 778271) (lf 792714907673067532) (lf 778271) (lf 778271)) (node (lf 17249018049) (lf 140748628918310) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 140753059053672) (lf 2483101701)) (node (lf 97318121808009) (lf 7600896320263237877800) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668971721) (lf 950352991003951142) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 765690006005432334) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 12416606357) (lf 8265042165009354391606) (lf 12416606357) (lf 12416606357)) (node (lf 62127843434569) (lf 134154579509308) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 828755800662409258) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691241495) (lf 1117004870861127756) (lf 3691241495) (lf 3691241495)) (node (lf 12953526425) (lf 8855446071655795523656) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 765686707470549000) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 8707628904894762926116) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 8265060162915189489688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 116009215311886) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564909216) (lf 6272631652368769122316) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293443) (lf 1098975077511102506) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 1153055657374416952) (lf 13221666949)) (node (lf 129205167022219) (lf 8265069178910537269288) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772278987) (lf 950367284923760682) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 140747018305550) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 105565599039546) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595533) (lf 1062977069569114216) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 129754184548460) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560971784) (lf 711652307095502872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 8265096221399022469198) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 828737102253850632) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164280) (lf 1044925280483246116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 7379454321087469649950) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1004392886789505044) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 8707628891700623392780) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 140748897353770) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 1099008059235991612) (lf 7305658333200028598407)) (node (lf 1351139264657915916) (lf 927843783054671918) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 130305886871749) (lf 14966718524) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1153014973027663892) (lf 16040960235) (lf 16040960235))) (node (node (lf 149538950201352) (lf 13087604776) (lf 149538950201352) (lf 149538950201352)) (node (lf 100617327796375) (lf 131953878499386) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 7231754255613330292744) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 114359947362364) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595987) (lf 837753097467314200) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244527) (lf 1004379691844468744) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 8781532959386884407304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 8707628905994274553894) (lf 2056435) (lf 2056435))) (node (node (lf 88859811084653856798556166) (lf 100066161770526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 122607895838776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 8781478918390379118604) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 97868346523698) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1062953977476120638) (lf 1138823)) (node (lf 57727112224777) (lf 116558836432926) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 122606552842276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 936836692953399310) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812294652502148) (lf 3342697) (lf 1153051260938453072) (lf 900812294652502148)) (node (lf 11289668611578869858322) (lf 1117015860944044078) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 113813078204559) (lf 1062965522885083192) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 1062939682751217700) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253525) (lf 900827140743299136) (lf 1253525) (lf 1253525)) (node (lf 11511308769138242404392) (lf 123158187999296) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 103367511432038938879508502) (lf 6272631650169745866760) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1675405039932047444) (lf 140753864228980) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10738630796) (lf 7527136356769936703512) (lf 10738630796) (lf 10738630796)) (node (lf 35738356260921) (lf 122607358803980) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 738678309214519308) (lf 1843297) (lf 1843297)) (node (lf 141303956250849) (lf 1153049059096592422) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 140753864360052) (lf 4630618117)) (node (lf 128104447385737) (lf 7379562412976084877352) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 1062965521677123622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 96766553194510) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758472331) (lf 3277173) (lf 13758472331) (lf 13758472331)) (node (lf 16443138197) (lf 113261912113206) (lf 16443138197) (lf 16443138197)) (node (lf 7583965263) (lf 1062972120357503038) (lf 7583965263) (lf 7583965263)) (node (lf 131957436235982) (lf 936842191719497770) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12282175639) (lf 13825064995) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 131954818023496) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 8560054936911655288840) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 96768029589540) (lf 16712130803) (lf 16712130803))) (node (node (lf 12953329823) (lf 113259898847256) (lf 12953329823) (lf 12953329823)) (node (lf 141300197630113) (lf 1004396184921784334) (lf 141300197630113) (lf 141300197630113)) (node (lf 942183) (lf 7674584201973245181964) (lf 942183) (lf 942183)) (node (lf 3449251) (lf 1153019372550635562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1044942872669356092) (lf 1006706695)) (node (lf 1053944578863022218) (lf 123156577386536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 1044957720505810986) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 8781587005880947834894) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113259295359110) (lf 954870333587488792) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638307680295) (lf 109963645616186) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 1099008066416705644) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 97867272781874) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715631349909) (lf 7526983234382605828120) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 123159127523406) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 882780298319200264) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 140748494700580) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400995) (lf 837756396002197534) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1004407180440879124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 96766418976780) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 8560172049193664806954) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2751668233) (lf 3318163) (lf 7674728344649111994430) (lf 2751668233)) (node (lf 61026049810471) (lf 12482723886) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 122608701276228) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 140749300727828) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 1597486) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8855337980866691924032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 792711608869699592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464106941382832) (lf 134151156957244) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269907) (lf 1080947480969199640) (lf 1269907) (lf 1269907)) (node (lf 35738356146207) (lf 1004396184519131144) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 8781587002582412951560) (lf 1728715) (lf 1728715)) (node (lf 16846250171) (lf 96768163807270) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005875314855) (lf 102265185058846) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 122608298491966) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 1062926485121630220) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 882806693846089784) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 140750643134532) (lf 1204363)) (node (lf 92919941079177) (lf 131951999451166) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 1004417077119418404) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 140748226936846) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3162479) (lf 1153055660595642472) (lf 2885804043)) (node (lf 12550856883) (lf 7084387493895012302902) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125265038) (lf 116011630624828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 61029808201775) (lf 828753601639153702) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1220741) (lf 13087801408) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 7822338331533634011208) (lf 16711622839) (lf 16711622839)) (node (lf 2023641) (lf 8707601867903835865096) (lf 2023641) (lf 2023641)) (node (lf 16712114405) (lf 8707610890496253411364) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399822) (lf 9150449835259330035736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 950367282910494732) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 828750301762093068) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157561459784024256) (lf 828759099868381226) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 1062950674377441336) (lf 9463472261)) (node (lf 128105521160329) (lf 7527172394363048755240) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 122607359049770) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 1062946278613024782) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080497675) (lf 3408249) (lf 2080497675) (lf 2080497675)) (node (lf 16443023509) (lf 9150593966940080570422) (lf 16443023509) (lf 16443023509)) (node (lf 6510223437) (lf 1004417079266902084) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946257) (lf 1098971778305130538) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 14228414548) (lf 12282224791) (lf 12282224791)) (node (lf 9150449853405433495704) (lf 9150512914241415659596) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973385241) (lf 96766150541320) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 1062946280089419812) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231053472) (lf 122605076447246) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892581) (lf 792724803277864972) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8707691958588081111082) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 1044949469739221052) (lf 10134560903)) (node (lf 7315218469) (lf 864791188308672558) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 1071979318270083114) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 1062937482922655764) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739465) (lf 819744752982736926) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091751) (lf 8855364999165921312826) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322191048) (lf 5460866824533992112136) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419347177) (lf 101165807665208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119309428007049) (lf 86871619387416) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078618) (lf 9150593983432754987092) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 1071931485487333384) (lf 16711884953) (lf 16711884953)) (node (lf 136904835801273) (lf 8560226089090658467876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11342749829) (lf 1008893184392413214) (lf 11342749829) (lf 11342749829)) (node (lf 112713432342661) (lf 140752454844436) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1044931879969292300) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 8707800044979138199594) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760605869319544422404) (lf 3473761) (lf 1153035866567475262) (lf 79791760605869319544422404)) (node (lf 61027123585063) (lf 12885426222) (lf 61027123585063) (lf 61027123585063)) (node (lf 936861435992506508) (lf 127558315540584) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772246187) (lf 1153025968144105492) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 8265060184905422045248) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 7674512142180183867400) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 1062953976402378814) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 7379517368183718068248) (lf 10671579275) (lf 10671579275)) (node (lf 34638307647519) (lf 122604673794056) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 1153051256106614792) (lf 1663131) (lf 1663131)) (node (lf 17248985325) (lf 828753594928267302) (lf 17248985325) (lf 17248985325))) (node (node (lf 1035920284480454790) (lf 105563719991326) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165191) (lf 127557510103144) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 8707800028486463782924) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 1098979475960266808) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3506477) (lf 127555160834108) (lf 155655)) (node (lf 22542605918217) (lf 8855355976573503766558) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 17181597856) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1153051256375050252) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370117) (lf 3309923) (lf 1153035866970128452) (lf 110511187370117)) (node (lf 12886352040) (lf 13690830894) (lf 12886352040) (lf 12886352040)) (node (lf 61028331806735) (lf 17181597872) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144652) (lf 747687708834709540) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10182981044251920580612) (lf 954870335869190202) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 8265069192104676802624) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 828750301493657608) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 1044949473497514064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805797005) (lf 7379535382582227583000) (lf 10805797005) (lf 10805797005)) (node (lf 864796144299327646) (lf 1004417075240370184) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 639588116927201292) (lf 6241820749) (lf 6241820749)) (node (lf 17181868268) (lf 936839987327369254) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 1089541) (lf 3350935) (lf 140751448440912) (lf 1089541)) (node (lf 101716168335497) (lf 7084369471799921393704) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 1099000915631702052) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 7010510423617259749390) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 133603213631667) (lf 8855301946572114755638) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 129756532932668) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503516619794991923246) (lf 1062940782262845478) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3691192343) (lf 13423370312) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297257) (lf 9150512912042392404040) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827015) (lf 792727002032717832) (lf 1827015) (lf 1827015)) (node (lf 2007269) (lf 7231889378995314442276) (lf 2007269) (lf 2007269))) (node (node (lf 105014032031887) (lf 9150485864056349065240) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744825) (lf 1071979316256817164) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345375905) (lf 1071944681640542220) (lf 141302345375905) (lf 141302345375905)) (node (lf 3252619) (lf 1044931881982558250) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1153029269094957112) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 109962437656616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 122606955495466) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 1044913185855340558) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 134152767963284) (lf 8265006138411358617658) (lf 134152767963284) (lf 134152767963284)) (node (lf 7584096337) (lf 1071979320820219984) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792527921232) (lf 107763951992900) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330573011789929414664) (lf 16107044899) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 123158993305676) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1062946278210371592) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295481) (lf 855774093315112996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1008911880453079192) (lf 136349643374616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 1062965520066510862) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 765688906493804556) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 1044928579018129450) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 1071984262045827132) (lf 13355835527)) (node (lf 7315365925) (lf 12214255662) (lf 7315365925) (lf 7315365925)) (node (lf 114912724082885) (lf 116010826203192) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 6789167512429386874900) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080049508360) (lf 954870333990141982) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015642841255) (lf 116560715481146) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 6789032397843495747592) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 140749837697080) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576584) (lf 8264898033328603856920) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 173727132655674) (lf 131956428636256) (lf 173727132655674) (lf 173727132655674)) (node (lf 680011) (lf 1153025967338799112) (lf 680011) (lf 680011)) (node (lf 9445854497302006923448) (lf 1153051257985663012) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 56628540203047) (lf 7084369466302363254814) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 14161412256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1153019370537369612) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 1153051258388316202) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 17181311036) (lf 1204357)) (node (lf 57727112241161) (lf 113260301500446) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 116010289233956) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 96767761825806) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 3228009) (lf 1153051260133146692) (lf 900803497552822404)) (node (lf 131954281685160) (lf 1008922871206674478) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858300559) (lf 140751649783858) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 90170691387428) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876947) (lf 12482723875) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 8265096213702441074752) (lf 66524816023577) (lf 66524816023577)) (node (lf 974919) (lf 936836692550746120) (lf 974919) (lf 974919)) (node (lf 1675405039932162148) (lf 140753058922600) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10738679956) (lf 9150422813661565763608) (lf 10738679956) (lf 10738679956)) (node (lf 105565935550622) (lf 1004392886252634124) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843423) (lf 666609714691473420) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 1153025969352065062) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 1071986465498316908) (lf 4630585349)) (node (lf 128104984289445) (lf 8264979106917989695528) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013001) (lf 116010289250342) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820872) (lf 7010528438015769264142) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 16443187379) (lf 109963377180726) (lf 16443187379) (lf 16443187379)) (node (lf 5436465225) (lf 17181597756) (lf 5436465225) (lf 5436465225)) (node (lf 131957436268774) (lf 93469226270762) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10268893331) (lf 13691543628) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 9150593976835685220424) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 7010528434717234380808) (lf 1630359) (lf 1630359)) (node (lf 8121147507) (lf 8781415881189735350308) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843104910) (lf 8855355973274968883224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288670369) (lf 122606285078542) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564843680) (lf 792723703766220812) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3318163) (lf 140749300908074) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 1062953972912341052) (lf 13221798021)) (node (lf 102266058326154) (lf 8855364989270316662824) (lf 102266058326154) (lf 102266058326154)) (node (lf 13893197963) (lf 950373881993625642) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 8781505941087655018510) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955783) (lf 878304192119652376) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930791) (lf 7600959380553625829434) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573321) (lf 140753059340392) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107185) (lf 130853696176238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929289) (lf 6715326495137909162008) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528610995) (lf 9150539936938691559502) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 7674674271766769500168) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466033208) (lf 1062939679261163556) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 417827) (lf 7822176178857304195102) (lf 417827) (lf 417827)) (node (lf 55531042054213) (lf 950352989795991572) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 1153014972490792972) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 8707718980185845383210) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3424599) (lf 140753326932028) (lf 1122313)) (node (lf 1351139265865875468) (lf 1008908577555300398) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 112713566560397) (lf 116011228856382) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 96766955847700) (lf 16846266603) (lf 16846266603))) (node (node (lf 149538950184968) (lf 107214866432046) (lf 149538950184968) (lf 149538950184968)) (node (lf 105015642742935) (lf 136351925076026) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 7674476113383164837896) (lf 1728659) (lf 1728659)) (node (lf 141303419117745) (lf 127554087092284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080595979) (lf 900803493190025240) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 1004380791356112904) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1153029265873731592) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 1153014974235623462) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120682653817520134) (lf 7084387480700872769566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 14161281084) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1153022669072302092) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 1062947380406353970) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 936856486444400708) (lf 1204359)) (node (lf 57728185999369) (lf 9150593953745941037086) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 1004407181514620964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1044923084010487822) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3195245) (lf 1153052360450097232) (lf 1138699)) (node (lf 11289920815357227327522) (lf 15033172014) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125297862) (lf 140751649833016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 140748495519780) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14295441557) (lf 1008913531800387648) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 792723703497785352) (lf 1777875) (lf 1777875)) (node (lf 16712114419) (lf 6272640672762163413028) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302559) (lf 7600923333064909127704) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 1004403881369075724) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 747685508469276684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956250817) (lf 1153051258119880742) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 140749434224690) (lf 2483200005)) (node (lf 101716705222793) (lf 8855301938875533361192) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 1071972720931880998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487591464) (lf 855780695753605134) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758472325) (lf 3309941) (lf 13758472325) (lf 13758472325)) (node (lf 12416491669) (lf 8265096208204882935862) (lf 12416491669) (lf 12416491669)) (node (lf 53331750395977) (lf 1071979319612260414) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877774) (lf 1044928582776586282) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671546515) (lf 13826023502) (lf 10671546515) (lf 10671546515)) (node (lf 106115288604825) (lf 136352864600136) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288981) (lf 8707628889501600137224) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 855780697230000164) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813471) (lf 8265096191712208519192) (lf 15100813471) (lf 15100813471)) (node (lf 869299194036617376) (lf 116010289053710) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 942187) (lf 8560027917512914272268) (lf 942187) (lf 942187)) (node (lf 3514795) (lf 828755793951522858) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 1062957271447273532) (lf 2617319431)) (node (lf 1053944578863022218) (lf 131952670539816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162629) (lf 1062965521945559082) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 765699907515662356) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113260302033034) (lf 10939990040) (lf 113260302033034) (lf 113260302033034)) (node (lf 93696104730989123407855638) (lf 7600977394952135344186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579145) (lf 140753327775852) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 855781796473192498) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119307817394325) (lf 7600770210677578252312) (lf 119307817394325) (lf 119307817394325)) (node (lf 138001260109995) (lf 9150666037728258162766) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 936823494652952584) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456441) (lf 8707718976887310499876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1466531) (lf 864777994169073694) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 950373880517230612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 855780695619387404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 8707746001783609655338) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4899151881) (lf 3375457) (lf 8560172060188781084734) (lf 4899151881)) (node (lf 34637770743823) (lf 900825483422728238) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 116012436815952) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 1153022669609173012) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 900827140072210486) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9150485886046581620800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 639585917903945736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818463007429755056) (lf 17181179964) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269899) (lf 10200924184) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 116010289004552) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 9002947931467330224136) (lf 2056403) (lf 2056403)) (node (lf 17249034485) (lf 936845490657034278) (lf 17249034485) (lf 17249034485))) (node (node (lf 127005875298439) (lf 7527136360068471586846) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 116011631378500) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 140746884087820) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 936849889374634040) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1044949474571255888) (lf 1335435)) (node (lf 128104447402149) (lf 136350046027806) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1044957720103157796) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 6272631653468280750094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 8855274924974350483510) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092016033906830) (lf 116012436029500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 91270203015206) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295408773) (lf 918844288233209928) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719529) (lf 8265060189303468556360) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777815) (lf 747672308961034248) (lf 1777815) (lf 1777815)) (node (lf 16712114389) (lf 792727003911766052) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777367054) (lf 105563317338136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 950373879980359692) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 87970325954572) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 96768432242730) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 1071957873766400056) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 7600959370658021179432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 950357389318963242) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 1098975075632054286) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301723147) (lf 3424633) (lf 5301723147) (lf 5301723147)) (node (lf 101167016476820) (lf 123157516910646) (lf 101167016476820) (lf 101167016476820)) (node (lf 7583965261) (lf 1062965523690389572) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 140748898172970) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 14228676692) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 113263388508236) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 855780695350951944) (lf 6510288969) (lf 6510288969)) (node (lf 1117028513516142774) (lf 1098975077108449316) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12953329817) (lf 9150593950447406153752) (lf 12953329817) (lf 12953329817)) (node (lf 1153027619828400288) (lf 1004407180038225934) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1925349) (lf 747674507984289804) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 9002839863767970807850) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 1062963868517138492) (lf 11208302727)) (node (lf 4093992973) (lf 900819985864507438) (lf 4093992973) (lf 4093992973)) (node (lf 100344237589254090412032012) (lf 1098994318964588586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 140748226986004) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435940877) (lf 878301993499017246) (lf 5435940877) (lf 5435940877)) (node (lf 105015777091735) (lf 9150512904345811009594) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080978823360118984) (lf 720652915320127496) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856721) (lf 855785095008075832) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6789122479188201341064) (lf 756688303369289752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998013082) (lf 123159530176596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9150593986187708924056) (lf 140746615652360) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302812360920) (lf 8707800041680603316260) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15369314469) (lf 1080950779504082974) (lf 15369314469) (lf 15369314469)) (node (lf 125908377215173) (lf 116009483894820) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1062946278478807052) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 1153035865225297962) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001325703) (lf 3490145) (lf 1153049060707205182) (lf 92919001325703)) (node (lf 61026049777679) (lf 927851479636181038) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027697804) (lf 129756533489772) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023324234301610) (lf 1153029266679037972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 900827140340645946) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 8855355995265201438784) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070630109380) (lf 1153002877594271752) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 1071961175657136190) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550660251) (lf 8264961083723387158552) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405495) (lf 1004410478170505224) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 1153055654153191432) (lf 2056347) (lf 2056347)) (node (lf 140754267570412) (lf 8707691956389057855526) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 8486322021408760414342) (lf 7600959365160463040542) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 129756533358700) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 8781587004781436207116) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 140749837828152) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 129754184122428) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 112160789856286) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 17181696160) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 792714907807285262) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261111941) (lf 3342691) (lf 8707908145663846449220) (lf 110512261111941)) (node (lf 131954281685160) (lf 1080977167783411758) (lf 131954281685160) (lf 131954281685160)) (node (lf 100948774286038799349235726) (lf 17181696176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177963) (lf 765702107344224292) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243039678052057092) (lf 1008913531397734458) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279136281) (lf 8855365002464456196160) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 87970057519112) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 1062963872007028816) (lf 2007157) (lf 2007157))) (node (node (lf 10403094669) (lf 7822257240352062128152) (lf 10403094669) (lf 10403094669)) (node (lf 105565935583414) (lf 1062965519663857672) (lf 105565935583414) (lf 105565935583414)) (node (lf 794719) (lf 8707502790911056789516) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 1044926379994873894) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1062977067220303976) (lf 872488965)) (node (lf 128104447402121) (lf 9150404808059149271080) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 140751649669156) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1153012773601722382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 9150449851752004452406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465229) (lf 129757338239036) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090831) (lf 96768433061930) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080563219) (lf 954875284275494988) (lf 2080563219) (lf 2080563219)) (node (lf 136901614297241) (lf 113263120072776) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023647) (lf 6567806576947399835656) (lf 2023647) (lf 2023647)) (node (lf 2007253) (lf 7674611236765148987428) (lf 2007253) (lf 2007253))) (node (node (lf 105014031999119) (lf 109961363914776) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691323553) (lf 140751649472524) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564909264) (lf 1098966279404814348) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260675) (lf 1062946280492073002) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 1153035866164822072) (lf 13221601413)) (node (lf 1400875) (lf 9150503887250951602216) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 950363986388828202) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 1062927584633257998) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 1098994321514725456) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 114361021759568) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988180) (lf 16107724912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124558541550665754) (lf 131955086458956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 140749300629512) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 882795691481989156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 6715371534432717832222) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1071979316391034894) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 7674611223571009454092) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 1062942977796046890) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 140753058463804) (lf 11208417415)) (node (lf 7315169293) (lf 864793387331960878) (lf 7315169293) (lf 7315169293)) (node (lf 130306155323595) (lf 122607895969848) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 765693304540315668) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023080049508360) (lf 1116999920575774750) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015642841239) (lf 8855446063959214129210) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745107) (lf 630578718649188360) (lf 1745107) (lf 1745107)) (node (lf 141303419314385) (lf 104464342564924) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7969822190145161560200) (lf 9150341748868272947224) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 7674728314962298044424) (lf 679963) (lf 679963)) (node (lf 9445854496202495295672) (lf 765703200144965670) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88858040197222780681601030) (lf 7379517371482252951582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 14966718624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 828739301277106188) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 1153052357899960362) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 882809992380973118) (lf 1335429)) (node (lf 31338833158153) (lf 8265096195010743402526) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 122607359000612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 87970460172302) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812293645844612) (lf 3260777) (lf 8707908152260916215888) (lf 900812293645844612)) (node (lf 131954281685160) (lf 1080980466318344238) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858267791) (lf 116010825252920) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 936838893184614436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220755) (lf 12483584058) (lf 1220755) (lf 1220755)) (node (lf 66524279021593) (lf 9150539929242110165056) (lf 66524279021593) (lf 66524279021593)) (node (lf 581655) (lf 1062937482117349384) (lf 581655) (lf 581655)) (node (lf 13724918087124272316500) (lf 1099008062188847212) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10738679948) (lf 102264782405656) (lf 10738679948) (lf 10738679948)) (node (lf 105015844192414) (lf 950352989259120652) (lf 105015844192414) (lf 105015844192414)) (node (lf 1827023) (lf 8781316788803793485836) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 1153029267886997542) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1099008063262589036) (lf 1409392645)) (node (lf 101716168319113) (lf 9150422822457658785832) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 122607359016998) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 8707628892800135020558) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 3195253) (lf 1155085) (lf 1155085)) (node (lf 12013838485) (lf 8265060179407863906358) (lf 12013838485) (lf 12013838485)) (node (lf 62128917192783) (lf 17181696060) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 855777398426681386) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671562903) (lf 13691805772) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 123158724870216) (lf 12416524441) (lf 12416524441)) (node (lf 2023575) (lf 7231889363602151653384) (lf 2023575) (lf 2023575)) (node (lf 8121147495) (lf 1153014974101405732) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140077751713934) (lf 9150503878454858579992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 1004392886386851854) (lf 141300197695665) (lf 141300197695665)) (node (lf 843877) (lf 6789140486433576091660) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 801734196187250730) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 140750239547452) (lf 7231862348606289805445)) (node (lf 128655344099490) (lf 113260972589096) (lf 128655344099490) (lf 128655344099490)) (node (lf 15772246155) (lf 1004417077522071594) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 1153025967741452302) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 86871016292486) (lf 878307490654584856) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772698647) (lf 8265042167208377647162) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595529) (lf 1071986467847127148) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363561) (lf 134152231059572) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462601) (lf 6862900447727854010392) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911211163) (lf 116562057658446) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 8707691939896383438856) (lf 14564368537) (lf 14564368537)) (node (lf 113643491687329514818043960) (lf 1071946878650122276) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351843) (lf 8264898036627138740254) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 116010289102868) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 801737500090843148) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1153025969620500522) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795335) (lf 3490135) (lf 140753461166140) (lf 1677795335)) (node (lf 34637770743847) (lf 1080966172666970158) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 122608298623038) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 936845489449074708) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 376867) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 7527172407557188288576) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 8781280757807751200776) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 129753110380604) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3959676955) (lf 927825091356901400) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 116009215262728) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415)) (node (lf 2056379) (lf 801737501835673638) (lf 2056379) (lf 2056379))) (node (node (lf 88859811120685952352403462) (lf 8264979101420431556638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302198343) (lf 14966587452) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 936825693676208140) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 101166881407032) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1044942877501489220) (lf 1335431)) (node (lf 97318121824421) (lf 123155906297886) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 1004410480049553444) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1062937482520002574) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3244397) (lf 1153055658985029712) (lf 1006739467)) (node (lf 11289920813158002606098) (lf 16107044910) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191291231262545068174) (lf 140752455139384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 765703206855852070) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 1080971125838446656) (lf 10268876933) (lf 10268876933)) (node (lf 12416639145) (lf 136352327729216) (lf 12416639145) (lf 12416639145)) (node (lf 1827033) (lf 738665109706276872) (lf 1827033) (lf 1827033)) (node (lf 2007283) (lf 792724804888477732) (lf 2007283) (lf 2007283))) (node (node (lf 10551960965571011592206) (lf 7822284261949826400280) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 122604942229516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 765699906978791436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956119745) (lf 1153052357631524902) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 882806686598266936) (lf 4630683653)) (node (lf 128105521225897) (lf 9150449844055423057960) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 1071979318001647654) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 882802293517877262) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112159649513604) (lf 3252619) (lf 112159649513604) (lf 112159649513604)) (node (lf 16443187365) (lf 8855392018564662329398) (lf 16443187365) (lf 16443187365)) (node (lf 5436448841) (lf 140752455188542) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 1062942981286101034) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 8265069198701746569292) (lf 136902151184537) (lf 136902151184537)) (node (lf 5973385289) (lf 1153014972222357512) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 936845490522816548) (lf 16712130743) (lf 16712130743))) (node (node (lf 106113677910169) (lf 8855392002071987912728) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119024) (lf 122607358820366) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942147) (lf 8707601870102859120652) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 7010591503803715354666) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3539277) (lf 1071964470836232252) (lf 2617368583)) (node (lf 4093992997) (lf 136350717116456) (lf 4093992997) (lf 4093992997)) (node (lf 44535388872717) (lf 1062972119015325738) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 96767761874964) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113260302033030) (lf 13087473688) (lf 113260302033030) (lf 113260302033030)) (node (lf 93696104703966975552176150) (lf 112162668904506) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353741) (lf 140753327874156) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363505) (lf 1062947379332612146) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715631349897) (lf 7822131139562495524888) (lf 101715631349897) (lf 101715631349897)) (node (lf 855786745484361882) (lf 131955220676686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885001) (lf 1044909887320457224) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 7674728330355460833316) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 900806791724908574) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1062965520469164052) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 882802293383659532) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 1153029268155433002) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899282953) (lf 3408225) (lf 1153029269497610302) (lf 4899282953)) (node (lf 61027123585067) (lf 927847081589604398) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886822541) (lf 122609506582608) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1062930883168141332) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 7674485120582419595272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 882809991307231294) (lf 1990771) (lf 1990771))) (node (node (lf 1532059) (lf 6863008534118911098904) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 122607358771208) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1153035862943596552) (lf 1728667) (lf 1728667)) (node (lf 17249034477) (lf 1044931881714122790) (lf 17249034477) (lf 17249034477))) (node (node (lf 819747502366670982) (lf 7600923336363444011038) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490512007) (lf 116012436684880) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 1153025967607234572) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 1044936280431722552) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3178813) (lf 1062963873080770640) (lf 1597579)) (node (lf 101716705222823) (lf 900812289283047464) (lf 101716705222823) (lf 101716705222823)) (node (lf 119311039013061) (lf 1062965521542905892) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 738668408241160206) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 16308953267) (lf 102266795671606) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 122609505796156) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 855775199403425830) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1745045) (lf 954873085252239432) (lf 1745045) (lf 1745045)) (node (lf 106115288719513) (lf 8855355999663247949896) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728711) (lf 7674593206973476683784) (lf 1728711) (lf 1728711)) (node (lf 2040053) (lf 6789167521225479897124) (lf 2040053) (lf 2040053))) (node (node (lf 88521357615247) (lf 7822320290746845429784) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223011896) (lf 1044957718492545036) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345441489) (lf 855771899526365196) (lf 141302345441489) (lf 141302345441489)) (node (lf 3187075) (lf 855780697632653354) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 140749836877880) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 7822320299542938452008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 950360687853895722) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 140749300678670) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080497671) (lf 3449251) (lf 2080497671) (lf 2080497671)) (node (lf 134152768077988) (lf 131953610063926) (lf 134152768077988) (lf 134152768077988)) (node (lf 62128917192777) (lf 1099000917779185732) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 97868347342898) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 1080987068958376032) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 116561923440716) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 882802293115224072) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 140749300858916) (lf 2039929) (lf 2039929))) (node (node (lf 15100813465) (lf 123155503644696) (lf 15100813465) (lf 15100813465)) (node (lf 565315) (lf 950373880114577422) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1153012773467504652) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1153022671085568042) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 1071971067906097212) (lf 13355786375)) (node (lf 7315365931) (lf 927841584031383598) (lf 7315365931) (lf 7315365931)) (node (lf 100344827885064449117683724) (lf 140751649718314) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 738671706776043540) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435940873) (lf 878304192522305566) (lf 5435940873) (lf 5435940873)) (node (lf 135802505339063) (lf 113262180548666) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898670284) (lf 6272523563778688778248) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057856689) (lf 1044936279357980728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969714099905612644488) (lf 6715371531134182948888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126002723126591642) (lf 9150666041026793046100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761931) (lf 7231979435594699227144) (lf 761931) (lf 761931)) (node (lf 9445854497302812360888) (lf 1153035864822644772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1026913085091496068) (lf 1116979577059917854) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 122606553661476) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1098975075497836556) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 8707908131370195288106) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 1153051259730493502) (lf 110511187370119)) (node (lf 61027123585039) (lf 1080973869248479278) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062962225558880396) (lf 129757338796140) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 1153035863748902932) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 918841538850160698) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558553) (lf 9150503900445091135552) (lf 35737953558553) (lf 35737953558553)) (node (lf 972894631594852500) (lf 738678308946083848) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662515) (lf 140750240350270) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 9150404799263056248856) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 936823494854443016) (lf 106115691405471) (lf 106115691405471)) (node (lf 1126021966727823514) (lf 6051171644292049518604) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17181917428) (lf 1153022670817132582) (lf 17181917428) (lf 17181917428))) (node (node (lf 1035927981061849222) (lf 7822320294045380313118) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 129757338665068) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1153035863212032012) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 104465416306748) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p33221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1140ef8201045a0ac46b78d490c0a03c40f482d1a2320a4a017c2d11ae23554017825f1a6100be1678d7505a235542fe8d1f0392343467d91091a9a073c3d481df040208b41588d6f1a9203c416587b3012a029c0508cf719da015c017843d0fee1e8c3d0880f000e16dc14b47b399f63524078860503922e045c28251049a173433d8677067a0d3c6b98293101e1e8c3fb81e9087a09f40288cf7004603ec29681a7092a03623d4cd71008a09a467645b585623522167cd1f221235340e78819059a35846aa82cf1ade08b42f981df008a446c36f8d7708030ea414342d19aee0ea488f42cfa212353410586050e8e176c6868cfb0b6a18cc1ff88210e2622b43cf87f5221235343a385db1a1a33ec10586050b6a18cc1ff88210e2622cc3d488390c5e0b441678707222e101c2008d66880f0f0c02685ff07cd10066868cfb07fe20848848d4d0416176c5c18b7f077e0f2401b840708020f54289886d0f66216c6b586831ae135ae44d86b70c0a2e0c2fc86950cc619ac3388d731a6235ac87f86a50882121a88bcd0d19f6114c88b8d67077e00dc1ea5117a21235341668d611a1a2e041e1804d0bfe0fa4280854d0a921adc6bb83a90f35208627784f11ace1bde1e1804d0bfe0fa22dad1091a9a1d1c2ed82cd1ac2445c6a48d0d19f6073c44587a31042225445787130e1a13bc27885b50dee359c1e1804d0bfe0fac2298d55224235c4342826904be1ae46768d311ae602841a586b2a2433554163847719da44841b2833d04ba0a9c698801b04a944861c88d77223f1b8c14548199a3e343467d91091a9a447c100822d1ade176c3a38605103213bc2788d67078601342ff83eb07d2114c1ff86331116223c3d187a9112a206c6bb91210d6e1b8c36b8d711ae6199434248199a3e447c1168d6f0c0a44246a687470bb608043838d0d19f62e048918d67078601342ff91250c5e18cc1ff83e90a0215342a4912710320c4a893c6b707221e6c6bb512583922224445879f0f461fd43e6843d00024492891d11f045a35bc30291091a9a1d1c2ed82010392343467d803722461adc317888911161e7c3d187f50f9a10f4892c005020d448e88f822d1ade44246a687470bb60804890881990321e8c4578712a243353418983910515447e8848d4d220e359c2f3911f1ade1d1c6a6820b0c0a0a2435b862f111e1ea440d83130fa30e4414247ad8f5a1f4288ecd0d19da073c88e511f839e17cc0ef80451aaa447c88dd11b19d9447e68685f3222e35240e781df008a33b46aa800b223b447412e8d30a23b19c412983530321446e1348d70a22f07246868cfb2212353407886f905960a5c406879f106a22b488b91071ace0efc2f3803709e21c3c1e9873f0e8e0ffc6b78d770dd2197a88bd1091a9a0b2c0e486f91a1a33ec0788297101a1e7c4448817040208b46b785db0e8e1814189862f07221adc1454d0d839e01246868d710bf2077c11682af057635bc6a48d750bb6445a88cc7f7118e203a88ac1cd04160b2c88a51178df2073488491171a99343688c8ced0312343288cc2691aa9445e1008217045a347c6b782cb0e8e1c34456879f0fea203488ac43d000a0a5a889c1fb00260942888c51d05f1443e2ac843aa21b434c0c8510b8a961402884c229039e441c6b39109001600940248cfb05520adc6a48d751aaa073407886f909e2041c3e5879f101a0a6419e8343049a34c2884c229220e359c0e781df056a0aa415b85bd0bae33ec6a48d751aaa03c427881cd0df21c44456879f101a0a6419e8343049e34c2883c1cf009a17fc0ef51058cf602b412951038cee0942880c5490b5143fe0e5805704e207aa87ec7c301af232c3f040d581aa004c06b4979a1fa25e458f84a7164525e625e84b31631257e1858301061a257a182c305061e25e287ec4c3096e12b459c50fb80aa18140f550f98a2e14540ba80ad0afd43de19483bca1eb17543548694a1e7145c28a80a5015215fa12ac67104a943c61ce90ef917a22fc415484d915221326b5d0ef04e635cc2018d6aa1df34c42018d2e8cc31b9c32fc6610b76197a876c6ed051943ae2c685530f2616aa874c58d0992111424b50c582e206a2212c58f2189106621284190a61439e33c8250a1cb19d435550e386be43863b987710ba9437e85c81af02f6008a21ec60503d910de21e8519086d43761e184fb0bf60faa86dc3c308e617fc08f83eaa1b303044aa46758cea19cc2bf50d7889615fc339849ca1ab15640b14955929603144aa50d382e605d401150d18ab20592867c8770c6f232443246358c6e16bc31a50cd889a127242fc1cf03a209023dac7b510bd432e2a884cd07e6430c863843b0896182c32986ac82330cbc08c8162a193163c1f98445098e125a863c58d099a43161f9849aa1870fcc2c684cd092d43063b78782a17f111423c46b38cee0952358c6b30b861ac285ec7e111961f521acc24d04a2059e0bb86790cf615fa0aec1670a3a05721abc3590afa0d5a85dc6030cd21a7a85cc13502f206ba85bc68b0d26175285ac17d035542ce0448438a163151c183874ca14b0dc485250af8d7a1aec83150ad865e058a855c5870a6a16042cc50a982e206aa853c5830976166a852c12b033111762c184bb08b9428e2c384c50a821672850c5830b0e12ec84fc5410b29427604f80a30afd) (ReplayFast.packedGroup 6 0x14028bac4e722e944de2739136a39718ac2a1807707de12b420948a79152229a8e4c51d0a5e1d823aec7350c721d7227ec3dd09f9140638e8500a2d7139c8b551c78f0e454a405c833101544ee2678424901322a4404439986da048c1cc913b229545062c580c122820e6a8e0c54723814716296852b05e9470e222857ea2c71dbc8b15131a2620b042fe82bca383051c895874ca37f42746b380b685e7050407542f185e214bc179518fa31e1d228dec7270a0142d62c890b4a37715548c5c1330632462a8dcc199236f44ec1ce51b5892203528d9c29b06320b02885c4e7221546c601d80b69027232c409410b82e216440978555215243142d583a5031e042c0c651af822646b60bb818c90d7232c4358512a357139c08a854f0a0146a62c684d90aa2169a8d3c177071120c6419883090bb22a442e51a580ea05228d1c7270efd4686195815ca33f1e442d5519d8a86466e3128750a3330df41da515b82e2456a2cac53d097e16528cbc4eb0afd4656308865aa327427401151918ed61dfa8c7c50d0825463608d81dea317044c0b051898e6e1d828c1c4d70b4d191632291830ba9461e2878144a30b01d40a251838d0e1db43be5167904e20bc465887f0fc221f48b38198a30315f43bf4815917e20528bfc14722fb21e48bdc8bf0fb11cce39a87330ba945e63b7877ea2bf209c41788cb10fe1f8443e81990ac616628aec58702de165c43a88cb02460de48ae5157a2be1f823f4c7e922ae0e6a8bbc4e70a0145d61eb84fca2e73b3475382731d3145064179141033545c607e8146a2df139c27e516d90fe21f28b5c1150a010c6e18d8760a2d3048c8a5409387ee14c2048c0910012024a5c2c60b0bda2e128b3c5090b31459603a8410a2c70a6c1ad51618ab60582085c165013a0164085515f919621d28aec7e10331456e2c88381027606aa8a1c55b2285451e29d84e5228d44c60c891310579456643e915790fe20ba89fc58d037e44fa8aac5570c9e1d923cbc58d0aa61e5a8a9c6910f011d66089818c87770eec3ac83b4a2a304540c650b5870604ec85a479783821e5a088c5410b31042e088810b0045453e2c6913ea29b0fcc21d514b8b160db40b781988f2f1e5c2d5486590ca23244245149a19e42aa8a3c4f7228b051c43288c90fad44fe2a9913ea28704cc0b0471b85360bd238ac7150e3617528a0c87f0fd144fe3c485aaa27b21f443f88c2a2771f844658826889f0604227857ea203163488051398a9613fa89bc3d709fd44d61868547029144ce0509102a26301140ef46198c361864298512f8cee1ab245bc1d10c3622da896c5cf0b8601740fd512b91861f7643f87dca25317b432c51278bda1a52891c1d3224544960218022a247028412941e9859a18240f451218c2e1ab288fc0ab0afd447600480b6a237185c36686aca22f155c29851138ce2093a884c6df0bda18441118658a1bb184411187f49aef033c030853088031b5c2004d758f9e227c3f74d738e6e155c32a876283d3071c101827b03d135be0538250907721cc41d4d6b8f661faa6b3c46f0afd35361fa843a9a9311b42bf4d1f8c0a18ca12ac0a104a934361d0828c99f70fdc0114cf7877e13c41e94ced8a9614c25c2c6c70cb522de03481fc8ecf012c86e475f8ebe146c3b3488d916e22325c1c18102fe008a5c0c60b0cd61b1c3564b7f8b961ab23cec79d000d22ce30586cf0d591e863d08006805f00bc6a048b18cf215fa406c8af118e222a1f5c3c308ee0faa1eac3bf0bce13c41ea446b88d615fa3efc8c510191ede3db87de910f15e423e48238e22041c3d6c7ad11691fe63fc880c90430194298481f87860faa40cc839101f227c45947f9918a207a3fac06303f51ece46287f48f4b1e943fc47b18b721ec444347a98cda1e7e337857e8e1f19ac35645b58baa008c0fa85d500461cec21ec13d05f100be01785b71a62085c0e7843d03be0114676825d1aa910f66868cfb0bfa35d40178217220e17cc21b8821221235346b787470bae16ec2db8d310f66359c01b83bf039e07e40fd805100c633dc04d843d0b6a35841728d4901e21be4003870f0f3e1e7221ec2c71a1a33ec2fe8d75005e085c88385f3086e20848848d4d1ade1d1c2eb87b3087a358417287a88b6f085c0e785b703be16ec2de91128f67085c0e781cb039a34c46a485b703be16ec2de81f90536093a2dbc009001607ec2e182508b6b0d046aa443d805e085c0e7843d0016004c0ef85bb03f510f6686802f042e441c6b3843d1aea44246a681cf0b6a01140ef85f31ade1d1c2db8d548f53352437c82cf0e1e20343cfc8c5115916de67d84f10bce35341c9871311621e9441183648b6b00bc10b81cf0b6a0b1c6aa911b0bf2077c00481f68b6b34340178217220e359c21e85b51aaa447488d45b599f635d427880371a9203c4167880d0f3e1f2c083443d805e085c0e785fd03be002c0228ced1aaa09a412e8d711a620b463388250805f00bc6aa42cf81e20a4a017c02f1ac20b3c6ba82d1067e16d2168c02f0b6e34c41678d750f52347c8848d4d005e358416682cf1aea17f40e48d0d19f6073c00580a703be33dc100822d0562015c6b78d49087a03c416847a9839e093487382b10f4705dc1ad45b7a21235340178d611a3e0b341678d750bfa07246868cfb039e09bc1a0825d19da)) (q (ReplayFast.packedGroup 6 0x143c243527b86ee05bc9004489891207642878569032d49e61f984dea4ef187c36252758cd61a52939c05d047949c634884d508f215e43c1526fa2fe165a936c70709ed49ae02383e6a4d3048c061814524cf45ec91740cd819a4312932c09d016d498e2679226a4c3136492fc5510b5149761f780c3245e212c2095187882a104c278918685730ae40c6522b8a8a1c1c28183c9082a48ac208525b8af211fa92cc1f30e76187292bc0410119492e0bb876f2495495638f875ea4a701640465251824622f606188bca49f21743f3409380c2024a926d1eb0afd492e3c0877f0afe17d43378694a49311d405b52478a221d32922c69122a647d42bc847d08f2011c1f452438e720a7c3825241a13a02da91fc549237948f62a485a6a477112c3538494a4730d6c1ab87731add48de439888aa257487489591e2a46b00f404651f9807611ea432c41510ca13ca09bc13723f148ce059921ea463029c881522f8fca216c45e522da43a44ac858522b8a1e1d1c0a45229807602dc009808ca3c70c1c8f1522787e6125a912c54b2379488e0628e528ebb1d74910d1eb0efd487e224847aa43b04941838148a4370fbc243521980820f928c7c625231d485e223857e8c8b04f432252158aa61e4c2d352138aa61e242d35211903e17dc2fd8782a41f035c43a8598a41b42ac867d0cf09e5482e27a863710ee165a3dac7b51155482609a8022a40f147486252058aae1954853d0a7087147e614e80faa2cf17ec1f3515f888a12528aec569090d44f62cb90cf09ed444e2818407058943ee2f883e6887b07c421e50f5a27a166a86fc0d710ea166a86dc2af043a0bda86bc29b05e1429e29587629197119c2bf48c983ba076c40f48c787e610ca462c03d008213fa45fc05f0a61191609b80228c7318e432248bd8b1247e2457c66b21e9161e2c390a68f8b12b43e248a98b0e457a451c58722cd227e2c890de86b3074c1ac489b8a824572085c1bd021522562c790d69127011486d488583a2444a43fc1d322250c161858304859f0734167459d841a43ea08cc54f0231066e2c5819a83cf07240f3459b8b0e167214bc1cd052d0a560e682948533073414c4293839a0a4a0f5c1c903d507be0e481ee87a30efc1e843d3877e0f4a243c589090d13de27284f689e71394279448b8b0e166a0cbc58b032d06762c5819c8913162424541d98b1212220e3c1c703b120fe43f883e8f43231c3d04883918e22ba41bc8c7106d1f3646387cc8fdb231c3f64873918e2252429c8a910a51f1e45487c68a2722fc289484f917e22f22b5c8c90ad52096464884e90072324401481d91962072403c8cb100d1ebe41287ae90e32094451486f904a224a41ec8251079210e43988428f8321cc3e047bd90e61ef240dc89f10351f3e44f87ce8b7323142dc43f1918a0fc23cec8c50f3921b6462889a8b73220c2dc4845910a16e22b5c8710ad5144e4368512907f21bc28943f1907e0fc2421c84307e1210642083f08f5f21141f840078f5e001a3d3c7a7000d480e30281ed839207b22cac5870b29480609581998b1606622cbc5870b2d45d62a59174a3ff05c40d8812f035542c639890b0a14b162c85251bb837e46ea8a1c327228544e62739138a33f16348cf43d5806e0f526b7c1d31add35ce1928d728feb07443fa513383a644ca862c5912189439e0e990e6a19b163c86646b383a61aca1f1c3c307c50fa61e183e88e0b13ac38240fb89da03ea0efc1cf03bd07f60e881fc83ff07440ff424d83a609322d6c58d0b5916ae2c685aa8b5316342d445a78b1a169a0fdc1d103f507e60e881f883ef07440fb450389ce140a27fc4e709fd11461e3845087cb0f0c1f243e787860f9a24bc58f092d093e0e9824e84a7074c129425183a6094224cc58f093112562c784948937163c24d449d8b1e127268cc02f1a310a9e0ea82a6a153164485441a98b2206a20d5c591035506b62c881ac90fb154443e515b8366456a12ac1d304a943760e890dca20b074c88250b98b2242e28fec0af01d906be2c881ae8a031534273811f0a0147ee1fa8530a3f3065c2b48486a13f15042c3814922fa427a8fbc7870e3e1d743bf91f523d51c8e01d808a89fb139c39184fca37b139c08f91bca3eb1a343928784a3e7163c1f98530a39701b41e48434a30713c4641487d8b1a134c2d4485590fe21523ecc58d2305078e2f9865a8223078c7c540798b0e044443e887910fe22fc46187d90a8e0c3c03c862b239516662c38598a3e305248958750a3df11148f6c4c908f143be2c5812303310e5e87783968fc314243f051eb8eda1dac2ea51e98afa1e0a425c8bf1095479e34691e6a397472c0a451e78d0e17528f2c58d0f1a16aa18dc7370e3e0c6a3e2c0770f89478e3988750a3bb153c8ee484790b2211a27ac4e509e9473e8e7839ea373162c8dc47e18b160e74413882b119622fc3f088bd0332472e28887508f8b472c075884b117e1f12452c6c5117a22fc45251cd8a9a47328f0c1cf057d477e3b2860f0a61463615f918d05811eae00388730f554776393916aa207074c88151db8246051a8ecc181089215fa426c073029120ce42687da8f9320cc3e451d7a2f61f1242cc8cb10b147563b782d18e3e1dfa0a5c1d305a1050e0a585090285474e3c691a8a3a3204c41351cf828e45ec41551cd89ce) (ReplayFast.packedGroup 6 0xd141648294a80b16441c554038b220dcc1b589f2a80301540f653ff8ade16343cd871f0f054ff62c786b0a7f70c5c1c653f98c0618c29fbc05704fa4fba9fac0d517794fb62c893ed07194fce1bb8a72a7e3163c36686b0a7df18240f553ed94560e2a535c58f0b22278451ec0c31515274e2c7859113a6030c5354a3b948228f42518a3aa7d7027406853e9865e07129f3c31505f11ace05386b2a7cb12c42628a4ca7c715c40c853e185760642515c5710ade28aa9efc36706b94b9629a92e494570a6c1af49c98b1e16444e480c314554f762c7859101a94f6e31893d990de1ffa9ebc05901a14f5630b87f4a7a715542d553d186f205bc9e453cf8f1e4eea9e6c6711add4f2e0de8192a793030c25890df0335076634c84af03b1070e2aa81c302c145be2a6871d22dd4f1e35483f909294f1621485f100820fa2853c557214d4f0e0df9260a563129c95853c18a7a166a9dfc5050a1e165c8ab8198a77b374c7998267200d4eee33893b98bf21a529dbc6270c4a29029dac11509fd4de629f93790b354ece453887aa6f34de443d53b18bee17ec3c253afa01a3cfc1318de09e7b3cf41318ddea75b401479c82571f494eae8028ddb04c63ce29d4d3a91e5e37341318fcaa7534e5c12e82571b714e5e9cb8f52a71f4e3c7a482591bdd4e3e12e82571b653cae7e18dc704c63c9a6e5c2c501ee0a9a6e2cdcb1e56371412d8db09e5709849c74dcb9be63d3412c8fc69b6f36dc12e82631e5536de6e582571b6d4e9e130905ca74b17e43c253a3840e3cca9d0c6c722514e7e0ee8725057d4e7623a84de9e6b3e7c79a82571ffd24fe79a901304ca3ffa498c5f903bd248649f8921095624c289ec53522794e6e1418329076d4e663e48880a61b14d498653979bea4e5612c8fcaa727070c8cf53919b2e095c6c9538f84ce3c829c6c14101d93ee62788fb8a717092475e538981064e1e03e8022a70b15242d549ad897613144d6523982fa48e29c1c1b326c54e062af8596a62b194c98a537f8b06165a9bec5830972165a9bdc541098201d42cd917d24394c6e43a90a2a337012402684fea1eb14fc25f90f5233544de2a59175226e1c1c07e931a85af07240e682d6a6f3229c36052ffa5fe21da9bbc54b26294dd61ab835b030209429b9c7cf020d15963f3885d0fca162c2b248338a8e189403a8149106610522b2c0c307de144c2b28486a6e3151c0a3512b8a8e44aa9b7c177031d4c6e398931aa47348e40d6536d8ca610ea9b5c54b226d4da63378450a6cf152c21d53658086011c27f536382e2063a9b0c09d01a54d7e0e3863110de1fca9aec6530de54d6e2bc8478a5c714742968438a4034b8c90053598f1e454a9abc1b326a949be2c0853524dd4d560b8818ca6a71ef444853518922137a937c4bb24dd4d3e22081d8a69b1dbc1ad5209827248229a5cb4f0d322a429a4c3cb1e054d1e2e58694a4d30fbc9345345849a4d0e9a193451f3a098c6e0534584ae09646e953439e6636b412e8f1ca683095c12d9006a67f402c6ef825d1f554cf6560933b14e20ddc4ef533b86f60dd44f953398a7e4ce2934c07524d14ce629c854713694cde2c284f6a66b183c3068530a667160427b5331937215045ad52ff904a11822f7c5ef25fd4cbe34880b6a2ff45fc850532d824a051a995c3cb09e94ca63988980a64f1cc455e53258a8e213c8bd87510a22051a991c35b21ce0d5a990c00b04a14c7e3b7878102960d7a98ec4d10b594b3605092cca63704948e0531989ae16b298bc5510b554c561f984cf08754c4e262848aa6230224191813321a104761ef811d22714c3e28c85a6a5df4bbc21951558d2242fa190c3210e6e4552986d15725c94c2e3488478a613155c3278432a60f002c046518986424622982c83d000d4c0e0538022a6030df41db52ff8bda1e1297ec5b910694bee37285a6a5f31e3c38f83b725e34bc43c252f785461752426c30f10994bd60508250a5e7017439152f18dbe1d7a977c041103d4bb61e3857ea5d70c7414183b6a5d30f2423d51558f2a4552973c47503214b962c08596a5c7455c85552e18c8247aa96fc0ed015e0644168c57d05a14b763c591d4a25701d4312912aa5b70b04162829d03b64adc01152d986f64b5e060819ca5ab15fc1ae92d38cf602b412852d19e3a0ecc797471b8a3a146c1be871aa59f0de40cd516382fa458a966c5bd04a14b2e0438022a593077411e52c782ee458a326c6430c9a1752962c17706fa458a961c7af000d4b06156835aa57f01cc187909ea57b16dc1ab52bb908a20ec1e852b980164ada95ac073256a0c3c46187dd02914ade059910ca56b0c3c3138752a56702bc0c840e581ca065c057816903214ac606180e4a55f030c0cb52ad90f245ec43a8813024a051c0a480fd00da0b04121829103c20b5a955c1df001207ea954c83d0fe54a9e80d84f11ce54a96328875ea54717dc1f3521b8186486a41fc83f118549f693e8196a54317ec1f1529f865e057294ec84f0e994a6e9358190a53314ac21d529787e612523bed0b723d61df294ac04707c94a4e2978160a52315ec23e528f808e4a362fd83e88673156c32883390ec94a2e1f485f708f94a263a38ee0a50f47a40c65285a1a6063245ec3ef117942fe26590be854b0a9438252838c961752940c70722f149fe2ff881ea4fb))) (q (q (ReplayFast.packedGroup 6 0x94400f82a303a614942938287171617e411685d50b6e18725d1cb7d056251425ccd403049e2e6464c867104d232ca5cbc1d30b1a14a42c88517283a0714a0d828501420cbc0b1824d04a200ec03e8be322612e36126824f00162faa4e4c59113920e9c1c59425171a505c9fd8284971b27241d394250b220e2c2db8bcb28360af24e4cb8d139216dc338825101422e2a5c6c9c90b6e2f7a4e4c9c9180d2df66108b97171a09945d149c9939216441d4838b284a0a1ca0b86e316fa0adc5ef49c9939208a4a1e946c939316444e4943d071a0c5ca1f49c993920ea4a11856f0142052c3c049c9843e509415f89c9171602840a58a3b99ae32bc1328c28939332c43718bde8fa316441c89455139228ec62287d117fe30545e9838d27da0a6ca1f81f10142094415e85cd0086043c0114bd397a62fba60acbff14761f446038be7072208b460a8bbd28a130565ff8a3b0fa22f9c10b89c907220ac4a0b4bff87221f441428be697bf2fbc5ff826517bd1f464e48c4514760e442c887d119a6315ca2b8c1498af318462b85cd139215c42b78c7304a20d7a639ca3b0fa2334c4e483910b22515a630ca3b0fa2334ca2a839101424fb262bc9c9188a28ec1c8941b17c63182622c5710ade30be0ea81d306bd3096076939927813076050814a8fa3272451d839128aa506c28b85290b1a16440e281630fa208ac15e829b03aa2f8c2b8856f071a0d7405082510b9a318260bcc17188a096c6534c1784ae099462b459d83921672411c6f910452f8e2b88529054203ea51dc9c914760cbc18b83910ae215bc2c68591071a0d6c15581c503192df62b786e30f0528ee3e88a3b066630bc4e4839117960aac1c8858d0b2207142b8818c947730bc5be8a3b13920e445e582ad05360cec5f1815717cd2f8e2b794490c221dfc2b7944b0f052f2e2b8856f0b2251ac1ad4b7d939251542b8856f008a0aa40ef92cd06bd28ee61789c928aa0e44292858d0a2e321c3cd8a3b0d6e002401293650076011c0218be30db61dec370843b05860a6c0fe8601179632fc0e387f310de31dc63d86310816100c5be4bcb984a30745e58c17183613c42018a3e985f2724a2a83910a4a149c2c68c2f001e0044022804318e6321c3cd8be30d0e1b2436d877b0d1a187497b82c297c72f8c6354c2f985e31ce199839128662f9a454c8a9073930be6178a3b139251542b8856f0efe0ab41af80a1263d28eea2a83910b1a1e6c2c785250b1a145c6358be30db61b84346942b0d2231ec8de83eb18e610cc2018a3a985f0e442c68c870f3631ac6ba8be30db630ba6bac2a9056a0adc6ba49c9872216441c589c8a7ff074c12991318b9a008a6bac56f0f060b0c34681de99631dec9ff4c61a8aa0e442c685290b22145ca0d81c502c600ec9c34c158ae2506c8984bbd8a4e163428b86e30ef65172543ccaf18c2097c66b49c9977a27241009455150e32c465982551892095c60a8931808a24c2658c25f04ca312460a8c978142094c0228beb8b7a077a5f1c56f18fe1e0c1328be2977b27241c8858d0b223264a0f8c6b177a0c640e28bee977b08041c885270a52325c64882f5051e1ba43718ca328a208441588c1293930e444e49403193127264e48bbd17a72fac5f94bbd93920e445de8bf293930e442c6859113922ef464c93e906c628c25ded41f062e504a4e4c3910a4e163429485910a2e334c0e2941b027e058c9ee89c9283e504c11082f89393334c293852919322ef44e4822104720be4658822b17a6305416282bd006a1bfc15385df01de071c6ba810293930d8c4e44cd3a84e31ba65fc5d70bd617a42f28cbf19a6011c1f5547581420932a39c5f328e301140ef546d8b2216dca36546fa7ba2eb2a36d43f07192e2e5c58bdf04c62fbaa35c2db071951a630881f8a8cf1be414c54659726303c1318c6aa7f716449fd546384c630a2a30c6110bda5052a2fc16f21dd516e2f9945aa8bb1d8c3cd5455a8aa508aa2dc23328b300fc0ef5445844e5112610cc2104ce098c653545785360e32a2ac391283932de3e687ba992f325c65b54538b861a52610cc1304d23082a28c56f0f05513e11c86eb051d513636f828e992f325c1c98caea8971b6c8945449981e2ddc1098c7aa88f030c5d6541f8b22507ca23940f13f5511ea0f8aa8a88b1844a21c05d03f9510602e808aa87f149c29482f905ee50949f651f1824647c2a01c591150e500ca06d40d14f550b630b81f897c70adc6074bc3995e0ecc5f74bb9874e2f8a5b6c20117722ebc108820f178650b45b6543d8752301aa1dc2a906b54f9e293852927cd50de03181f6a8072b2c543d403286d27762c7859113ba030c5435439818629daa1bca730b220db44f053f38b2227849f98a64a86b121485d54338b1a16440e2543180ba07eaa17c05d03ed50b602e861103f530be6078c7b040e30baa15cc770dc2321aa14ca2328520de451854298b2227425e3cbc7176609fc62d4bc784ee09d45e34d6b9ad64fdaa13cc6b0726319aa12c59106960e2a5f5c39317d5508e2b8818ea8431be4386541f8b22500c4f0837114c950762b88191283716342c8941982260712a0bc5710ade149c294859106b60bdc1c6541583f600642ea5413946228e42c8836d13a1504602a93eea81f0ddc565540d86f227eaa05c22100ba502630b81faa80f) (ReplayFast.packedGroup 6 0x4e7694a939d07c9506e1b8836d153d4aae95589f2a82f1e0c9dd82bea82b030425e8373073a20b4a09c7c7280b02c407447b58e8e0e72360c699269e1ed43605403899a15442c690c7252e15cc2268093019d4d3e34c934ea197154486584cd07e64c349fdc0090016033a9fac551099a45329f9c0c106e646dc0ce47e182de0db43f093e6a7e311040618197249e121a452c8a50ea1475e51880b100e621348eb80eca7bb4f7476051d1873a474416a53ed86c60e629f4c0db032d4f9e0b7836d23714f8e761900d0b4a400a9eecff50b4a3ff29e9c36d0246517c85e913499a3152466850c38a8e0c343a848558d06430c863843f0d2e118442a938ea3e3151c8f84d7582de0db41b18d74915712f4058868308c61b1442ac85511554ed679d93411f4d4e863988aa8a5f3044c97c539d8236064a717ce471c42095c7175393878a13a4298538f8d061b02894d1290bda514a8b5cbef0a9e459c8b542a185424e3a6efcddf09e2362a9c7c12d01f54a4e28a852302c1422628d92928c570f2c3159088a6eb07540e882f6a67715f40c75331a002402c2788e6ca08b39e482c84f120e139d68258e7509e2411298fc3f700d54aae1b692aaa61b10ec21a85f1103d4c2e02c803b011d4c260898bef0a9e45ac2fd83e726ca064a3a9c17502260cbc8d8815c8e9705cc0ea82a70ba2434a283c74b0a0e1d4a46ec2c5057a1bfc15348db91b6237401152ff826201fc0af52f981124a7a892c18d021e44940c752f7823e063296cc551099a16a2966c5490273047c8bb40f3827203cc01152ab86d227aa941c1d1282921362a3884ca45b151c916514186e6450289ec5812279487699c9330a4170cb497c51fd82564b628f1c54723c547b62a3921c8f5f0f043d743f187820fc2420c3c11081210e1e0884289f717ec27d518d84424bca8b1c60b274144c6053824c8e370c5438d43838706458a896c5350b02482a27fc54909fd3cae0df93d289fb15549c9431f8a9613f20e1c31f0266070a6bac7e9033533b60b881b1031916562ca84bf19af21ec45386c499a7139c67648538976118c42992e4981705f42c88c0a99a3047c27f4cbf8f1632d638f8784996702bc0c94cb187860f1c8f64ca9823e1c9c9434ca38b1e304a64cc11303253246356849c98ff08ac0ef4c738efe31862be818c98b70ef437285ac98af15f43c04c53928e312634c88f2988b0f0c1e28559087131069c78f2a986f01cc84f4c2385060ef2610c1d71b8a09946db434f869e15fa60bc76f0f0130562ac83c3078a194c8594c13878e13a4607c17718171dbc2bf4bff89962fce1e183c726152fbe2a793b497c705c42bf4bd38b06128c22092ff25c9214e429887a97970f0c1e29308978f08b48c64bc3845a51ca5ddc55b09d20f1439b81330a612ee6097833722c12ece9868198975f30741af4ba5925e24941e5893c97470c349b84b9fa1c20d6a463c4cf118d2db68fe910c89f713ec1f446418c824a0a339c60b0ce61752293c2870a4d2dae6358c0f04ae30ea535c009002602da515cc6b181e099463f43eb808e17dc1f542f5850e0bd4293d46518d6303c12b82651876307463f42f58b1a16445358b6d27d215c42b78591173e0bd4515838d06b90bd65358b6d05ea0a1ca028b6b0a4e163429485910a2e0be410d8ba2973f2e7c17a947527c52e8e0b181c4973f29ac5b682f527c6076c0e78be301422e7c01185cd04a12e7e2c685290b22145c0e28b7380fa058a17ac2af05ea0aec5b9887f28a12dce293856f055e0aec3828a6b03ba073c2b8859106b65144338814b003e1754a0b81f307192db61438be685eb0a1c2b8856f06be4fb4293852905ea2daea0f8c6e94d729ac0ef85f90bfa5142535c04500924f8a4e9cc4f04ae327a4e4c58f0b1a4e72143c58f0ae215bc14389c906ce0d74a018a8727ce4f744e98283042e1ac45e38b6b14d62eec12b8bae96d7163c3588bc714d62eca4e9c9c90ae215bc143836706ba500c543831527ce4f740e885270a520bd414f942916d62db44e98c411816083c60b821116e6314c896946093a715c42b7836706ba50a413a8b9f00ba07ec3088ba30682274a5d1cc91194608446094b9f973e095c5bd820f19212e7e6098b99868229ca5b5c9c90ae215bc143836706ba50a4a018a87062a4f9c293852905ea2e2c1588b6b03be2e562fc878296d7011401f8b99173e2dac10a8c9104ba2e525b5cb6b04ba2dea5cfcb9f04ba328a5cccb7318a608546204a878b224fcc5cc933b06f22a7a4e4c9c9050e2a1c9f683a728dd2a1e2c7859127e927261438a6b13922e8c13c8c4917724fb24e4ca6b13920a1c9f88a869747316c654827104ba095c12f8c37174a308c6688217126127261438ba3189227242c78bad8dae1ac25d1c28707524fb25c5c611042e17cc95549c984f232d2143c28717462f0c4e493f10ce2093c2b7937505460944005801f175a02845e583b317152f2ea318ba8975b17e45e5822d03bd2e8e2b7878113920a1c1d98571031a15bc0c780a1049a0d6c1578bde973316449f98b97a67627aa143c9c9172e0a1c89993dd0fa22fcc6018bad04fe29ea143cb97139215c42b78b9906b60a8c5d1867104a2007c9f882870dbe2e2c5e5c67103a6149429385b70bf218742ea4287972e27242b7857117320d6c5d193f10ce2)) (q (ReplayFast.packedGroup 6 0x28b644d853f0b06424a44dc53f0b0603f485088770c6e226c962811f157249b4a3d489ba14221d406b853f01fa21e48bd91db02460bec44d948528fd226e850887922f612ec44d4941937e45fc03c894102ee048c2a380fd023e4b1455a947b0ede161438382b309ee0d6c4318a6106ce035c96b494da8fa47024a0c0fd023e2ba445c878f23ea048c2a38abd128625045ae8a2d062a517c2c287e30fca18dc8bd84f7109a05143838a5300da1dfc141865323d607cc12148b9929a2ba203cc0791172285a504c37513b522e6504807922fe508c4df947b0e0e22e2a24d10b289122e68588a95117251b606b91fca84726fca118ae8a87f0c1c398884f102a42c416a870705220b02a11c2c70f1e0e3c1bb83070256410c194927b14a61f948bd884ca55b0fec24e4a0980f2285c03c8a09137d475e25b83ef27e1411e0608a94945b0c542298b2f0f1e47d4a11807516ba0f8c1e58d6d01220a0c80d4a0980f245fc55e831508a6411c5048ae9145a2a543c783791dca0e9c8214a2d8f1e3ff2504c30f141228b41418a52945b114c823878f29022a52504c453208e048c516878f05064bac1b38a6d016203040ce8e730fce05043e380e293cf3eb480682571e7d25361bc8a9480f301e48bf89e71412256c8508879109e42c438391e30c3e45ec18387310a7e47b44a6937b00e6272a504d1d7214221e442790b110ea035c93d947d26f62b4a4f3c07922fe279c4ad8125060e14fc2c1943f23c642c430f870722161e3c3bf87850afa19fc0c880af07d6166443b8879104a45ec8f6937100da10dc24f84cf08c611842788441141149ce1248fac93cf279c8ebc53f0b0612ec2cb887501ae427a4b5c53f0b06166443a80d723fa49ec4b5509fa3fa25d24f3d0a110f2213c8f190b10a7e1cc4183861f0e0e253443c917b23da21d406b927b28f601cc518494d85060ca49564853a4e6091203cd17f10a6475c03c894d08a60c544e3c727222501e68bf91d7213e214c229946d0b06114c4f38079138e0ca4a11520f8f1e468a8ebd17f10a6427ca4191d6a127483c84954898b2e521e43a80d72125520e229946d862a508a888c51b22214f3e3938502a4e749cc04651d78a7e160c25d859711021f2443a80d7155a2604091807501ca0304532509fa44a214a849c98f284a0de44ba413782e604da44dc28323ad214e44d8a1310a6226c500909312b5226e429889b0b06114c55c9047165212d4a36489b90a6520c29f85830b3221d443c80d722f6427c25d93cf0246213444d948586ce4af6a2f92bc91371e3c9758a311136288aa41c453208e427e5568981212701d484f485390a6424c25d831508a6411ca41853f0b06165c44087c9032602bc4ad80ed0f1e01cc1de828313a1520e29f85830b2e21d406b948302de52141b390ef284952163c783b8a90721e48bd887501ae263c091884d14620a0c1da8367257951b64dd8ae511362a42849c4bb2125411e18a837d208d424e849948328da256aa41c37d07560e9c4f989e1290302c41248fad28ea3782a36c5830a7e166444087c928d951fe3c783b6a8db02c43c792eb13a201cc0765093a1264f3aa12c98f284a25d29e7c5830a7e166444087c912ea02c4994c0c101d1424e2c1853f0b3221e48bd831508a6424c1d38283208e475e091858323ae226c4268a22a57b06740608a72a127424c3c79024a127048c2c1853f0b3221d406b8315099e1e3c95e83b706ce517c0ce80c315bd411e0bb829b06ae0af40c89045814251b24f5d0611fba097c849485390a612ec28685110b0614fc2cc887922f621d442c80d7265227ac426878f24a228a455983290ca6133c82387452121214e25d88531571278e058846090a74f3c4c0878f0b0614fc2cc887922f6213ca3f836729021d34383877f0f0a15f433f80b10322214c12a83eb09e239ac82291db0682278aa40c2fb061e0edc1418a28a8ff2a7c2cc887501ae517c4f553cf8b0614fc2cc8879109e4f3ca3e874ca79f4f3ca3ec70728f71e3c8bc5479856240d29e7c9810b0614fc2cc913d11021f240a080b101d945fe9e7917f28ef06c4a37c1710eb1427e29f8583096a165c43c917b1096433c1e5918708221d1c287909ea2ff4f3c8bf8b14a8db011405b517fa2fe2d92a35c11f26ad49be93290c4a2ff49bc9ab946b01fa14fc08f89b7060e04948bf546ba2b6047c55b526fa6ae518c07e89c3060e04949375463a2b62afa079c171215206b404e80f2a4f310e493c843696db12ec5b653cfa79e2c52a30d22507d610daa1fc8c322da50fa8d0c1bd02264682a2ec55900760ed417c822100ba023a867c4b50796433c2cb5455893212741f984e2a8a301d49155113a22645da95ec31506fa0a6c1db82f1257a0af2889c54b2225512e02e81fea893101c28153cfa8524f3aa1fc4bb26fd50f60ba818ea867073c15e5429837a114c089875906564f2c0ae8175236150960b79426a79f286c4e194290246114ca1281770ede2d9455f90a1060e21e4427917b2162478c8f693710e0e187c03680fd22f21e0c8d683ab07620ecc1ae884d279e091452a5429a58a270c5b290a110ea035ca14542b824603f40a080e4a8532baca2f8379152d0d261248348a84f03040cd542596ca428443a80d715d649ec55f5423823e1c9c889541f91362a5aa0ec7070f05) (q (ReplayFast.packedGroup 6 0x151c31283cb0f6e050420a886510921c1c41290c10cfe117a434c123162220cc57b48578ede05dc14d8bae88c7114c42a817729560654231830f060e215c07e8b1115ee1ede2c281230a8e1eda42bc76f05f6114c0bb819110ae1e34434814117b252ba434c4530ede1e349148b89295d215e51a8aa505360af41af81db21251ede99588690f6e4612231c85508a605dca558123228a03f40c880af16222bdc2c28547079652c438390c10cfe12dc03a846310ae0522a58c54709e621a43db91a4a28b215422981772956048c5888585228a2bcca589146a28b16140918547228a4caaa58c78d250152ae08f94aaa95f05dc2c694ada94e515aa55c19109ff15249b284fe90ab2154a55830d02464fcc53954ab90aa4fb618693eca9534fcc54b52ef80ea2a028e5c4cd07e6154497793f490ab21545654f03832e030453348c38bee17b421947dd8a8e1d3445d88c30c6e1f7427991cb029120ce25e883290ab48fc0918f03295605bc42a8b0b0186065c3f3885d29512156588858502de2152a55cb1115ee16141e588ab8c4a22aa419c3cb10653c0e78191d7a3a62c52781c16f0246114c58a878d23e22c4457b91d7079612dc78185a12109475e8e9878d15ee169c8eb84d1161552a62528a7aa94b0c3409194a48fb7213431387daa94b1cc41b88299292720ac1ce511986e629ca42bc7b710ad43f625e80b10d06118242ac4bd0162215405c819721fa03a22b5c5a50875142e2c584410186129c9f881970a1615ac3f147a78f4e1f3c08149bf8e620c043a648158c4e1f8216ad119137d0a66186884f22f620548f190b1174644d416a82d90df203c414c5119a9361f4418681f9032a114c88c81770ede07148d6936f02364904849949317d1446618693ed15d10a6614c91190b391ca608f8728a9470c3409193f2a8af0d7ca2b835ca93707e458947298e5245daa4ac37306e22982a1ec3fd0c394d3e1b98a94894b1294063934ea8534c943f2538b82ea15fa433c85d10cd2b162be819094f329e41b9836d14d929e6562837914f14d2630b8242a4ff18640fe51998b8e174439e93928caf17042e3865699234cd432b4a8f8b8e0f142e683c7192107e6a1481f894ff127436a8496936f02741d249a38456508a315c13305f10e9602c80ce83f307e431583a4931701dc4b1462b8c5607048cf85510f2214542c6845323e21adc92591991d7a262c9a48ad304922a024c5cae504922a424b9c04d24fd18ae0e0858d08a6525453f919f0f2214542a891f10c5626dc4d183cb249625cc8cc949b131518ae22987910382467c2a891f10b5a0a0c375862a94ff52540e0858d233e1e4428a855114fe0244a1e4a7f88a647c4141924b23322a3c568938b14fd2a3e7818ebd07962b841248a8ea93709247eb5495838252548cf87911dba1544194845323e202444b4947f134e01dc6b6549583823b74194919f0f2215440488329287b50f40398d10a87b2914a09c0751a214b060488d10a3e34ec41f14edd83821e441de43a59dba26fa1d1c1770ede0e941d883a3258245e276ecedd06520e440ca807914a6189c17d8073062a4c9c8f843a582ee46b49b782ab074945c634186c49dbb3b744df504385660d7a7f8c04321253b761c8819500f23b741839413258a2af276ec12303f24ce476e8a95258a2af4a4d837b0fca45ec8b8943e9dbb3fc476e83b3074e410a76ecff1292a3b728ccd475287a0d627f8c9bf29465294a518ff12331529e969857e9fe32af454a837b1ffa0eac7f854a3a58a528a8ccd4a323323b04a52c3071579528e1c8819500f2504e25e8ae91172504c54a54a1885e197aa09d45f0182504c3f3511385761e0a6e5cdcb057d32a604e80ce83f332a40fc870708a6444c3c283b12135444e65481f90e0e114c88983b10efe15f408f929b8a06442c4b5929a995332a40fc870708a6047c281910b032625ac93551c190a60204122511388a607e4383909b823e444a0fcd1c1213507de0fb81f900ce186227fc54922ee459c27f549f823e064a8e0c11f2381426e08f909a874b1dbc1af835b183a0e943c053478b7e4d1aa4dca9523fa2af222fc45f0abe118a84dd49b21361c9c65483b10f094ede57483771579426ea4d8391032a01e435b84530e7e25ac1948727244a140c9db865f24d6426c1d88192a93b1a0c8248ee107663fe2a4dc453138d410e45c9042a93318948484edd91723b72a4bc51b0a3a0bdaa4ac3a91dc943ee21090fa8fb71b1445387daa9270aac1af549184ae3adaa47c83b0fe2071aa46c67104a528fe03a8073147d18ae4dd89690c56269aa45c3f7010210e2a41c0c3090d520602c808aa8ff26ec1e589a69cb7396c770547d8e6228a2a25c731157d396e72d81411a1d508e2fe9470a6ff08f4a258244a6e300ec84952d78bf6011c40f526d82464aba8e0c5490382114c0c9818d26ca05d405b517d85d20b9c29850bd856e5122516c5170afd25ae2fa85f70a052536849835e92830fdc21d489b8a964c5203cc07901fa45fc44d8941129a25ac08f89bb097651ec383913c92d701e444d894101fa25344b544a389464dfa4a6c12b21420c1c8be9370928326fc8bf8079113604ac39880fd060e253444d807901fa0c1c0958ae924f642f49b8489b80f245fc4a0889b130245fc03c8941258a28b2849c0a1016d) (ReplayFast.packedGroup 6 0x2a3608993ca85430164011417f82fe0a8253cd28b08f528d6041811702b9231602280a117d6094245dc4c101d922ae30c81fa914b427422847e980c6033a027c3df118a4d948cd804e83331fa40cc48638fbe0b3a42ac3d717dd1d4e28f857e8a8713049e042b98a12491a125c30b073907e61b3839c823b092c8ee811d0ea607e4588411d8496150c2aa81bf0b52114c089885517de45dc984811d0846057415c8175016e064a42ac24b0a8606fc8dd81130ea606340b48ab906022ae440ac12b06e246e23a9c1f9102a150c12591bb037e46bc42a8f2b0aaa16a43c6845309de1cfc9ce8113031a064c3a98661032a0e245548af7162a2b2c1bb83cb0c4a41d242ac1f9102a150c12591bb037e46bc0898555032a498497c92d925fe06340ba80d1032a0e245548acb16160ddc061828f1c69205642a8543049646ec0fc8195037e46bc1c4811309de114ca0d881505f60c2c180815d155a28a404183cb07ca3bda40ac543049646ec0df91af2836044c79584530f1a06340c981690ea6205242ac24b0a8606fc97c91bb10aa0c2c1808a2890ab150c12591bb037e46bca0d8113031a05a497c9261102b215440a812b237120565148815153d215655f885515d51f861e585390b0a13ca2a1d49b11562ba42a18abd060221522a1c7e10496114c0998543063222922a1c7e1165e22ac57481f914f2526c125845316ba16141e585430e0e044c18c82c5080e218c185874714a60d8c829822d2001218e1b190368a8705bc2a184f310c6035c823819a91670f2c55a48a5822a2292455d49b175e526c1258453151a22ac17d830b14a6044c14d88b3057922ae3f08b2f2936092c22988bb11562d7245dc5430b0a0f2c279863711761d342888a349167076c459494d9bc2351c06d8e3e916705dc3b7894d05a91f86a4d88b30fc233ec5748abd10ab04ac9f347e18496156455287071166526c5748113063221841628a53061621543f080c30c3e189c8838b53118e2d92552d49b0496432c67d8aa50a723902090c12121a943c60449314a19707e44598a792936092c5748e41022614e44308a5306164f9c2888848975f2af4180812b14692a363838987822646ca459c24b03f2114c39f89870e0e22ca51cc73b23f5261ea4d824b08a628e42848539130e2ebc5464e41a3ba2d72546d3f323ba2a3251cd49b14722a9467dc3011579261e3b781770226261a5d7c30123ba2ad2552d495264e212251cc24b02261dbc0bb824b08a6261e4c382d4946b4fcc54a498782660c6414d90d506be021484948b382260b5417a91dd0ede15648bc90c10f361b6c1f586e1086e10cc042851f248122ae2a7811522d64d9416a48a58a9e45ac462816287c717dc1f1486782660c8c0b14865a2660d72430c13301120c8c86a42d582ee0642125c1f904960b52405c0c114691f7639287170ba9092e91f88a505e61f74433886511660bec180830b04951296383867f2181092e0ca845311ae23544c789c3134e26044b481770ede12f4963829b06ce0d7c4ba8247282e030438b824b1366129434c886110160a02125c76f10d21334865864d0472020412580cf1c71219617987dd10c9219e432886706160db419e89c3134e25a425e819508a650944ba87e7018221743e384a501d626cc03690ca90cf2154060897490cb474c4d347dda47e0bcc4558a39096e150c91f82f3032a1e3443284d1131e45e438387dc90cb1e34664886510cd1f761ff89bb0b0a1f72433c3ff08a6219c4c34a39a47e0bcc51c88aa94eb150c2c283cb09e61d1c20748ab87fe26eca3f89c30b0a22aa51cc8a506da0cf41ff923f05e60654229878d23e228e41c5907694730ffca3f4a35818625ba459c9c3282a25d2452c2f3133921a61f984cd0aa2472c21985fb11861e0a433c3cb210a4a540588dfe90cb1dbca57485582de0db48db819a90a3154426685a68a0f189c2834849a1e21d3233dc67b08a120fe05f879c90670c0409593f28fbb26ec4d9947f082a219c27947db818603a220ac4b70882486a179c2f3061a215419e8123082a1dbc8e987dd27e612f4a52883f0e0e1e0c33f87db106520fe19e830d02464fcca5284bd23a6151c95a883394ca0c34511831705164f723f1c55107e6133421a47dd882a474c179830d024652a2360c3c519f51056179830d10aa05dc0918453082a4fcca558a8110662a4220ac85505e60c3409193f3032a114c0bb94ab0ede52bc54b8a8115221e341e591f119810bce42a8849082a219418382fb0d6e05dc091854708a62c4455484bd05361dbc963835f06ce29eca0b80c10e0e06743f187e70c6e1f1c1799336882b2194424841510aa1f7438390c10cfe20fc58580c314f612f4360483f8fba1c1c860867f097a15442a3845307e6133446191cb0c3e20fc9d088a4907f05dc09192c710ae0d9c53d8191018203f4a14819c8fbb2c443b784bd0b0a15440bb81230a8e065422992b5228e28e407e818d032202bc3ee8b0b0882030c41f85a50f021a0c42b846127424a74428483f8246162c0ca883f27420c5c06a8e408fbb1dbc2a8817707e613343ee85a70e564e8414d831728060d7c9cf86771166472a432d225082920fe27285470fba1d341f6883e9093475c20a47b7a3fa29ea231d1fd14e91056229885502ee52ac2318869162202c425e8af70b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x18843a0856908861a9295aca85248e2b5a825ca31248e288a633d24714c929769238a808c470d9c52f406f80de13140de83e18a7e521c2cd406f8a7e048c03784c521464ad443a887710f2220443d80d70c6e213c425917b0f92229c858918f07c2412c89692b7155a48947f9862309ca160489e84f30202319a311d0a310ea21e442790b1225a0d9c29f884b098a463c43d88a711021f248bd88770c6e035c7f984e50b0244f427981010792297431152b785f60ca4a3e874ca25b035ca2f8a9e8c4740cc31183b11ff703b40a08ffaa09703f408f913d1fe50f8629f806f214621e442584c5109e463c43d88a711021f248bd88770c6e21d406b831507c21c9c38584e50b0244f4279810101fa0f2452f836714ba319e1d98623256e2e62311c3c901ae048c229858b015e06440b48071032e19fc06180bf01b61b140a486210c461d141e8886b106e21025ccc0e901da03040a0903f17323efa52eca5d076d297e06b81232579297607e87750ef601c40c880af01da05046328c671fea11a42bf43e1862a428c44087c910ea035c26283e10e1644f407e82c514ba0ecc144822b209605046be4a5d898a44f495b933f1ff602bc9c642d78e4e0f82038c57b030a11fa037c70700e21314851887510f2035c425917b00de047c8ba945115a649ec556406f8e0e01c4851887b114e21e48bd887501ae131429f83f10afa0b5c0374709860e2a7a16bc2fb075a0ec48ed87850e124092037c707098a14fc851887501ae21e48bd887b114e0fc42be8ff309ca1dac44087c90246114c2c5819500de03f407f82c103220a9c05780b3002a03a407680cf0182030c05d807505ae29748648a5e9fe72ae493d8ae487e31c1c091877f0f060ec41d9867f0d8a1d1c0a48c6518ce3fd423384750afe37440b493e880e31c1c03883e1823e140c1f091770a3a146c18a82c103aa0b141f882f90756468c73ac7850afa11dc0c843f1878639d41f891ea9ceb0f0c82383f183e6441a038c123214621d406b9485214621d406b807107e21c2e548924715c90fc62be90a311021f2426283150e0e114c03780fd09e2064405780ed02821c2c1d9828907e20f0c73a470b9fea11cc7f9470981fa4b9a1f8c2c1058a06440ea81db042e08ac05780b325b603a4322843d017214ac0354071a14621ec45384c5062a1c1c3bf8783076619fc36287471fea3fbc98f84751f3609746e8406f8e121c2c27290a310f6229c43c917b10ea216406b84c5024614fc2c591db028a44b43a3874300ea01bc03883bf07a21b0c362886b106a181c33283f10b72122447752b783a6093c882824d10fe1734009800b016611fc95b83c901fa44b227ac0fd03124ba427a531f90fe1e0a450c63107a2210e41b888a8d4b035c2c5886b032e030406180bf0d4a210c45052c391923fca1e0c17709ce486c08f8d490a0504de087813685af21e48bd884f10ea204c29f937b0e62478c18391ed10d6188416b806f00e20f049615309862a426a8c7c075231d1226060869909114c06a158144a48f05bc92352ff888a131c94b52bf818612c4091853f24fa065c5a380d710ba21d41f792e516662d843939174a0871a4422284cb217e4f1c8a993b123d521763f380d710ba21d49c084868b2f163c609876f0f021a1c3468177185e454c8bc81230b2e127c25d84c11642278c2b99043257e292442687d501ae4bfa95fc28326b9410e2c78177185e22bca5386ff06bd278e2c793c7232d165e091876f0f0219fc29f90430b06165c43a887701ae209495f843f13c54afe2c78c130ede1e04343868d02ee30bc2bf91970a3e1aa49e383a3093a1b941db80b906ce0672821c1230b1e1dbc8a990430ae64afc97fca8502ee0304a5393df03394afe3b791530a7e035c43a85970ac64c5497f50438b1e304c3b787810d0e1a340bb8c2f22a615fc8cb84e7278e0e8c59f86e526024b945588a8528da21d2228c1770ede15cc2b68451213a02b45dbd04305a91f963b7817722a62a1406184b10246065406a87e5032e47f40ce856315620d9c95f92eb14911f963f280d722f621d442692e514922cfc14184e7176e15fa877cbf321de4f1c926892326d624ea877cb2726d62d3a404c809263e03044ba816f02464c2493d90ef06ce2a142c192bf14ca4bac511531f82de14fc97f89b10b06522297fc53f02464bfc0cb4809893e12ec26089b11642202498ac0c115092026091816f032e1f943f3917b1012213452482830ca61bcc34b8a8506f24a2a984c53f25ff035c43a859725ca160c97f519b8af211f426a857d0af2466c0c852ffa3f62cfa93ec4b10b06165c43a80d710b249f28cbc5d521c2465a967c5630b2d49f622080c324f94a761eb936b031211ea945c2490501491e06092cea437047c16a51fb8e4e047c8d187850afa4a6a2cac6250b2928d61978a34a327148c0989192a3af012c21a51cb8bee207a8dcd40f155146de12d8eaca3670dc4720497d86020c344be519b88fe13ee02584faa30b07c4035514786c60e6a8a2c8a3073521c643887fe94eb12d453a50cb86da4462823d243206f42dc3c1417f821a05fa720c37314c938fe0958371033938d6197824099f7194c3cd4beb83e24c7a5d7c1d503a60d5a566c7270f0510461f784a108212ad605c8496954b2a9425f84a915b52a9656684af15a1) (ReplayFast.packedGroup 6 0x2d43929457057a008c1ac81df0a2a12fa283c30b0a0d23be56988611461219e8ee87b690cb1c1c99947e5993a095c62646238a2a13b401184bf80fa219a221c69109aa11e21f8c17710c905a629f8623088605a400388ee82d321ec4538879109e21d406b86230f6e044c003853f11f2189425f83f105aa06440b4857d0fca144478148f990ee18dc3db8113000e14fc1f882d5158e47743488ac3032201c42be83c90f061c1c27943f191021f243118007015e0fc453d48ef90ea035c46ad24714f521060ea94328c47118c3db83190266044c09b8007108206440ba862315ee021486a4841863204cc0898137016602d4311caf71232246c86a862180fe008a303c4450931118e303812b0a7e18843038623000e14fc3db8b1508c62026262859a88c72c5443a80d724f6118c56547e58e921c1c3c1867f0d891d462ac90b288c714fc43c884f10ea035c089873102ee0b540bf80b3016a0bd43b78c13185e008c09887e508c61564360807f21aa0bec3a8874d0c3e1c1c21d847521811f96098876f0a7e189487a874905f61c1c86082c50d26359c0ef851516e51ede00387af8b2606540e2474382462e8a352c30d12ed181e0ca8593000e071431186a50c0e477431180070a7e1cfc2c98743098a166c44088310f5e15f40ba81850f6d1f6e3e7883889e7160427947b7832a1e6ca0d83890f020e6c6fb868b04ba094c7e747af8a7e47743a184c50b3622043e488310226064405793290f5d1ec627684eb054d1ebe52c836d228d1d0e54e8ab70e8605bc1b6858122891d0e1b18a9c8c0f06542c98007038a477431186a515362a84855887501ae181a352c73f02ee044c16a82f50ede164c3cd8abf0f02131423a8cc91acd188e29f86a50c46001c2c98195038a1d0c8ee8ab9153e42ac43a80d718cd1d0e0ca8593000e0714348876f0f061c1c29f91dd02260b540578ab90b0242ac43b88810c6e1f2427983c9217e2acc3a0c4b10fb51a9635280070b2606540e291dd162242ac43a80d70f6d1a960038aa88d031114265847c8c4704ac310c30106e222a2303d24714b5165e04490d488a301b40b144438982166a03cc7270f0901be3298432800f164c0de8391032a001c35b80790a7e01bc3c789b111ae23548a990430ede26cc4c793d112e90b5e2c791c280df164c0de8391032a001c35b80790f1e01bc16b85970ede51ec59e87810fca1a1c22842d78f1e202456b406f85ae001c3c786910f0a454c8cd876d0ede02cc1298189015e1c1c29f91f50e4e01bc922849f0b3621e4440884f0f9242c422142d7800e1e3c348878522a6466c3b6876f0166094c0c4853f05ae47d418a858b061e01bc922849f0b3621d406b862325d6412a037c6910f0a1c1c8a9857d0af215bc2ba83ff09aa11e44f583c9096201bc877458ba07e412412f8fbe88872ab453283f189824ca21f0c58f088a132c9e390bf0d1e1a248cb406f8b024832003c1bd000e270c2c981bd07220654003807900de2d1c55f937b060e2ccc89b8b61215621d406b91fd152d0f3e09b82c525b60774009843d0b6a1cec3b6904687831114263929c80df164c0de8391032a001c03c8b4702464b14575816f257e2d5c16b8b610b0242ac43a80d7032e02e48648b330982507a003c007037a01bc962853f098a166c43a80d7213e2602037c06f0e4e01bc08f83c1000e05dc1d1d29b218101be1e0806f000e14fc1d184c5214621dc43c88810c6e213c3e490b115622ae499b80fd05aa02bc9948a6487470f0400381770a7e1c1c26290a310f221ec8bd88a70ede0e8c8bc90c1075619fc1ae93bb058a03f48ed87470d890f0600383cf0ede1c9c8de851707810f3e262806f000e14fc2cd88791102213c42587c9079e42c48c78ab9155a44f407e82d5015e03a405c80c321922aca1e7c53f0b3621ec453887922f621d406b80070ede0fc2080c47508de1252037d2c5000f06f40378007135a0f82003c12300de14fc26290a310ea21dc43c888110f6035c412863722f61f24453884d0e821d0c19480ff1fe6001c27285810766297c95a844311de4cda07fc7272135001e851887501ae048c43c917b109a1d043a1884f00de0ca430390b1225a0d9c1db90a310ea035c7f9858110ee18dc29f84f3077e131489e80ff020221e4425884f231e42c4272812310f6229c44087c90b162ac454f88f9079e3fec0b7877b032e49f405f80bb000e45c431087af0a261cb43a287b10d023fe2303d0a310ea035c7f984e5024621e48bd884d10f6229c26286070d4a1d0e514927b14611a9619488408c0f428c43d88a710f245ec43a84c5024614fc2c591db028a0c1c3a3874300ea2a7c435816f0d861b1430386650d49210638380fd09e20b1496183070e8e45c4558474180de1d0439393088e831d04851887514be0c5444087c901ae1314385913d10820ecc477d2b5016203b45cc814110fe5272420d0a310ea035c09188790c461c2c2c08315076e1d0443b86370a7e13cc1df84c5227a03fc08084e51096213c8c7887b114e22043e492b522e23fec3bd884114e60304a1580e908b63fe2420c621062a14fc2c5816f248e065c93e88ef017e02ec3d088410a261d14a4e4ffb81623fea3a0d0a310ea035c38393090e161604272812310f6229c43b8825098a14fc221c0d7256a45c49c790fd0c4a)) (q (ReplayFast.packedGroup 6 0x187c362890b12122b44570864100ea461c0488d7c817702ec41f44cb898a130456844bf832a164c0e283f10d2232fa244c50107e111762a1859b0a8226121f8c07107e2117443a90ab16c50fc603883f108ba21d42a18489078227142a090a30b3612c45aa44899662428c4d2445d81ae01c422e924715311176038817f15d90fc60ca8593038a1a443c7807885231c0c160417f852206f40ca84bf02fe1dbc14881bd032a0e341f843e1888a1dbc61783e088a3185c89743e18d22132c22e83e10f0617ec4f1417f852206f4244855f0e1604543b791c70ab605dc3a4817f215611442828b4e88a30dc455c417f8ede220441887c90e5a1cf45ab8935098a0e7417d8177185e05fc17a811305aa02bc05a80ed2326114239ec37115651cb643a91b30d85157e2448291037a01c40ca855f097f0bd425f455f8ede05dc2c9873d0abe0b5c0b6851f0f36457c3c0811308ea0b522afc75310ea42ac2a18505164a21545a64505818612c4396859b0ac6157c282819b249e520a3a9c6c316b112263b78291037a05dc0388b1709121d2616b851f22be1dbc08982d50e3e11d43c14489822a1dbc8e3848910ea42ac58844899616216406b84b1162a122453d4115822a47321f8c3f10e83044c16a473d86e20dcc531472f87de2172385c1130e151cb6258848b074621d2385c55b02660c9c0b18737130e0b5414d8721016a0af417b821b03bd1b0e25883a28c8f19443b241d990b2035c06381970ad2076231dc3c7078611fa310c76f26b1165e32a843a8b2b111495644b580e612d2148c76f00e2164c0ca81c5258a4d6496e8ac1138a2da4148931a8a0f15348bb44f78a6a219225ac3030291129606184b110ea035c09184630ac6065a231c541024622043e4887922f621d406b8073260230da22ec7730d4e05b2207c019003e0f1406784968747216406b80c3033a066c287915c8523035c8fe8a9882db163c22284cb0ea6457a090d3f31509021629682f880ff0cbc2cb407187460a44038853f02421edc08991dd02660c64420840f07fe218486a806d00fe02140b685830b32220441887c908ba451c12588ee88bb0db44888b6c82db117c56b8b3f149205bc0b6440fa3ba14fc23185830b3221d444080d710621294865845d2296143c52e83cb081d117629f85830b3222044188877104a2b4c25a83cb016211742b493bf081d129629f85830b3221d406b870a88c72cfc855887501ae4ad2207d0ab10f2212c43b8637098214fc27987b5081d117e1b68ad682430e8c1488071000e14fca0d87af0226477431085830b3221d444084f701ae20c4125845f153e28a48a5832f01120482230c6130e79117ea0d853f23ba18842c18599110220c427b824b157221e442588770c6e044c0ca83890e7e164c25d8aad0796433c383845f158a4a5454f8a2902de0cbc9df8a752081117e3bf87830f360f8c370907287470a4400380710f6e044c16a876f02ee065428383a30ede044c16a8595015e05dc17a853f0e7e164c31085830b3213dc22f84630f361e0433f8e410ab214fc2c18599110220c443b88250976118421f857f0a46092c514832f0112058a231c4630a7e160c2cc8881106239041258a2888c70cbc044865308c5117e29f85830b3221dc41284bb15722ab41e590cf094a117a310cb3f21562ac427bc881106205a21d1c177023e1c9c1d1429189ee001c0388b010b0614fc2cc829110e91656023921082d7191c0b544f78f6e044c16a876f02ee01c4003819509ee141e14d831928ae411415e44f78f6e044c16a91dd02fe05dc3b78c2f000e0bd460980710a7e06549d08b01162242ac43b88790c6e213ca2b838d183a02841ad8783055a1c1c96b87e10e922bdc30f8463010a1882231c55925c6058a1e6c76f21821b843bf434786f22a6a185c5830976166444087c928090a4606b88d5159505b6185858111460e720b5c63b0ba905a61808371073904a627492ec824f09747d640bf87fa4962038c8670f6e05a423180070e7e164c0ca87d1097e01c43cd83190226114c29f87410b0242ac43a881d219602fc38387850efe0b04162867f0d261da42be8291032202d40ef8201068e2bac2ca88ee817f42ac43c884f10ee18dc43a80d70b0204fc29f84f709e60efc01b80bf02de452c0cd85110252049c05d8749020617743e587d30f3a20f44a2862507a102fe29f90ab10ee18dc2c084f709e600dc1df887b114e21e4427887501ae2bac48684c50a0e23bc3128595079a1d2436185110e5e1cb43328bb3033a21140b6816b017e1eaa3a0cb6115ca13141b6859b079f2204418914680e31a440ca800708c61edc0b487d1097e0c64089813710ce14fc48c90ab10ea21dc440881d0c6e1f241e787410e0e1e0c16082c50ed215f41488191016a23e4038834782de0d8c1a347418a7e118c0b487b702260c640ca80070fa212fc43381370d22246485588770c6e22043e483cf10ea035c2c0813f09ee13cc1df83c9006e42fc038816f22964f240cd8129024e24cc05d87a6879f1a441b3836d121e244403883c909e61c1c3c182c50ed6441c02683ce80e301c485f819115be02bc3a04919927a24ec572816f06da4f245a78445099611f405980b500460fec55a8d7491f3441c2ff886107d112fe18c8113026e05dc3b782d5130e0a6c6098c2f0166) (q (ReplayFast.packedGroup 6 0x1c9c08f8503234639d48fd515d8f2216b2041c08302c5122e486848aa2a70dcca13479f82ee1e7c60b48bb80ea22ea8a5c71f0f0a1dfc57092e10ebd45160df8758a27b45eca49513789221ac2897c1d503a20bc2385c5dd0e1516ce2d981ec883b149428c852d0a3e4cd411c841d0cb544b60d890c49fa307ac9ec862e9a633f442048d309eaf10247ab51199d4e3b0c12b8e88a22f01c408e50f5a0de3f2c1398f8aa1df022486850df86d6451a86dd1050ce2447c12950d78e3e433e19892a4a1671e2c65f875f0cfe49da195c1bd065542be00b801d01a50d860ea81d306c142b6089929ea13f366406d8d02a13702940b880d094cf098478e4a5b94ce27541bb8a5a85a70d1413782d314b1412e0969192a0931bb4145504382ee0d44a53504180ea4f4a7fdc65b0cb21cdc88b4ff39fe642bc82d86b920b93fce82f90650d7e41a2546cf3326823e72195c1330656462c8d08a8d0a365172781d03f1ea6080c7c54eff82262a348d089a3057939060bd81a89b8b0dfc1c082a69b6f41c43a390669b57083c1048f189afb1a9c94b4b9f83460352390c0290bb6102427883d3108618ca38dc37d065a435c39b829b0e3646243b2872102ee18445cf4d6b86fe06cc1dc4ccd8f324c62079c11b01e533263c491d498cf485c2ea4c378aa61e24617406980d207ea617c1b50b552fe60bf91ae976715542d44b9982260ccc8b04b73838a3bfa5b6c78723a92d561c391fe969b04ec3a44b158ede05dc58a936e964b154c3c4831a96471dfc3af87610c1a47aa58acd67182d2c460928307028d2c2e8368f5315d7096c7e54ae58a461454856468f8d1e1752570c7210bda1d7a563c3bf257525ae4b5850322ee11dc2a5926a947f18443fa48198bce20624c5ca3f1316267a2f8c5f107d12b0e22a840507a120662788cf705c3206438940678a3a0b840334ac183fa3b9c19f83451d5922dea488eee83fb0cfc1a18eae80cf22dc0fe80670a612ae66b581c6956f004c005808e956b004c005808a956737146db826904be36aa3adc15b0862024232fc0f1020910ae3ad842b0cbd0a5e37c82968bd317a401a81c6953b177c0e3490b8596242a54dc203038d2a2e17f932c94eb15148d24a6380ea4b0252fc05926c105e60bc81a894bb05c40d749eb88a613bc1e5939d1a1526b63c6931c8f5b03c427886f9020a1eb4388410381e2040a499c933130f49e427149779aba102482c494587ea10e249dc01f002202da007c01d001e02da499c5570aa6138a48cc44b0939243e00a801b01a524369cc80e892171ecc3ef94010b660a5a484cccd192a1d1c66c4903a0561d1c81940f3831203ca480c5d90c0a102c35f863091f317742ce88ef87a220dc3fb48d5846a22f60ab808a8f6f1fb40e347b5814e094a287c059011a002c06945098f6e1ed2209c5090a1e104a43bc077096e00ba027c54b009d19e633c825290cf2fdc5fc857e878312c41e048658b2205c409448618a7e166a3a6c547061a1d3242ec171270649940d448558aa6169a422c6710cda0d7241fc49509320fec06747e182e206b23dbc7b71bba098c9de47b784ca099c6e947b59e7636b413493bc8f5f19e412747ab958a1e023d3c36f07391d4e0da9260833b21d40ce474b838216aa3a4c1b521511cf601385d908b61c2e20483d08b2f1dbc96a450582264d5a1e7c17701664c8a072c3cf01ca06f42a190ab15ee2154588448982661cdc39e43cf90ea035c1e7924701ca06f453d43cf82fe03940de8aca822b0f3c855859701ca14142588114879f141407284b10e9212241b683ce891305fc28284b101ca122438585968e9306f4585473d864e4dd231cc36d0e59141607285970a0a18e49728115822a2d3a31cc17f01ca06f42828639110220c439e914716151cf60bf850515bd1c2e48089030ab647da31ccadf06da2c2a282c0e5037a165c31c92e50e1614141b6850116211c2e31c92e50b2e05fc2808ae4833b06740cd8509259d18e607281bd10ea035c1d18639248e0db453d463982fe03940de887507464464565459781ca05fc0388aed0c7212c42cb463980e22d622cbc071037a165c31c870a8e5f12c4396c3a30e1721d428246398746165e1b68b168acb04fc072455f802e007406744f5a1be517a279c1770e95132ea0d92aa897f14d427942a58e720a92252c84125b5118e3c3863888bb12b42b243f18462436a1ebc4ad11790f0626284c1164507661fc849c832f14f426080c30e5d0516562877e81cb05fc1f880e50a0226eca4390aa81cb0fc425f80e5028a05bc091850103b2428c43a80d7032e030c05c90c9248e2a2a0eccb61215621d406b81970172030c8648b56828b05fc0a289a7290e150a0a2c4bf032a164c0e283f101ca076409185410b3621d443c888101ae45ec3e492470f164bbc0a280fd25bd076626284c11665039625f83f102fe11742ab898f15d6048c2a090a3098a21d443b888101ae18dc3e483c115ca16040ec8adf088a43241f984c709ea02e4072846300da165c51841d990ea048c0ec8a72878321e48bd887510b2035c2a081230aae05fc1e083d726d62b7c07e9251094a05141f68a3100da195421c4489898a12c456d445d897e0fc40ca8593038a05fc265845d10f221ec425917b114e12244c785410f160cb465f871f0cfe1a2c3bf875f0ed6) (ReplayFast.packedGroup 6 0x141c1ff82af1d520b2c753822d1d6a1d1c30288232405141e4358e870cfe30146808ea718fe0804116821704523ad474b8eab0bb218147568eb10bfe01341f484ef0cbe3aec3a38507055e3aa4165871328021ecc4564507809a17fc32f8ebb0e8e0fa420391ab1caa141c0a089a508163acc23985428cbf01342ff83e909de13ec1588e551d5200a40a080f10cbe242c3e54ead9d4e21ac7438c7f045a3ad410b8e970c0a3014680805504523aac100802d0812220c75d8d0585760ac472a8ea9028203c4659c07b12161ee2441c4090bb21d1c39086331caa222c157888328423aa263fc86b1d0e19fc63f8eb528e6150a63fcc051a0221ac74391071d623a9c33f840918fe0aec75d82b51d5608543a38a430f0a32fc3c3828e98ff3014680886b1d0e441c7588409005a19fc72a87110a85301e02a8605041a07b2388d1071d62178ca118ebb09e233dc41c880f0e261c443a386f91d560aa47544c059d4e21ac743803f0cfe1f6c11585fd0bfe3aec7588543156e024405b813f0226114c72a8bab87aa00dc278850c974708d4142414f80b6053c0454b3d884645ac0464ad7844646524d8c0f128cd26b641e87bf00f5150e2a18d9d1b2e097c6d1492d9d0e3a4c12f8e8c919316343cd43e7808e0f9c885881e916f22dc435c265236d216636f91268e571d342a1872b087e17e43ed8d0104ba341a3edc03f18fd1f5602092a28e571cac3a6c74d1d0e098c756474d84ba0964746472b887e1f544b9874d0e7e1f6c12e85431dd217e465980490576077c77982af056a080410b822d0bce3b4c3958e9d10b21d22434c63326a601ea3edc0af10d21f544b98eb10fb63aec2f385430bf21d3439f843f0e5632cc02481df055e080410b822d1d523a5c75a88598c0a0b2c20488588fb702bc435474d815e1d343ed8ebb10d70aec0c947db8e9a02bc3ed8eab10d30ad40c947db887e1f542a1874d12e63ac43ed8eb50bba10242fc80af042a1d1c0c9804903be0abc10b8ea910d23a5a3a6c5430faa25cc12e886b0e9a3ba2435c77b1de91d3612e843f0a861f6c2fc8cb300921d340ef8ef31dda0abc15a8201042e179c2048ed30e563a74434c2cb0c0a2166a008823a7b218ca3edc6df045a44a23eac7c50a861dec75e825d1de91f1608f94488e9b01242a185f903be0ad4116872b0e921d1c75d825d1de51d2675a825d1dd91cae755825d1db515ae78792891e15150e2a18eb704ba3bba2a1c26904c23ab229ccf131e1a1d1c772443f887e143e7538d9904ba3b0a21fc43f223114363ed810889cb1a543b6909c887f011405b83ed17ce2f9484e87771da10fb67538ecb04be3b0a0a1c4f1006e03c441141218286281c09080e38286281c98a80e3168a16340a18a071aea2b5c3b7936f235a010c05b9241013a2eaa071c3d7168e050c503873f0722164c29f8071101213143cd888101c63c2476888311362138c147816926222ac21ebc143140e0f5c5a2807107da2b5c0b7836309c90fb63b7936f235a010c05b809d01460fb421f92410a3e2eac53f80c3167910fe2c7944716790fb66038c0524810f5e0a18a07125e24b42c6878d23a63cac59089b100ea048c1f6913515ae1f540bb8c1722f2035c42c86870bea0f5c59e84d10b4e278c28a844d02ee1dbc0a1839108270d64a2b43ed82864fb4503412187da048214cc73105310fb603881bf168907e611a8090828751dc4d8830d150a050c5a281b503f242d4558836f247e0fb41ce41f982862d140da8a8528ee26c4186839115ae0dac0fc8b2100ea0ae45a391e5135a147459e8749218a03141c3850f0f8a143468242b980ea0c342618625073a20ac425917b082629d20fcca8523a64b645a386b1167a1a647718ecd1dfa343418b8386828751dc4d8839101c6150c8558b21244a2cfa071c87922f6038c07e811f02862cfa071c539156221e48bd884b109e21d406b8b01061a07e40718b3f087e2c8403a84c114ea48ac15c4539910220c443c917b109e21d406b8b010b26151c39f89bf23c647b4545937b0e0e187c03680fd164207e40b881910a722b5c1b491468a7345e4860879b079a51820fccb010b2604fc2b540e390f245ec0a180fd160222043e48831061a1cfc0b8813b03f214e40d783170172292403992b301c5050e5808547061a1cfc3a18a8b0286281c55880730a72143618b8a48887f047c43c884f10ea035c5808593061a04fc88591390e0e17ec858874d15621cac286843f0ad7281c0e29169235a2b5a21fc54b09ce2204418887510b224bc496859102e204ec0fc8a3923e606bc59e80b90962121c21f924c8a732c045a4856b0a722ac22b5d0ab16022204418838315ae437c5424539a15621e48bd884f09de05c429f89bf024a4dec25a91e323da2a2c3838b211492187c03680fd058a0644a1f88c903b60d9c05b92e3013a06ba272d141150904864d8830d024604821f6c82b22f60c3409283ed0aa229d459043ed824a1cc4415917b109e209c1868b3f0a7213943b791e3137e187c38391790f1a2d1c8ce8b2110d22cf42c48ba323da21ac07e806d07da15ac8d6434986c60d228b5d16b07c92ece0df8bb2a31f018c069418ba46a023401d818aa317482429850d18f9220c41ce80eb05f601b48685187a18a006400f80d2a2e3319463182cb185945863b592429ceb)))) (q (q (ReplayFast.packedGroup 6 0x7c00c8abf11b612cc3964b5586ce24d400885cd0042007c2e3801916aa2afc259872d11b606ec35580d31892031470c4b55866e171c00c813317761cdc8a181fb05ee0abc2934975878645bc4724585926e1e5c48d450b82de1614091850a926f24dc5f9913f11ad24de4a1893711d22d540b7836d0b260f0c8b789751c1d2d565f988d6926f2fcc46b859107220cf45dd8b548fb304ec8c34115926a007c00c84b10186065c08a80d125ca384c48f84d5126d1e4e2a987930fb12fce60288e917e630dc4a190ab1d0f2204418914706d623ca727c4e1244530168b480d710ea14046028943215624f2707c943127a480447d4c0586da065449a8391067a007c00c85530f12034418d80c30712393a5f9c3c322de24f2588c0db1ab92a5e03a841095230f0c1e38478825316340bb81288fa31f4460944d789ae2fca50fc1b9025e461a4bac7d1177525b62c68c1292bb1e44602492d81a644b245bc8b7125923c639b859102764e4a351c5750ade14c2350ca9506d62ba22d8c6a10b621a8a423c27714e51f5e0918e868f33176c204865e8703068c1d241bb8366042a0a3c04903bd042ea358147152e042c54a8a91098a14d40dd92e510f245ec54c838114ca05c49ab875901fa2c444ba41bb82162a5426292e5065a1c7c43d88a72165042e0858551233d042e540810b0f2e2a62085c8f311e206ec085897483770e04532814722562a5a0a3c14703761e6498c8c2f0a3a217231bc09d223a4d82208c3ef079611042088847090d13de27b895d00ea287a27bc07300ee25b20a3c1b328de383c54a935701fa1e3c1c08a65153225d429f8307024a051c3eb917b0c6e21e48508a8528d61a4454884f70f091c7638e83c322dd383e3ca832d1c1d1c762a6871c9dc70adc9d281de8f4f0bfc3d34149824a0522768c78d23a61f6426b854924890a6614c882a829301d42a282ff227a05221edc43b086e0f6c3604eb184063fda756c57f08d24902323c71722c10c9639b83250c8d3a8e2aa87990e953a761e591648c8f154c3c986468acf04bc8964513815e4e0a22ec45d0a26159c9574a75818612b41f7812324ce29d267bccf724320572743c54500ea497272cc42f09c5395623e809d107d1cd609982b305ed067675182111d09065e06181970d860672328c28306724a94328873505764dfa5e3cbc7057d383e38f92f107791c2e016870a9a9336ac68e4d1f82262102682cf731c6609c47ce42db85b650b267bc04b07c91d760928a74896b049425a471da2de1c749d8875c996746b49ab838e98ff133c94b485d82e24e0c42e8043031930160e09384934b03f454541a58cd61b3434a40a5834a029445ac83f01a922b623990fa90d7125c35a400390d6000c33f892c8a0f1814105805704e23f42001c8ad0a0e000c12f867f0a863ba47618edb0bfe441c3ed8201045a085c6838eed1d3a181402a88b51dd6102c480888911221ecc3de81ed05963b4c1578e5912170504014807a916b011423980b71126027c0c648ad8a0e000c12f886b0cfe24b47748ec30452441a411c6051045223e301863111121ecc139859c9107181410688238c624f6487f4819808e3524920480f8396026c029879c8f5b178c3d647bf90da1a7a31ac20d0c69141e2f1800304be21ac33f892d0a863b0c0228507040208a4115822d042e3b6c6838eed1d3a00b420480550c0a18d41388e0f013a02dc229870b106a20ec41e87118f6622443df94010c660c1c03d46358c0a102401685e311f2167434193da8b7321bc31845078cfe21ac4968543008a000c12f8ec328e6508c7768ef30a0e39642dc8edb05523b4c0788edb006e13c42f18ef5075e18d432f9373107118d620190ed1dd516e677984f10e8e18b41ff84090b72341a316c03710311786448862c8b733bcc3a3808f0122016c02e8b9923563a741058a508a0f097ca118ef3008a077c2dd94731dda0ad41578edb1da6141c1ff84091a0e044c04845078df21d1c12f8ec30bc6141c68385b90bc21adc147870d1dea0ea44568ee70fbe501a2f0c635041650c474e45b98df2178c1df8667039622243ef85b9280e180c7738ef108023bd2283c7470bc600b410a829707a21a0c386880d0c690a5e41c880f0e19000e435867f1d0e141c1ff85e11d62000c75585431d4e08a438882b51ca9000e33f886b1d0e141c1ff85e11d62178c41188831d76150c022947303be3ad42dd87470e2239541578ea90df21c3445688b50f661f7c41d91151d2e223c1e88003005a0a5c68082c72885223e33f886b1d0e141c1ff85e11d62178c41188831d76150ca398eb50e8e01143888e55055e3aa437c870d101e223c22986830c6a085405b8d0102262ad2388d4731d6a00dc38848838bfa077c022854290471784758850707fe21ac74382011d4e08ac10b8d011d2e00b402a8d0510d63a1c753822d1d6a085c74b86050bc23ac41158d010402220c75d465f806e33da2f0c86b1d0e17fc2f08d010fb63a9a2f0c65f1d5621ac74391070402141c1ff85e11d760aec1588e551d5200a40a080f11d4e085c74b80551965197e4358e87220e08a475345e190d63a1c88385e11d2e085c75345e18bc221ac74391070402141c1ff80550cbe3954014814100f61efc4378ea7045a3ad43a38d1e8e2703c4485465f8bc221ac74391070402) (ReplayFast.packedGroup 6 0x4a60ca81291e62082c79c41959e2e3dc41088f768253081c75841158b2215fc29181aa81d73de4816827d1c75031e77d8ed71d6e0b4c752406f895a49a2003c1b701d604a408a80c7032a01bc49a801f003203441bb8007122a01c40cb40078022007c31080b71252001c9b743778022007c22980b706ee1e3c008801f08a602dc60982d528f6305c15d94650186129c3728bc086ef2454038936e81d70e440758114825317342e386ab0252045449a8c1318a6300a0dbc96d022904a6094811512da250a094c0c700e201ba085c5510e95036615782b10a05031e0db88e880df031c1bb806f01b2237a063c0c7123625243cb810a81b325b408540c79292042c59288fb0216163403780c7182623b2063c0190b8e07fc00f837701b20dc41c889350b9a031c094838504a6389471682730d6a3932094c935018e0dc41c880190b8e07fc00f837701b2042c2e686b5071a393471282730252439c716410b82160eec48a894902161e2c03791d5120d0eee085806f0fa2241a1bbc10b128606d48a7894882ff084468a410b82fe25240db83770032007c068859300de24d41e183c50776136c2ab864f087201b408583d70946237a1ebc3c322de0f5c251c7871792304a1ebc4b111fe241497288810f9202c495843bb878645bc2588bcb0776030c7288bc1182623fc48283cb11f90eee1e188e311be25d447083cb1976304a1bbc9350216164c26f8019003e034449a84b100de2f0460989108497155c21c410b8186042a0bfc17f036f0f1c2748c0b022905fe08a81b702fe23a20dbc1150032007c068893511d2065ea238c12822b01bc48840eb85ea304a037c06f09ad038e7048e0b04e63862037c1b7032e045407580e30f1e04741258011003201bc0e08ccd011a2474a0988d08497250c0dbc19701d6038c49a878f00e214fc77a816f067a173400f82531d7a0d049e44197928e24d40cb80eb022a235c257886110ea035c28941979286038c3c880e30382065c98b86571e1a251c3128924822b0454075819501c624d42e6801f0b8e006406886ab018606f46298e18822b038c751894301d61adc1e18bef02de038c49a853f24fa04541b3837717e5045649a84b1032a1b0c43a92e5022a249a075c8e901d6038c3c7801f0366456c2e6833d04a600842e882a70775042e06288d881d723a4071801f0032034c2e685c70d5606cc49a87e10216251c06286991c31038e12584d701d6246c0db894301c606fc9f688d681c721f408e80e2836f06dc1eb87d911d10f5e1eb81b511d10f5e1258942836f246c49a81b7018635d20dbc8fb1236135c125836906020e74415917b11d2250c0da81b710ca235c63085471349092e26b80eb123624d4125853f0962166c44084a90c7223a2125c8d709ae246c186824b128e246c26b853f126a12bc2c2859a8497135c075891b126a14f41eb8c150a7e12c42cd888111d620c412584a906da23a21ebc8d7126a246c07584d70a7a0c3429f83c3078e110c1eb84a30b0b220441888f306d60e7229ec53d01d601bc4a1453d81d64f0c4a1406f878600441e280190aa201bc26c8584895305c409791ff036206a41b380b921a1110608f83c3279d03ae49280eb0882135c0cb89350a7a12a432b84e10f3652644a3453d81d6250a15cc4e114f103ae220891b01d60ae426bc19712910ae64a381b50fb2287c49288fb11ae0da415c40eb8882251c0cb894911d2246c22081970cae24d449280eb126a007c00c80d111ae18940df80c31c2903ae8b487e70f8e12b403a80c301d5110648d853d08822492243c4a107de142a220c78d00220064795808d09ae110479588d68883065c49a8441090e0c3439a84a10e591cd653a88e28e5b0fbc1e180750a1635b41e58cd111c9121e1f7892b11ce128428544418a8a065c49a81b50fb230bc2d693850a3a127c86280b9088224ac54b893888830fbc3968487088224ba396c30d10b645ec3ae88fa8a7b24944a18935095214f448d8e870b35194608f850286930dac1a44585811610d2037c3c3078a154426c806e8a1705bc09193f0832f24d449b8585032e142a0fecee703fa3b52285c91b0a16235a289c16f24d9142e4a184b10a0224f4972887b114e0cb43c58cbf0e3e1dfc33f875f0ed2187c328892f0a162f4c28988e88ca319fc34886c5128d0eee77a8ebd06863b6219bcc21156506de0978650832f06dc0cb83bb022606f419b833d0042174416382a702ba516c15e43bb836e06f419b833d004217440cb82c7054e156c396852f025e1d8c77f838f07751cb60db81bd1731194600f8019125906de49b891a832f24dc48d855b0b0a0cf449a85cd003e171c00c873517e6065c5dd873711e22d5406882530d6a194427081b709622482328c0890caa31120dbccc51782313c624827913b9065e1b38337126a00442e68021003e171c00c88f70962065c55f872d11b606dc09781bb0d5643bc0698c491c9d065e49a84b106ce0cdc0088021003e00643ca8c1511ea065c46d81b70ca22ee25f9c32b11f52d563ca83388e6b2d5447d8795066e156c00885c7003204cc39b83212312023c0fd873502c52d562c2894316aa23ec19b85cd0ba2171c2e081330e6e4a0c17c4b55866e156c49a85c700320d9c5aa81b707562fcc0998bbb0e6e46240fd82f70562149a5f9c0110042)) (q (ReplayFast.packedGroup 6 0x3164a058b710c2e074417d84eb09d2147c2908515099a19ac2ea85ed0bea17dc6288c5d0ec6312c21c874708122bd2266c4cd188517c662f85e5175a31622f2cc5f0d2e17c42f287928be31f4462f85f116e2083c5278a230d361a6452a869f0dd231422f8c7d118be0a4c61594310c2231441088c43149e288c34c85f114a91f4662f82931856088c62882010442180c34f86b70d7a1ae46268c5517c2147c28a85a509be138423884388f2715cc28f904909291a7e2ef8c4309ce2dc40158a9d0fe621bc31786310e8e0ffc205840918ba313462592a108e213322f8c6e3099917961d98be08b5f1e4c5f043e58812290a14ac5730a3e169426d8a7f09c50a4e14984e7052a17ac2f285df1896315462883eb278a17c45c7429585260f945f08c390fa216bc14a8c4b00722ec414983a70d3d1f4610185af052a312c01c8bb1157231641498b7101be31345f08c39074e1b6414545b384720a1214ac2950b6517c65b880db17620f965f0801d18710a563f9886f0fe21ef410184e7008e0f9462687d118a24f142f88b7107fe00ac02a81bb05290f9602384e7115a11cc62892d707ca181462e83ff0e8e18ca3e8c4e707d6315402386050d7e18c431783ff0e8e4a3462e4295852a2f322d7c5af09ce1f42149c4e705261f462f585e5189631541f585b3971e098c621429385261fdc3f685af953600d40188bcd171e0a560c48be08527311c166820309ce0a4c3ef87eb052a480c0f68c510b5e2a6c01c802b18964f145b842958406139c000805515362a745b885eb18a24f1462542939886311c166852105f6148c0f082f9040615dc2ba84eb09da0d741538c3d067e0a4c14a80050b651e4e1d98c5e854300ec27484ed013a0a8234fc285051608e462885df04062ae462c86d718bd135e2668c1f04be3022266c26504ae3152247cbd102822de2244cbcf02822dd2209c5151459100630493f706a321c434f42ef8e261ee2176c2ed05de370412f8dd285df09a41308f9c85db37747d3825d200d0b7615d833682a70484580401d973e00740a9841303460e9c46f81c5099a168c47286d70515055622d8cb8803b055400e416d892a0294249415582a6068c5cf83a702aa05b41c5879b02ee0f820b6cb9f088a054c1d381a309920a2c37186d71ca905561d381550f260a2a0aac1a3074e0e2c0d183a7038a0bbc244876f02ee068c1d381c5173e11140a993fb0b1e05540b691b50802135c53c416d874e05dc5cf816d051500760a981a305da0e9c5cf82dd091e169440a86e30dae1f442bc8351278e20fc00e809d21c20a140ee83368fa3054c0bb88150dae068c5cf83a70926515c96984948b4316ec2de86ac891f068c9fd83a705ba05dc3b7848f11b20b52247c3a728310d3622c8cbc85df068c1d3838c85bf13042628b1e82a7068c1d3838d173e225c0a983a705bd0556273857e82a705540d183a7038a0c8c0a988e71a1905561d381a3112e05540e28133071605dc5cf848d0b1e15fc28a88e082ab0e9c0aa828485bb068c1d3838a82ab068c1d381550452085c16e851b0a3a0bdc1a6838a85bb055411481a3112e2e7c1d3828b09a2071409982dc85db006400f80ce85bb23840e24155973e225c24784130fa2055416e824105da0bbc35141558346225c1d3851b0a3a16840e2832302aa236c1c547d1912e068c9fd83a7173e0164475815903462e7c1d393fb112e01644758151026623543e848eb838a133404642df89a20a2a16ec2dd05be1a8a473c1a3074e0e345cf889709a20714099838b091a163c14283230fa205dc28a851b11b615fa472d297229a11341d244d7813a06240c284d70afd238e25e84c51639225e0d183d7074e2e7c1c5838d112e237c0e285a70a32146c28e937505360bdc3f4809d014e02a4879849527aa185c10b90e1057e17d419b48dba7f60d3446d48df83460e9c1c6838b0536237a249c58f0a3e124c2bf48df83460e9c1c6889711be04cc470c1130fa104860908b488fa34fec0b187d10749237e09981a327f6146c0aa88db85ee1f443f448d1814e033a146c3170519225e1d381a3071a0c5c142441383462e7c1d388150dd61ba4369858f112e0e2c2d381770a2a146424a8579089a104a44bc1a3173e0e9c40a86df0dd61b4c44b93fb11a215e42bd838b038a1d0446cd09328ad23460d183a7038a205437586d3173e20fc04e87410715225e2228e54902b0e9c14547e79cd634dc0a08fbe8fb3169427147d18026007400f809d22191e960f687a5112d1dc639b838c869f0d441a747698f361d5c3c1475d9bbe375a3adc0751ad91cd626892148e5b10246b8471d803e006406786208d87328c00346ab88120f4a33dc09d0922463a297c6d926a1019e29780668cbf132c52d4657805a23e21c0c0a7070115163c3871c8287179c0a1406f8a8a01ba31cc5e31585103e00f840e8897112c6be423b84761d6a311c5e70cbd0f5e1e383d6877704f41dd4621951e001a2dac0ad0cf5161665880068a7b2ffc00344a5862e1292289d12f0b69135e274862287c32ffc1f044af80124702254ce752489128e25e938e881f007495c43d7881e001a1ddc08117d50e1608f90bc86ef20541ce8563105e45b498942a58ee20a920ddc14100f506de1c381bb071d06ae02383eb08ee4d9c9514197a54e40ca0cac6bb157d) (q (ReplayFast.packedGroup 6 0x11c456444b899e112a42ec1b310b927ae1ff89ea94c70ffc531459782ee165a447c20d111d2afe198914a8a5314a482542f3827e0bca285c4a70a151c4e1048712954b09e4a1a40a58af602923cfc7730f3d1f5e25687d6953f427c7064a8b8d8210ea532c1f305e129564c7836d12b5282e24289df84fa1002493cadd018a29c2324c9df018a282a1b0c36114aa1924493419986da066248cc13d03e20bda1bbc37106ed132e1c484cb209d23de48790b8909b01cc03a8a45064a2ab2409c78721ad14de36c90608943438463344118a6e128420848118ab243c208bc117153e0dac532411786de045a327c2671b39189e3278557118d186603482f68b73246426e40698a62186403443698e661d8a08bc36914e5020e08b8082896b17dc21b44ab8a46427216cc1571de907965528ae7154a2b3c55284ab15b105262a3830d06de04943988149073a23dc42488271056204c427917b05b2430c54584b503ca176c4d885b910211446313884d0a22430a559d34b16c12a6ea2a84de87a720f41e94a978af21dfa547c3ad207d2a365468ee694ff29fc80683a7209d29fe1d58a7e951b3bd41d48ec2901314fc404439b86d60e6a53fc3b31ffd1a3e344868e94cf4ebc52dcc1d13cd118e3c384630ebd0c6e18a878b0e3e472418d4a55848650ec11f431b862a1e2c39b831b24161c7c65f875f076e0be42ab8ae115ad29460de8ef4901320248ac839c949f06d42d64a37864e1cdc2ad813305361c7c16082bf0ec6045c2f983f187e2077a518ca31146e3d2c1348db4946f09941338df0946338047b0826320c528b6a3a85089453363473b82611ccd289e6ae8f530426419a512cdf520da288e1308fca943f3cf48054a099f463cdc12b900293e30ca449849ef9a76095c69249ed8a32146c30e49e59b1633840a08dd093bb1dbc1af4127a01a049c6f049cba002375c12e8fa0934b3a244c5c2571d4d25fe1e283c7092a001a4baca8d12ea3cec12f8f1c92eb2a3413293b492db08c4a3949679fde37441348ff892bf028412a893d8cf21e0249cd3b713d228244f749378ede1eba49ac495125f48c49698496925b0cb492a492ba642077a494c2510156063a493c63d0ba922e645c8a16924331ac5c9825d187524760018ee09237000c75b48f991f2246c1338a66923736b412d8dc08cb317cc32c437982ee0d720cdc3790335067648d819d1d35246e48d8edf04063a4248dc20704163a2a486c075139523fe262890d214513ce15e88dd031a005427948d58b8a2dfa0fec1fd158223541a08ea8833703040b7819b22ae218247dca2314620dd45144335866a4e240ae48f99e763e9c12c8ddc91ef0dbc8e8465f84a24b4c12781810afd0d1e265865f068e0dd41bd89ec868f0d1c4f242fd91d6257c18482fd12fd020e1978082819b05c490480cd224923d63ee922091e3178c01983d091db029c06948eb91d625844af896691d723ac5128307146d23ae17f895f144d239e36986d90875239654083731401238659380c31401124624884dc91bf17e43ed84710dee441c116843a91b716eca2948d98a9a0fa232dc5f3045a196a29dc5f3045a196229ad21d267214d429d89bc91ab2b047694345a09e40d41a28fca917b07cc17c434d93e20dac4ef4155869a055466148978ef60b12438c57309ce25cc37b842108f921a60e984eb09d219c42fc85d485b7086416d47f986261fc640d87fa8fdb139c28f851523960f8c020843a869b115c1a647d1807e08bc45e47ad908618c234fc2b107cb15d43c142938ff20b3a0afc15f187106ee291851502c606240b2415f852630242bb815f057606ec177d423032106ee34f8b71052630240af82bb179a00a41008217045208b46158c3f18a2015430282ef189610240dd87b90f6607b416582b118790bbe02a829318120aec5e6802909ce1bdc1ff82b103760bbc61e415f8d3e0a4c60484e70a3e145462e815f07ca080410b8229045a30ac61f8c510bb61d1c3d689730dee10ec2388473188631541348b8e8f5b31443028b7100aa0a4c6048c4b081218cc44487b303da0b2c1578c3c87cb0a4c604804918ba2dc428f85210a2a441c15a81df189630fc2f98c510ec610e43a3821507c9057e1498c090aee1f4461f822902be3144a39819082bf2f341498c090fa230fc1149107189613c434f8b710052147c29185150c3e102421c87ed027e057c1d687f1171e24c462a82a90f5a30f23f8c4e70ae602bc0588b1b08f611fc372828e8fdb147c28a869f0c3e10e45b884e713151f4634f8b71179a00a41498c0909ce148c28a82fb0282058c3e88201042e08b46158c5100aa18142ed87470e42312c37b83ff10d11f4634f8b7102820a4c60484e7220e312c2788963041208546158b8b18a11a7e1498c090aea1a7c15d8793972a1f6a34fcbcd0d3e30fc1498c090456139c29085150fb6516c88385bb0bfa31446258c5d0ec613c43a38a51041650c4615469f8526302411582b718ba0ad45e691070552312c0a18c3c8d3701048e546998bbe081c30286308caf0f5425b8622899b17b436e865a85270a4c61c828b18be30e437184cc8bcb102432b429398720a4c2f28c3e8be3145437192fa8bcb0eb45f045af8aee0642149cc390b5e17c462185730a3e0a4c1c98be1188e317c00e9049092d0a4e1498c2b0bca) (ReplayFast.packedGroup 6 0x39e219cd00d08ae0ce41bf906d0a2317e43ed437f88ae0ce4115838d1bea0dfc2889061085e10b483382610fb63f2c2fe87290b6e41c459f8f8b09e239e415a903f0ebe082c6db8a468a2309843ed8fcb0b7a35bc06e8e4a88af40346fa845920da3d4c6568caf04b23f2c9e68e4b01ba41843728456867340346ae8df5006603042c98cad195e14442f185f9034a165c3728695067219b433787a90efe137c0ba818302e20adc15894551cf21fa481f90351f16050438987cb0205178e2888d5d1bea0e341ff906d0bc623c441d889104c23f2c2db8f8b0b2e1c6c833820d0c0a036c3188e4b0d7248c4837471b8dd6186611682888b2f0c046ae45119aba37d46568caf1ea6116483680e120c21b9412c8fcb08af492c43f440d88060f420f1c60b0466078a1c6d00d081a14443ea9059081a37d422b85110dca41841c686df20ce1b34060840301ba12c47258b19279a165c7e582591ea5144622b840d1bea03042c9906d0a22418436c84db08b2165e115803f0122023c02f8059093a15ec0c78151032114461c680c109822c8222bc40d1bea03042c984e320c20e3416f440d9bea3574206845720da1b9418044578d6e357407090610dd61b6483790671aba115c82c840708b3099c7a944578cca176422d873d1076226434243398326026615d9181031d025e04c809706723f2a211c0e11ab910366ae8df50182164c2718300872f17dc935438d88b2115c83687d520b10dfe22c845b20c2108c82c436f9aba3d4c51382050bda2b5c7c54321828204220fcc2cd2405030606081f906424032192c359014237d2190cb7f05090c06070906083f303040fc8325201a32b46578ef50b2e46a435b8f2b195a32bc00e90431c963f2c180906d0dca2434830430184b63d4c115822d042e101c6ae90671f1625dc2ec8882825f08ac1168648818303040fc8383018207e4097837f036635ac91c82ab235904be58981f923aa0c9406081f9025e0a14806412f82ee0dbc81f838d025e06c48a890ef19ee416419083010a210dbe35b900d040208d41148237043e35747a990671f16015401585df0c0a2a743f587f30f6621bc901859d0c5e18c41b7840d25020e5a265c0db1be90e364be89bd05fe2aea19cd3cd1c9503060fc80c106490c8655788b31555044601d819081834034088871b1dea0074725838d01820e340888b550e360c840998cad195e2a0c08e8a930ee20c9c2ad8339053618621c6c1111dea1c6c00e8e4b02ee32b465789db0ede305ca5386cd1f9609e48374321871a1c6a088c2831dea06f41d683a714fe213481f8baf099604441908a53143a25641878a14822304441bd8abc822304444ac44cb91e62884265897106062982192c32503f11c6e8278a171625132e4ed8a83023a1c6c5494325995a32bc92541f983f2132c192484d909a02446ae80731389117e55a91b0864b40340fc845f064a1a844274325864a456c589484fa09e068c77a44878076520222fc1f908be2a542b38e4b109e121c48690610db241bc13c827d1f963e2ca3a8221162237d2486c0dd01be37d49148d5c890f273c04890611aba1b6406d906f1bea09e4243484f9c9603145a98e4b24c6133c88290611f96037406f82711bea35748c68f8a909b02444b289a11ab919264bb9066899706d477a445f899607e2192c45f0649132e22f828b20190c961c38325209d121ea3a8fca88bf06cc77a432595d22af41ba8a9483f3132c5c78add1e5646a45c582c703f20c940488d5d109a02446ae8969134d07e656e8b8b03f2121c1c5904f08be0dcc08e8a98890f46a47958487064a02445198d5d132201dc4b04487a3523cac5d6884f15fe2b2457a8487096e134483041f99e5646a44fd838b209e281c32484d103f119268d488e5096e41820fcc0d51c9625540fc832501223574039890c83f3035472589550c920c3481f89fd018a07e44eb49fd81aa392c4aa89fd03f301d480681f91ab927564ea80c1287127564fb80c513a9121e57f8af5090e2c22519c0911466357250ecb45023a2d9a4f4ca7f1de9273e04880df1ab9271603a8a40934301dc4d04111939e01cc6ae89cf13d2276ca1781108a232d0c5ad83cb1659132e5288b8f16aa144426589c5164a0e248dc904e938b27ec265cb25099514465288b8f0a22287458089c502462bb40ccc16f033127164e28b01823a048250ecb17109f0474580451193f6286c50e84cb12b60c3481f839f1056213c8bd8511062e27425d6c993023a266a5ccce4b01ba37d25c7cb7f171d2e5612c8df49727281c50983cb14012e3e77a88b914fd29467958a5115b91ede2ef87b70fed117e22f8b0097170e2c1a3904e96ff070477a4b71a20a22c25b0d03f1ea63c0c107940b1ab92d560e28ef4935726ac4ac811d13792b761c58adc818f000c0634b49a1821e0c33c8974963f000c777464f9dde193c7464b1d9bce3d04133903a96371ea434a4ae784de3e7251ec0c114792b7645c904e946701d40398a32917b1cec45e4a17a69e285a56cc2b113b91a06348915525fe1a049478782958734ec06d8e32937f1d1c802480986022022352c3010d490e5e1808397137d2b062d2843492d301d403b896885fb0e4417e46ab8bba1aaa552c6bd1549019e29180669203083448048f188b623c231cc02d0c71103e009840e915b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc2888d5d004e419c04b8f8b041a07246fa80db1c964f3487a85e520b20a9623883008393180c6ae845308ea11dc830905912ee1af42ee87ad0e15025e8068057026614446ae8217126237d4070832520c1009e8068057026614446ae85f920de01742298bc3045a37d40ef9107012e009c02490591cf20efc1528fcb039619a40e48f8b21ea182402a82df0fee5044104903f056e0aa483890350bce0ce216fc1cb077e20dc3d083d501e251e483841c98266015c8068bc31bea437416f8e4a8267015c837805d1ea604cc83381c91f16115c72593cd1f9609646fa847508ee1034830905910761af420188910d31115e7a9813320ce07247c582070bbe015c837805d27ee1fdc41b840d1bea00c455c440d8bbe114c23a847720c2416401c840c839341bc09990670c063d4c2ef8057201a017422981c91f9609646fa847508ee418482c86bd0072100c1e88835107621b44488aa50c62392c22b8a268393015c80693cd1c9630746fa8b1104420724192c6e5051104ce7a9805720de403402e84530dbe04cc7c582a51f9643d412c8df508ea11dc8309059064a357411c8288864b17ac01c820500aa101447793ee854b403402b93cd1c960a946fa82df8dbe32b465780db01ba35748308ef5047210bc266944f012252840ac814d0c1a0eb48ef42a5983a015a099c5ed0dbe32b465790dd0446184456b8e4b25fe001c1528fcb04b237d423a906101be357420e9445231a04cc7fd42d9949a131452542a5a212184411181d10bda19c4442928328d21c5415241c981ba418202bd06f201a017483682df00ae3f2c130825b1bea3d4c4d1878480af41b43328453064a08aca2d87db0b6e441c83385bd0bae17f47c590590c0635bc83881c9077e392c02b827d05b21006105903f056a0aa42008e7885b31ae433282d927dd0c968368cad195e3d4c133832485bf41bc8368665201a01742298d5d0a1a132c7e581cb04c237d45e190670bb2180c35c853b20b225dc16f802d158e080410a9423207e41c415486f9206914ee5e19067220e11cc10b90611f1614be205888e899735742658df5084232b465784228a1b3d4c836825b1f96099c6fa84cb995e32b421542df9aba0b7c82c4457844201649b092ff2615100681a833987aa1be497e4227844e28fa190c059011d0256217809485c7432435742df92ee1c2c421838c85b31fdc439868483c7468c4b940c1845a196c29d81df220e0ffc39f871f00924164838862d1cf1025636881e280cf018c476405d81820c8404a8067201a01747a9822b126101766578cad201a019c01d80b705be419c051809d02ea424c7e5805d20c20b6436680c911b6489c87242d98bbe4184725906f0d7a121433482792176227444682e30402084455a82d9207d0b8e30184010c623e2c1ff8221156d0b7e36f85ed09c901768068067007602dc04e8e4b0146424c7e58593195a32bc37282df00ba0b8c26f90672762515482c940b00723e2c30287b721fd019e6568caf201a019c0228931178617e4100821720ce069483782e320c21af48378f8b008a424c05b8fcb21ea02743348e4b090a1002171c6e509ca02da033cf5305c6419c2ef8a2700ce41846ae900d195a32bc49d800f067210dc02385f7035649041fa91ea8673102c2c980c9072e238c366905920de180c318888b106e12ec38542e386724032033cf53201a164c372806709be236c3878d5d0672419c17185f5276241c43bf90590af2515404e80b7008639e420dc5e925521e62171ccad195e0b8c34a4339995a32bc42c82e38f52061477a415b8d9649d204ac321012a00ec806815b0456268c05b910720e22adc55a905907fe04fc0898e7909e2188c01b850c82b70ce47a9405d840200ec6568caf05be419c1088207207e3e2c0a7918d00ba056c047927f08360b8c2984339a0da00ec8498aea85bf1bac72c40c989760b7a04ac3210182357422b8045201a2f0c83380950402083410a9423220e077c7c5903f20e241642dd85b705520ad41df802d0fea3f2c81a8e791c96072c04d80f10f32014c98240959aba164c836833907fe2f0c83385d9008a424c05b8fcb013a392c02984cb1f161814441827121fe1adc31a87fd0ffe41643e0886f0c66025435f9060812b011405b8175012a164c26f848311260324038818c8997011405b8013042e077c22cc5bb03f50ce620390591786419c2ec8045212602dc7e5809d0cce392c19c80df20c10ce627184db0d6e1b6419c848320de222430182790f7d115e1908f5320da32b4657825b1f9610ae050835883ef037c72540679ea635746568caf0402289c102820f0dd63e2c81f84df09c61844215806707e607dc298438d8d724fe219cc6b70dd61b64833906f08124fe20fbc2e303ed0c8619c9059071a17dc19084570fb64032190d00d0672416422c8973009a37d46ae8027071a17dc0ef87c5042e08a41904459871a37d47a98d5d04b23f2c9e6842181b6392a1c6c33920b20e34210900d0bfe1f6a210d06d08b237d21c6d06d071a4032190c11f06423e2c81f82b11cf21f2c3899034871b0ce482c8df5071a11640268973039e35741e183ff0182164c6568caf06fe418421090670bb2132c725852f20de1ae42118fcb111e3e2c031811f2219108e053835886ff108c6fa432189de0e1408f903f0642) (ReplayFast.packedGroup 6 0x2044a0458387f243322c0c5830b022cfa4ded17f1409253e4c68071129d26861fa83f909b926662a8930c932327440388a5686f72a141bd8ab092fb0abc8bb454f88f2307423d4119972e2782041c54f0232020c9c3448b898a122a4bbc5c70b9a1ab44bf497183aa47824b2c6b9204125866788ded042a380a4acc9e712be4eba1b4c71f06621dac3b68dcb0c8207741b449558c5a40ba45dd39911750e8e25383a2909b25f4426452f8d7a14ba184c04116790c0e1848302909f13b4427438d8bb20e3209ec13d230924b63c5892c868b086c1a2439788ee0e5a279d1ad09e50a66092829882db05b424c44e581661392495c13f14c5237e46f8972921b000c77d489f89622be22b0c795219d0d262b1856106911f5e738901909e240ba3e1c4f11d891d160e99303113d16262b18561103a0d2222ec0031e21015e014805688b7330466a845b174d0e8e06183a30f865012091c3ef095a16242a38123018629d43eb922f0e8a1172480d25723f123be02f90e891c700e455c418b816e490404e85232189005e0b880170032062a00bc17103161fd4004801700b21072182cecf0e8e3b22181c13f060a0c0c55348bf8282340a459c36b13c122960708d82913b0c144754899836a481c2d44893966a12b45ac48918006343a446c969148922164428d8901c2394a442c0df01b637f2421c7f10621196e32d8842910719ac890487388ea138a12cce2b04b2387a411c82319cd1aae01686aa90d7129c25d8b04909f05cc2bf484d93320c1c5514843a0b635542049050904734ac12c8d168fff1ffc6e941798162374a09ac13502f120860b891a68fff38cc06e900285b719c416d47f580264c1a3eac09d24911eb63d681928f83374c07090028f7f06cc0c941638a46058a3dbc74d1b391eb60c8817103891dc68028fef042a34ea3afc15725e516567998d3b0426401222bcd3b08ae400a217cfc3274e37ba190c05b117d025601f8095085e138404783210b291d566838d9d01c23baa2a6c54d0aae1bda394cd2b1ab20984673448f891e323a38dd43722b61fa238acfb52076096c7a04711884235da387c4c311c51b463688d491ef51b4636882051b563d02368cd170406352a359c191081e15dc1ac46af837a1d6234cc01d116d199e7a7825b1f91196e32d90530816354a32dc403080a355a2cbc59720c5183668b8d5904b634aa304ca6b013a32a405b804326ad1416282905c8bdf3f047a2825b2099178e7238d8504ce387a27fc4ff1f11165e7a5825b1f8914ee00e818c8a6f387c12d8e2a8127024c9b0450da0ba3d241338dee8a0b3f0c12d8f4889ff3c6412d8f66899b1dac2f786728997061433a840089032b0c6e9445781be38ca0a6c159029a14c2218c1c5163d10862c8918a883b4824862440da41206ba200c8a5012d0e0630585f30cb90dbe3598677220a21aa1a8c18909fd0d1601f94408673191417b430181a2079c41042e3870a25ca152c5190939081e3328a0a83cf0184068414f9956326c2788bd0825f41341c08eee818318241a89410812f06142bf405d83a6438433c40578282040a013d00d004e025c36680570a2217e46ae80c120ce0174100820d03be3e2c004940880bb403404b80570a22357402e812f1bea0a9402e8453201a009c04b80570a22357436685f90182419c0f38f8b195e32b416f8fcb20b2179413789e90515030630580c0825f14446ae845308ee2f0c498905920ce085c114812f0bba00b43858f8b207e20d441d883d00aa18143884057804e403404b86cd00ba32b46578f5300ae08045b082e31aba502c7c5820720ce17b420e8b8522c610c4217875520c214c419c8fcb172a00ec0a742e39ea619ac366806d040a289c1b78f8b0c16437417140579ea6025c013900d00ba015c6ae830120c20ce47e58b951ea611dc82c85eb00721b34144823920ce523c2064339812e4f3460e8b988603025c013805d195a32bc23a8df5272a0b7e33582db90fe04ce3b7865e80af3d4c013900d012e017403682db1f1604cc83084cb1f96015c0708df480af00ac366845308ee41642f5840507a220d43d980df1c963bd41458057151d04ce0368f53012e017423a8df5272a025c02e84751bea4f3409942db804e025c335911b201904ce5888e4a812f143402e900d004e41b40999067012e0b6c6ae822b05be441c24042df84561b6414442db80ba4034013906d0266419c04b8df5060204cc833805d201a009c83680971bea108480682df004d025e2ec845322663f2c0e58667012e3d4c19c82012846441c8389059077e0b6c6ae940b1f16181420042db8402441c82c820d042a1c2c7c5903f106a0b6c15a82a90fbe39e481a834513610ce604b8f53008a44cc7e585d906723574a05822b1f16441c82c828505121adc36c90610806208c72589b70a0a520219cc0971ea6114c0f38f8b08ae41844808339111640fc41b82290e16441c82c4457a2663f2c229847320b2179413882df1c950ce602a86051202102c192c88911221ecc3de940112160b2c73c82af20690b7e36c913683cf085c9ea8e4b01be14dc1444133a01a009c0998df520da079c7a985f3045a288c33b892a83cf40340138133039337d4133906c826741b45e18f53012f44cc575405780aa3bd400e904f04de0b340f34027a01a0174229906f00ae)) (q (ReplayFast.packedGroup 6 0x2864a3894730b7616f431483b307524304195d123123a246c58f8003121a3c2c2b58341145e085410588911d4a510c195918c8c532864a3885bd28e61e143c8878f197e285c88390c122460fb40c493570ca2288c4c8801116d218a49988b628c53276c3148a5104be39c44aa901894a3398c7d0862d1f55288e0088b66944340ec3a3906293b7276c8134a19a18228645c682ec94331e141d991e9031d1d763ae9330942f0ad415b8a17008a28640a249bfa67e26fc9984a19856a0ec44be4a17856a0adc0ef8ee30bf20ec4943475d8fae09a43ae49bf94421d72008c011142e097c80589bf1fdd285e7d58f9b0e8e3e924f4c3b9076a278e3c7828893b7097c7d249bd956a02da4bfd17f16bd25f60c9818d126251c42fe91e8818f0bc40634977841250424a4ca171d8519de33b85d4928f44444be4007800e276a4a1c007206d020e00380828e8b001c3a24369800e0da2266c00709991c46003871080bb001c02e4339800e0ce2210c00708411076003841c881b001c20644a1800e12821b0c00706c11a3e003868e88c7001c23140cd800e033247ac00711e91cce0038732866b001c19a493b800e479a3bec0070ef924960038abe8fbb001c3ee491f800e4822294c0070a5105ae003816a922f001c4f14915800e411a079c00701e5244e00391248c8b001c3224673800e19ca320c0070c812446003924c920f001c5c144a5800e1292326c0070c992416003928491fb001c8f548af800e22ba289c0070a2523ce003910c91d3001c86948e5800e438a46bc007216d175600385d48047001c01148cf80c6090a45dc2af06ad004681380111ff121966898f1504123c7a107c265041e353c1018d20841f083c1028f7c8eb7145429181648a1b14347b082571fbd1436132825f1e5113a6274850c86970d2c15f471d93ba0e3a274c4e904ca09a46d946c3a04e40141348dda8c9f097c7d0463b941e04745ad462184ca09a46d74129a88604a22adc55b0ec5173605980b50b9917466389183179d173600392092151171e6d28d9704ee367a2e0c8e515ed14f610b9470839307247a98db904d23d920e4c1c904ca14f22c2cef50aa73a5412b8ebc8a7b098c70244e99eba098c6fd44bd9446193a258cc19183615fa220c9bd14310fc622083f1094e12c45a04441896612f42628b3687e32d4425d8b38854b1d2c0e082a513d10f5e01e91d6878b000c78343c38dca0cda199c4130b510c560e981cf26850b760da935485a3001c0e993028337001c3c28ae10aa62c8a080c78f1845001e220800680231d1c81740078022001c080819b09a20f5a0cdc0110e39040600888e90d8600441688949128624440cd849f07ad008651f801f92ea0ecc45b4019862a0a9a008c8650d860b440088021003e00649ff8101016e069c9b181b305ba1e6c3bb82ed0dda1b5c4bf42dd803e004405b801900421b0c9ff85cd0b820b7434a83f1024d0b769b181b10366069c00c80210d86007c00893ff0f5a0b743c241a782e206d40c7410190ca001c080858509921ddc52741018786001c8aa853d0666006401086c3003e00449ff82d10b1e17342e883c50b8e13a40d9915b054e07fc3568621020251dc2ae9199034e031a313ca3f05761e12274c3c3000e4554168879b00320084361801f00224ffc27488f3051649ca29ec0070b9a171c35692fe89d31b0c48843338786001c8aa801900421b0c00f801127fe219431d877727060a2c093419b833623ca168c2d10a7a0ccc00880190c4e023427483c322de1e1c5d2875b1249189e00383c30c4d13a619988d6878f100c6b142d185a217342e088bb0d2a233c23a828b2426250c4a380070b1e0f1c27484c51d8e40943bb8096919f22ec00f86c3119e004400c802127fe1c7443288d38eee049a467c2d1051522ee16888bb0516001c2c78011078e13a4010801f00320bb460793fe919b48c417648bb8a020b441998007015e24ec2c28a91098e1b0c46988cf06c6233448388fd120a22ec85548cf919e245c48a89131176428a469c0110032001c49d8a91098e02340138021003e1b0c9ff858f07860f1c2748b1f0312025c3ba828b1a764cc448f807511a5174e1328f3e87e31b94366897e8637025c1f642d18786001c168893b22aa32fc23a897685a31e2c16880190042007c00886c327fe17442e985c1065a1c7c496831b054e2f1c093431b8f161c7c0a2832d239224b400885c10e6e0c6c1d383f114a10b46168818e94a31b0c00f93448667001c2c78bbb0ba2008436182a7066529368068fad04be40c2199c33302261c7c1604a4b9f3e097c8094a4788ea169a1b9ca7313e60dcc56548b386da22ca325c3310c964b22520c7870d2232d251fcb0b147e3d9412f8f2e947f095c1328fe492cb12cc2568af28d77259480e90270d7640a24b2c9650d7e1af4816496592ca407a519c1f3292d28b612f8e1c944f289c6bf82691c41289e13282631b0d288e511826504c6368a511cd9304d23a4a510c25d1cc613c47d04a1d84c609749684a179d1209947654a1584d240c24fec25d1f3d27ee05392d321ce15fa4bec2b112f91ede51689748e9b1d349c887b693d3457498b84dc93b7193412284af25951c3e8c88dca819303243878b2b096e2d024ebca7f151927465b88252939f1afc80249c599b233042788bd89283) (ReplayFast.packedGroup 6 0x24ac15f87b105252abe0af8aab84ae2f720a3c5f9028d1d263a48eb51b42095c4988e90954f2a9c6e482691fbd2a9e12f825d1c0118863108b1c947b40f412e8dea941b3f8c83482571ec5278607982dc818b28f450680c513c12a966c08d7f04ae361254bc66f152e17d434a45a18b4249d22cbc29303190d3e969834f144d1436286859687870f0c9a14aa38826169a310c6211bd2098c7a14a9984be3812513d2d30f5e447c12645e3944e178a54ac27b1fcd2a4e00d800d016d2a465738ffe951f0eac0c94a8d951a097c12b8f54951b3c8c1328fcc950b00ec021815c95070acc9a64a15a01a28546f04a7f926e1e0253ac6e30b09298e680825719fd298660b895f0a1128663bf8a190f09294e77a8f1104ca3a522dac5b526d225d2528c059022128460c68ff1031d258642b811c83c3074450840e383c2038a3a7c6bd0e9d22862de88a08ec725c43b1410ba47e042a39ec9710e79066e3c4819a88c725c42314863849e25d2105c863270507e610581f88fab07444b0467783a619da3afc0450fa90896112875e9497075437f85d4945f23a42bf409584660252511c971178d2626354898894331dac49d49ef91fa1e023cfc5a70a2a16b4768858d0ede05dc8bc8c0f0f3e16d42008bb68e331c642ea499b82e206d497b49958f1a16ae16e81a7008606d476885ab0a3a49ba475c40f06712276578807513291ad63cb86b4860727bc68a42fd913a0bf418188ea9297057c634825f18f90c0e181899a91df1114477480ba1b2202c4a54a1780d6008a508c90f12c1281623e92d3066d275e7328fb91f791c5638a89d71e3e09947dd49d784ae097c7a149cd981a31a41328c7c89af135c0af8ca504b630424e0d105012d017602e88189323374471880dd1fe922969699103107d036e06d88a5005d24d605384d10b1a24d2451c8a3153124d696983590a3e24d2452c8a519e5228e58089e081b7036c4514111a46a0444046411b8236043c011498b9b323b0c1318e8886ff0dfc830498987f225f631e925892cf4c3c24d4961813a018c011495d805a1d3a4aac90706bd25265bb8b750afd240663c8c7b0afd058e28a81628cef182c33b47378a7e1d1c66b937c8ab71cdc2ad48ef91de240404648ef80b223ba071c0e304e209f475c493f874a03542268c7f0fe9129e59f84bb094e2d2a452c0dd19c1036e06f80da9147229471c458982de0db486f88270b12228a31dc63b167d13d62a084f481f703ec011492b8ede0de2460c5d90c0a083431840db9c72036c6ec487194963ffa20cc87108311b1636293b30b351d8e28a84eb0ec522862e184471221217630e85d48f2f18f49a4474f8bba100c30188a08b9b17e40e781850f524ee447e8d66897f452425f450182ee245a27ec1710b9a063a183c2091ee5047638f90c0821739d4280879a81cf2d940e087970b1a13f43c8919f0216145418380e713822cc403a892b1a220ca43fa8edd127a08ac2c240e796ca13f44e18b650e9e07048ae80e7023a048c5a384c916ad039e03a81c1233e14743c8810b12ba13f4073885d273a281450880b1079637e49148d6c8e9f1e440858b32860f2c5492540e78f2e2da40e0919f0f224574264849f0a66147428d85190216286c8ad946326c605c4862944b060e02bc23a8469082602e489b878526c242bc3b687070e4a018c47a861d0c3e1d3c46087c701ce01d459948f184560a22431c0f326ad205e4af8c1722f2236c9a386710bea17520ccc36303311eae0bb91ad0ede4dbc1ae934d183a0acc86047719c82008a3b1c6410e7b1ccc3b1466191aa22d232cc15f18d2095c6064639969202844ba4365856a25f2188c43709aa1e6a167c93f1baa095479a42c9929236647618e8904aa262a00cc17702e60062149c043030e46fa0a2ca17028a0aec2fe871f05625164a3882930f1e1dec1b282cf12ce1964883839113ae3fac73690011a760b240a08639106a20e4389881b1ee60c4430887708c73401c39e88f10c721b0c1ff8661200519661348ecb1fda351473883ab2026218c02b42cf86ca05142fe94710562373c50b814505261dec2fe947106ca1e3ca2c871f0576374c4b383911b320eac4f28ce11b16375419f82c9059e1f7c40b8311042a08243618dbb0c23184432c4365828a0a4c15d83b312f90a4e0a285fd03be002ca3894590e3e0ac415d8a1712fa1eac16a948d004e0d944a783a70526255412e8fb2929f373c12e8f9886cb05142fe9471057625f40e0802703be002c3d582d5291a1c7c9e5836526ae18a41a1833f024e0e9c7e74629929e26221b2c1450bfa516415d897d004e077c00594710f560b54a46871f0562285c31483a705260d9412e895486cb52343f3429387220d9412e8d2919f2349c69682c9067e0a4a1b2cce319be339466d8ce906860b24149c29306c918a618789e504ba18a2431c2c9067e218c3e54955872236a46e68d911bda37941d3825f02820d0c6fb8e0505920b3c3ef88170622258410491091b7d24f6a46893c8c533e6c0a08e628a07376c12e8fa4861f338412e8d24828b18a42fc893103be01240a287910f16255488386290bf2077c0248503001651644988a1712fa4d5c16a93cb291a26fc5b18991139a255c039830f1a7126460388b5c92ab18a42fc81df009224c44be83b3028918a650b8785197e))) (q (q (ReplayFast.packedGroup 6 0x1dfc3b58463050e0b1438782bf0312010c08983bd0772040404586df0dca0b940139461151a14e408a8a63033a102c5214287801a1dfc3b5856f0aea25c450c917914d601143e28973126202dc141939b020218f400d81bd03120b0415382e705ca2624121808d03c728e42169025032e129a006c5f50ef61de400683bd1dba06f40d9818514d6003c60e82870d0e0bac36586c7084a0cac28b852516d601140f1893111ea10cc0468796884b1b1c365800f14d6145428f84eb0fda196421988af008a24c404686b486570bac2fa877b0ef200341de800f09961c5c45742eb8ef600341db8c1d077a06cc0c2800f0bea1de476e828706560bac920804513cd0bae343877b0bea14945b582b112620bac47a432b8a3e13ac32c893b056224c4175c97d0e390a1e53592750d2a2a5c14393eb24ca163c02286590afd0a1e54b80e395361094042cc7518ee1ea2006c7790ef617d40d280e3038206cc0c2800f001a2a5c40b8413010a01140f18bc30a220a1c05b92652482261c3fc8425018a2efa042ca97065615fc034c48719590036071800f14d606240de85f5034a1de43bd868705061b7c37292f50e46009c00680b700365184034400da5ea06240068047086e01a61d3892b050605140de81c111ea1c7c9078527057a237439d855d010a0bac034848782be095c61340858e76021430e40e38bea06943bc877b07723074143848726ae06342bb84df10b21a5408086e514d649040a28ca919662a1401d8047004e10dc53184f7057a038c1728e9704ae3a1226fc487031a15ec2bb9357050e1dec60e85f5034a1de43438a6b248232a450b82a5854a2a6c2128a8c890f0aec02182870ef630743bc9241155e32b2195c58f0ae215b42c683f11392327c2588257189d08562b89240803f007c3bd82c882ff08540bf42c981960b2400f93430cb22dac19582c4879f1ea434a83b38eee359a164c0cb2686007c1d8843f08de19645b58c0f05910cae3bb829285930ec40659343015e0b22104c189058904563a48eec819704542b584df079e031c1d983af0196278c1418209013a32a44db87e906560fec120915f170222da104c58f116e08242d087770b2e1262104c4450c0e19ac1fc40cb8f5615ac26f83cf018e0ea41d983af0fc247fc8ad80cb09fa0a24243871b0dc614dc10488fa89fb0ea41d990a90a5a1f8408a84df05060cac27e915f0b92173c356432b8c120f3a08ac4df07520ecc41f884302e20cac08a4843907e15ac26f858f0f220f3c06383b310861bb45358ca9116e168454d85978ae615ec2cb484388ea22da41fc3b30ad6031c3bb88b68ff3027405994548f5715ac1d4892a87f3125c24c83f90dae1ab22b5c3cf09be163c60e80c707661e5421544df8f220f3c06383a907661e3c3d5856b016a137c1f88a8c8ad70ebc1d983a9079e1eac3c786b113d21e44063856b0af615f404f818702e60b14279877b0e4a1c5c33e85128ad70a1c358818d116e1ddc3bd8ab1052625c492185230ae622f446b856a8f571eaca3a479597fa2f741328bec8eb7035485784fc8a8710d411c8432891b191c28943cf818e0ecc3a683b315850cae2bd848d0359031e1d483b3075e031c14186e30dd21e541e7854328e2508c45d85bb0b7a0caa1e7c283158d07be81d82611bcd031e1e7828904560ecc0638891075e0ecc1d483cf0512031c3ad8217045608b410087f9107e097c48e8ea5121a01541c881ef095520fe1d980c7079e2c7a3fcc3b3079e031c48d47f188121c2c01689ac8eb708b448d8b1f04be3c2a330cd791aae097c69945c79f0209747b444ab859a210c0fc406b91d222d403543c197ee2dbc5fd8bf5180207f635e895c818f17e406384530512085c115822d079e073c1d483b3075e1e2c3c887770ef61a2c50b82870b8e11d423b846f078212ac49581fc89570bc414e829f122a144c25588bc8783073c27e41fd87820b040fe8be905250f0621b87b10afe139407c82a711aa198441f83c11d3e3be46848ef701c617921e0c939018a0f0470941fd858207f4149875b0e122fc22e3c3b3079e1dec3c58289042e08ac11681cf07520ebc2e3820b125642b40c982af05e207f43f887091dce09746cf4709a67a1c244c747f19d763abc75a87472679171e76d8eab04ba366a063c289042e08ac1168201079e0ea41d983af018e1dec3c88777142e1cac2fc86950cde49d41c882870ad6366c2e38d9519ba36946d08d9f1b4e25dc16687470ff115ae9329241084a2a6c5fb41ef95920aec1c880031dc224344488ea512363c2c2b582cd00aa181413783130fe207ba564c0031cb5031e1448217079e073c1d483b3075e285c4958ac914d623a40c682af018d2b260c9933b22252b1e462936f17190f3e1e783b3208a2b0a1e7c3a907660f3c561c18f26de05d412643cfa8ea0f3c0bb82af0319109624f83f1084a032255fc5150a3e10ca55ec5f9142e077a546ceb31dd6095c7474a2d8642022a45dc8bb2359039e2c980e6942f0124022819290cb3d6c132908e8bdf148c28f84ed142d01ae28c851d00d514de54685ee841f38bc29b82651459082638a86d1041e2aec432820904be3c6a282c505157a097c1328f26957b3f6c12b8f5c9577344c12f8d1a945b28b47174aa59bf609747ed425984b22a9255cc03904221d3a558c77b0eee) (ReplayFast.packedGroup 6 0x73c15d8286832b00140ca82450462441a122c005009a06542738973039e441c15a8244852f147c2738515000a237c88381150c8621a20cac00509ce06542758973039e15d4883864312850456273815f12960fac08a4195832a0abc002804d09ce25cc0e78287a20e09162bb84ed0a2a064420784731282008a0cec11305810656002857509ce147c28a819511be1e0a0cac005032a441c10083ff09ce320c6328c6318fa1be41f5811502be21a4300864318f21d1c2ed8633101a1c320cac5750cfe1e0a0bfc005220e19fc02684e712e617fc0e784eb09da148428a894b033a2e4423980a118ea008c48c89410ca6087433b9171032a3202019c3431919001600282af05760ad428f8515006608f421c851102fd08f62f98a2282ff001407bc2bb07c900ce07b80050066051c094c19d172100ce29085150252147c219843901ee04540af803303ba086c5c8819d02fe21a20cecc6904d231f2094c0f7022a057c00282bb006615d428f851528b610d4094878281ef00cc07b819d208a252a10ac21d28e5067600280490066147c28a8bc3087208ac08989bc81ef001428f8515028e03dc1168511087103de00280330312411421f4005806615dc2ba851f0a42148c28a80050bfa0ac415b819d0872435410a85af01ee2f0ca38815f06be252c6328c63043a1954003848906860bdc4c686a513050856002819d0a2a147c21c857718d208b4177419d800a0ac40ce851118c631a415b85fd0066073c2bb851f0a42148c28a945928b6086c2198c2d05ee45c40ad8c810c3a21a4472815f068609cc52c419d800a17f43ed8c6918fa252c13480f7172105fe0ad861c82531b749dd41078aee0632002c107000a320a083c5af0aea147c28a8bc30f2610e2002c5af01ee00cc1ff85d1179e31c43118037106a20e43d987cf179e057c022894b24ca24c45da82010212041c00280f118c60aa4632848928b6086c63c8c2d0c0a09c40f540f7a08a00ce2bb8033032200cc07b84c7039e15dc2ba84ed0a42011423a812928b625b4a39821d045a252c050818d004617bc5cf843d0f060ac40b18c6522e212244c0412981ee11d402284d5039e13b428f8515087223c44a580a10252008a019c2bb0aea00cc3c14129a9162312019c2af056a0aec07b81cf09d6147c28a85f908ea051c01984390c9a288c3388095822a057a019c2bb056a03dc23a82af09a6135422983ff012a14445c88c71190631946318c790bce00cc37c8747052e0f4208acb9104ba31a207bc51f0a2a10d4a2d8432804b2aac5f6400d803e4ea2003c007004a19c400680f7074e24a207bc0070196009443f8177001a0b545419178800f00940e9800d000e4eec0a58013001623cc15d947b10fd001e00693af033a009433882870d2a0bac00689290bda17d410a93ab11b64d1ca328099030604540de8edd03a61ddc1d5817f04a64d3407b8129048a12bc003923482534eac08a92c7025105fe00580a7015a43e42bf851f047a2ad40bf423d8bda08f442984511536230a175c78b15c10a1e3c7828682ff05fc52b412994ae04a40bf419d8652051400693af001a05141d8898a81332b1416a81910aee436a012c099001a00943bd8126804b026400693430bf22484012819d0d2a0bac185825d18d21ea40c18ec28617067404c800d004a4d0c2fc869512422e443d481831b310bae04c800d268600940ce85f90d2a24840af87a903063a9a172cfa504ba40120cec00d01320baa012c099001a064c1728099001a4d0c2fc802503be1f144b989bf03262cfc058933f1ba207043df8ac5072219fc4e585e706161dfc3c5863b12fe067439b8b628617064c0588dd31b8237440e087bf27964cfc9a186b70ac214d403b89e528b6086c2818dbb0e8e141c1858b5a80ef26d44ab807113710096006809926861f149e58973137e2cfc058933f004a00fc0ed89e51396362c670810912c6179c03b83d30fa50266065800d067e064c04c800d0e9a0cfe1bd800d067e0e9c1d681bd019624ac1d7866d0cd61dfc9d48511057637346fb8341076e263c6778d8f028228f21dbc341108d0ebe00680cb075d0dee00680cb06f61dfc3b683afa75217e40a282830d290dee19f837b028a28721bdc3a70196003419f83ad03660dec15893a886f709749d485110576085c17883af01620dec50343af8b8e39a47db8d2d1f620ea638987cb00ad0cfe065802686570cfc4a742eb8f1e049a172c3b1024d0b265d382da854b309c614857e850f00349d74215943e4eac3a393af076204566e88fef04c63cc2080c00b029503d607c80f50581038e1948144801b040400680e3075e009c0219093075a27c42a94101801a038c1d783ad235a09544f8858481c7307400689f101c600341d889e681c7003419489312231003600689710202236c08a82870bf2011447e877f0756038c0c685770429067659f863b097225fa071c287001a04044b888db0bf2061c9a385d524ea01140ce8edd01c50a1e0ce8c1d001a0b244f3419d822a0e9c080800d075246040c6804324ca25c446d877f11fa17e454b8c1d0b420a9208ac00d0202236c08a80cb0efe0ee42ba856f031217341624115820200344b888db268e0edc76e83b5030a307416485f9008a175493a80e3a4ca19bc07141018f1e307408081c118b50406535800d22f2)) (q (ReplayFast.packedGroup 6 0x7c417484fd017e0fec0b684970cd61ab43058059048502fe06a83bb0d621e2c48a855d192202fa27ec6db0d9250f434744f789420d4c4f880cb09ba06141da817102ee0e3a26ec3530942001c15882af1262137425284a1000e0abc1a989f109ba0a7414f80450bf2004c0c683ab0d16144a26ec0070d160d4c25085f90f1e0abc0c683ab019613741e787b109bf307449544dd800e02cc2b7825106f22a1c63744cb9c7a38dc2788e0686a7128415784cb06a60642265c4cb000e1a2c3bb84a1028a1e2c3c882af0bf2032c0c983b10f7e0de40c880f9081e12e40ed848d023324e499e8071023112e625c8ffe899712841578a8e897327f46ea44b38ef6142216cc2d927ca12cc5b244a1803e132c25086710196307425c44cb86aa1eba25cd465020e197a1a9c57d0ae215dc1a990da895f028490f4019855646b40c691230b960062253c6390a11128606589750a1212760508364891f34bc1308cea8913045c4ce44878a3e13ac42e446390d62bea22dc32101190c9e193855a88ab1a8458944518d22001a216c177094110964d589af00e2254a200c65519f50f9610e861086cb28ac4e6835886b702848828679012d0cbe0c2835b13810b3e053809d11f106fe18b82a682bb0dcca06836b114502ee8a281bf193205c40bb91bb068e20840ae80bb037e02bc1978365059d05767958bb302ba43b21e9c05911d1057619780bb9a3e044c0df85550b1a064c0c692932112057454280ba8783073c0e989748773259458384c315e10ede3c1877f12761e6a1d7c0b3031d0dee3c6878480e722344b48073134d0cee19d82c086bb0114932423d941a08f412f82651e590d0e3d48d6708010cfe3068abb04ca095c69a430b8dda1b8c2744307949212dc52242ef9c3603746d442eb9ebe098c6ff42a1a0fe097c7e74297995a309c1328cd4852b41b483390591f1618d46ae42459e921bb47a9423d8cce2832118cc17127907be86081bb85760b52001c3c50006224406f8e16834b06940dd826104d23ed20ddcdc304be07ba0d2cfbb1bd2097481d417f911620dc058870a82cb17742ed85d92115058e0448e3482ab29ac0e0890482a3268430e414f9a760c1c7f74107972231a41318c0c81ef0ee406583b4818f016401140bb864223a203bc71f12e22492036c03302fe05445e7807709ce05fc0a885af039e0a84057806d036206fc09f8033000a1bdc6388c83176a00dc08487cb0176283c4ff84c1184902ee27380050dee00cc6388037077e02ec1588c628177073407880ba80ef05fc0a88033179e139c0bf81510b5e073c150813f0066001437b8c71006e2eac08484530fa620f432b8c75052a3212019c5230a2a08c4083814f006606f40b24033820e145406384e7006608c42bb852100ee064415d82af0ec208f44848b6280ef041c063852101ee139c01981b30a2a1d2c0a78231178606243b2834300ed03de2bb8a17031a063c15d80f705d62af20a7c107000a08ac04885770d5d041e27380050dee15cc0a78155008a041c11589a3156e024405b813f0226114c23c90ed19822f645d58cd8820f055411881bb0066139c0aa810717860114057814f0462001437b81cf0ae6148429185150312058c0d2825f02be16dc05090450bde11e405c801d093e03a417c828b20921f1c768876510f614d42cd8c95109a2d6a0d2c155020e06245e1814f006608c427380050dee32f46498ccb170e2f5c2048141133d058e019823109ce001437b8c9b16f2123c6508409133d041e0a780f7020d05560a784e7000a1bdc019828b09ce15cc23f8b3f02aa1bb422d415582aa2e6c5d084551739053e01984e7000a1bdc2b9851f05161b342f886e5092a0c2c23d84e7167e129c0588b9c806708c40a78511052e058c2fc857709d613b429085230a2a06941778bc30a7a09140af833f000e031c5238765195a06340d983a705f20a9c019834397b232540a08b88806700cc314433f85de053c185c5f90a7a2f0c0e7828b09d6147c29086cd0c3a24ea177c2970b5d069614b814f0a2217e40e785770aea13ac28f8521031a06440228bc30a7a069430e88690baa0d7c15882ee834b15dc2ba9133034a0d74059801d0bdd0bbe14b85770322053c2fc853d008a063428884e7000a1bdc0e785730a3e2114335801d0bde127420782ef0dc62712177c4e7000a1bdc26e897919722f542788cc685d714841168217040217e400281cf09d6147c17582ef034a187449d851f016e499486684dd12f22fda177c47505de1b3414542ef88a6144427380050dee0f02175c57505d50a5e0a782bb0aea0a5c366828b05d7031c3bf4297829e15d429084eb039e051c10b822d0a3e187415d877f1276032c1454287819641220a7c69f01ee16bc11881cf0aee15d4022814f01ee0a1c1af835b0b6e028429d85ee829f03dc122815f178608c427380050dee0a1c0b18297197a324c5eb8c8b19962e1c2048141029e0d0c4c2429784be053a143c9a30581091602281cf0b6e028489191310b7a1f6c2f7414f978608c427380050dee14842918c8f029e326c6448ca10bfa508c4d1853d15ca2de424782f718621024165897a846308a42bb82b5031a0eb41424195877e00dc355880f106905fe0898162800b06541188005056e441c14b82b1045a05fc63e4231832a001402684e712e6) (q (ReplayFast.packedGroup 6 0x3fcc7c48a0b0cc619a41d04309893a35641f88e471e9a513c1429063040208842ef8f89096229ac18484a6896308047238f8907e23d3423984a791c6415224ece47086a037c24e905c87e30fc428484a3886a1276824906c89270a1421ac0cb20d90fc67238df301ba41721d0d2f51f8d0c8e2038973085e334a146c2bb051a1dec9d7428d8ef60aec52d427b8a42121a0ecc6cb03b2136a042c68b000e1a1c1458671010a1a2c21f4085810a1a2c00386710d0e06144e487a904f60a2c32c427b8a3e19ac3af80050b710216345866f0cd61a1c33685c304f616341918333051a0e840c285cd000a00cc4bc8084874301142c685a90a2a4902199c18703120cca161c5ad030a2a8a146c28d0cda19ac337827b0646163434580070ce21a1c91f83eb12f2154492f85a7030a0d0c44b851f0cb22e8c21a428d8cda19bc13d858d109e1a2c00386710d0e172c50483a102ee06142d682c3054e0a3444b42c384f60e840c285ad0ef60b0a1d0c66f0ce219b425887e513a61ea213dc66f0cd609ec94b868b000e19c433682f5244a0fac1d081850686104c28f80050cb210cc21a823928990a3e1f8828f14110e86337866b04f64a5c34586710d0e19b42e78a6b07e2219c546804511d10dee72b88bf1d8109ee33686870d16001c13d82f501920dec022857724810dee3d48033010909ee1bd868b0d0e19b433785bd000e19c417a80c9041209ec1e784b104ae057a1bdc68b0d0e19b433780070ce20bd40648c9d012e2a32191c499092a124c28c81850b5109ee0c28a8c84133d7c83082571fb906b651f9133039100660108019218251d200cc4a700320a141bd8021116e062410482c5125614dc0d6834706460712104c3a1094e1bb428280210032062400e82c5041e2e8c06f833e835b0064860820902ca0084253828511ee06b40c481bf0f0506b60b8875b035906fe16182c50e0606fa104c3a1094e1b5c11e86e90a1a1bb42828165004202d400c828504020dec35b8483088a181c85f915f18fe146486088b70312007416291770a6e087c1f485d70c0611542608631111221b413d41658042129c0b2909324ca083c1d086ed0a0a006406f833f116e2e8c1044165804229ac00c84a7050a08041d086ed0dd21b5c35b8047008600ec162821f218251d411e850d0a0a0cfc20581650c0618c4444886d093a14dc13d80df09064d84107427b8b6209ec13b869d0cca3daa24ec5050d32037c107448b808602da1d0c021147e0d2e05090e725a60a5c51d809714a5008619b90c10f5e1e0a00cc0190a12032c0e440198042127401080a128ea439c1a583a1075a00643d1434b858a06241a580f687630ec400043318aee05dc513432d865a0cc4142445b893a25d222cc6e9039111062208fe504d23732220c25d1531031e01d809d018d10be28d9298884b07242d284bc8833000400384750b590f4e0e08000878f10bc552826904be371a1d7cf571a310d4e1a983af1ac10ed61a9802f075f41cc204907886a70d4c6af840b20e90d4e20283c684ff08bca2c4235a6e2114c050800104fe0a14881822b046a08e41a98bbd08ee11d41d78c0117f62fa45fa8bdd15722fda1d7c25508de303a1a9c0a1000209fc142822b17be1e541ac431d8dce1382182cfa304be400a180c25f1cc50b9e4ba82ed28e251cc2fe801085cb027418042cb8596276c12f86bf1f450b2e4e79002853f402c817825f1f550a767d1825d1bb105b61728dda8003032c0b6800104ff2f945f3842a83ab0164468400181963b0c06589a501960fb40b689310402001c229847508ee3b1476381d50d6e1b6c3648ec91d9a177420186030e9e07f431880011a06222410d87b31d3245cc0f541d581962f941f6816d13e23b045f38931040217e402281cf079e0754119821b1d3209fc1e98e0c84ff032c1f680bf1d7e0b2c76486051d4e0e4487f87fb10361dec182831283ab032c5f3816d07da17e45f283cf000e11d476389f108ee3b141da893108a6340c0ea8ec71702037c0528e0c83ab340c1008ec9048607f44418ecc82db032c28780cb02da063c9b781752919070e39d891882db3b2c76182691b31055647483af023503b604680da81cf039c05f84a101960e443c5814505620c74860878323d21db449b82ed055e02bc022818d075606f44388535117205540b6835d0b02166444087c9038607540768441168e445c5b440ed837a032c17680af098a4cc43eb80ed04be1a0c4eb8e63028210920eac1bd0a6a22e42c0859910f6229c1c88b3f16c645fc251911704fe27620e1c58101960e442658b3f16c6122c8bf416d8942051418e80bf05621e0c15780cb126e0bb402291e9031a0eac0ea840f0c8a22f40ee88fc82ab25cc2ff840f053a123207cc45928e1039e25082a90382128415784a102da032c1da82e905ce0df405f81d50386039c0c98a1728ea05548f786b1156640b47d4825f2011039e250816d0562039c2c680bf03aa032c3ae804528ea05544a5887d23de035407c84cb0b3e202c22d8ac882db25cc43e86f681f31ac42c680f90d76516c0b6875d08321bda0b6c0d524be51d437b8ac91016132a05fc791017d03e65598ecc817f12841a989f1019613740c283b5055e03e40ea809f12620cd40b88007008a008c2be85710aee0ac44b5847508de17e427b829f0c8a) (ReplayFast.packedGroup 6 0x8ac10b822d003e0e9c01280a51f9e038c0a2820107223efc7f08f6d1a6e1814166805500ee07b2052c92d028a009c07181cf04ba097c0528341016a29b45388a6f0a7e131436293790c4a1a5c97f8a68816b09dc13a826f1f2e3e547bf8e271b7e235404e88d7041646840678613087a1c22052c4531aca41f47c6907f1bee015423a8477086e0ed483b85e5044e09241388acf11fe2b42012c01f074e00340a2822d0506032c01382170456114c358802504ba097c0528d65210241f47c6907f1bee09cc23b85e520ed0296358834114e609dc1378f96804b038c0a28201072200947df8fe11eda34dc7e7859d059a015403bc7fb0956206c3f3831305761d1c7f440258d623f3c54a8f6c803f00340a2822d042e08ac14180cb03b6038c10081cf03ae114c07b8367003e0e3c0db8cb327060aec05780b30f0a033420e867f08ea11dc05c8437004a09ac400880705023f8469b8fd703fa3f72012c6b1049207947c882732129007e0ed81cf0c8e0094207819318e6063400f86450562315c3af80a505ee184c46b40258c8e076c0ee81cf05760abc0aa81c30ef9007e0e7840f18e62414158813d0a560ce2006c221003e28fc167800d004a062415e82c5030a02d405982210a4e1a2c23787791ace213c32c8269074e098a012c2d1059e003405a80b30442149c00083bd1cea22dc348868b0d2611d41448077004a15dc8c0818702e61c5c42084f3120a23d419a86450e760ff4298855d0c9a0204a304025859e088400088b70d220ef4006828908de11d4349868b04d20b4405a80b30a4e00940c6810f000201dc07b876b0ef225c415f870f04f223d44898dc503ea0e9445a84cd048100960128d6685a3003411081c1083222da167c221059e0ec41d689e6859f0ec42c2400d801a0882134c0cb22f21dbc0bb8268858711249c542a5a0b63f6412b8f5a82bf1ac44f64025804a057a13cc317026e123473a877f12e20b1415f88f50046191408982e907760ff42ae86a284430884086828b13cd08f616e81a708ea11bc199422182c61ddc086852705160b0a0b1c10d051625d2086c691021a14141528a3e821b1a444ba8285093e058c286810d047a1b5c51f41638dd2194c254410d8d2e1a444ba8285021a127c10080190e4e290435b84530c3e1bbc3ba868102c617643328685246e0e320b1c61f12ea0cdc142820108a600ac0b1833f03fa088423682d084430cdc26b8527012e22da0b1c975050a0cdc5d18a5f04421c54107848504f22a2453e8a77061a058c4b7427984f209f47b5410d893e1a4419b80190e4e02d44ba86b707fe12a494686d70dd2455411e850d0816100c19f810d059e0b467ea82571eb10b3e132825f1e490b262ab863f1a990b0e9a1865908de025c88c42599046037c12c42ad8b222f8a152c6910dda25d213dc47508de0b0a134c37913ba0df41d382b31965098e37f82a70e4a0ab4246423986ce0d5c1a34227841a1fc2109c2fd1aa107ce0e881f30fb9084610b8e61045633f41168e81042239ac73c825f04ba3a0c6c886cd0bf249d422984771cfa17941378e7b102a3972108cbdb17b239e48998d9104d20b7c741420584f615fa101d3a9029602ac43f92d30ede0a941318ba9059107a6812901b080a351a0e3d0252036100c815417d95223dca0b0c05914be23b4176412fa7464012096c26719cd043601586650402088452f820f141613fa082cdbd04c23d9a02ecaf915fe27d45778123132501063fa8091045648a41ac8336805700ac803403d84520a12015c435005641a414586d720d900ae015803d200e085c249403d9f12401c0208d5900ba417401e802b194a329c07080df1be6391c777843503120a142118e7704523f1c014903b011f05041f84041808200aa02ec4a3200d01061158492807b401c1008492806b025c1aa835a80570c2401a84a3005500e62398031808e4992015c02b1ab200c401c8435174500e6184803592ea0b3c6528ca706b100c61848f4d207600c41088203200e418c86e8f8880630c240158d59207601647a68ca5194e00c473b80350072029c01e81050bd2071c83585d70bd6415421493c50082495c04784f905a204b411c933502c214240c2805c820b00ac6ac8309044e3e247a687eb0f6607a4097403d80723d340188e77006a0c240158d5900b2417434b90631fe6177c3018a9d0fde1fcc16287cf10de18c41ff840320aa01042fd83e924ae0b44277813f01de041201ccf4d006239dc01a8841061200ac6ac905d0d2e0cdc01d80c701de00e48318ff30bbe180c54e87ef0fe60b143e7886f0c620ffc201925320aa04fc2fd83e909de0412018c03120c600ac6ac803d0612016401c82d1007a0c2408694810472401a01cc975086a16ca018c3090056356482e8f4d0d2e187c2ef86030d7a00c43f9886f0c5e18c4510817d20d500c601e8f4d038e00c401c8df320aa027405b8187022611b4528929714bd05f61ff840309f64152015d05d200e084c0158ca7061232948988697014e4b4c45a817d13f500ae7a6830921ba3e24102802b1f8e0cdc1f883a1207608dc24943f184e650443fe87bd0cd2015403d84ad09860302109cf4d0056417434b90631fe6177c301821308164d7a1d0c1411cee06247774309a00e1a5c24e8d59086a0fc4723828506120804110823920ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8408e90eb0e6a06d45938a010b820e8a08ec0011da22c8405d89a7166a0bcc4ca8a0081d31d648568a3504dd02e612780b9024a28040748aad06e22cbc10189a702561adc1bb880903320bec59a8ad30e3e04745fc874102260b1406bc085277102e6000824f01d22ab40928a0106e202ec4d380b906c62b4c6648b3510660a640b440b98002093c0928a010176269c0748aad05fe0dc41cc839515a6209c41481770ede035c4128e3f214a02e42b1856911c243f459090e90a3e0b5a092c001049e03a45568149165e02ec16e8c37134e03f459a82ff024a1cc42a391cf000202ec4d38c37166a151c49181a713c20d9c16e8043036a1644127836315a61dbc0c58263047a50720a4c0e9155a093ca3b89a72146220441887a7150103a60748ad302de05240008961146e2c941134149800205bc50080e915a61adc1278b351502528c4d380bb029105be074838315a503a60b78a0101d22cbc1278a8128ee269c85188811062437a0b7c24f01d22cbc0b784c504e2269c8ee8b29215621d406b9153150103a600080e90176269c12793ed164a2cd2074c0010176269c1278a0104d205c409d81a705ba2d340da8b35035202bc07e8a8106ce0c3405c839d104e20ac4168807264a1f1c07486bd251509c61b684f484df01f4474410b8002042a135c001070d066e38f8971033509a661b8a0084c70c34424425d81960532127c00115ed05260008741146e215c3cd8c1680e301c45b68b3480e31cfc03886b728ee269c19e8383155a0524540407180022cd45978a0102ee01c48d680fd049e04841f08b270b821cba127c0710b0e21e48bd87430eb2269a113c1c526dd0886000828a84174274050800509ad080e095854105fe22a20fececf0f86395a0d9c6db0dba06ca0fad0031a76101480041f1807600fc284412f825e3dca0e0c00111de0ee20deca09275a102c18141bb9f2610247c741b3a0b235742029060832f05c420640fb91d203ea0c9c00116e5057e00084630976227a0a8c1411d86062473641459cda4cc407882b11fd503364ba82ed1a76014c76181891cda4cc448582b71fdd032e1e386ed05d902fe02a8226816b404469e8409201d009601284b3275d009601280b50ef60bb205ac00105ea0aec359402580020bd40938a150ce21de4642865e803f00040e781d30441001e53381448003009400384a100020ec406580cc800f00940038a3f003e0094003834a803f02fc003c01f000e009405a858d02a2003200fc01f016a009456193a882a30b6c1018cac803f007c05a817703221dbc8bc828d074e0acc3d140b5983a009405a4145a01a174c81840f7a5a6072414b88b125e9033615e82bf03120a3428440bf839200960a280cd004a054487b80cd02a2009405f8c87190a0d3a05fc0bf019a05440f840bf819a03dc00f80bf004a30740c289dd056245e207bc0f702a303341d38151017e1064019858d069e009422e4151803e03341d3802522f205dc15d818c817f02fc0c981dd019a0e9c1148217050608b401281cf233e457498b851b0a3a057c00389ef0f0a315c60b81510562124451981a9071d057e03b84c902bd064e05f80f786523b72072c0a71169038e3bc857e819b038c05f80e509be033460b40e5803e038e19481c101ed033600080cd0382007a066c0cd0ede0de43d18c1d05624302066c3d3017f02fc00f876f019a00943d140cd803e06ec8bc40bf803e0abc16a40b5801a001a00fc01f019a038c05a8193036611440038391017e2d940728a1a817f065c06680e3032602d405f877b0582060c0c48777004a06cc003868b072206f445c84c501ca27cc0de824f1242025419588cb200506f663784b918da436a0cbc0cd01c6064c0de81b3016a1144003819716ca270c2b28a1a832f02d40fa8c87000e11d423784771cea03340718193204a13145ae8189190a065c3bc809683eb049c43f80b4819b07d400f9343019a279a0fac01f016a001ca46840f051a07d41d880bf057d07d605a8255275e007e05a887f016a007c00341c3838639b20f8c0251499076e6a2825f1a49070e1808e70826f076c4b9811f11e502d605a87af016a070c09b850903db05540f2c5710661015e02b8cb7121504dea3a80b4819b00040c483b109420af205ac1e500021e3c01283b103860f0465f897512960bb44388145008a06140f68783056202d4066813705e247143ee81f10faa225401186b1014619f20f6c1c312ea05140ee81e507620f0406688fc83cb070c0dbc1b71499070e65f80cb0f0a315c3c087250386007c0a681e5031a0e9c1d6800f11fa07b40a282b114ca009c05a82a083db070c0658a3e83cb032c31341c3819629fa0dbc78518ae257c9f08a60832700041de4155a7c21e0a0a6c441144904f67ee825d1bfd04668bc817715b103360668a4c81cf38ec12f8e28819b25d40ed894b197e0bb43c78001004a21c408c8617019a03fc10580b501ce0bc208cc02510e200043c78975197e04641f2820b016a0bc44a380e6823300944388001197e0464296852b0c360be405a4119804a21c40008cbf24b202d2066c6b10c16185c9fe86150c26090c0a680cd2192082c05983a4819b023421e80b586ce082c08c407791fa01dc38b877e814b073c15d82b111d501de47e88d70f0100961d58000803f00340a280cb0506) (ReplayFast.packedGroup 6 0x444e428180020c4213cc001281909de000837284eb00043d6427180022752137c0010ed109a600088c884a7000417a41c580020712127c00115f108ee0008afc846700045814213800227da0e9c001132d06e60008b0c83470004587418780021e6a0b5c0010715057600089f882a700044a8402f800201c426892151da20574017887702a500be00084d11da202ec0398307005d057600080bb012104e600084d101da04e4019858d113205dca5641398af21dcc24b83f9261d03b676880ed0262101c01981170002033c268858d026201c490a8ed10b2602ec44c8041029904c68d486d7218d03b6000811709a248540678ed10b261bc435386a902620bb41b782530a320fec1f9800b0b5201c420380ed017602340a640ed89a206e40764131819e134490a8ed128ea00042c9889902ba0e2c4384125839e0fcc2a8843312e617fc38c8138822f134490a8ed10b1a045c09281310ae615e40b58233045a036c022924082d717cc32e83810c1e126a098c4d10932125c367930e824b24d409880cf05da1ba411684d1242a045c06785f30cba04949e341319da20d7208bd1a90d9e13441f98495242a001422581cf02d6194c2a892d90936113408b857b000246a436785511da202ec0d38191127e4fec15d92cd2619045e00081cf0b1a01140c487110e721c0437d80bb0675033e00084d1022e1b6c36385ad12ce033c0d1838b0ede169c9e68519092a15eca2b40cf89a2045c36d86c710a2259c2f685a70a32155491d80cf00b2024411d92350c7a08cc09840cf8002045c36384d10db6169c28c8495089a15ec2bc923b0aaa485442889670dbe16ac0678063030e30743da81910f460a8c14d82ab06c201cc10941878002045c36384d10db6169c28c84950af20de42d58555242a2144038818700ea074c52a899c83a7134408b86db10a201c4768923d07c641dc202907a830f00042d58ed10b2605746b24131858a292c15e4117826215e42bd85931da2134408b93f500e21e3491e83e30b5621540a685a70a3248ec28a858d0cbe0004a2b414d80020e2c0ae8352826313443c685a70a3248ec42a85ab1da2045c9fa923d07c601c42c98495092e1b342af9231037a17e42808001071605741da40e581ca126208bc11702621b24268803b1da20434932913a8263045c26888510219045e3c684d11da2053408b81cf0a221bcc33586a9026222ba08bc1870d9a4d0c0838116830f13440c3414d89a217e40a6818792ce4f349d4414d8bf205320b9d3cd268505363668a668263073c3b587dd0efd045e2c682da821b3b445d9922881971a4403580cb0afa027c948850909aa17fc0268acd07d1027e065806b013e15c42bb8359010706141f6406b80020434065857d0af615c42bb8ed100d6020c08b85ff220e08a43ed82ad085605dc0c3818501d20e2c5648431121a26741c9891c822f032c041806b0ae215dc2158185116d020e000806b01964a44824857106620532035c10d019615f42bd85710aee3b4423b84710bee1a2436f86cd0dc6045c883804d042e1f6c04182c302e201aa041c001009a441c2be85710aee0b0c0b9817111d20f6c1f4949f0106071208bc5710aee15f432f93a8821b00040e781d30219020e098808281971a4406540f78002098c17a846a8197000407b824f09aa1bdc08b826305ea11942bf80cb00020bd40a6921b144d032e24f89370195093e08b888702aa03de08b833725a611f40008117066e14245be904901ed08462ab88d882c70cfc282840b0a19045e1278163039e17fc47e8477049e058c0b0811708da011c10886150c2609a435181cf0ade15d405984210c8a303c0b742698c2a11cc2ff87db0dae239c254421182c6441c31e847308ee17fc08b86f10fb635348de86f682c315bc2ba842a822f093c2b785750856058c88385ff039e093c23b84730422058437881170c2e23f20b0c63d11f9045e000821102c6441c2ff81cf049e11dc23684730dea23f49e3876f0eea058418b838710e2045c5658a7b06ea2aa20b0c0010a9a441c1218011084e058458b82691126400a134c363124e039a108c163220e17fc0e7824f0ade15d423b846d1786085c108878512221b5c4f6421182c6441c5e1854d049e11dc2398ed107921c1c15d82b109f2277494787750ab21bbc00082170452525c1c382111f9640d47c582d3209d084600083870452162c10882a108aa12241c98b17097e05049168aa082c7000423b824f0ade15d42158162849f000423b846d08e6011c209824f0a3e13b42738263139a135c0e980a100320a14011928f01024db2131c4e7000a1bda127c00108da0bd42bf423d96fa529c19b422787863102101c6fd052106f60de8199886e01c20b4c11319da325c498814928e217f4a39816900020c9c1c5800106320b9c4388b1721960d320b4c0010292325c498816882df00040b4c347071221c20a4c001050904ae378877b0de504962bc8780809f0f5c027411d8fba286205cc6490dc2196a038c00101722ccc038811d165d01c65408125049e01c42c48ad2824b2804a3b89a7049e049459a830d0a8201c45698a8106d60e74413882f103a45b41a48598824b093c0388ad301722ccc491854506c62ca4855888110620e6c54040718256093c0928070825702e4599412581722ccc000811d9da2)) (q (ReplayFast.packedGroup 6 0x4d2027c01d08ae045c04e823f009e1bc48818974822f1f0469d40dda0ce35741068f8a803b052409a806b003a01c420380190016011c06e86e302964e5a06ec02b09d228c420581168033101c95191670031007609a806b025e03740188755003a04dc44d854b07be0354487894103421d140ab81658dc60dfa0abc3370452069209bc03102020024005804b01a600bc4088274820325cc8e5881f0bf6006206ec13500d604dc4b980dd07d64b5c0b240dd92e6055c08084e90bc6037c06e8ce6820304048e5415784b2089a09bc3ff1136152c4a0813702ae1b8c0accd5d03ee41820abc13500d604bc01581570dae40fc11481ac82af04d435b815703f2056444241378a9610ec2928d4d026a0f7c1ee84e700d6003c05b88fd213904be35b82fb006a04bc09a81990dae1b8c015814900d6090442f8973080e226c2a583ff128207e409b863702ae056406f8e4883f335547c2905f20b60e342ec8889111e1ecc7e193f711da390a0ccd0671aba3e2c83080df01c2102c02a8ef51c9637d400e904f03f21ff43de890b031239e2097c03505f61bb437286d920ce35747c5802b20de0154302814904820314192838c818b0ffc324806b080d01ce01a80730dda1b5c371802b025e01c409a802f1da21adc3a980d502ae031472181591c91031601780c482b3037c0708e231c8a36142ec852f008e424c71541579a3a356c6aa820719e904be03980350dda04d476882fb07fe101c120814880e700bc768803505f616ac8d480d500e204bc203824100e6031467a412f806a192208bc12d1a2d00d63748d5d1f161ba4369906f0dd6418435b86df005619945058e4b195e32b40708ef51bea00745e1809d147e4b4c8738035065d02e62d18ac08127247c29481c4809f0a3c02786db012617b40c2814918d20f3a049c14918d5013e0a48c6b022e0a3c0c28149009e024c63483b2812705249b88f9c809f013c049828f017204bc1128557030d04be0a48457026a027423b8047016d013e147818902920b742d185a5009e02e422b842f27ea091c172404f81761c8c04883f7009e230c097409382ae1b8414781490172066422b842f08ee06ac3f6851907e6024a0abc28f031224c40ac8157112d091e28f84e707d610ca0acc03b156a4cba08bc28f052e00ec08b85a302b22ad40488557265e061a08bc149022e0e5c12380710dc20422123c297022e024405d839700e205244398108822f0a5c0a48931048e045c23a86e11392196401d81d18eee490208bc28f0312045c1f988c3086604be23b877b07cd045e0a4893103a204bc1488299052e00ec123811708ee10cc32c8a090a560b6405d8a2c822f052449881d1025e0a4414c8297048e0a3c0c2828b01761c8c55a83f7009e1fb408b428b9262091c14542998b1a163c16c8c9e85230524635828f030a0a4421988c70a3e1ddc1a14291852e0a3c0c4818508ee0a4434d4297851e02e40a48c6b18d20a6405c822508ae10bc8a68092844b06240c284750dc2169414b927883a30a3c0c48185029231ac634822501720a840e892e308ee0a5a150c0b90533168c2ab854b07d604d4370818683a30a3c05c81850f5207444558009002600541fb8a8b087214c437085a50bee1ccc0c3422592620a3c0c48225112d0a5e1f582918ef64a6a05cc071072e02e409a84750fb10a3e0a48ec2824b004c04e8124829f053c5e186d083671024800419981720662084d003200a100c80040b9836602e2081cf7320124fbc3fb87cd020604247f582b126610a3635c900483ab356c82b840920c9058e68e8f8308123e1a041c08305d904e6800864f203104d621b865b00e104c631e85d4824b04d43b8411792ea16d43bb857e822b196408a82af0ba1041e9a19465020e0b6a086c26b23fd03b615b82b5158a1e0a072c0451262077c2de87252182448c14f40cf89ce15cc2bb800514f2063c2d282b8809f1544219402f809e00bc06780e500e226540768975066e26dc09840ed81ca01c44ca804f03aa4b4c93140e587fe039402784d1017626543fa88a481cb013c01780cf09a2043419b404f932a1cd408b8071009e033c2688ed10b2603943c68c1723e20532072c0e501da00bc06786d32266142208bc0e5009e00bc06784d11da20fcc2a887e3261a239c023850881cb03b4268899525a60392027c02f019e13447688549247a045c1f9914d009e1b3c374913b24ca142208bc4d1247a03b401780cf022e142436b899b01ca486c882411789a24404768835081db00bc06784d11da225d419b80ed220248f437493f506a103b601780cf066e134476880ed252a011c1f9899881db00bc067897509a21f8c03880ed0dd2058a039c0bb00e503b601780cf09a2293c19f802f019e0cdc2688ed10a0a29ac06f8ca9041d00be0178117019e1344768835d01da052411593f509a2033c08b802f1da20d740768149045600cc2c68071080e108c32d83c7154e100c205848f1ad103b646686f0805f045c26881cf019e3b4407681390de21a9c0178125008a29ac05b8907089a077448b4125822e033c26881390de21a9c17680db125e09441f980bb0fe900be08b80cf09a204e437886a90d4e3b44092802e800300045d1403d800200f2145c001051d0176000805c8473000411c42898002100205dc00101750a1600083b68507) (q (ReplayFast.packedGroup 6 0xe7c7a985a50371013e02a804f1e91015601680df1c3e43740a48201046e3a347a0818900a900a60298029004e015c03386ed0391019e0148057004e006422c813480af006402b802680530064013802900a6015e37286df026900a601382210032019c09a80270db21bb4015805700520374062905920ce37d4837817f0719019e013822d0291015e0138217029100a601488230e5200640138149045a015a014c02916f62de416d4057826a01363728220807b1ddc02b402999ce0064013802b1aba00a414381348053009c1338d170dd2186200cc027005200ac0a48201007a02c400c8ce704ce345c10b822900e6352a00cc0b1007a009c0a482010052006419b8217045201cc0d24019803200f40138149040208849698066803302c401e80270292080401480e1009a085c114801900e701cc110404d884a13a200cc62120720134110806b09b20062058c03d004e0524014802b01fe0cdc39482170452033408281a501620aec1588a2907523ebc1308de281ff00f40138149040200a4015805325a603340e4830b01fe099c033812c81ff36c40708d16819b080410b8229045a007406640679bea1ba437686d7003a37c46f7840b01fe01c463f806681ff037c0708d84807b009c01e80f980d60882077d25f003e03bc32188fc81df168c6a688fc818300cc04b403d804e030401e80ff12e50336097903e8183011c932909300520cfc10780df0a0a009c0148287147d02c60148027013b1e14883804d0bfe08a411687830eda061c108873c813724dc19b408f865a066a03dd23f023e477413a4057981e436a02ace5f1e42023c78c40298052014e1108026805300a401386e502c900a62fb802708ee00a401c86e50dbe06aa014c39708ee17dc01383f707e6105c01c86e326c20562013c0b10052009c1cb922507d500c660e800c804f00c409a80290bda014c0138029016231ac6348ec3030a0f3a029c0290db64032018c029006240040cc80b10052013c8028f331a76165423a80850d2a17d48058053016e010c20d8e6c80a700a40588c69001604dc806404f88ea17b436e8039810a1a52018c0290162094c23a8045016e17e4634819909c900a60588031013a094c63480291d86013c822835b08d2303a014c0b1013a094c6348029042a00e40ab8071200200ac80285d91a7600c41ae867b08a6134c80480c10e16009c140860310761cfc2f0404f9f3a072c69d8039200200b41df80b1013a094c6348029042a055c0389005008a00c41e08e3300a6026c027845309a61c2c01388350f3a03bc05982810d82092a027cf9d1c66026c69d80531d86072c01c80b1013a094c6348029042a29ac0c481c3009e015410080f880ab02c469d80531f3a00e4800802d013a094c6348029042a055c80280cd00f606540a880f105523faa027cd3b200200b41df90050f721eec3ce8837028a1aaa01ccd3b013a00c4058803908e6441c7618e33080e25cc17182010312014c1ff841f22ee0ac402b402983420fb40d080b1013a01140188189030a3ab4014805508e6013a02ad0051ee600ac69d809d006202c480081570c6a01c4682817d06ba131c5cf40299a763dcc02a8f9d038600a404e8031078202c4456896d0be6053c0a082030ce640241398102834310ac058409d88b602c2018c0b108ae027401889cd14560682018c0b120063b0c0c2818900620ffc1e0800504a606b469d81c300523e740d9947312da08740a78fef02823dcc02a83f100ae242c80482b10f7619d480588370c9a195c1018819200106ce0588ec308ae0d7412981ad005634ec7ce8189038600c4002818507fe0f0409a82cb07b2441c40c81b30cea074410c8617040617520e8d0051ee6090c46082b7055222248058feb0f661f7c4d882490b3906ce01590030162011422b835d04a606b469d90050bb23e7401892ff201214bc0f08f72835b00c40588457000a02741ac403180e206b422b80b1200607d469d84c1006201d406589c301762d920d6c4c3200506861ac8974828334ec0e181411fdd05460a88fee833f101c09fd22512e5045e12990da8163403408b80b1034211c42298c69090206b401293cd1242143c99f87771196067c0e28183027e40045d58e6c835b127c9f141a18162120417680a7004a05ce87387828163120405882ed226207bc28440b1890205cc63485f9034224840d6869503661dec3d48dd301621cac3e2818312e626fc59f41b38342049a02bce6d1fd6015c7f741ad8332045a0d0c11727760666370900c82f3094c60740d3850e08840b18a6b0dca1b643248f8b20de28fc038827d0142133c0698e4a82c713543248070826f11d44e481d081830a34804401d803a1bb406081370dc2116a060c01d01823b442d284d900e2101c6838eed08123ba2060c137003a1bb4060847309aa01c40abcd3b03664012060c137003a1b8401586d50dda1adc82280c107fe34ec7b990051f3a40242ec888e818301c420384db02c6075424186651a7603041398f9c826f007437086ed02ae01c469d86ed0dc21b0c2049001019604da0abc02b0d86176435b83ff09aa04dc7b986050c62222c41b8d3b02f21c2c80040d183621564a4580d0826f1424027c973220e0e14121401d803a04d422b8117008e027402781cf026e101c4b993770a96243c54541378196) (ReplayFast.packedGroup 6 0x321416d81268003000c010802f0002089c110402f8042000c0008149044208ac00c825d0dc61b9409e4021a5a624dc010802f006605e408b402f8042000c000822106161b9417590608043000c000878100420c2c110402183da000e00180a10042012c23a802e8097000c010822100d64b4c2a74041838a08d2010c0030142008411893710032000405b9045008e010402a80d28083000c0508021005f0a1c1184021983a000e0268001029200bc001800d045a08ac03380710042012c044923f0ded00860178003009a003403380710002052411581d71a3201d410b822d0b1a11dc23780530eee03040434003805e02ec2c68149009a010404288590042000c01d9229016e1544123909d0eee169a001c08510b20134000808f072e474c001408f80320a9421b80711a62095c1d74021810a2164047858d0b260524019822b008a0d740109241113201c4203876f029901060268001008100be0a4804d000200bc04d80418a0a0104025822b004201c42038088813700bc0a4804d0002026c10486e30441026e04288590002075c11580210bf23464038840700721b8c029d09108124212017c053031206140a4804d0002114c006825303ae00cc116822b00ce34640388075005e1a4c23b846f0d22038c1e79097210a2eac73f402f80e20034000802e80a70524026800100a600340eb822d0456085c0338d1900e201d4043402f80960224065802e8113033400c408788a60f147828ea108ee02fc7804053809a00040078a6b00a602dc47480a3078a3c243bb886680a701340008a17151901360268053044101e6239881e80a71bb436c86eb0f021db43c28149147e073c11582170452011415882bb0bfa01e43ee858b13da014c065881e80a700644a2807100a6022412f8087213102267358d3707523eca043cd7b08124232025cfd9211e097c82d4041878e2f0c282402f80960272000c02f00023b441104001805e000403884c30982052424f8b650d2201ac23c92d3010e0032017c00100e212dc2608b45093e484c0008071095a12dc26180bb008206d4110802f0f1a1e7c4d4824f14062cec8208ad48083484c02081210475021e116822b003202c433080c5080a097c7e9406983de0932025c7270ded0006000849f0292012c033800d00d2021c044809b0866145c215409b8002127c0258067001a052403480870a4a10aa044c1490ca60882043c5150a3e150a034c0f90001012e000849f0096019e07c80c28097000424f8a050d220882010cbc3027e10da001c69510b212d2000c49f029208848e98653000616440b880430362000413a804b0456021c0108abf00ce026c11e402184421d9c080802109ce019e37182db2751012e24f8437009601ec08040018006010c0b8859104420524329849f0312019c00084371032011c2738100800305241158001010e4dc416280b72482082c3bd806880cf000c0218189152608840a48653093e1dbc49b8067045606fc3ba8779147d019e21b8047244a0402021c1710b224d8c0c6800f008603cc05b818b024a1dbc05740038442474c0a4849f0006163c40880fd038a022453a88b68007052411091d3093e035403381c504420524329849f04a6022400186e305de161428894608007052445b822b000502261988a1080cf194c044910f0a5a019a07ec3f30b1e0524061822b045a0c8c28e914c81870524115822d086d01be182901e80bb0b142f9945b03be08b41bd4041932a02ec768858d24c201c409691e50f1a14542a491f100ba01bc5098b9312b601d476289eb0dca0102037c0fd00ba3b4493091e50a921e348f8807121d6265405d802f0246030c03789ba824747c40388b4f13662d641e5807527a6342c56f87f5022503f602e8ed124c247942a4878d23e214cc096849f00e243ac4ca80bb005e03f4091828304660f2c4f587f527ae09c470841238246030c0e94123882a216c42583ef02463a740d140fd80e2054c0ae821300ea09c4208405da1d649844ca80bb005e3b44090805c8187030c1e580d51c2101be930807121d6048c1f7806f0a1603f48d68ae2825b1e342d6411f85b601cc0b584b882274dbc24591ac820b08bc498410382d618aa07fc0a104a60d62070c409027103760bb835e819b34c412f80cc81a710dc0388865019a09941d740cd8e5a420a062cd79080a421a058c40b080635a412f8d2e80e701cc13c8276815f04ec135407f86320672039c8b304ed019e089807e80af10240b640538376348a027c11b11e500d680a84092039009e0e787570c820abc382401da79a049a00cc0270442009c00c80cd0291006600c8027003a1b4c110402b8c1623f43c187810eae00a62d281868033009c00e8019026a1b64110401d803a009c0148019006a04d40a4802b043e088497a9475050e170c0b1909314d6010c0ff829b057900760138029003200d409a80d30442009c00c81490402015c00e8294806b009c0a48223040200d4110402b8056015c029402b809e009c015825b1f960a1c015825b004e00647e5813500ab1ba4110404f804e3d3c027805504421ba451f40558032009c09a849f048a0882027c0191e8e345c01480af004e19fc02b826d100a200c8b68829009e04d47a5849f08ea10243018149007201c410085f5063e3d4474681891cbe1c84278874710c2)))) (q (q (ReplayFast.packedGroup 6 0x640128027007217b42fb80350b4a10fc0038019000200240058025003a009c01c85ed0bee00d42d280a102260952013c02500160024018402580160024000897501422734003858d06b100660058009000200643c0816112e90066004800112b2001c005801d0ede1dfc2fa827b0071001e0048001000e002c004801d000200940188c1d007217dc2f68018804b00940048001139a25d45158167001200044ba8a2b139a04cc012c009000200943b6877710c500960058009003a00043db8255004a00342f68038804b002c004801d000209545b5800d0cb24904023801980aa06f2005c0090002041c2844009805601140048445001611f423f84c700f61bda005c045001211142c7802b009600742fc868b0ef6002c04c803d028e0ad4131876308f613240c3400b808a0024222858f00961ddc0158001012a0b5c0bc804880130114229802b0096007400c8001004e002454f85a5004a061c270873f07fe0014005868b0eee026c2338179022e2484187933f139615fc01685e703060f444df82e08017155c0e7800105da1e0c0b9876d0ed6496c076800b009a17fc39e40098056012c00080090eee1dd417680a702e5002601380450056012c00e80570d161dec04d8009031e06442d28147056a061c90284e080af000401287828013426c004817502e2079c2bd85710aee009c022802b0096007400c80010bf21a2c04d803d03be0c3c4e5805709c20a2403480d125f1015e000878909a6167c648805700e1009e022802b0002009c2bb857100ce4a42024c171023d009e025802b008a01d400080db039e00740c7819102aa0aec02485f901ee051c0678253021e0ad491980270046061c032806100c6168c05c8c91048501d63bb8886804f073c02288a1009600043c182c30bf2051c15a811b0e66009c4674069838a143a022c0450056000400e93bb124202542fc86950f52019e0b88177023d01762d2850e808b00ac00082ed008a029c03440458056012c00e800101b62a7c2d280450be617fc02ac933030d0116015800101b600740258a9f0b4a138c0e7818700ce067c499402b80020154822843f0002006402a904506ba007406b81db00ba011405b80a3039e067c02585a51536061c49985f30055017603780df01cd015602e825300aa012c3bb8475000211dc23780791d8d0176129805500961ddc23a800108ee11bc03c8083052624c40e780e90ef61944022801d00ea01c4a30925f12da01744e181fd098a26d203ac4c3138601d46814083803a000428a800518ea16a403884c309822d9203cc185012e001463a807112921014638405584a60224022804b039e0064000894b03b601e43ba871701063ab4450881900aa01c40378405027102960e787dd056e07cc39d80a480f31e0c3b5876d0002022414f80450096073c00e80b100e201348ba807926b604e426981870e7e429c31682b5038501e6022804b039e00742ff910700f223f416480ef030d02c600e83ff0162042c37b40b18f061dac3b68089000200640ed804b039e00749ad81390812276ca398641030e16941f640898142439c025801d183a1e0c38f81870142439c60e8783057607940c682b104a6012c2d280890f460d3c03bc57300ed022688289d100ef098c23c404b8096022405080768113012c000894d014e01de0a5823080970004093804b00ee24c202ac1cf00a901de02281cf003a00040ee8a4d007211d423b868b00ee07a42e2807100ab013421b404b8002293200ec001003a015402587810eda1dbc8918a4c810f032c0cf404b80aa0074000845b04a6007402a8087015e000400c81db0f1a1e1c1e0804b0b7616fc2f985ff0bfa0a144ed91e9017e03842ff85f30032076c03892e306ba29ac2fe829f0be6276c2ff85bb03ba07ec0b48139087e06240e281c3035e1e64316814304d620d417382c70f660aa46038f6e80970154a38801d010e02bc000801903b601143c683c1010602c43c1876d0ed623f402589db017e0d7405b819f011201c421b92e307ea1b5492c816f04d606ba044c3ff0816022436a858309b502fe00083c10ed61db402589db0af2027c22180e100e102c602a9471000200740438083129601141e087750e2e0adc9208ead05ae228402586b5025502be3b790c105620372043c055008a1e34000801d07820284849947525a605dc0b98251013e0f8422185fd0b86172c23c8071063a094c2168c7918e210245ba4055803a0152034c0010a1201a4176401d8002007400386db0dc2041c0009461072e00d660e81bc803b021c370801d0d2200040cf8034810f00740e7868d0d220004057893b010e29ac5498045208a0d74498819f0046046405180b1016a01c41fa94610ea24b8c0ad925904d60a9c52e8239032502d61ff81d9038d02c600091d3132a01c4039816b0169021e1298002803b073c00086db0dba021c498801d01b502be2e2871714310276a2d8106810f1a1c36d863d023900d621b8071010e027401a8d40813b100c2058d3e810f10dc0438070813717dc2388694811f100c4e54087a03a350c202901680d717e433893bb015a1b24102406784de061c31f88fc80ab0004029c1290a120bb40f78253144d01362f9864d03bd012e2f9813128e500ce00083ec805f13b43bd80f5079d00865b58659213a1ddc4f340038002) (ReplayFast.packedGroup 5 0x490416e816f014a111c18d400993b64012002c00100061e043b781b680070014001887e800b0024000812700020024002801d268617e4003803f03be002c0b6800d010e003c040808f00e1003e006800900024d0c00385f9007e077c002801d0d221e3418a88130ef64cfc3bb827f001605b404a89210006013c51780a9089a1ffc4c8815f0e8e0d8c576400d800200249a18007007e0c5400680150036013a006c7770002002404a8921000600340d3811e801b000400493430bf2001c01f809512420c540068023058623a458d400d80020024002801d268617e4003803f03be000c02c80810ffe00640644005801200049a185f9000e09fc01f81df012a248418a8005001a003c3bd86e1003e03d4011807d004205c403440218002017200fc7a911964ee2007c0090002049a006c0090002234a002c0090002234c0048001012a24841618005001200049a180951242000c9dc87a902f6047a002c00900021b8409340038002002418a80070ede003401f85f904a6000c0078013000a02544aa91d9089e0ac41e68694800b060412980ad0afe00143a087f4801f052c006876f0012003a001c00d0ede0024001800f85aa0abc06e4003801e1a44003800d04a617e401f81df04361dbc005800100120c540a580ab00d6000a00ec29d2005003e006876f0012003c16a8177055e03dc06e84af0295003e00685f9000200249dd8695012a19bc0bc400d80020024083400b8002002404e80068013307400080070012007c348800d08ea11dc237800b0076094c082893128b61a4c059800f07fe020401188e9023600bc071901b1ffa40cc73989030c59003e00380090d22003423a847708de003c000800b1262086c100825328b6114c0388109003240547d18f75203a181400e8e3921fe1fdc41b80210eee1dec149902307aa39ba010c001038d007600484770002001c006945b00e211d412981050d261a4400f80c7005e071a00cc071000e130c25684c116ca02ec47781c106c62b6a005d45b000a01c42bb85750015003e003945b00021dbc0bb8179000a01c4005cc7118ea100c4804009800e00ec0008a6b001e02dc47480a30012002c3b780dd00321f440bc82b1000a04540368110803300045b58659181d002e003803b016e00040108007007602dc06b800b0176474c3fa400b800e24c410d8253033e035c2fc8a6b00121f44a2d8189007602dc051800f010a499454980010016490429084eb000a121c2ea80710d9202d2005c9c704a6001c00085750ed61ddc3bc88fd05820a9c4c4873b001606c409d81e30fe9002e08181c48013000421f400780020074004800b000e)) (q (ReplayFast.packedGroup 4 0xefc00880eb19162f5c6198bc5199e07ac0e680f1006e277c3fb80bd0f4100463428c2d22e21e92005c253000a002c3c68003000225d405780170eea004c0088015000a1dd4001800112ea021c00381f128ee022c046822f24e20b040c48042802b05bc03f800e80230044001800112ea02bc00d4011800a005c3ba8001000e000c4ba945b00261dac05782af18c21f44008800b010e07c4676808d07fe49c45498015054d004e00280170eea15f40058003000225d4043878d015e252c00381f10782004c535805b00be0164938801b032e159c00c826b01b215748be401b80e605ac438401992ea159c0d48091031208bc1604017800a002c3c68003000225d4003945b129607c41e087832482427438382bb05621c9c0728717001a020403e855d0642003c0b88ead114204ac0528460801f07141f6400d81f6024c482400b800600044ba8007001608bc15b82a9220e0ad414f81390386050c006400b800a061c1348003000225d4057800728b6252c0f8800b16d2003c0b783ed031216940c286bb00de19d426180150e0e1dd492080a501c9005603880030002070c4ba8007053e18b409c819f220e0204252400f800e02ec0da801710fa010a006cfed1f32097c7f5400b800e000c000897528b602bc4a5800503e2004417387750576) (q (ReplayFast.packedGroup 3 0x1c1e080052452117c2ab8d7306d10016229800728b6094c005873f00060004004800f0312070c38f8783053e00142ed910700210016003822f0006000400781890386094c00583c1000a1e24006817112962284a2d800908a60d1439f8775053e176c325873d0a9a004609c84f105c20f52007c00300650036020800e8017002c050800100060d940058003000e4dc40508173000a0aec006842b0aee01dc014818c801b001c000800326e202840b9870703e2039410d820105620adc2fe82bb28b6439c229800507821adc3c6809f001a014402c80ff0a4231c403b8c790bba1b542438663002218143018c348023) (ReplayFast.packedGroup 1 0x2000c02980010006116c129800b00060004003945b0e3e1e0c8608161000a0c9c086816e800b0004001825300161c7c3c181612182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33221 : (runProg 6 (evenMask 217) (s33221,get4 s33221 0) p33221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h63 h64 h78 h87 h90 h94 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R (R Z7653 u24 24) u94 94),(R u1 Z3 1)⟩,⟨Z989,(R (R Z5284 u63 63) u127 127),Z989,Z989⟩,⟨Z1840,(R Z6282 u16 16),Z1840,Z1840⟩,⟨Z2575,Z7027,Z2575,Z2575⟩⟩,⟨⟨Z177,Z3764,(R Z7816 u64 64),Z177⟩,⟨(R Z1172 u24 24),(R (R (R Z5558 u63 63) u87 87) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1995 u110 110),(R Z6482 u24 24),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2737,(R Z7286 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z474,Z4526,Z474,Z474⟩,⟨Z1420,(R (R Z5767 u63 63) u127 127),Z1420,Z1420⟩,⟨(R Z2204 u110 110),(R Z6766 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2934 113),(R Z7377 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5001 u63 63) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1604,Z6006,Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6888,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7531 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3599,(R Z7675 u24 24),(R u65 Z32 65)⟩,⟨Z1021,(R Z5335 u87 87),Z1021,Z1021⟩,⟨Z1875,Z6336,Z1875,Z1875⟩,⟨Z2633,Z7078,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z226 65),Z3824,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1286 90),Z5666,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2050,(R Z6582 u94 94),Z2050,Z2050⟩,⟨(R Z2811 u63 63),(R Z7314 u16 16),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨Z1446,(R (R Z5795 u63 63) u127 127),Z1446,Z1446⟩,⟨(R u107 Z2233 107),Z6802,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2987 90),(R Z7414 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z755,Z5024,Z755,Z755⟩,⟨Z1656,Z6086,Z1656,Z1656⟩,⟨Z2479,(R Z6927 u16 16),Z2479,Z2479⟩,⟨Z3319,(R Z7571 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7741,(R u65 Z65 65)⟩,⟨Z1039,Z5385,Z1039,Z1039⟩,⟨(R u45 Z1892 45),Z6412,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2663,Z7131,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z308 8),Z3862,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5706 u63 63) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2067 8),(R Z6650 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7333 u16 16) u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4706 u63 63) u127 127),Z579,Z579⟩,⟨Z1468,Z5828,Z1468,Z1468⟩,⟨(R u43 Z2249 43),(R Z6823 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3054,(R Z7444 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z819 78),Z5051,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6148,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6959 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,(R Z7597 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,(R (R Z7786 u64 64) u94 94),(R u65 Z125 65)⟩,⟨(R u22 Z1105 22),(R Z5527 u87 87),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1967,(R Z6448 u64 64),Z1967,Z1967⟩,⟨Z2680,(R Z7214 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z366 8),Z4220,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1394,Z5739,Z1394,Z1394⟩,⟨(R Z2100 u72 72),(R Z6719 u24 24),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2880,(R Z7358 u16 16),Z2880,Z2880⟩⟩,⟨⟨Z614,Z4942,Z614,Z614⟩,⟨Z1518,(R (R Z5859 u63 63) u127 127),Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z6857,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3101,Z7479,Z3101,Z3101⟩⟩,⟨⟨Z936,(R (R (R Z5234 u63 63) u87 87) u127 127),Z936,Z936⟩,⟨Z1774,(R Z6242 u16 16),Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,(R Z7626 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R (R Z7657 u24 24) u94 94),(R u65 Z19 65)⟩,⟨Z997,Z5292,Z997,Z997⟩,⟨Z1853,Z6298,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z7054 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z3793,(R Z7826 u64 64),Z187⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5569 u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2020,(R Z6498 u94 94),Z2020,Z2020⟩,⟨Z2763,(R (R Z7295 u16 16) u24 24),Z2763,Z2763⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4538,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1430,Z5771,Z1430,Z1430⟩,⟨(R u43 Z2214 43),(R Z6771 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,(R (R Z7387 u16 16) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z708 78),Z5007,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1621 u127 127),(R Z6026 u64 64),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6898,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3302 126),(R Z7535 u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7679 u24 24),(R u1 Z37 1)⟩,⟨Z1026,(R (R Z5362 u63 63) u127 127),Z1026,Z1026⟩,⟨Z1879,(R Z6348 u64 64),Z1879,Z1879⟩,⟨Z2647,(R Z7095 u24 24),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1335 90),(R (R Z5671 u63 63) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2054,(R Z6592 u94 94),Z2054,Z2054⟩,⟨Z2819,(R Z7321 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z530 43),Z4632,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1450 90),(R (R Z5806 u63 63) u127 127),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2237 107),Z6808,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2992 90),Z7418,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z772,Z5029,Z772,Z772⟩,⟨Z1660,(R Z6100 u64 64),Z1660,Z1660⟩,⟨(R Z2483 u110 110),(R (R Z6931 u16 16) u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3324,(R Z7575 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R Z7765 u64 64),(R u65 Z69 65)⟩,⟨(R u22 Z1044 22),(R (R Z5396 u63 63) u127 127),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u109 Z1925 109),Z6420,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2667,(R Z7142 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z326,Z3875,Z326,Z326⟩,⟨Z1361,Z5714,Z1361,Z1361⟩,⟨Z2077,(R Z6670 u64 64),Z2077,Z2077⟩,⟨Z2868,(R (R Z7338 u16 16) u24 24),Z2868,Z2868⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4728 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1490,(R (R Z5836 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u107 Z2269 107),Z6833,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3073 u64 64),(R Z7455 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5197,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z6168 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6966,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3399,(R Z7602 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R Z7791 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1115 22),(R Z5533 u87 87),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1973,(R (R Z6458 u24 24) u94 94),Z1973,Z1973⟩,⟨(R u49 Z2694 49),Z7219,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4252 u63 63) u127 127),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1399,(R (R Z5746 u63 63) u127 127),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6723,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2884,(R (R Z7363 u16 16) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z618,(R (R Z4951 u63 63) u127 127),Z618,Z618⟩,⟨Z1573,(R (R Z5870 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z6865,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,Z7493,Z3105,Z3105⟩⟩,⟨⟨Z958,Z5253,Z958,Z958⟩,⟨Z1781,(R Z6254 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6997,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R Z7632 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R Z7662 u24 24),(R u65 Z23 65)⟩,⟨Z1004,Z5299,Z1004,Z1004⟩,⟨Z1859,(R Z6314 u94 94),Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z7061 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3799,(R Z7836 u64 64),(R Z192 u72 72)⟩,⟨Z1254,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1254,Z1254⟩,⟨Z2032,(R Z6536 u94 94),Z2032,Z2032⟩,⟨(R u126 Z2774 126),(R Z7302 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4552 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1434 u26 26),(R (R Z5778 u63 63) u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2224 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7394 u16 16) u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z5012,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1625,(R Z6054 u24 24),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6916 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3306 126),(R Z7556 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7684 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z5372 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1883,(R Z6366 u94 94),Z1883,Z1883⟩,⟨Z2651,(R Z7108 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3845,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1342 90),(R (R Z5686 u63 63) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2058 8),Z6612,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7325 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4656,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1454 90),Z5811,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3009 43),(R Z7424 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z5035 u63 63) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1670,Z6118,Z1670,Z1670⟩,⟨(R u49 Z2495 49),(R Z6937 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,Z7580,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3674,(R Z7776 u94 94),Z88⟩,⟨(R (R Z1091 u86 86) u87 87),Z5405,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1939,Z6430,Z1939,Z1939⟩,⟨Z2672,Z7152,Z2672,Z2672⟩⟩,⟨⟨(R Z348 u72 72),Z4092,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1369,Z5721,Z1369,Z1369⟩,⟨Z2083,Z6692,Z2083,Z2083⟩,⟨Z2872,(R (R (R Z7342 u16 16) u24 24) u64 64),Z2872,Z2872⟩⟩,⟨⟨Z602,Z4927,Z602,Z602⟩,⟨Z1507,Z5843,Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R Z6847 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R Z7459 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5207 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z6198 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z6972 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3418,Z7612,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3735,(R (R Z7796 u64 64) u94 94),(R u8 Z152 8)⟩,⟨Z1160,(R Z5539 u87 87),Z1160,Z1160⟩,⟨Z1981,(R Z6466 u24 24),Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z7234 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4418 u63 63) u87 87) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5754,Z1407,Z1407⟩,⟨Z2175,(R Z6730 u64 64),Z2175,Z2175⟩,⟨Z2889,(R (R Z7367 u16 16) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4974 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,Z5978,Z1578,Z1578⟩,⟨(R u109 Z2321 109),Z6870,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3150 109),(R Z7502 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z970,Z5265,Z970,Z970⟩,⟨Z1807,(R Z6262 u16 16),Z1807,Z1807⟩,⟨(R u113 Z2551 113),(R Z7004 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,(R Z7644 u24 24),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R Z7669 u24 24),(R u65 Z27 65)⟩,⟨Z1017,Z5307,Z1017,Z1017⟩,⟨Z1866,Z6326,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z7065 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R Z7845 u64 64),(R u1 Z200 1)⟩,⟨(R Z1279 u26 26),(R (R (R Z5585 u63 63) u87 87) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2046,(R Z6572 u94 94),Z2046,Z2046⟩,⟨Z2797,(R (R Z7308 u16 16) u24 24),Z2797,Z2797⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4586 u63 63) u127 127),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1442 90),Z5789,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2228 107),Z6787,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2982 90),(R Z7402 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z747 u16 16),Z5016,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6072,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6920 u16 16) u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3310,(R Z7567 u24 24),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R Z7735 u94 94),(R u1 Z45 1)⟩,⟨Z1034,(R (R Z5381 u63 63) u127 127),Z1034,Z1034⟩,⟨Z1887,(R Z6402 u24 24),Z1887,Z1887⟩,⟨Z2659,(R Z7112 u24 24),Z2659,Z2659⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u90 Z1349 90),(R (R Z5697 u63 63) u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2063,Z6630,Z2063,Z2063⟩,⟨Z2841,(R Z7329 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),Z4684,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1459,Z5819,Z1459,Z1459⟩,⟨(R u43 Z2245 43),(R Z6819 u24 24),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),(R Z7429 u24 24),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z810,Z5044,Z810,Z810⟩,⟨(R Z1674 u94 94),Z6132,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2505 49),(R Z6945 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,Z7590,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R (R Z7781 u64 64) u94 94),(R u65 Z115 65)⟩,⟨(R u22 Z1101 22),(R Z5521 u87 87),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1959,Z6438,Z1959,Z1959⟩,⟨Z2676,(R (R Z7179 u16 16) u94 94),Z2676,Z2676⟩⟩,⟨⟨(R Z352 u87 87),(R Z4200 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1385,Z5733,Z1385,Z1385⟩,⟨Z2092,(R Z6710 u64 64),Z2092,Z2092⟩,⟨Z2876,(R (R Z7352 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨Z609,Z4932,Z609,Z609⟩,⟨(R Z1514 u94 94),(R (R Z5851 u63 63) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6852 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3091,Z7470,Z3091,Z3091⟩⟩,⟨⟨(R Z907 u26 26),(R Z5229 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1769,(R Z6230 u64 64),Z1769,Z1769⟩,⟨(R u49 Z2523 49),(R Z6976 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,Z7618,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z7803,Z161⟩,⟨Z1164,(R Z5546 u87 87),Z1164,Z1164⟩,⟨(R Z1990 u110 110),(R Z6474 u24 24),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2725 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4509 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z5761,Z1411,Z1411⟩,⟨Z2195,Z6751,Z2195,Z2195⟩,⟨(R u49 Z2902 49),(R Z7372 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),Z4992,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1586,(R Z5994 u94 94),Z1586,Z1586⟩,⟨(R u109 Z2325 109),Z6874,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3189 126),(R Z7508 u24 24),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z984 u87 87),Z5271,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1827 107),(R Z6272 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z7021 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,(R Z7648 u24 24),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7654 u24 24) u94 94),(R u1 Z5 1)⟩,⟨Z991,Z5285,Z991,Z991⟩,⟨Z1849,(R Z6284 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z7030 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z181,Z3765,Z7819,Z181⟩,⟨Z1245,(R Z5561 u87 87),Z1245,Z1245⟩,⟨Z1996,(R Z6486 u24 24),Z1996,Z1996⟩,⟨(R u22 Z2750 22),(R Z7289 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4528,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1421,Z5768,Z1421,Z1421⟩,⟨(R Z2206 u110 110),(R (R Z6767 u16 16) u24 24),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2937 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z698 78),Z5002,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1610,Z6007,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6889 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7532 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R Z7676 u24 24),(R u65 Z34 65)⟩,⟨Z1022,(R (R (R Z5339 u63 63) u87 87) u127 127),Z1022,Z1022⟩,⟨Z1876,Z6340,Z1876,Z1876⟩,⟨Z2639,(R Z7086 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1287 90),Z5667,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2051,(R Z6584 u94 94),Z2051,Z2051⟩,⟨(R Z2812 u63 63),(R Z7315 u16 16),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4618 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1447,Z5798,Z1447,Z1447⟩,⟨(R u107 Z2234 107),(R Z6805 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2989 126),Z7415,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z758,Z5025,Z758,Z758⟩,⟨Z1657,Z6088,Z1657,Z1657⟩,⟨Z2480,(R Z6928 u16 16),Z2480,Z2480⟩,⟨Z3320,(R Z7572 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7747 u64 64),(R u65 Z66 65)⟩,⟨Z1040,Z5387,Z1040,Z1040⟩,⟨(R u45 Z1898 45),(R Z6414 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2664,(R Z7139 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z309 8),Z3863,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5711,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u8 Z2068 8),Z6658,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7334 u16 16) u24 24) u94 94),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4708 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1471,Z5829,Z1471,Z1471⟩,⟨(R u43 Z2250 43),(R Z6824 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3056,Z7449,Z3056,Z3056⟩⟩,⟨⟨Z822,(R (R Z5053 u63 63) u127 127),Z822,Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6152,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6961,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,(R Z7599 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R Z7787 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1112 22),(R Z5529 u87 87),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1969,(R Z6450 u24 24),Z1969,Z1969⟩,⟨Z2681,(R Z7215 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4224,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1395,Z5740,Z1395,Z1395⟩,⟨(R Z2101 u72 72),Z6720,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2881,(R Z7359 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z615,Z4946,Z615,Z615⟩,⟨(R u22 Z1521 22),(R (R Z5861 u63 63) u127 127),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2301 45),Z6858,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3102,Z7483,Z3102,Z3102⟩⟩,⟨⟨Z941,Z5247,Z941,Z941⟩,⟨Z1778,(R Z6244 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z6983 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,Z7627,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R (R Z7658 u24 24) u94 94),(R u65 Z20 65)⟩,⟨Z998,Z5295,Z998,Z998⟩,⟨Z1856,Z6300,Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z7055 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3794,Z7828,(R Z188 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z5571 u63 63) u87 87) u127 127),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2021,Z6518,Z2021,Z2021⟩,⟨(R u126 Z2768 126),(R Z7297 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4540,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1431,(R (R Z5773 u63 63) u127 127),Z1431,Z1431⟩,⟨(R u43 Z2216 43),(R Z6772 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2960,(R Z7388 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5008,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6040 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6905 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3303 126),(R (R Z7538 u64 64) u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7681 u24 24) u64 64),(R u1 Z38 1)⟩,⟨Z1027,Z5366,Z1027,Z1027⟩,⟨Z1880,Z6350,Z1880,Z1880⟩,⟨Z2648,(R Z7098 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1336 90),Z5675,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2055,(R Z6594 u94 94),Z2055,Z2055⟩,⟨(R Z2834 u127 127),(R Z7322 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4640,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1451 90),Z5807,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2238 107),(R Z6809 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z7419,Z2999,Z2999⟩⟩,⟨⟨Z773,Z5031,Z773,Z773⟩,⟨Z1661,(R Z6106 u16 16),Z1661,Z1661⟩,⟨(R Z2484 u110 110),Z6933,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3325,(R Z7576 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7768 u64 64),(R u65 Z70 65)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨(R u109 Z1930 109),Z6422,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,(R (R Z7144 u64 64) u94 94),Z2669,Z2669⟩⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,⟨Z1362,(R (R Z5716 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2078,Z6674,Z2078,Z2078⟩,⟨Z2869,(R (R Z7339 u16 16) u24 24),Z2869,Z2869⟩⟩,⟨⟨(R Z591 u16 16),(R Z4923 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,Z5838,Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z6839 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3074 u64 64),(R Z7456 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5199,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,Z6176,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6967,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3412,(R (R Z7604 u64 64) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7792 u94 94),Z139⟩,⟨(R (R u22 Z1118 22) u24 24),(R Z5535 u87 87),(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨Z1975,(R (R Z6460 u24 24) u94 94),Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z7226 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4312 u63 63) u127 127),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1400,(R (R Z5749 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6724,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,(R (R Z7364 u16 16) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z631 45),(R Z4968 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1574,Z5956,Z1574,Z1574⟩,⟨(R u45 Z2312 45),Z6866,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7497,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z959,(R (R Z5257 u63 63) u127 127),Z959,Z959⟩,⟨Z1782,(R Z6256 u16 16),Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z6998,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R (R Z7634 u24 24) u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7663 u24 24),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z5302 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1862,(R Z6316 u94 94),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z7062 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3800,(R Z7839 u64 64),(R Z193 u72 72)⟩,⟨(R Z1275 u26 26),(R Z5578 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2035,Z6554,Z2035,Z2035⟩,⟨(R u126 Z2777 126),(R Z7303 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4556,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1435 u26 26),(R (R Z5782 u63 63) u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2225 43),Z6780,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7397 u16 16) u64 64),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z5013,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1626,(R Z6056 u24 24),Z1626,Z1626⟩,⟨Z2435,(R Z6917 u16 16),Z2435,Z2435⟩,⟨Z3307,(R Z7560 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7687 u24 24) u64 64),(R u1 Z42 1)⟩,⟨Z1031,Z5373,Z1031,Z1031⟩,⟨Z1884,Z6386,Z1884,Z1884⟩,⟨Z2652,(R (R Z7109 u24 24) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z282 78),Z3847,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1343 90),(R (R Z5692 u63 63) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2059 8),Z6616,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7326 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4669 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1455 90),(R (R Z5813 u63 63) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨(R u107 Z3028 107),(R (R Z7425 u24 24) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z5041 u63 63) u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1671,Z6120,Z1671,Z1671⟩,⟨(R u49 Z2496 49),Z6940,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3333,(R Z7587 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R Z7777 u94 94),(R u1 Z89 1)⟩,⟨(R Z1093 u86 86),(R (R Z5411 u63 63) u127 127),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1943,Z6432,Z1943,Z1943⟩,⟨Z2673,Z7160,Z2673,Z2673⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4100,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1371,(R (R Z5724 u63 63) u127 127),Z1371,Z1371⟩,⟨Z2086,Z6696,Z2086,Z2086⟩,⟨Z2873,(R (R Z7344 u16 16) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z603,Z4929,Z603,Z603⟩,⟨Z1509,(R (R Z5846 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u107 Z2274 107),(R Z6849 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R (R Z7460 u64 64) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5224 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z6204,Z1755,Z1755⟩,⟨(R u113 Z2520 113),(R (R Z6973 u24 24) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3420,Z7613,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3756,Z7797,(R u8 Z158 8)⟩,⟨Z1161,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1161,Z1161⟩,⟨Z1982,(R Z6468 u24 24),Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5757,Z1408,Z1408⟩,⟨Z2176,(R Z6736 u24 24),Z2176,Z2176⟩,⟨Z2891,(R (R Z7368 u16 16) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4975 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1580,Z5980,Z1580,Z1580⟩,⟨(R u109 Z2322 109),Z6871,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3151 109),(R (R Z7503 u24 24) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z971,(R (R Z5267 u63 63) u127 127),Z971,Z971⟩,⟨(R u107 Z1815 107),(R Z6264 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z7005 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,(R Z7645 u24 24),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R (R Z7672 u24 24) u64 64),(R u65 Z28 65)⟩,⟨Z1018,(R (R Z5309 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1870,Z6328,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R Z7848 u64 64),(R u1 Z206 1)⟩,⟨(R u90 Z1281 90),Z5653,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2047,(R Z6574 u94 94),Z2047,Z2047⟩,⟨Z2806,(R Z7310 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4588 u63 63) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1443 90),Z5790,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2229 107),Z6789,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z2983 126),Z7407,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z748 u16 16),Z5018,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6074,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6922 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3315 u127 127),(R Z7568 u24 24),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z7737 u94 94),(R u65 Z62 65)⟩,⟨Z1035,Z5382,Z1035,Z1035⟩,⟨Z1888,(R Z6404 u24 24),Z1888,Z1888⟩,⟨Z2660,(R Z7114 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z302 8),Z3859,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1353 90),Z5699,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2064 8),Z6632,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2843,(R Z7330 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4690 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1464,Z5820,Z1464,Z1464⟩,⟨(R u43 Z2246 43),(R (R Z6820 u24 24) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R Z7430 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z813,(R (R Z5046 u63 63) u127 127),Z813,Z813⟩,⟨(R Z1675 u94 94),(R Z6136 u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2506 113),(R Z6947 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7593,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R Z7782 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1102 22),(R Z5522 u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1962,Z6440,Z1962,Z1962⟩,⟨Z2677,(R Z7184 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z354 8),Z4206,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1391,Z5734,Z1391,Z1391⟩,⟨(R Z2097 u72 72),Z6714,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2877,(R (R Z7353 u16 16) u94 94),Z2877,Z2877⟩⟩,⟨⟨Z611,(R (R Z4936 u63 63) u127 127),Z611,Z611⟩,⟨(R Z1515 u94 94),Z5854,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2278 107),(R Z6853 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3098,Z7474,Z3098,Z3098⟩⟩,⟨⟨(R u90 Z923 90),(R Z5230 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1770,(R Z6232 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z6977 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,Z7619,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z165,Z3761,(R Z7807 u64 64),Z165⟩,⟨Z1166,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1166,Z1166⟩,⟨(R Z1991 u110 110),(R Z6476 u24 24),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u113 Z2726 113),(R Z7271 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,(R (R Z4512 u63 63) u127 127),Z455,Z455⟩,⟨Z1413,Z5763,Z1413,Z1413⟩,⟨Z2201,Z6758,Z2201,Z2201⟩,⟨(R u113 Z2921 113),(R Z7373 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4993,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1589,(R Z5996 u94 94),Z1589,Z1589⟩,⟨(R u109 Z2326 109),(R Z6880 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3195 126),(R Z7522 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5276 u63 63) u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1828 107),(R Z6274 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z7023,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,(R Z7650 u24 24),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3533,(R (R Z7655 u24 24) u94 94),(R u1 Z9 1)⟩,⟨Z992,Z5288,Z992,Z992⟩,⟨Z1850,(R (R Z6290 u16 16) u64 64),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z7033 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z182,Z3773,(R Z7822 u64 64),Z182⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z5565 u63 63) u87 87) u127 127),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2006,(R (R Z6490 u24 24) u64 64),Z2006,Z2006⟩,⟨(R Z2755 u62 62),(R Z7293 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z483 u26 26),Z4532,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1422,Z5769,Z1422,Z1422⟩,⟨(R u43 Z2212 43),(R Z6769 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R Z7383 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z699 78),Z5003,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1619 u87 87),Z6008,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2334 45),(R Z6892 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7533 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z7677 u24 24) u64 64),Z35⟩,⟨Z1023,Z5353,Z1023,Z1023⟩,⟨Z1877,Z6344,Z1877,Z1877⟩,⟨Z2645,Z7087,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z231 65),Z3828,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1293,Z5668,Z1293,Z1293⟩,⟨Z2052,(R Z6586 u94 94),Z2052,Z2052⟩,⟨(R Z2813 u63 63),(R Z7316 u16 16),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4620 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1448,Z5799,Z1448,Z1448⟩,⟨(R u107 Z2235 107),(R Z6806 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7416,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z764,Z5026,Z764,Z764⟩,⟨Z1658,Z6092,Z1658,Z1658⟩,⟨Z2481,(R Z6929 u16 16),Z2481,Z2481⟩,⟨Z3322,(R Z7573 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7753 u64 64),(R u65 Z67 65)⟩,⟨Z1041,(R (R Z5389 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u109 Z1918 109),(R Z6416 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,(R Z7140 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z310 8),Z3866,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5712,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u8 Z2069 8),Z6664,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7336 u16 16) u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4717 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,(R (R Z5831 u63 63) u127 127),Z1477,Z1477⟩,⟨(R u43 Z2251 43),(R Z6825 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3061,(R Z7453 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z5055 u63 63) u127 127),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6154,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6962 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3394,(R Z7600 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7788 u94 94),(R u65 Z127 65)⟩,⟨(R u22 Z1113 22),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1970,(R Z6454 u24 24),Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z7217,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4232,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1397,(R (R Z5742 u63 63) u127 127),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6721,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R (R Z7361 u16 16) u64 64),Z2882,Z2882⟩⟩,⟨⟨Z616,Z4947,Z616,Z616⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R Z5865 u63 63) u127 127),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2306 45),(R Z6862 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3103,(R Z7485 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z954,Z5248,Z954,Z954⟩,⟨Z1779,(R (R Z6246 u16 16) u24 24),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6991 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,(R Z7629 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R (R (R Z7659 u24 24) u64 64) u94 94),(R u65 Z21 65)⟩,⟨Z999,(R (R Z5297 u63 63) u127 127),Z999,Z999⟩,⟨Z1857,(R Z6302 u24 24),Z1857,Z1857⟩,⟨(R u113 Z2603 113),(R (R Z7056 u16 16) u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3795,(R Z7829 u64 64),(R Z189 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5572 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2026,(R Z6530 u64 64),Z2026,Z2026⟩,⟨(R u126 Z2771 126),(R (R Z7298 u16 16) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4549 u63 63) u127 127),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1432,Z5774,Z1432,Z1432⟩,⟨(R u43 Z2222 43),(R Z6773 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7391 u16 16) u64 64),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5009,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6044,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6908 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3304 126),(R Z7545 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7682 u24 24),(R u1 Z39 1)⟩,⟨Z1028,Z5368,Z1028,Z1028⟩,⟨Z1881,(R Z6354 u24 24),Z1881,Z1881⟩,⟨Z2649,Z7099,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1337 90),(R (R Z5679 u63 63) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2056 8),(R (R Z6598 u64 64) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7323 u16 16) u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4646 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1452 90),Z5808,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2239 107),Z6810,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3002 43),Z7420,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z774,Z5032,Z774,Z774⟩,⟨Z1668,(R Z6108 u16 16),Z1668,Z1668⟩,⟨(R Z2485 u110 110),(R Z6934 u24 24),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3326,(R (R Z7577 u24 24) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R Z7772 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5399,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u109 Z1931 109),Z6426,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,Z7149,Z2670,Z2670⟩⟩,⟨⟨Z344,Z4080,Z344,Z344⟩,⟨Z1365,Z5718,Z1365,Z1365⟩,⟨Z2080,(R Z6686 u64 64),Z2080,Z2080⟩,⟨Z2870,(R (R Z7340 u16 16) u24 24),Z2870,Z2870⟩⟩,⟨⟨Z596,Z4925,Z596,Z596⟩,⟨Z1505,Z5840,Z1505,Z1505⟩,⟨(R u107 Z2271 107),Z6842,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3075 u64 64),(R Z7457 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5202,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1745,Z6182,Z1745,Z1745⟩,⟨(R u113 Z2516 113),(R Z6970 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3413,Z7608,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R (R Z7793 u64 64) u94 94),Z141⟩,⟨(R (R u22 Z1121 22) u24 24),(R Z5537 u87 87),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1976,(R Z6462 u24 24),Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R (R Z7229 u24 24) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4380 u87 87),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1403,(R (R Z5751 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6725,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2886,(R (R Z7365 u16 16) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u45 Z633 45),(R Z4970 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,Z5960,Z1575,Z1575⟩,⟨(R u109 Z2319 109),(R Z6868 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7500 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z960,Z5258,Z960,Z960⟩,⟨Z1784,(R (R Z6258 u16 16) u94 94),Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z7000 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R Z7639 u24 24),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7667 u24 24),(R u65 Z25 65)⟩,⟨Z1009,Z5304,Z1009,Z1009⟩,⟨Z1863,Z6320,Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z7063 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,Z3811,(R Z7841 u64 64),Z194⟩,⟨(R Z1276 u26 26),(R (R (R Z5580 u63 63) u87 87) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2043,(R Z6566 u64 64),Z2043,Z2043⟩,⟨(R Z2783 u86 86),(R (R Z7306 u16 16) u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 Z498 78),Z4572,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1440 90),(R (R Z5785 u63 63) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2226 107),(R Z6781 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2973 126),Z7398,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z724,Z5014,Z724,Z724⟩,⟨(R (R Z1646 u16 16) u24 24),Z6064,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R Z2456 u64 64),(R Z6918 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3308,(R Z7563 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R (R Z7704 u64 64) u94 94),(R u1 Z43 1)⟩,⟨Z1032,Z5378,Z1032,Z1032⟩,⟨Z1885,Z6390,Z1885,Z1885⟩,⟨Z2653,(R Z7110 u24 24),Z2653,Z2653⟩⟩,⟨⟨(R u78 Z291 78),Z3848,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1347 90),Z5693,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2060,Z6620,Z2060,Z2060⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7327 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4672 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1456,(R (R Z5815 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u43 Z2243 43),Z6814,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),(R Z7426 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z807 78),Z5042,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1672 u94 94),(R Z6122 u24 24),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2499 49),Z6941,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3337,(R Z7588 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R Z7778 u94 94),(R u1 Z91 1)⟩,⟨(R Z1094 u87 87),(R (R Z5414 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1955,Z6434,Z1955,Z1955⟩,⟨Z2674,(R Z7175 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4118 u63 63) u127 127),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1383,Z5725,Z1383,Z1383⟩,⟨Z2087,(R Z6698 u64 64),Z2087,Z2087⟩,⟨Z2874,(R Z7345 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z604,Z4930,Z604,Z604⟩,⟨Z1510,Z5847,Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R Z6850 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3087,Z7464,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5225 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z6210,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z6974 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,Z7614,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3758,Z7798,(R u8 Z159 8)⟩,⟨Z1162,(R Z5542 u87 87),Z1162,Z1162⟩,⟨Z1985,(R Z6470 u24 24),Z1985,Z1985⟩,⟨(R u113 Z2719 113),(R Z7256 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4480,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,Z5758,Z1409,Z1409⟩,⟨Z2177,(R Z6739 u94 94),Z2177,Z2177⟩,⟨Z2892,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,(R Z5982 u24 24),Z1583,Z1583⟩,⟨(R u109 Z2323 109),Z6872,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3185 126),(R Z7506 u24 24),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z982,Z5269,Z982,Z982⟩,⟨(R u107 Z1818 107),(R Z6266 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R Z7646 u24 24),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7673 u24 24),(R u65 Z29 65)⟩,⟨Z1019,(R (R Z5311 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1873,Z6332,Z1873,Z1873⟩,⟨Z2626,Z7069,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1283 90),Z5659,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2048,(R Z6578 u94 94),Z2048,Z2048⟩,⟨(R Z2808 u63 63),(R (R Z7311 u16 16) u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u78 Z503 78),Z4592,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1444,Z5791,Z1444,Z1444⟩,⟨(R u107 Z2230 107),(R Z6797 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2984 126),(R Z7411 u24 24),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5020 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6078,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6923 u16 16) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,(R (R Z7569 u24 24) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7738 u94 94),(R u65 Z63 65)⟩,⟨Z1037,Z5383,Z1037,Z1037⟩,⟨Z1889,Z6406,Z1889,Z1889⟩,⟨Z2661,(R Z7116 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z304 8),Z3860,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5701 u63 63) u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2065 8),Z6638,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2846,(R (R Z7331 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4692 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R (R Z5822 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R Z6821 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3047 u127 127),(R Z7432 u24 24),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u78 Z815 78),Z5048,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1677 u94 94),Z6140,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2507 113),(R Z6950 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,Z7595,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R Z7783 u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1103 22),(R Z5523 u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1965,Z6442,Z1965,Z1965⟩,⟨Z2678,(R (R Z7187 u16 16) u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z357 8),Z4208,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1392,Z5735,Z1392,Z1392⟩,⟨(R Z2098 u72 72),(R Z6715 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2878,(R Z7354 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z612,(R Z4938 u87 87),Z612,Z612⟩,⟨(R Z1516 u94 94),(R (R Z5856 u63 63) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2294,(R (R Z6855 u64 64) u94 94),Z2294,Z2294⟩,⟨Z3099,Z7475,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z924 90),(R Z5231 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1771,(R Z6234 u16 16),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z6978 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3437,(R Z7622 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z175,Z3762,(R Z7811 u64 64),Z175⟩,⟨Z1167,(R Z5552 u87 87),Z1167,Z1167⟩,⟨(R Z1993 u110 110),(R Z6478 u24 24),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2731,(R Z7277 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1418,Z5764,Z1418,Z1418⟩,⟨(R Z2202 u110 110),(R Z6763 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2924 113),(R Z7374 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4997,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1599,Z6004,Z1599,Z1599⟩,⟨(R u109 Z2327 109),(R Z6883 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7527,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z986,Z5278,Z986,Z986⟩,⟨(R u107 Z1830 107),(R Z6278 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),Z7024,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R (R Z7651 u24 24) u64 64),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R (R Z7656 u24 24) u94 94),(R u1 Z18 1)⟩,⟨Z993,(R (R Z5291 u63 63) u127 127),Z993,Z993⟩,⟨Z1851,(R (R Z6292 u16 16) u64 64),Z1851,Z1851⟩,⟨(R u49 Z2587 49),(R Z7041 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z183,Z3774,Z7823,Z183⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5568 u87 87),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2018,(R (R Z6492 u24 24) u64 64),Z2018,Z2018⟩,⟨(R u126 Z2762 126),(R Z7294 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4536,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1423,Z5770,Z1423,Z1423⟩,⟨(R u43 Z2213 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7384 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z702 78),Z5006,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6014,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6897,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3301 126),(R Z7534 u94 94),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7678 u24 24),(R u1 Z36 1)⟩,⟨Z1025,Z5360,Z1025,Z1025⟩,⟨Z1878,(R Z6346 u64 64),Z1878,Z1878⟩,⟨Z2646,(R Z7094 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,Z5669,Z1306,Z1306⟩,⟨(R u8 Z2053 8),(R Z6588 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2816,(R (R Z7320 u16 16) u24 24),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z525 43),Z4628,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1449,(R (R Z5801 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u107 Z2236 107),Z6807,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z7417,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z767,(R (R Z5028 u63 63) u127 127),Z767,Z767⟩,⟨Z1659,(R Z6098 u64 64),Z1659,Z1659⟩,⟨(R Z2482 u110 110),(R Z6930 u16 16),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3323,(R Z7574 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R Z7758 u64 64),(R u65 Z68 65)⟩,⟨Z1042,Z5394,Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z6418,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,(R Z7141 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z320,Z3868,Z320,Z320⟩,⟨Z1360,Z5713,Z1360,Z1360⟩,⟨Z2076,Z6666,Z2076,Z2076⟩,⟨Z2867,(R (R Z7337 u16 16) u24 24),Z2867,Z2867⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4720 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1489,(R (R Z5834 u63 63) u127 127),Z1489,Z1489⟩,⟨(R u43 Z2252 43),(R (R Z6828 u24 24) u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3067,(R Z7454 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5196,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6160,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6965,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R Z7601 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R (R Z7790 u64 64) u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1114 22),(R Z5532 u87 87),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1972,(R Z6456 u24 24),Z1972,Z1972⟩,⟨(R u49 Z2688 49),(R Z7218 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4244,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1398,Z5743,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6722 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2883,(R (R Z7362 u16 16) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z617,Z4949,Z617,Z617⟩,⟨Z1572,(R (R Z5867 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u45 Z2308 45),Z6863,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3104,(R Z7492 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z957,Z5249,Z957,Z957⟩,⟨Z1780,(R (R Z6248 u16 16) u24 24),Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6992 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z7631 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7660 u24 24),(R u65 Z22 65)⟩,⟨Z1003,Z5298,Z1003,Z1003⟩,⟨Z1858,(R Z6304 u24 24),Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3797,Z7833,(R Z190 u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5573 u87 87),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2029,(R Z6534 u94 94),Z2029,Z2029⟩,⟨Z2772,(R Z7301 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4550 u63 63) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1433,Z5776,Z1433,Z1433⟩,⟨(R u43 Z2223 43),(R Z6775 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2970 u26 26),(R Z7393 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (R Z5011 u63 63) u127 127),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6050,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6914,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3305 126),(R Z7551 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7683 u24 24),(R u1 Z40 1)⟩,⟨Z1029,Z5370,Z1029,Z1029⟩,⟨Z1882,(R Z6356 u24 24),Z1882,Z1882⟩,⟨Z2650,Z7103,Z2650,Z2650⟩⟩,⟨⟨Z247,Z3843,Z247,Z247⟩,⟨(R u90 Z1341 90),Z5682,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2057,(R (R Z6600 u64 64) u94 94),Z2057,Z2057⟩,⟨(R Z2836 u87 87),(R Z7324 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4648 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1453 90),(R (R Z5810 u63 63) u127 127),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2240 107),Z6811,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3007 43),(R Z7422 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z776,Z5033,Z776,Z776⟩,⟨Z1669,Z6112,Z1669,Z1669⟩,⟨(R u49 Z2490 49),Z6936,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R Z7579 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3672,(R (R Z7775 u64 64) u94 94),Z87⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z5402 u63 63) u127 127),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u109 Z1936 109),Z6428,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2671,(R Z7151 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4084,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1368,Z5720,Z1368,Z1368⟩,⟨Z2081,Z6690,Z2081,Z2081⟩,⟨Z2871,(R (R Z7341 u16 16) u24 24),Z2871,Z2871⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨Z1506,(R (R Z5842 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u107 Z2272 107),Z6844,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3076,(R Z7458 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5203,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1748,(R Z6186 u24 24),Z1748,Z1748⟩,⟨(R u113 Z2517 113),(R Z6971 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,(R Z7611 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3722,(R (R Z7795 u64 64) u94 94),(R u8 Z146 8)⟩,⟨Z1159,(R Z5538 u87 87),Z1159,Z1159⟩,⟨Z1979,(R Z6464 u24 24),Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R Z7232 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,(R (R (R Z4417 u63 63) u87 87) u127 127),Z406,Z406⟩,⟨Z1404,Z5753,Z1404,Z1404⟩,⟨Z2155,Z6728,Z2155,Z2155⟩,⟨Z2887,(R (R Z7366 u16 16) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u45 Z634 45),(R Z4972 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,(R Z5966 u16 16),Z1577,Z1577⟩,⟨(R u109 Z2320 109),Z6869,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7501 u24 24),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z962,Z5263,Z962,Z962⟩,⟨(R u43 Z1789 43),(R (R Z6260 u16 16) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z7003 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,(R (R Z7643 u24 24) u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R Z7668 u24 24),(R u65 Z26 65)⟩,⟨Z1016,(R (R Z5306 u63 63) u127 127),Z1016,Z1016⟩,⟨Z1864,Z6324,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R Z7064 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R Z7842 u64 64),(R u1 Z195 1)⟩,⟨(R Z1278 u26 26),(R (R (R Z5583 u63 63) u87 87) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2044,(R Z6568 u64 64),Z2044,Z2044⟩,⟨Z2787,(R Z7307 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z499 90),Z4576,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1441 90),(R (R Z5787 u63 63) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2227 107),(R Z6784 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7399 u24 24),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z746 u16 16),Z5015,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z6068 u94 94),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6919 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3309,(R Z7565 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7734 u94 94),(R u1 Z44 1)⟩,⟨Z1033,Z5379,Z1033,Z1033⟩,⟨Z1886,Z6392,Z1886,Z1886⟩,⟨Z2654,(R Z7111 u24 24),Z2654,Z2654⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3854,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1348 90),Z5694,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2062 8),(R Z6628 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2840,(R Z7328 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z554 107),Z4680,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1458,Z5818,Z1458,Z1458⟩,⟨(R u43 Z2244 43),(R Z6817 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),(R Z7428 u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z809,Z5043,Z809,Z809⟩,⟨(R Z1673 u94 94),(R Z6124 u24 24),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2502 49),Z6942,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3339,Z7589,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3679,(R Z7779 u94 94),(R u1 Z100 1)⟩,⟨(R u22 Z1100 22),(R (R Z5416 u63 63) u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1956,Z6436,Z1956,Z1956⟩,⟨Z2675,(R (R Z7176 u16 16) u24 24),Z2675,Z2675⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4120 u63 63) u127 127),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1384,(R (R Z5731 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2089,(R Z6700 u64 64),Z2089,Z2089⟩,⟨Z2875,(R Z7349 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z608,Z4931,Z608,Z608⟩,⟨(R Z1513 u94 94),(R (R Z5849 u63 63) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2276 107),(R Z6851 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,Z7468,Z3089,Z3089⟩⟩,⟨⟨Z883,(R Z5226 u87 87),Z883,Z883⟩,⟨Z1768,Z6218,Z1768,Z1768⟩,⟨Z2522,(R Z6975 u24 24),Z2522,Z2522⟩,⟨Z3433,(R Z7617 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3759,(R Z7802 u64 64),(R u8 Z160 8)⟩,⟨Z1163,(R Z5544 u87 87),Z1163,Z1163⟩,⟨Z1988,(R Z6472 u24 24),Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R Z7261 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5760 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2178,Z6742,Z2178,Z2178⟩,⟨Z2893,(R Z7370 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4991,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,(R Z5984 u24 24),Z1584,Z1584⟩,⟨(R u109 Z2324 109),(R Z6873 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3186 126),(R Z7507 u24 24),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z983 u87 87),Z5270,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1819 107),(R Z6270 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z7015 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R Z7647 u24 24),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3598,(R Z7674 u24 24),(R u65 Z30 65)⟩,⟨Z1020,(R Z5331 u87 87),Z1020,Z1020⟩,⟨Z1874,Z6334,Z1874,Z1874⟩,⟨Z2628,(R Z7073 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1284 90),(R (R Z5662 u63 63) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2049,(R Z6580 u94 94),Z2049,Z2049⟩,⟨Z2810,(R Z7312 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4600,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1445,Z5792,Z1445,Z1445⟩,⟨(R u107 Z2232 107),Z6800,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7413,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z752,Z5023,Z752,Z752⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6084,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨Z2478,(R Z6924 u16 16),Z2478,Z2478⟩,⟨Z3318,(R Z7570 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R (R Z7740 u64 64) u94 94),(R u65 Z64 65)⟩,⟨Z1038,Z5384,Z1038,Z1038⟩,⟨Z1890,Z6410,Z1890,Z1890⟩,⟨Z2662,(R (R Z7117 u24 24) u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z305 8),Z3861,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5704 u63 63) u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2066,Z6648,Z2066,Z2066⟩,⟨Z2852,(R (R Z7332 u16 16) u24 24),Z2852,Z2852⟩⟩,⟨⟨Z565,Z4696,Z565,Z565⟩,⟨Z1467,(R (R Z5827 u63 63) u127 127),Z1467,Z1467⟩,⟨(R u43 Z2248 43),(R Z6822 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,(R (R Z7433 u24 24) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z5050 u63 63) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6146,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6958 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R Z7596 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7784 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1104 22),(R Z5525 u87 87),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1966,(R Z6446 u64 64),Z1966,Z1966⟩,⟨Z2679,(R Z7193 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u8 Z360 8),Z4212,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1393,(R (R Z5737 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2099 u72 72),Z6718,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2879,(R Z7357 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z613,Z4940,Z613,Z613⟩,⟨(R Z1517 u94 94),Z5857,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),Z6856,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3100,(R Z7478 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z932 u86 86),(R Z5232 u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1772,(R Z6236 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z6980 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3439,Z7623,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z176,Z3763,(R Z7814 u64 64),Z176⟩,⟨Z1168,(R Z5555 u87 87),Z1168,Z1168⟩,⟨(R Z1994 u110 110),(R Z6480 u24 24),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2734,(R Z7282 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z463,Z4524,Z463,Z463⟩,⟨Z1419,Z5765,Z1419,Z1419⟩,⟨(R Z2203 u110 110),(R Z6764 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2928 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4999,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,Z6005,Z1601,Z1601⟩,⟨(R (R u109 Z2328 109) u110 110),Z6886,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7530 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z988 u87 87),Z5279,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1837,(R Z6280 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z7026 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,(R (R Z7652 u24 24) u94 94),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33221 ok33221)
