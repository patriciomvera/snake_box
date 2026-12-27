import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s20907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939716652) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 7822347334334842257472) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 107762877497404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976913)) (node (node (lf 2885804043) (lf 79172890591248) (lf 2885804043) (lf 2885804043)) (node (lf 4362477609) (lf 116009483075620) (lf 4362477609) (lf 4362477609)) (node (lf 680003) (lf 7010528451209908797478) (lf 680003) (lf 680003)) (lf 8389566525)) (node (node (lf 7748434236364146507923) (lf 7822320290746845429784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1044923083607834632) (lf 12953526455) (lf 12953526455)) (node (lf 2056347) (lf 1044931877553012784) (lf 2056347) (lf 2056347)) (lf 3260709)) (node (node (lf 855771900802187414) (lf 123153356161064) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115624272048) (lf 7231916388498450808846) (lf 106115624272048) (lf 106115624272048)) (lf 16443547813) (lf 3457393))) (node (node (node (lf 1204363) (lf 900825489529700416) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 927853681478058060) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 7674593222366639472676) (lf 1695823) (lf 1695823)) (lf 7047094321)) (node (node (lf 1679505) (lf 7822284257551779889168) (lf 1679505) (lf 1679505)) (node (lf 16308953267) (lf 950373881993625642) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 1062940778772791334) (lf 729159) (lf 729159)) (lf 16779165886)) (node (node (lf 2080579607) (lf 1134993975837786142) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078618) (lf 747672308961034248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810637) (lf 9003056039848619868208) (lf 1810637) (lf 1810637)) (lf 3277113)) (node (node (lf 106113677861009) (lf 900814491527741484) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172896167502018) (lf 765693304540315668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047028777) (lf 684626312694005776))) (node (node (node (lf 1351813) (lf 109964249989192) (lf 1351813) (lf 1351813)) (node (lf 11879669927) (lf 116007604027400) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412365) (lf 7231916400593078714404) (lf 53331750412365) (lf 53331750412365)) (lf 16980549875)) (node (node (lf 13892706443) (lf 9298113855443775946768) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 950367285460631602) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023575) (lf 8560090984400371990570) (lf 2023575) (lf 2023575)) (lf 3227907)) (node (node (lf 101715094462601) (lf 954849990474891294) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356211743) (lf 7674647250169005228040) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 8560172056890246201400) (lf 942183) (lf 942183)) (lf 3408201)) (node (node (lf 88255274378863047984037892) (lf 7600923349557583544374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135164195684672269221896) (lf 936838893184614436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819) (lf 864780748853870616))) (node (node (node (lf 7305658333200028598407) (lf 138551552344184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819161231) (lf 950360686377500692) (lf 12819161231) (lf 12819161231)) (node (lf 5436416017) (lf 1062939679261163556) (lf 5436416017) (lf 5436416017)) (lf 66528306077753)) (node (node (lf 88520417992841) (lf 7822194189957278826520) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076653869361651925142) (lf 1062965523690389572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 8560226092389193351210) (lf 15101272265) (lf 15101272265)) (lf 3227925)) (node (node (lf 12550660251) (lf 864793387331960872) (lf 12550660251) (lf 12550660251)) (node (lf 1564855) (lf 8560226073697495678984) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1099008059235991612) (lf 7852597349) (lf 7852597349)) (lf 3424599)) (node (node (lf 22542605918217) (lf 9298023806540972556346) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 96767761154096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127590573) (lf 102265520603176)))) (node (node (node (node (lf 155655) (lf 864791194952532022) (lf 155655) (lf 155655)) (node (lf 10994736873683535806474) (lf 954868682172563520) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027432139) (lf 1044942876427747396) (lf 14027432139) (lf 14027432139)) (lf 7449944113)) (node (node (lf 1663115) (lf 774698308798349328) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 950352991003951142) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 7674638259462424887334) (lf 1728659) (lf 1728659)) (lf 139104664527069)) (node (node (lf 1243006692703223812) (lf 927825094175735832) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 6789140484234552836104) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 7674701315354766327856) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 10805829785) (lf 9297978762848117375020) (lf 10805829785) (lf 10805829785)) (node (lf 565315) (lf 936826793187835918) (lf 565315) (lf 565315)) (lf 7449927719) (lf 3228021))) (node (node (node (lf 7158066364012550996100) (lf 927847087293972544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477755949) (lf 954876378753957966) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465358) (lf 6567806592340562624548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577896691)) (node (node (lf 1679533) (lf 7527172381168909221904) (lf 1679533) (lf 1679533)) (node (lf 12416606373) (lf 1098994318964588586) (lf 12416606373) (lf 12416606373)) (node (lf 581655) (lf 8560226090190170095654) (lf 581655) (lf 581655)) (lf 8389599329)) (node (node (lf 10268893331) (lf 7084369466302363254814) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026797) (lf 8781397851398063046664) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 7010591508201761865778) (lf 778271) (lf 778271)) (lf 3244351)) (node (node (lf 8265006124671624741008) (lf 9298077842039919706156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172895966150788) (lf 7674638249566820237332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638249700) (lf 878304191582781456))) (node (node (node (lf 13221798021) (lf 112163273244748) (lf 13221798021) (lf 13221798021)) (node (lf 12819243175) (lf 950352989393338382) (lf 12819243175) (lf 12819243175)) (node (lf 5436465225) (lf 9002803831672416895012) (lf 5436465225) (lf 5436465225)) (lf 16980549845)) (node (node (lf 7600770206283894702214) (lf 7084261376612771282968) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930791) (lf 1098994319501459506) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385289) (lf 9002839863767970807850) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 6789122479188201341064) (lf 1134993975838441502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691405471) (lf 8560117987306438590472) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 1044939574134423612) (lf 1990885) (lf 1990885)) (lf 3375437)) (node (node (lf 15369347237) (lf 9298059833138968330294) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035271) (lf 91270203015206) (lf 128107132035271) (lf 128107132035271)) (lf 9224444023324234301610) (lf 107212585238552))) (node (node (node (lf 40134926016521) (lf 684626316250775568) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780697633505422) (lf 1062965520469164052) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573321) (lf 8560145024297365651492) (lf 123709085573321) (lf 123709085573321)) (lf 8389615675)) (node (node (lf 11879587985) (lf 7084369463003828371480) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1071984268823871592) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 9003056036550084984874) (lf 761883) (lf 761883)) (lf 3424537)) (node (node (lf 1269909) (lf 927847081589604392) (lf 1269909) (lf 1269909)) (node (lf 4362592317) (lf 8707908112678497615880) (lf 4362592317) (lf 4362592317)) (node (lf 7315693605) (lf 8707908142365311565886) (lf 7315693605) (lf 7315693605)) (lf 3318163)) (node (node (lf 57727649128487) (lf 9298086856935755857978) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 1062946279820984368) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135037413930598572) (lf 109964249595944)))) (node (node (node (node (lf 1138821) (lf 878307492936286266) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 1135012667536113728) (lf 15772000427) (lf 15772000427)) (node (lf 14027432133) (lf 1099005863165591656) (lf 14027432133) (lf 14027432133)) (lf 893033)) (node (node (lf 13624500363) (lf 7084387473004291375120) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944592) (lf 1062965521677123622) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762089264516544363790356) (lf 7674647266661679644710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1139548161054703836)) (node (node (lf 10268876947) (lf 9298113859841822457880) (lf 10268876947) (lf 10268876947)) (node (lf 67624059232299) (lf 7674584199774221926408) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305045) (lf 8560172052492199690288) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 123705863954585) (lf 7379562415175108132908) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 8781695092272004923406) (lf 1663171) (lf 1663171)) (lf 15638257831) (lf 3375481))) (node (node (node (lf 4630585349) (lf 1008911880586788928) (lf 4630585349) (lf 4630585349)) (node (lf 11611234469) (lf 1135023662652391508) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717199) (lf 7231889378995314442276) (lf 131405532717199) (lf 131405532717199)) (lf 16846315699)) (node (node (lf 17043571204103) (lf 900799098364952592) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443138213) (lf 950367285326413872) (lf 16443138213) (lf 16443138213)) (node (lf 1777863) (lf 6789194546121779052586) (lf 1777863) (lf 1777863)) (lf 8389402689)) (node (node (lf 12282159251) (lf 9297996769550045495326) (lf 12282159251) (lf 12282159251)) (node (lf 1423172670715281452) (lf 7674611221371986198536) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 123709823844560) (lf 882806686598266936) (lf 123709823844560) (lf 123709823844560)) (lf 3547567)) (node (node (lf 417827) (lf 954857687056285740) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 1044916484390223892) (lf 13490512007) (lf 13490512007)) (lf 15638233288) (lf 900799095143686160))) (node (node (node (lf 2617368583) (lf 113262784872526) (lf 2617368583) (lf 2617368583)) (node (lf 16040583345) (lf 116008006680590) (lf 16040583345) (lf 16040583345)) (node (lf 5436465169) (lf 8560090981101837107236) (lf 5436465169) (lf 5436465169)) (lf 2023667)) (node (node (lf 44533509398543) (lf 819738698689347608) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855638) (lf 1044951124375568440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 1062942977796046890) (lf 8120967257) (lf 8120967257)) (lf 3211529)) (node (node (lf 1269787) (lf 94566053412904) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 1062924286098374664) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 1062957271447273532) (lf 1892547) (lf 1892547)) (lf 3359055)) (node (node (lf 10847144912192706764834) (lf 1008906380142968886) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107132035269) (lf 93469226270762) (lf 128107132035269) (lf 128107132035269)) (lf 8389500973) (lf 864780749256523806))) (node (node (node (lf 110510650499207) (lf 9297870661063897497616) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176731336846) (lf 116010289201200) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085556881) (lf 8707745998485074772004) (lf 123709085556881) (lf 123709085556881)) (lf 16980598971)) (node (node (lf 114909770817673) (lf 7084387477402337886232) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772715033) (lf 720654014831771656) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 8560090987698906873904) (lf 1810635) (lf 1810635)) (lf 3408159)) (node (node (lf 120957017735316) (lf 1135012667535654952) (lf 120957017735316) (lf 120957017735316)) (node (lf 4362575929) (lf 9003074032256896827400) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 8707908152260916215888) (lf 15906709733) (lf 15906709733)) (lf 3473761)) (node (node (lf 31339370061861) (lf 7527172407557188288576) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772262603) (lf 1044932980823097394) (lf 15772262603) (lf 15772262603)) (lf 1135037413527748780) (lf 10939727912)))) (node (node (node (node (lf 1138823) (lf 1008913531397734458) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 927851482454802504) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 6494001601647080685604) (lf 14832738501) (lf 14832738501)) (lf 892977)) (node (node (lf 1679499) (lf 9297996761853464100880) (lf 1679499) (lf 1679499)) (node (lf 11289920813158002606098) (lf 950360687853895722) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002018649834406084) (lf 855775192826740774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846282943)) (node (node (lf 1253525) (lf 837756396002148382) (lf 1253525) (lf 1253525)) (node (lf 102816351084699) (lf 6272640657369000624136) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 8707800048277673082928) (lf 14832804045) (lf 14832804045)) (lf 3162419)) (node (node (lf 15100813465) (lf 8265006130714777223212) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115941660810297348) (lf 6493992585651732906004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15503777959) (lf 3219847))) (node (node (node (lf 1122437) (lf 1135012670153392192) (lf 1122437) (lf 1122437)) (node (lf 130304007577765) (lf 950352988990685192) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416623758) (lf 6567833613938326896676) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13724936103172250681444)) (node (node (lf 113809185431687) (lf 9298077826646756917264) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443023509) (lf 1062965522348212272) (lf 16443023509) (lf 16443023509)) (node (lf 2023635) (lf 8560081977201117233194) (lf 2023635) (lf 2023635)) (lf 794689)) (node (node (lf 31337759285257) (lf 864777997927317534) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656265465900) (lf 7231916385199915925512) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 123709555343520) (lf 1098979471933276216) (lf 123709555343520) (lf 123709555343520)) (lf 3260741)) (node (node (lf 1466531) (lf 1135001672419835948) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 792723705108496420) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 107212048367632))) (node (node (node (lf 13355786375) (lf 123158389522528) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 950350790772703252) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395921) (lf 8707691955289546227748) (lf 53331750395921) (lf 53331750395921)) (lf 16577781943)) (node (node (lf 1225023082331250696) (lf 954846689523728408) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 135802505322675) (lf 116012436029500) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901657) (lf 8707718980185845383210) (lf 8120901657) (lf 8120901657)) (lf 3440913)) (node (node (lf 1269899) (lf 954863182198259752) (lf 1269899) (lf 1269899)) (node (lf 12819325111) (lf 8560145008904202862600) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 1062977062656868412) (lf 1990851) (lf 1990851)) (lf 3539279)) (node (node (lf 127005875298439) (lf 7527136375461634375738) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013001) (lf 1044928582776586282) (lf 119311039013001) (lf 119311039013001)) (lf 139104127639757) (lf 107212987891742))) (node (node (node (lf 900799099506311300) (lf 918813493921382416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288703017) (lf 129756533358700) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322190992) (lf 8781695104366632828964) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846315707)) (node (node (lf 3422724115) (lf 9297996766251510611992) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 792721504474628104) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 8707691961886615994416) (lf 2056403) (lf 2056403)) (lf 3522847)) (node (node (lf 10551960982613777399822) (lf 1135017065582231592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389089) (lf 87970460172302) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443613413) (lf 9003074085033454960744) (lf 16443613413) (lf 16443613413)) (lf 3342697)) (node (node (lf 57728185999397) (lf 7600977398250670227520) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1044936279357980728) (lf 1679437) (lf 1679437)) (lf 1958119) (lf 837764099630121004))))) (node (node (node (node (node (lf 90117) (lf 107213927415852) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 8265069192104676802624) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124497688531386436) (lf 114359947362364) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7449976881)) (node (node (lf 1171595) (lf 1134986279256391696) (lf 1171595) (lf 1171595)) (node (lf 3288670225) (lf 936838888017231908) (lf 3288670225) (lf 3288670225)) (node (lf 1745107) (lf 7231889380094826070054) (lf 1745107) (lf 1745107)) (lf 8389500989)) (node (node (lf 1220629) (lf 900803496411463704) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 6125057697579801018376) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867216195738) (lf 1062946276330930224) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3309861)) (node (node (lf 855771900802187406) (lf 1135030259721961512) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115624272032) (lf 7674638246268285353998) (lf 106115624272032) (lf 106115624272032)) (lf 15369543845) (lf 3482023))) (node (node (node (lf 1335435) (lf 900827140743299136) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 1008918474770874444) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 8560036937906308562980) (lf 61028331806735) (lf 61028331806735)) (lf 663601)) (node (node (lf 13758734481) (lf 8265006115321614434320) (lf 13758734481) (lf 13758734481)) (node (lf 12550824083) (lf 1044951123436044330) (lf 12550824083) (lf 12550824083)) (node (lf 729111) (lf 1071947978161750054) (lf 729111) (lf 729111)) (lf 16510730430)) (node (node (lf 3691192343) (lf 7084324430306089467934) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 7010510420318724866056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2072797) (lf 8781713125362212110384) (lf 2072797) (lf 2072797)) (lf 3178813)) (node (node (lf 123705863905425) (lf 9298059827641410191404) (lf 123705863905425) (lf 123705863905425)) (node (lf 7822338331541218279556) (lf 7674611227969055965204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500509225) (lf 711647910458277904))) (node (node (node (lf 1613957) (lf 1135017068199903304) (lf 1613957) (lf 1613957)) (node (lf 12819243179) (lf 1062965519663857672) (lf 12819243179) (lf 12819243179)) (node (lf 5436465229) (lf 7674638258362913259556) (lf 5436465229) (lf 5436465229)) (lf 16443662549)) (node (node (lf 10671480967) (lf 1008885489422041104) (lf 10671480967) (lf 10671480967)) (node (lf 134152767963284) (lf 950373882530496562) (lf 134152767963284) (lf 134152767963284)) (node (lf 1108004269683425430) (lf 828755793951522858) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3252619)) (node (node (lf 88520954912905) (lf 9298113863140357341214) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 8560090965708674318344) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 8707908139066776682552) (lf 942187) (lf 942187)) (lf 3424585)) (node (node (lf 10773348921001831055364) (lf 864791192066850870) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877768) (lf 1062939682751217700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787) (lf 878307490654584856))) (node (node (node (lf 1122313) (lf 6862873421732043227152) (lf 1122313) (lf 1122313)) (node (lf 16040583335) (lf 116008409333780) (lf 16040583335) (lf 16040583335)) (node (lf 6510223377) (lf 1071946878650122276) (lf 6510223377) (lf 6510223377)) (lf 8121032761)) (node (node (lf 10805715081) (lf 8264916047727113371672) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 1098994320709419076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 8707800044979138199594) (lf 15101272217) (lf 15101272217)) (lf 3277077)) (node (node (lf 12550627475) (lf 900822184887795752) (lf 12550627475) (lf 12550627475)) (node (lf 1564831) (lf 8707800026287440527368) (lf 1564831) (lf 1564831)) (node (lf 7047258181) (lf 7674728344649111994430) (lf 7047258181) (lf 7047258181)) (lf 3473751)) (node (node (lf 57727112241189) (lf 900822188109135930) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 855780696961564720) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307497500845) (lf 107214866432040)))) (node (node (node (node (lf 155659) (lf 878307492667850806) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 9298113881832055013440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871749) (lf 1062957274937262148) (lf 130305886871749) (lf 130305886871749)) (lf 909393)) (node (node (lf 11476787339) (lf 9297933711458680799248) (lf 11476787339) (lf 11476787339)) (node (lf 11879686289) (lf 950360687585460262) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 8560081975002093977638) (lf 1744981) (lf 1744981)) (lf 139105000128748)) (node (node (lf 10182981044251920580612) (lf 9298086838244058185752) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399027) (lf 738665109706276872) (lf 34638710399027) (lf 34638710399027)) (node (lf 8389402717) (lf 8560145030894435418160) (lf 8389402717) (lf 8389402717)) (lf 3227943)) (node (node (lf 10805829777) (lf 7084387488397454164012) (lf 10805829777) (lf 10805829777)) (node (lf 581699) (lf 1062927584633257998) (lf 581699) (lf 581699)) (lf 16040927463) (lf 3277173))) (node (node (node (lf 1089541) (lf 927848738507571264) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 1135020364117508174) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929432590) (lf 6789167521225479897124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846332147)) (node (node (lf 918828891648376964) (lf 7600959357463881646096) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12416606357) (lf 950357389721616432) (lf 12416606357) (lf 12416606357)) (node (lf 974871) (lf 8707908129171172032550) (lf 974871) (lf 974871)) (lf 8389599297)) (node (node (lf 10671562903) (lf 819742001653530654) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 6494019600652427411464) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1044932977064640562) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 303139) (lf 927836089292013612) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 8560081965106489327636) (lf 5302198343) (lf 5302198343)) (lf 128108541542600) (lf 864780748316999696))) (node (node (node (lf 1105927) (lf 954876383787122766) (lf 1105927) (lf 1105927)) (node (lf 11879637135) (lf 950356287928270862) (lf 11879637135) (lf 11879637135)) (node (lf 44535523123217) (lf 801730897652367396) (lf 44535523123217) (lf 44535523123217)) (lf 16443547861)) (node (node (lf 1187857) (lf 711652312061558808) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 116010825252920) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 855777391849996330) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 864785690750451752) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575611) (lf 882780298319200264) (lf 12953575611) (lf 12953575611)) (node (lf 1876163) (lf 1062953972912341052) (lf 1876163) (lf 1876163)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 927841586850152502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 792727003643379754) (lf 114912455614601) (lf 114912455614601)) (lf 1941613) (lf 1135014318682636312))) (node (node (node (lf 40134926082057) (lf 9297843639466133225488) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731369638) (lf 1098994317488193556) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573265) (lf 8707718976887310499876) (lf 123709085573265) (lf 123709085573265)) (lf 2072827)) (node (node (lf 14027071633) (lf 7822239225953552613400) (lf 14027071633) (lf 14027071633)) (node (lf 35737953558569) (lf 1099005866588143720) (lf 35737953558569) (lf 35737953558569)) (node (lf 614427) (lf 9003074050948594499626) (lf 614427) (lf 614427)) (lf 3473689)) (node (node (lf 1319061) (lf 954868679756480552) (lf 1319061) (lf 1319061)) (node (lf 4362592313) (lf 8781695088973470040072) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 8781695118660283990078) (lf 7852564549) (lf 7852564549)) (lf 3375457)) (node (node (lf 31338833174537) (lf 1008908579166224442) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 1071953479075741744) (lf 5302231115) (lf 5302231115)) (lf 1067481769849749676) (lf 113260637044776)))) (node (node (node (node (lf 1204357) (lf 900827140340645946) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 7600977402648716738632) (lf 15772115115) (lf 15772115115)) (node (lf 14832771277) (lf 1071986464424575084) (lf 14832771277) (lf 14832771277)) (lf 7315726417)) (node (node (lf 1187979) (lf 7379535378184181071888) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1098994318696153126) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 8560090982201348735014) (lf 134704738771141) (lf 134704738771141)) (lf 139104597410012)) (node (node (lf 10268876947) (lf 1008889887468552216) (lf 10268876947) (lf 10268876947)) (node (lf 34638576115755) (lf 8560027915313891016712) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 8707746005082144538672) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 123708011454623) (lf 7527136367765052981292) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8781713106670514438158) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1008913531800387648) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 1135030259722158176) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071971074416656582) (lf 7674611236765148987428) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9224480056519836713138)) (node (node (lf 43432789811215) (lf 9298059812248247402512) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416491669) (lf 936845485086998576) (lf 12416491669) (lf 12416491669)) (node (lf 2023641) (lf 792726996932493354) (lf 2023641) (lf 2023641)) (lf 991329)) (node (node (lf 10671546503) (lf 7379562407478526738462) (lf 10671546503) (lf 10671546503)) (node (lf 11658900736126696767532) (lf 8560054936911655288840) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1013430876934635680) (lf 936849882932019256) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178821)) (node (node (lf 1351843) (lf 9298113870836938735660) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 1062930883168141332) (lf 13893165191) (lf 13893165191)) (lf 7315742763) (lf 1008885487811190800))) (node (node (node (lf 9597689991) (lf 1135020368882270286) (lf 9597689991) (lf 9597689991)) (node (lf 16040468623) (lf 1044951121556996110) (lf 16040468623) (lf 16040468623)) (node (lf 5436448841) (lf 828752495416639524) (lf 5436448841) (lf 5436448841)) (lf 16577880247)) (node (node (lf 44533509398537) (lf 837753097467265048) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091751) (lf 1062965522885083192) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 1098971775351881770) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 3959676955) (lf 1135001672419213352) (lf 3959676955) (lf 3959676955)) (node (lf 1581247) (lf 1071931485487333384) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1044949469739221052) (lf 1990891) (lf 1990891)) (lf 3408207)) (node (node (lf 10847144904496058220550) (lf 9298167919530025418806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 855777398426681386) (lf 114912455598217) (lf 114912455598217)) (lf 7315497005) (lf 878307491057238046))) (node (node (node (lf 110511187370119) (lf 774698303698042896) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176328683662) (lf 14161281084) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085524113) (lf 8560226089090658467876) (lf 123709085524113) (lf 123709085524113)) (lf 2056435)) (node (node (lf 114910844559497) (lf 7379535382582227583000) (lf 114910844559497) (lf 114910844559497)) (node (lf 66524279136297) (lf 639585917903945736) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 8707664940288851722288) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 1302559) (lf 954873077803057192) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 6493920524759159963662) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 8781695128555888640080) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 26940786647049) (lf 7600959383852160712768) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 1062947379332612146) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 13087211560)))) (node (node (node (node (lf 1204359) (lf 102265521111098) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 1008916275747618888) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906480325) (lf 6789149506826970382372) (lf 15906480325) (lf 15906480325)) (lf 7315529777)) (node (node (lf 1187973) (lf 7379562399781945344016) (lf 1187973) (lf 1187973)) (node (lf 11289920815357025861650) (lf 116009885728810) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8117540287063797563540) (lf 882796790993616934) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577847487)) (node (node (lf 14295441557) (lf 864777994169024542) (lf 14295441557) (lf 14295441557)) (node (lf 138001260109995) (lf 6494001586253917896712) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 8781587024572645507120) (lf 16980353237) (lf 16980353237)) (lf 3227955)) (node (node (lf 12953329809) (lf 864785694508711980) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 7674584206371291693076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1908841) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1135014321366990912) (lf 11074084997) (lf 11074084997)) (node (lf 15906250925) (lf 950356287525617672) (lf 15906250925) (lf 15906250925)) (node (lf 1071970524325265550) (lf 6789194542823244169252) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13724936101522781798484)) (node (node (lf 10671497359) (lf 8265069165716397735952) (lf 10671497359) (lf 10671497359)) (node (lf 101167016476820) (lf 1071972721602969648) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728663) (lf 8707655929791062081578) (lf 1728663) (lf 1728663)) (lf 3162371)) (node (node (lf 10330573011789929414664) (lf 9298023791147809767454) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 7674638242969750470664) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 7674701319752812838968) (lf 843877) (lf 843877)) (lf 3293509)) (node (node (lf 1351717) (lf 7084387493895012302902) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 801730904363253796) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 1134986279256612880))) (node (node (node (lf 10134610055) (lf 1135030262339436640) (lf 10134610055) (lf 10134610055)) (node (lf 12819193999) (lf 950352989795991572) (lf 12819193999) (lf 12819193999)) (node (lf 5436448785) (lf 855774093315112996) (lf 5436448785) (lf 5436448785)) (lf 8121147497)) (node (node (lf 9731956873) (lf 83570937102360) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 127557509644348) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272277) (lf 7674728333653995716650) (lf 15101272277) (lf 15101272277)) (lf 3457297)) (node (node (lf 1532059) (lf 1008906378532012072) (lf 1532059) (lf 1532059)) (node (lf 12819325087) (lf 7674728314962298044424) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 1071984262045827132) (lf 1597603) (lf 1597603)) (lf 3391829)) (node (node (lf 1035927981061849222) (lf 7600923351756606799930) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 1062942981286101034) (lf 128107132035209) (lf 128107132035209)) (lf 139104127639725) (lf 1135014319085289502))) (node (node (node (lf 900803497552822404) (lf 927820693310341136) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416605713) (lf 134154579869812) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322158224) (lf 8781713118765142343716) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16846250171)) (node (node (lf 10134659219) (lf 7379562404179991855128) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 801728703729385480) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 855780690384879664) (lf 1728667) (lf 1728667)) (lf 3178789)) (node (node (lf 10551960982613777367054) (lf 1135020364117164072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691323553) (lf 1044923084010487822) (lf 106115691323553) (lf 106115691323553)) (lf 15906676933) (lf 3195245)) (node (node (lf 57727112224777) (lf 8265060184905422045248) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 1062950677867495480) (lf 59928551710789) (lf 59928551710789)) (lf 1958095) (lf 878304193461829676))))) (node (node (node (node (node (lf 155653) (lf 837769597188259894) (lf 155653) (lf 155653)) (node (lf 10994520700901422022666) (lf 927847084408291392) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12249124504285802504266) (lf 127554087092284) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 909417)) (node (node (lf 1269899) (lf 7084324422609508073488) (lf 1269899) (lf 1269899)) (node (lf 4362477585) (lf 950373881590972452) (lf 4362477585) (lf 4362477585)) (node (lf 1728707) (lf 8560054953404329705510) (lf 1728707) (lf 1728707)) (lf 68727329366077)) (node (node (lf 46730922074131) (lf 9298059816646293913624) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526425) (lf 6272631650169745866760) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 1071953475719888944) (lf 1810525) (lf 1810525)) (lf 3326245)) (node (node (lf 855771900802154638) (lf 138546787581992) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115624206496) (lf 9002803819577788989454) (lf 106115624206496) (lf 106115624206496)) (lf 9003074085041038983332) (lf 3178869))) (node (node (node (lf 1597579) (lf 918839888039215168) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 9298167931624653324364) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 8781397866791225835556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577299093589848621104)) (node (node (lf 1417349) (lf 864770301345923088) (lf 1417349) (lf 1417349)) (node (lf 16308986035) (lf 1062965521945559082) (lf 16308986035) (lf 16308986035)) (node (lf 680007) (lf 8560145025396877279270) (lf 680007) (lf 680007)) (lf 137455464202430)) (node (node (lf 2080563219) (lf 774706005379743774) (lf 2080563219) (lf 2080563219)) (node (lf 1126002723126591642) (lf 7674593206973476683784) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 9003074054247129382960) (lf 794719) (lf 794719)) (lf 3244349)) (node (node (lf 123708011454617) (lf 8265060173910305767468) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412634141899923931268) (lf 8707628896098669903892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108807751456828358694338600) (lf 819734301515366416))) (node (node (node (lf 11074183301) (lf 1135017070347386952) (lf 11074183301) (lf 11074183301)) (node (lf 11879669903) (lf 1098994316682887176) (lf 11879669903) (lf 11879669903)) (node (lf 44535523155985) (lf 8560081973902582349860) (lf 44535523155985) (lf 44535523155985)) (lf 139104664461525)) (node (node (lf 13892706439) (lf 9298167898639304491024) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1044951123972915250) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8560118005998136262698) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 101715094446217) (lf 1008893186003435550) (lf 101715094446217) (lf 101715094446217)) (node (lf 1432179870104240182) (lf 828737102253850632) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1892581) (lf 9003074058645175894072) (lf 1892581) (lf 1892581)) (lf 3457353)) (node (node (lf 10773348923200854310916) (lf 9298023804341949300790) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485861384) (lf 765703206855852070) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155) (lf 927848735823216664))) (node (node (node (lf 22541666230281) (lf 7084234350616960499728) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040386703) (lf 950373880517230612) (lf 16040386703) (lf 16040386703)) (node (lf 114912858317001) (lf 1098968476816998436) (lf 114912858317001) (lf 114912858317001)) (lf 113643491687329514818043960)) (node (node (lf 11879456905) (lf 774702706844860440) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 1098994321514725456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 8707908131370195288106) (lf 14564270233) (lf 14564270233)) (lf 3293461)) (node (node (lf 10805797013) (lf 1008908577555300392) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 8781587002582412951560) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 8560172060188781084734) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 31339370061863) (lf 9298059835337991585850) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 882802294725836848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127393965) (lf 105564055535656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214598504502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 1008911877701107776) (lf 12550774955) (lf 12550774955)) (node (lf 13758980293) (lf 1062977066146562152) (lf 13758980293) (lf 13758980293)) (lf 909361)) (node (node (lf 13624270987) (lf 7084369458605781860368) (lf 13624270987) (lf 13624270987)) (node (lf 12953460881) (lf 116009617293350) (lf 12953460881) (lf 12953460881)) (node (lf 64327135043605) (lf 8707655927592038826022) (lf 64327135043605) (lf 64327135043605)) (lf 139105000128732)) (node (node (lf 1243039678052057092) (lf 8265096191712208519192) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399019) (lf 7010501413119470108680) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820749) (lf 8707718983484380266544) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 12953329823) (lf 8264979109117012951084) (lf 12953329823) (lf 12953329823)) (node (lf 1614019) (lf 7674701296663068655630) (lf 1614019) (lf 1614019)) (lf 16577798375) (lf 3309941))) (node (node (node (lf 1409359877) (lf 954868685058244672) (lf 1409359877) (lf 1409359877)) (node (lf 11879686315) (lf 1008922872817385556) (lf 11879686315) (lf 11879686315)) (node (lf 131405666967755) (lf 765702100633337892) (lf 131405666967755) (lf 131405666967755)) (lf 16443662515)) (node (node (lf 1171471) (lf 7822320286348798918672) (lf 1171471) (lf 1171471)) (node (lf 16443187379) (lf 950360688256548912) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038938879508502) (lf 8781695105466144456742) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1024097)) (node (node (lf 12282175639) (lf 7084387480700872769566) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860077) (lf 765686707470549000) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517712) (lf 8560145031993947045938) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425)) (node (node (lf 319523) (lf 9298086849239174463532) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 8707655917696434176020) (lf 13893181639) (lf 13893181639)) (lf 128108541542600) (lf 864770297789153296))) (node (node (node (lf 1006706695) (lf 1008919579315667022) (lf 1006706695) (lf 1006706695)) (node (lf 16040468647) (lf 950357387439915022) (lf 16040468647) (lf 16040468647)) (node (lf 6510223439) (lf 7010564478907416199204) (lf 6510223439) (lf 6510223439)) (lf 1135041812513980628)) (node (node (lf 26939175854089) (lf 9297870665461944008728) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 950367285863284792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385241) (lf 936842186350624810) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 900814488306286632) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575607) (lf 936823494652952584) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 936856480001851452) (lf 1876131) (lf 1876131)) (lf 3457357)) (node (node (lf 1368103) (lf 9298086854736732602422) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 801734202898137130) (lf 128106595147913) (lf 128106595147913)) (lf 7315742797) (lf 89620801191966))) (node (node (node (lf 79791760605864921497911300) (lf 7084261372214724771856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071953479747289230) (lf 116009483894820) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085556937) (lf 7674728330355460833316) (lf 123709085556937) (lf 123709085556937)) (lf 16980599027)) (node (node (lf 14027202705) (lf 819738703118647320) (lf 14027202705) (lf 14027202705)) (node (lf 35737953558553) (lf 1071986467847127148) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 801737494722134064) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522841)) (node (node (lf 1810593) (lf 1008911876090232872) (lf 1810593) (lf 1810593)) (node (lf 4362592305) (lf 9003056017858387312648) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 8707800059272789360708) (lf 7852564517) (lf 7852564517)) (lf 3408225)) (node (node (lf 57728185999399) (lf 9298167921729048674362) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181279307) (lf 97867272781874) (lf 7181279307) (lf 7181279307)) (lf 1135037413930401964) (lf 113262784528424)))) (node (node (node (node (lf 1335429) (lf 918841538850160698) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 8265060189303468556360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906513101) (lf 1099008062188847212) (lf 15906513101) (lf 15906513101)) (lf 7315726385)) (node (node (lf 11611021451) (lf 7527109330774125920272) (lf 11611021451) (lf 11611021451)) (node (lf 11289668611578869858322) (lf 950356289807319082) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134705007206597) (lf 828753594928267302) (lf 134705007206597) (lf 134705007206597)) (lf 16846348527)) (node (node (lf 1220755) (lf 9298167903037351002136) (lf 1220755) (lf 1220755)) (node (lf 105015911211163) (lf 8707601867903835865096) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980386013) (lf 8781532981377116962864) (lf 16980386013) (lf 16980386013)) (lf 3326251)) (node (node (lf 10805780625) (lf 7600923344060025405484) (lf 10805780625) (lf 10805780625)) (node (lf 46734412161093) (lf 765699907515662356) (lf 46734412161093) (lf 46734412161093)) (lf 16040911015) (lf 3449251))) (node (node (node (lf 4630683653) (lf 105564055994432) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 950340894362599432) (lf 15906218155) (lf 15906218155)) (node (lf 936862535504150670) (lf 8560054952304818077732) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007157)) (node (node (lf 9961593089371192508422) (lf 7600977371862391160848) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16443187365) (lf 950373882396278832) (lf 16443187365) (lf 16443187365)) (node (lf 1777815) (lf 7231916403891613597738) (lf 1777815) (lf 1777815)) (lf 991297)) (node (node (lf 12282159239) (lf 7527136360068471586846) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465914) (lf 8707628889501600137224) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709823844512) (lf 1044936275599523896) (lf 123709823844512) (lf 123709823844512)) (lf 3195205)) (node (node (lf 1368227) (lf 1008900882584829996) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 7674728321559367811092) (lf 1646665) (lf 1646665)) (lf 7449960491) (lf 89619862323216))) (node (node (node (lf 10134560903) (lf 116561319755860) (lf 10134560903) (lf 10134560903)) (node (lf 12819194023) (lf 1098994317085540366) (lf 12819194023) (lf 12819194023)) (node (lf 44535388905489) (lf 7010591500505180471332) (lf 44535388905489) (lf 44535388905489)) (lf 2023655)) (node (node (lf 1225023082331250702) (lf 864774695634141208) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 135802102669479) (lf 1098994319904112696) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 7674701312056231444522) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 1302683) (lf 837769590141796392) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 1098953083654209544) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1062963868517138492) (lf 1925315) (lf 1925315)) (lf 3440975)) (node (node (lf 88859811120682653817520134) (lf 1135007169977974838) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 882798996190953514) (lf 128106595131529) (lf 128106595131529)) (lf 68726792233005) (lf 1008913529518686238))) (node (node (node (lf 684626317392527492) (lf 837748699420753936) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450033) (lf 116011631378500) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 8707800041680603316260) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056427)) (node (node (lf 114910844690577) (lf 8264979098121896673304) (lf 114910844690577) (lf 114910844690577)) (node (lf 66524279136281) (lf 7674512142180183867400) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 828759092486406192) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 10551960965571011592206) (lf 1008916274136809512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 765699907113009166) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 8781713142954398154832) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 57727649128485) (lf 900825486644019264) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 101165807665208) (lf 13893197963) (lf 13893197963)) (lf 1958123) (lf 138549404860456)))) (node (node (node (node (lf 1335431) (lf 107214866939962) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 1135017065582624840) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906611405) (lf 747687702123823140) (lf 15906611405) (lf 15906611405)) (lf 860241)) (node (node (lf 11611021445) (lf 7527136352371890192400) (lf 11611021445) (lf 11611021445)) (node (lf 12550856883) (lf 950363986388828202) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 936839987327369254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16779231470)) (node (node (lf 1220741) (lf 900806791724859422) (lf 1220741) (lf 1220741)) (node (lf 855786745484361882) (lf 6567788562548890320904) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 8707908134668730171440) (lf 1810645) (lf 1810645)) (lf 3359031)) (node (node (lf 15100813457) (lf 9298023798844391161900) (lf 15100813457) (lf 15100813457)) (node (lf 117111747322053) (lf 8560027921910960783380) (lf 117111747322053) (lf 117111747322053)) (lf 8121032777) (lf 3383707))) (node (node (node (lf 13221568645) (lf 927851487487967304) (lf 13221568645) (lf 13221568645)) (node (lf 15906218149) (lf 950357387037261832) (lf 15906218149) (lf 15906218149)) (node (lf 1712209) (lf 792723698397610020) (lf 1712209) (lf 1712209)) (lf 13724936103172250566740)) (node (node (lf 13892722831) (lf 927820696129224720) (lf 13892722831) (lf 13892722831)) (node (lf 134152768077988) (lf 1098994319367241776) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023623) (lf 9002803834970951778346) (lf 2023623) (lf 2023623)) (lf 3187075)) (node (node (lf 10330573028832560988180) (lf 900806794946347038) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244535) (lf 8560081958509419560968) (lf 35738356244535) (lf 35738356244535)) (node (lf 876645) (lf 8560145035292481929272) (lf 876645) (lf 876645)) (lf 3342661)) (node (node (lf 10773096719422698307588) (lf 8264979114614571089974) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874249) (lf 90170691387428) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 89620398538776))) (node (node (node (lf 11208351879) (lf 1135030264486920288) (lf 11208351879) (lf 11208351879)) (node (lf 16040583339) (lf 950356288330924052) (lf 16040583339) (lf 16040583339)) (node (lf 6510223433) (lf 936838887815741476) (lf 6510223433) (lf 6510223433)) (lf 8121131113)) (node (node (lf 11879456911) (lf 1134990677302902808) (lf 11879456911) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 129756532932668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 8560172049193664806954) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 10671579283) (lf 100063611633704) (lf 10671579283) (lf 10671579283)) (node (lf 1564859) (lf 8560172030501967134728) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 1099005860212703292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473749)) (node (node (lf 26940786663461) (lf 7822284280641524072506) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 1098971778305130538) (lf 128107668906121) (lf 128107668906121)) (lf 130307900154029) (lf 100066497314856))) (node (node (node (lf 900803498022609030) (lf 954842291477217296) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4362477613) (lf 950352990869733412) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229187940496) (lf 9003074047650059616292) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2072701)) (node (node (lf 12013707411) (lf 864774699392434200) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 87970057519112) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 882802288551755824) (lf 2056395) (lf 2056395)) (lf 3195173)) (node (node (lf 86441664369572064459407374) (lf 116556286296104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288670369) (lf 765690006005432334) (lf 106115288670369) (lf 106115288670369)) (lf 15906676901) (lf 3342701)) (node (node (lf 31339370061833) (lf 918839885153534016) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162629) (lf 1098979474886524984) (lf 59928820162629) (lf 59928820162629)) (lf 7449976937) (lf 1008900885470511148))))) (node (node (node (node (node (lf 90119) (lf 878304194132918326) (lf 90119) (lf 90119)) (node (lf 10994736881380184383522) (lf 9298086860234290741312) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249124504285802504260) (lf 129753110380604) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 7449944145)) (node (node (lf 1400971) (lf 7379472327789397770256) (lf 1400971) (lf 1400971)) (node (lf 11215908654132547092496) (lf 1062965521542905892) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1990867) (lf 792724797909237798) (lf 1990867) (lf 1990867)) (lf 139105067245805)) (node (node (lf 46730922074117) (lf 9298077831044803428376) (lf 46730922074117) (lf 46730922074117)) (node (lf 105565532897432) (lf 6493992579054663139336) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 1098975073886765104) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 855771350710796430) (lf 819749698234925100) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115221553312) (lf 855761998687207438) (lf 106115221553312) (lf 106115221553312)) (lf 7047274535) (lf 3195253))) (node (node (node (lf 1597587) (lf 918841539252813888) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1135019264605880396) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 6494019616045590200356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679219)) (node (node (lf 1679493) (lf 9298023783451228373008) (lf 1679493) (lf 1679493)) (node (lf 8929061901273685835922) (lf 1071972721200316458) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974919) (lf 8560172046994641551398) (lf 974919) (lf 974919)) (lf 1024121)) (node (node (lf 3691241495) (lf 9297933719155262193694) (lf 3691241495) (lf 3691241495)) (node (lf 9224227823600260169882) (lf 8560036922513145774088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 9003083061446384140336) (lf 778319) (lf 778319)) (lf 3277117)) (node (node (lf 123708011454609) (lf 918828890037256236) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 792714902304587796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108541542600) (lf 837748700024881168))) (node (node (node (lf 13221666949) (lf 112161125761100) (lf 13221666949) (lf 13221666949)) (node (lf 16040468651) (lf 950340894765252622) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412361) (lf 8707655926492527198244) (lf 53331750412361) (lf 53331750412361)) (lf 16980549861)) (node (node (lf 13892837519) (lf 1134986279257047056) (lf 13892837519) (lf 13892837519)) (node (lf 31339772796967) (lf 1062965522482430002) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 8707691958588081111082) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 101715631349897) (lf 9298167906335885885470) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575611) (lf 7674674271766769500168) (lf 12953575611) (lf 12953575611)) (node (lf 1925349) (lf 936853181466918972) (lf 1925349) (lf 1925349)) (lf 3539273)) (node (node (lf 11611185285) (lf 900819989085880374) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 801732003874881574) (lf 114912455614661) (lf 114912455614661)) (lf 15772246187) (lf 89620399194136))) (node (node (node (lf 40133852274697) (lf 7822104113566684741648) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040583311) (lf 1044951121959649300) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573325) (lf 7674701308757696561188) (lf 123709085573325) (lf 123709085573325)) (lf 2056315)) (node (node (lf 14026940553) (lf 9297933715856727310360) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 1062977069569114216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 8781695107665167712298) (lf 761931) (lf 761931)) (lf 3375385)) (node (node (lf 1319067) (lf 1135009369000722472) (lf 1319067) (lf 1319067)) (node (lf 35738356260921) (lf 9002947931467330224136) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 8707800055974254477374) (lf 7315693637) (lf 7315693637)) (lf 3539291)) (node (node (lf 26940786663433) (lf 9298077849736501100602) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 1044931881311469616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135037413930598604) (lf 107215269134376)))) (node (node (node (node (lf 1106053) (lf 864793393975787578) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 9298167925027583557696) (lf 11611234443) (lf 11611234443)) (node (lf 15906480331) (lf 1071984265401319528) (lf 15906480331) (lf 15906480331)) (lf 7449747505)) (node (node (lf 11476885643) (lf 819734305072136208) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766673) (lf 1044951123167608870) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 6789203551122010554406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139105000063196)) (node (node (lf 1243039678253408260) (lf 954846691940007960) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 33539064487979) (lf 7231862342004387381256) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 7674728336952530599984) (lf 8389369933) (lf 8389369933)) (lf 3195179)) (node (node (lf 15100813471) (lf 837764096744439852) (lf 15100813471) (lf 15100813471)) (node (lf 1630403) (lf 7674728318260832927758) (lf 1630403) (lf 1630403)) (lf 15638257863) (lf 3252619))) (node (node (node (lf 2483101701) (lf 954870336271843392) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 9298167936022699835476) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 7010528450110397169700) (lf 131405666967695) (lf 131405666967695)) (lf 16577880243)) (node (node (lf 17043571204107) (lf 8265042144118633463824) (lf 17043571204107) (lf 17043571204107)) (node (lf 12013838485) (lf 116010288382000) (lf 12013838485) (lf 12013838485)) (node (lf 1777875) (lf 6567833617236861780010) (lf 1777875) (lf 1777875)) (lf 1024065)) (node (node (lf 10671546515) (lf 837756400163045406) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311917) (lf 7231889363602151653384) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709622460577) (lf 8560226096787239862322) (lf 123709622460577) (lf 123709622460577)) (lf 3506497)) (node (node (lf 352291) (lf 8265096202707324796972) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 8781442893991406600212) (lf 15503794375) (lf 15503794375)) (lf 15638249672) (lf 878307490117713936))) (node (node (node (lf 2617319431) (lf 113260637388878) (lf 2617319431) (lf 2617319431)) (node (lf 12819243151) (lf 950360685974847502) (lf 12819243151) (lf 12819243151)) (node (lf 53331750412305) (lf 7674647265562168016932) (lf 53331750412305) (lf 53331750412305)) (lf 8121147447)) (node (node (lf 44531361898505) (lf 774702701744554008) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 950373882933149752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 1044928579018129450) (lf 6510288969) (lf 6510288969)) (lf 3178761)) (node (node (lf 7969822190145161560200) (lf 1008900880973791272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575607) (lf 1044909887320457224) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 1044942872669356092) (lf 1925351) (lf 1925351)) (lf 3539277)) (node (node (lf 10846928731713944436742) (lf 954863184614424630) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119311039013061) (lf 828755800662409258) (lf 119311039013061) (lf 119311039013061)) (lf 8389501005) (lf 878304192522305566))) (node (node (node (lf 79791760605869319544422404) (lf 711647914015047696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176731369614) (lf 116009886548010) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724066449) (lf 8560172045895129923620) (lf 114912724066449) (lf 114912724066449)) (lf 16980599019)) (node (node (lf 97317584773257) (lf 9297978751853001097240) (lf 97317584773257) (lf 97317584773257)) (node (lf 66524816023607) (lf 1099008065611399276) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 7010564485504485965872) (lf 1810643) (lf 1810643)) (lf 3359007)) (node (node (lf 1810581) (lf 105561169854504) (lf 1810581) (lf 1810581)) (node (lf 35738222010417) (lf 8781713103371979554824) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 8707908145663846449220) (lf 6778560549) (lf 6778560549)) (lf 3440993)) (node (node (lf 57727112241161) (lf 1135009369001230394) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 855781796473192498) (lf 13893214411) (lf 13893214411)) (lf 9298226494919463764140) (lf 123156241842216)))) (node (node (node (node (lf 1597573) (lf 954870335869190202) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8265069196502723313736) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 6272640672762163413028) (lf 130306960629957) (lf 130306960629957)) (lf 893009)) (node (node (lf 1417355) (lf 837748703581650960) (lf 1417355) (lf 1417355)) (node (lf 11289920815357227327522) (lf 950357389318963242) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704470204565) (lf 8560118003799113007142) (lf 134704470204565) (lf 134704470204565)) (lf 16846348479)) (node (node (lf 10268876933) (lf 1134990677303558168) (lf 10268876933) (lf 10268876933)) (node (lf 138001528610987) (lf 8781388844198808289288) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 8560226095687728234544) (lf 1843421) (lf 1843421)) (lf 3211569)) (node (node (lf 12953329817) (lf 7822284272944942678060) (lf 12953329817) (lf 12953329817)) (node (lf 97926681079912863791333380) (lf 1062937482922655764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781927) (lf 3187075))) (node (node (node (lf 4630814725) (lf 107215269593152) (lf 4630814725) (lf 4630814725)) (node (lf 11879686309) (lf 950350789967396872) (lf 11879686309) (lf 11879686309)) (node (lf 1071971074416656526) (lf 8707628904894762926116) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 68727597867093)) (node (node (lf 113809185431691) (lf 8265060158517142978576) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443187349) (lf 1044951123838697520) (lf 16443187349) (lf 16443187349)) (node (lf 1728711) (lf 7674638261661448142890) (lf 1728711) (lf 1728711)) (lf 8120967233)) (node (node (lf 1253401) (lf 7822284265248361283614) (lf 1253401) (lf 1253401)) (node (lf 1423205656064114732) (lf 792708305234821128) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 123709823778976) (lf 1062950674377441336) (lf 123709823778976) (lf 123709823778976)) (lf 3227973)) (node (node (lf 1400995) (lf 9298167914032467279916) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 765702107344224292) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 79172890812432))) (node (node (node (lf 11208302727) (lf 123156242038880) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 116009215361044) (lf 11476983951) (lf 11476983951)) (node (lf 6510223437) (lf 8560118002699601379364) (lf 6510223437) (lf 6510223437)) (lf 2023607)) (node (node (lf 10035389090457605750792) (lf 927825091356852248) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642841239) (lf 116011630624828) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973286937) (lf 8560145027595900534826) (lf 5973286937) (lf 5973286937)) (lf 3375377)) (node (node (lf 1269907) (lf 864791188308672552) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 7674701293364533772296) (lf 12819325111) (lf 12819325111)) (node (lf 1925283) (lf 1071971067906097212) (lf 1925283) (lf 1925283)) (lf 3457359)) (node (node (lf 15503515783) (lf 7379562422871689527354) (lf 15503515783) (lf 15503515783)) (node (lf 128107668971721) (lf 936842191719497770) (lf 128107668971721) (lf 128107668971721)) (lf 110016824868412175078228012) (lf 89620801847326))) (node (node (node (lf 7379382255801213173892) (lf 864770297587630096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055115281) (lf 116012436684880) (lf 26941055115281) (lf 26941055115281)) (node (lf 941365585509941392) (lf 8707908128071660404772) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056379)) (node (node (lf 1204243) (lf 837753101628162072) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 765699906710355976) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 7010591507102250238000) (lf 1728715) (lf 1728715)) (lf 3490079)) (node (node (lf 10551960982613777399830) (lf 109959216431144) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691389105) (lf 801728704132038670) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 8781713156148537688168) (lf 15638241445) (lf 15638241445)) (lf 3211625)) (node (node (lf 31338833158153) (lf 9298059838636526469184) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634004080183119200394) (lf 882806692772347960) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040911055) (lf 138551552344104)))) (node (node (node (node (lf 1597575) (lf 1135014320964337722) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 8265069198701746569292) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 7010510435711887654948) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 860209)) (node (node (lf 1417361) (lf 7600923328666862616592) (lf 1417361) (lf 1417361)) (node (lf 12282388627) (lf 950367284923760682) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1044926379994873894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16779231422)) (node (node (lf 1745045) (lf 86869471985694) (lf 1745045) (lf 1745045)) (node (lf 1126004372998078634) (lf 6789149491433807593480) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353229) (lf 8781695110963702595632) (lf 16980353229) (lf 16980353229)) (lf 3424567)) (node (node (lf 15101075617) (lf 7822320301741961707564) (lf 15101075617) (lf 15101075617)) (node (lf 125908377215173) (lf 6494019607249497178132) (lf 125908377215173) (lf 125908377215173)) (lf 8121032745) (lf 89619861889040))) (node (node (node (lf 1220741) (lf 109962102505544) (lf 1220741) (lf 1220741)) (node (lf 1062946280693907620) (lf 950360685572194312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523156041) (lf 7010555471708161441828) (lf 44535523156041) (lf 44535523156041)) (lf 139104664576213)) (node (node (lf 10671480971) (lf 954842293893496848) (lf 10671480971) (lf 10671480971)) (node (lf 134152768077972) (lf 950360688390766642) (lf 134152768077972) (lf 134152768077972)) (node (lf 1630359) (lf 7674647268860702900266) (lf 1630359) (lf 1630359)) (lf 3219847)) (node (node (lf 10330573028832560988168) (lf 9298077834343338311710) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244511) (lf 8707655911099364409352) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 8707718987882426777656) (lf 876647) (lf 876647)) (lf 3375433)) (node (node (lf 10773348923201055662114) (lf 837769594302578742) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99135754527527676485877828) (lf 855774099891798052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 878304192119652376))) (node (node (node (lf 13355835527) (lf 138549404860536) (lf 13355835527) (lf 13355835527)) (node (lf 16040419471) (lf 950357387842568212) (lf 16040419471) (lf 16040419471)) (node (lf 53331750363153) (lf 1044925280483246116) (lf 53331750363153) (lf 53331750363153)) (lf 8121131065)) (node (node (lf 14026940559) (lf 7084324427007554584600) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 134154579509308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 8707746001783609655338) (lf 14564368537) (lf 14564368537)) (lf 3178773)) (node (node (lf 10671579275) (lf 1135007169977434152) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 8707745983091911983112) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 1071986461069115452) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 31338833174565) (lf 864793391090106426) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 801737501433020464) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127590605) (lf 107214597963816))) (node (node (node (lf 900803498022609028) (lf 1008885487810969616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288702993) (lf 950356289404665892) (lf 3288702993) (lf 3288702993)) (node (lf 696403) (lf 765703200144965670) (lf 696403) (lf 696403)) (lf 8389566573)) (node (node (lf 12013756563) (lf 9298023787849274884120) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242289688) (lf 936836692550746120) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1663131) (lf 936845484885508144) (lf 1663131) (lf 1663131)) (lf 3227941)) (node (node (lf 720663361889681550) (lf 1135023662652096552) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 869299194036617376) (lf 792711603769704462) (lf 869299194036617376) (lf 869299194036617376)) (lf 16443547845) (lf 3285391)) (node (node (lf 57728186064937) (lf 9298077853035035983936) (lf 57728186064937) (lf 57728186064937)) (node (lf 59929625468997) (lf 104464342564924) (lf 59929625468997) (lf 59929625468997)) (lf 909421) (lf 1008913530458210348))))))
set_option maxRecDepth 524288 in
private def p20907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x375c25984e109c62534467866b0d1a1a3c34e85790b6e16bc2f5859d08e221cc03e8e2d80ce2c023afc79d0ebe12b2715c6b312a138a632886550ab9380e0c68e029c4f1a34712c68f0b6e15e42f54e039c060d54260869e9683120c5a04e2389c214c2710c1191c3f148c0b847578f061d5a4a5c9510d6a252a70ec66b0d3d386e033813e9b8719246e14e19860a052270bc305070d0d261aa867706921a7a6c1c35f1b05385624385029c2719b43464e1180ce04ea707c4cf08be14b21a4c4c10692360a6e3c4831b8d1be639886f89c1b144c23885328e3f1e5438f4e0b8ede1ba63ca86e89c13148c703c6710d1938161aa81810a021a7a6fac123068637d2701c3551afd379e6f386ee9beb134c29281531bea05da700c6750ce615726ffc67706be1a926fec483093912661ce84989bf715c42f44df9890612626fbc19d0a6937d60a7813c80ff04846f1407d80fa003c03f4df38cd637c628a868c9bdf09341724ded8bea17e42ae4deb853a0c726f4c5230d1d379e3ce876a8ee7066428b81708e5f1dcc3974de5855a0c8208bc07507c9044608b81110051378e294833f02a605da6f0c5170a69377e1e2875b8eb61d063cd87409bbb0d2c34f4ddb8b161a726ecc0b301ad375e28a85348e5b1bbc3ce872c9bab134c29641c1806e07026e9c4dd0a3a126a6e8c519073a126a2ccc5990b2e130a6e7c6570d3d37362b885a89b9715cc2d44b578ae217aa57ac5bd010e08d410a41d1859216240e8408f811e140a16dc1b90c5e0b6c5ab81da8e1f15c457a47078b6a372237fc05103561bfc0e9853b0a7e06fc6e08dc88dff06ac38387090f2e1e6437d870f037e14f46e4433986721bfa48ec4b109662472393c77f0e4d372604082089b8f144424e41d18356077c0e84dc58a461a326e1c51b0d19370638686fa8e771da439d4dbf848e36426dec7890df536de2a785a8838b06ac0e24db5881e107428143af875e0f9a6bec40d0a05175e2d985d696cf0ec40144b5b871212341cc4b5780360a9a24bc047092d2d1e2db85e8964b1c8c19846bb8d76003238cc16306411bb62be85e887530e3420d83a8882f0e242b5848d0735102e20b840b0a051b363cb87188d931b34376410d8c760434349c6c90f191a2e34584f30d25017e02f84c295ff0e341d4478b8e721df63bf878a805701043be823d039200aa57ac5910b5100ae5b1802b167618546be8b610d87162c2d443398d861c9419c477d80562cec0d981cb0aee15f45b0861516c51b2e365877c8f131e5c383470b8d861c2a32cc5b3040d122e2f383678b7216ec28141d98aba00a40ec855d0052196409a82e4866b1c243cc870e8057122c015824916ad00ae245802b164a0c345a6402b95fe08dc6d98b5b0d7e2d9c0158b47036601040e585770afa2d845b18661169a2bd4246856b168e0d9c342863d0f121b0c3928334964b0904598478781f20a523bdc15b06411b162c086bc8917122c5b386bf8b0208dc35ec1b31b69122e592823703661af42458db716c1122e5a68681046e00ac5a386610ac22bfc57a81ed0b0e1afc2d283b5091618f43c586c50e721dec3c34b65871a01242c183a48f0f08dc3c3861116c51e1e2be85eb0b6e18145b2477b95fe2bd41fc877b16b60e2401a839a8ef7184420d8b628917122c2468b5b0eef0e340248583074d1afe11b802b168e19842b082c916ae2bfc57a87770d7e1dec3c3863d0c72122c246854316b60e34024858307520fe45a6841b16c6175c111824316611af65928aff15ea08dc0158b471b662d6c1c4856b006a12346dd8b610cc236f431e867d1b7e1c1c35e873307360fe42e785ed16c536fe5a381ed0b0e1b960d681d08d931b243724dbd83da161c0d687850d7a1c1c0e84dbb846e36e60d98db78aee36d602081ca8e1b1e5c38643e9836207b416383e895ff05ac57f43e987d2002414c4b418a3a127239bc78f0e6d00ae6d98b5b1b6e00ac0228af505520ad45a08b67169a06c407c8627091a04346da86de9b6f36cc5ad81b303960acc15482b50abe15f457a8b4116ce2d345b180f9091a06c431386850c761e146dac6bd0e320a6c187830b1662090c5ab4db3836601242c181ca9b631e3c37f4daf8ad200cc0e24dad8b8e024410a45f18a22136c29945ed8bda151c2f84dab835e01440e94da98166281269dc6d711a31e743774761895a1bcc3ca876091571a9c4fb42fb85f611842298da885f70bec6d4844311550bee22d845114250bbe17c82ef05f62342474c2f305fa23a2699cdab1a760da46994dab86d60dc46a34da9916a11244544da7809e161c0e94da592a216844d04da38122140a48ec52f0d3a13f421945b18b6224742cf893c8e8b1e0c3a24da189c211cc29945b18b42167448f45af8b6215142d74d9f83d20774589467b82aa05fa33cc67b0cf215720afc15f00510fa62c381d487c70fa425883e2892f0e3424b857f075116fe2e085bf0a053676272814c9b37055c0ac80289b331e6c3ad4d9787ea10ea6cac20d0645364e1d684389b2319dc3504d8f88da36362898530863f04fc0a7c6ef0f3a1b9a0a4c14f096a052218ec31f0a020c726c5c0a1013e17aa6c4c5d91b0f177c2ae4d858bb617842ae4d8382c206026c0c6070c0235626bfc155030135f65b28b630c062cea042c0850112140a6bdc1ab0381) (ReplayFast.packedGroup 6 0x221e03288869d6b053c73f4eb38cd60de44708e1d0d1a1a3c2ec85791c513ac604580289d5f15c434546ed8b7a1bb2756ce65085538f617e8e3c8e3b1c743734eab80ae395a753cea70a4619ac347857902b60d2c6c883231c3a16dc0db84b91c523a761c885029d13160432649af868e0e024c8c5070a311ff6377819f0ff9238633583791c4e1a823ffc3530bf61a8a3fec6ef133223843fe87ff1321238635988e093230d4c75448e191c226bc4d88e9d08c6141c7448e2b100620044c38ea906760d2c4c88153131d3aa6753866b0a461a3c2bc8e1d1c861a82753c66b1b893a962bc8ea38b6e1572750c29d1d3f19dc1904e7d816639f42144e9d831a249274dc0b302e93a6639b8396935f066c44448e19d32238426989ae9d33133426388e29333266435986a7136d26664da86ad13711cf639e87048ddf266437784e31bc21bbc0cc89989d2b1a7434f85f306763a542154e97891e1d342034e958eb21be40bc4e839d0605d2749c57f07413a4633b86a49d1f0eb42194e8d80860e8a745c4c1029510961d58424817302e401440c3830e02fe05f80c300511e0e1d587829d13379c28c4e878b062bfa742c5f30d451dc63ab87709d0712a42134e8180862bfa73fc34302a6264273ec4eb02e91e5626d87949cf719c43474e79897a10ea6efc3950a1a377c2484e7780860e9273ac121016604ec72ec6e91cb939ce04180aa830313040c04e71875602cc72e872f078539be27085349cdb12a409f4e6b807a01da731c15b0ce2398a3c1c0b30f0539a633b869e9ccf1a7c34e833b0be605ec2148e658eae1bd2731c68f0d1a140c2bc85bb0bd5398620a80aa8ca7166c1f246338afe1a2a150c653054218ca3a2c085015512b625687450785397e18d85028eb70f1414fc75b091d04c6098829e9cbb1bcc3aa87829c9b00e4055801900ed392e26e849c886316fc21883f69c8b048c17a813e9c3f00f41d1478f8af217a209ac1350f1d383e1ca849108021d363a6875c9c1714341ca8e4b092137de08f864c8e830efc3a084009ba7145c6fb4dc9825e00a26d7c4b50cf536b61ca8c0a853f0a7c0804da78afe0e926cfc3ef0865363e28a85369623145c29b4af589d6109a4cec1551c3d266e0ad8170932f04bc08049958cd61a82474c5151c451e6e2ba83a48f33144426d85308f2f19ac34e442587d610923cac5110a691e4e02c84c28f1f04c401447878886173c20084251c761d223c1c5271c151dfe2db85ea8a4b149470741c18ade07023bcc1ad1b910be617c88e88ed3079c6cf41b183621e1a3b3c1ef1b4d19660d786588ecb06ac6d741798a5205e20e7c1ad039d0a660d88298852f06c414b429b83620a6a14ac1b10529074e0d681d2841306bc1044205835e0812105c1af0415081e0d78206872f0e241cb439987120e621cdc389073506fe0d581be884f149c213448f88fe123a0bec52902f905d6294817482f714a40bd442b8a4e10aa212c527084910a62938428838706ac0e141bd835606f2006c78f00191b863c786e08e6b1e6439a46fd8f321bf23a6c7830e991b6e3c186da8ec71e543c946c18f361b023a5c79b0e951cae39587788e7b1cac39e46d58ed21b52369c7690da51c863bf87208dc71dfc37146bb8f2e1aea276c76709d91b063b284ec895b1d8c256400d8d8200324c9c58703ab06b40ea4991824e05de29481768a5b134c28cc5250a59126626e8519093106260aa8189025606024c5c4831ba50b6e2cb82da882f00d420b4707835e1c1a1d0c38d07410e9e1c683a68c67121c3194101891204020e5c1b30395076e0da81da893f120c24f449b8906126a1fbc39107ed0e8e1c683a2874b0e341d24215836e0852491c02b16210a9e0dc82a691bf13847264885836e2bd23cec1b71b591d462708d8e8ddf266446f899b09b221cc353859f133a19ac3a88885052201941418e5d0a2e138429a8531031e248c09086ee8ea3145c0ce8da11bee14dc4c884b309b610f4235847100d61a744cb8995132617cc1ca852707560fac2128e4507891bbe294843d1b1e11a44c9899507d602cc06b86d70f3a1bbc3a8817502f610a40a9833b0be636444c54e5d80fa16bc59e4e5b86c21a8a72cc5cf17f5382e0ba84eb084d37562698525027e382c6ea4e57807201d2078c0f100f926664cc86b31335376e32a8dda893b1474241811f0939395670f8115023a394e04980289ca30eb42614e4f891a2af2726c51308da14ca3a0c7410e95392e3ad83be9c93144c233841e9c8f14a409081768e8719bc336855c8e5f1e543a146f78dee1cbc1ba488780d6221a38dc78f0e35391671d873e892311fc2484e438b6e38a2720c1b305791b1e00687690d8d38fe090813c9c7b019409f46eb8e8a1baa594c4611a2d1cc606c86dd8e621b7236cc6e90db12c5e5b58b1703c62ca271dc79d0ea138e628a8191129d126624184989ba3120c6e84e378b46135403483ab08960f0a3c0c7830f0138d632386909c670fbc28142df8b3a0efa16ec2dd09820b7a718c6571c3938be27984f506411276324849c860704b41818119029538ae3358657069e1a7a4a9c47f072a123a4a8c03901551c763ce871c929f138c29a45f58bea38a24a6c52302b6381c4a5c2b702e1233e0ad8e1e90e7254443986a712a521ce4a589510a4638ac4a7819f0a6e)) (q (ReplayFast.packedGroup 6 0xe001866b0d4225d42db8143036e3a9c10a80251d51050e33586a11c3a19544ba8dcd000616dc61f8205040e050c1498651097a12cc18e85fb0a7a1ca42cf881b103a38a46c385a10c8e15ec34489e28e5308143f187e11d511a2634683e507be145407384788a7b327c611821f19090d1606e80ed0869081633586a112ea16dc0a180031c3a19547158309068a2e1c4c681db04090d162a5854d1d51081e33586a10286370c0018689048e081c1268204840f0a4c33586a1000625d42db8dc30d12091c18e8e1d0caa19443fd898f0bd6191c34685150fe508161028c81061631fa0a1c66b1bd2387432a8dcd0cd61a842db82070596000c1498e1d0caa19447158c3f068a0e0c1c082bd048e191c18e85eb0a7a0c4c1858eef185a0a340a1453d900a201c6c343459c3a000c33586a10b6e30fc10382cb052612cc7158345048e0df418e8dd70a7a3bbc4de453d85961f74189830b185a078c29e895c868b081c1658e2b068a3a9c39487dd8fba2552394ce1d0cd61a8400182070b6e30fc18587290fbf078c0f48c3c8fbb167c4df4729870a081c16580031c3a1954328866b0d4238ac3ee87df12ba361c47085150a7b1acc4ad4345800619ac6e186891c3a1a842db8c3f068a3114680821f19723a9c4424345800619ac6e18689070a387435085b7187e081c165829306ca14f462f830b04360d1461a8729110a1c6c71781b10d1a0adc5ce453d9c56077411282190fba1f7c6678eb31c5e2212103c0031c3a195433586a10a7a25d42db8207177e30fc6e68d491a1608946344bbf8a7a25d4103866b0d4216dc0018e1d0caa091c5df8ee918a926f64de89be977f3abc2be8bbe840f19ac3508dc3000619f41b28689048e320c757857d0af6081c66b4c839c3a19ac35085b705260c7400186550ca217ac3fd8dcd1ddd1fee3fc87fb1b0d315677581cb177f335c634821f1a9126360db85c31de208524bac66b1bd11fce359898c8d130d941c28381060a1ff229ec66b1bd21a2433586a1000614f42db8e1d187e21cc0f681e318aa0df45df46898cd61a84001853d0b6e091c70e84b30d1217ec1468c3f0c3a319c20a84790f7b067c6eb46898a7a0a4c18e828d02862f4c10f8bfe88171674359897482cb166c00f8017071a1fcc03a83e50b3a1fa20a1c1e3037619ac35085b700060a4c70e86550ca212f425c84b306fa0aec15e86470d1217ac7748b870286065c081859b0cd638ac7018165033e140c205839107ca361c2d887bd0fba1fc43f787e105ea37d20a1c14300e92e1e00e801f1c5114f6001838106ca19ac1c28305170e14f261fc57d1dd2072a5c3c381070a2e1c29188e0970f187c30e84151a1114f6347868b0a360ad43fe8339867214f4635822918b514f611282271a950ce661f8d0d045633ea199c57d0395045e00f87f30b3a066c08b87e8800719ac291868f046a38ac70e86510caa19ac291868f1df637343468ef30bc2179432486a10b6e3ba457f82170cfa0d940018333190a320463f8c171dee320a199c293063a1a3c10b867d066614f46178ccb0aca078c19c453d85963bf41858c2d03c61f743ef8d8486670a4c18e8cd71dde3bfa001ce2b1c3a194432a866b0a461a3c6e6868d1de617842f286490d4216dc7748aff06ca000a103c20718d1081618783131931000e149831d1df6085c33e8ef5040a3bbc77e82070596329c0018c9e840f35246b280038ade000a102c56500060ccc37d870d0d9a08141898c9903c61bfc5c382530c3e33ea102c2070a860812199c565038a06fc01b81e31935000e18783330a7a1c943918db10e1a0714001820a9deb3bec10b867d1e020c3c1998ef91de93c0662d8c1d06263bfe1658efd900a201c6c24efb836a076c00f8d849df3150c18783330e4a1c8c38d870d040b0a6c00582048a7b150c29e830f06661c946d8871b038a001414d4ef786160ccc2b280370e4a36c40e24ef58e461c341034ef384720ad41c04ef1804a38a2777ceef06260c2c6674eef9a920c3c66b4de7898e379a769c28f1da53bb623385309dd73abc2d44c1983de30624dec6b313793ba600a80171c513b9e2148ee589ce1462375c6a10d46195470043c589b21674033813f0dd60f12771c5fb1b213ace70e866b1d66194432a8d850d1d0fd61fa80289ba313746e84ee1807e010c24d415f825e06140c1813302bd3b7e71486a29dbb38042fac69f0bea1a826eec6771bb92f7e5ef8be1061e2f2a76dc4fd083d3b660b081829daf36f40e94e538136394a4cec18d1339265e39e839682bb05744cb412f825e35fa76ac15502e13b4e0cd83849b0f16dc6c34ed18d5a245a767c42f08f13b361f584289d9719c41904ec989fa1a826e4c1331b913b0e2898ec29c0b060429a84b3096a38120c0c4f509e60d540c083550d3d3b1e397865d077d3b1627084730a7112b629383ab09593b0e23885369d8313640338e449d5b0c7c73f417d9d5a05f274bc50d072a3a5a73ac3ab1ce93afe279869e9c1f0864113822519a1243610f82211a051346268890c9c1714341f58e0b0c22383a73ac0671ce93af609381231195243626584d91219163e1eb83c9098516362c7858d09853aee75d8434921f243c2698a2c9d77099c2194eaf8ae63aba19cc339037d12461ca84909d7302041024eb782b63a7a6f3cde71321) (q (ReplayFast.packedGroup 6 0x3ad46c34eef8cd61a3a776c3eb1dd302cc7334ee1811609c2062c0c500513b4e28e849e9d670d2c6c8413182ae04c2754c5d5080903ee0aa8d7f0306020c07d4e9581663a52750ce4b07520f8a70cc4b31cd113960cb81191c310b96272803906fe0b94072877580ae01e2398c77508b21cc221bc43708760eb423e4da38cee368c1914e0d8696056c33b8323032e04641828e0d06fe091c7484e9f83660aea74bc281050a220a718c09d0a2e38c2745c3eb016605d473284269c930a0413e88729b8b145c335868f1b8a176c2f086411c5237b434e4e3186ba398c25c8e6899f7145c26d8cfa9b2b0d84718449d89b6127265dcc47121a32ea04ec35d0cee0272576cab915ce1824576409d82b6365204ac095013a00a2723c24d04921a92722c2a31c7b04a40804c4199fa31041158d129c5f12bc25d814a9c1b12cc7454e0599fa341c2468ba687cf0f9c1f0857515fd137e029803900f1046e00e851d09be046c2bf8ee10749380e0ab81b9054e15646cd4de9949e130a45dc45b08ae110c45d4de788fe143436043bf89aa143c1ca8637053f0a7c1df4ddf88a616746b94dc385860aec31682a69b2f03046cb411b82362d026e0c35b1db1369628e815b1b43047c0b84d8b8a2e136c08f8dfc8923143424840fb826603ec0144d8789b238f26b9c4c91bbd34a626c8d28992f16f464b47bd889a1ef2486c2191219243e268890e9acb0d647504d4989b2391262ac51718a934be2c58dcc9a5b144c77641c183560702695c5171a55314626d8c50989b06646264193832638121fac439086e0ecc1fa4431834a1e52046c503011a10c2695c19d1b411e1e1f5850f0f0d34a632782f50cc9342e1c6851d19f7047c24d4cf199e21ac4354883699e320ec35b886099df338c68c821b1aa9335e1a983849983056c1a58e9e803b147400e4caf871a0e447244c2589b614446fc40bd87220e3c23580bd08692c5e1c6838f0aa2152c27084730b520f7a3f1c7e3162e07bc0fd8c24995b076c3b44c8b871a007263ccd711a2e180c6b94c238aaa152c6c54b278a0205c23f1cb6b195a078463c47698fc6322c3b48c2303e62c9a18ac3150a05324e2918391090a324a00ec4df0039323e3358391090a148c0aa850299171f8c59e8c4503c2322a0bbc55d1906323c35686b910c220dc2ae8caf00060d541a5833b1c56203442a881d0fb2049c660815302ed330623184570f7202844244caf8cd6370a653c34f0705326628e849a82ef379c0bb4c97845e17aa649c67102b6140a648c2891679323e2ae885919071ad435986a710662174640c35300053156235819d0a6d3146288849a989f0d747344c4d8a2e253a625c3471109003e007801901550ea6021857b075130fe4b7896b0c6e25c261cc1b9036e0c923b3c5c90ab906b60d68766985336f40e14c1981ca3aaa609c05700e90cce0208332931b26340e14c0f9b7a073a5f8c1531c8d2fae2bb8bc78076072a4c6c6d30e05083e2a785ea83af084410781d7131a076a5dfc0570b2a076a5ddc3db00f1075e2a881d700512e762c881da970f015c029826c9687164458ec05703b52c6e2d9820894270a241c049bd9b7a23824c8c7230d020cda4c6c01f0ab92016027880492b70b24372495581020822470c0511009201e02881d2900b16240e945dd8bba15723fdc0510b0e074a3fcc4c7132112ae02980c8859f370410442cd859e12ac16647f387a62d923f8c4e3034638323f7c4c10d3a098c34f45e588ae17923dec443089228522f2c44d08ba284a29ec3d50aea00f41d3440b89923a5a103cc1317d6185460740038cd637a4291800282870a9c16040038006045e0cb83050705007608d849a8007050c335868d003a3aa470e80270006195432884bd096638ac75382a70f7a1a842aa854b003e17ac77981db1b9a0a241c68017003e0e140cd807507ca11f42fd82fb1922313c69781e3022d05960b28c57184607ac589416582ca077c0fb8b2682cb2d240f08c968287179400e8ea9002e152c0e5866b003a3aa41c88e1d0972140c346801f0006195425e84b31c56059c1c181db055a02841828eeb040e05945f8401d8cd6050c00e840b002a008c055852308361a3a00eced3042e387432a8eeb0039050e0d981b50a9a000c70e8655097a12cc0a1840b051e0e140d380e301d60f842d387f30fc61fc435987ee8817155c2a6866b0a461a3c05085ea8287387432a8eeb0366005401181b50372000c70e84bd097212cc33587f3003a085c05585230d1e36d420a81670a620f7c103840b0fe1007600187f30c3e000c3f981b703720c740d9853d003a30e4625814305121fe229ec1b703720c7400187e110e61fec29e828919d91fee3f881b9000638742598cef0cc634a4359837d1bae1fba29ec1b703720c341448cae803b1fcc00a81b5037200740f1853d03f201d41828c8e8fe706dc0dc831d036606d46288c931a5634b4660821f061a1fe43f081dd051233c2319c57b0c651f8e3f181f503d2080458147e38fc607ec0f18b1a8fc7306458347dd8fba333c62f82191a011f763ee821b044a30d23eecc45043e32e2394c51f0bbe1a3a344c8730b3e369229ec53d03f6078c58e453d992607845a1420797762f1c0f18bf0840b0b0c07e82a6828731341868c288007387432a8e2b000606d40ed801f1d51) (ReplayFast.packedGroup 6 0x189c08586930c750e6e0858f4b07353a2607c81089d0b009400b80aa9cfb0fcc21d4e7b9cc625b435a89809cc71acc7314e798d5a2522731c6ad1309396e35389469c2b2524356894493a71a9c4e940fb82d603ea0d6c563035a0e5c39a87089c17051c03a4e03977a08645e84dd58cee3caa6e7cee10429256e0f2895a94ef29dc2814da982aa3a72256c069095935fe28b85309873148c73d4af59c76234474148bd8a2e067c29a4525831e35fa24cce89057d05e60a9833f02f1117e32b85fb1cb50e767008e8a82eb38ec4688e7c818b032c35988bd1872065c359849902ea19ac06281531872065c35980b30a4a2bd40bc876b08be1fe435c839c8a4b065c359833b06860cfc6e789c282eb30e40cb86b302ea113c29241759872065c35981750a4b28143588a2a82eb03140a98c39032e1acc059817515ea05e43b5845f0ff20e743588e9082eb031461c81970d660cfc508850b02ea1fe4292839c82eb0cfc1a189c30cae0cec059876b11a238ec0ba84a91d0a10aa062cc39032e031435986b913bd05d60a981751bc636a261cc0cb0a5605cc0d48c8102761acc768413b8a5605cc06581370352320409d496382b6380a248c4c90921137e06d84de83af06d40eb43c588c20f123c1c4491c151d6e2918e6289d7112c3c1442789921d6a09dc13b1e8a04ec4b180cb0d66109c27588bd889e22f2275c8d10ed614b47a1849e884f054c0908c388277258c269812102e614ac06581a90d66109c23184eb0de62344374876b0a5a142c24f885f143a019c09d810306a617ec35086a30cea3c2a275c3ef02a604845f88175067602b4275442782a604842138c3982ea02cc3568a2a884f23443b58427143228ac2858524884f23443b584d3089e109c296850b1439258e06287718d661ab44f744eb8bf6133e73c86a288bf133c213c45f0166109a0cac06512c505f60578f24818b1acc0628195032e05f4251c6b9114905f60ad84a30ce230e406281970a421acc64987290d1e1764714869d0be605f470a84998d7228121ceca09073a27d2214c0b3093210a2251c6b3018a065c6ea417d8d3e0cec059844f0ee2128c2508e6709d605f2748ca31073a2872213c3ab084d375635c864a92e70d74748487d90fa019c4b948bd88c622f26d1c88100ce25da325c6ad14210316050815b0a421acc2958173035219dc753834b1bba3acc74e8c391d6e0c8c26084b9097a368c7a482590702097c17482a3018a127c053802900c2018c2838ed10242118c6ea45078d5a231a24fc50b0a0e28c2152c0651e9903160ad867706960c8c1098eb7054a30e42908e9d023e3c2c24f864b01893d36178813e95eb38ec46880b302f605e42548af49e4701047914f0b8966342c7854e9d890a3a72744ce890575334e6b08cd3043a341a74fc1b91d3d3d2e3718738818b30e46f68e90818303040624f49848e1a8273ec0b31cf9127e290815b0906047c6be849e826304540984e7d9cfa12a42154f4787de11947474ee586ba17d270ac3ef0bee3852213c6f511a21d5c3b58ee5084d3b9e15683808ee31a7434f85f306763b9c0bc84e909d614643b884289e8b0fbc23285fb1d1d38562ae86791c293a0e0598e829e87047c6e84ee78dea23443ab876b1dcd3d062c685a89bfb056c61c4da784422f4224dc02f0ad2070a0b1c49b1b4e37f2089c11302c53cfe093834102f53cf60f388049e7701740ed4df98af615e46fc44998eb21be40ba42b79ba20adc24c4f398a9e17a279bc5570bd13cd6090831f02e93cce02980289c8b048409388ee9173230445983951171058e0b18e449e6310447464f199e3205e26d0c51d1b413cbe2b781c49e5b02141fb475d872a1d74212c43f08493a2e6f68e8a873b0e7400e475d8eba123e265850d091d3c2e7858e289e573ca42814a4f959e2ab40688a4e9ccb02cc1f58e649e4708c405c474f842e1d121acc65706b23a42202c45b0e9e101278ac4e11e2939960bd8e651e453ca633b8da31e4f0c8c2e3c5c707ed3c9605886ba9e4711142134f2189721a726e3c4db1b8d3c7e56f8abd04522bba5b3c38f16cd115622a80d88e9f035436e874e9e3b1b5c06a4e5d8756397231fc7430c7d3c6e04b81348ccf199c350440588b6174c2024f199a760352252c52909493a2e32b869c894b0fac05984451d1605d42528f178d821bc278ac4690a613c4e2b885a69e231b4c0364f0f823e3c2a786c6470c8237b2785c64b16813c2632285e10d2118fe347868d0c7e36123aec7570eb916662cc81da9e0f152c2a885a69ae701a422a85a31ae5219e46c806910cd3a1e0248e869e0b0e546044eeb9a82387c5a44de5833e0e1a6edcddb1dd525360ad85230ce225341bc8de51c0d395600c81591ca936de2a38db6857b0f6c2d74205840a0af2781c54d0aae17aa273cd611a4a089463e44079a6e33e41128c588807100c27384069c330d2c70c853492b3019458042f385e60bf417a89588f370f443cd4f0185560c92475c15b0cee0c8a179c8d905e623aa77fc05300e93bf611e85ec9d6b151c2a9864c9d0315fc7404e9b9de63ad216cc1211d350b5e16c82d709853bee32b86a29df308ec2f64ef78f3a021c2818ef58cea0852779c5490aa6179a778c32d11e902e604380aa816f02dc05c4eb58af219326c3cd8713050ece1d9843a9b0f)))) (q (q (ReplayFast.packedGroup 6 0x12cc7618e270f2d200639c8801115b240425788ac90031ad44448925131e20044d0498f933226ac0598739189a2394090866b0ea2269c1f58445050a399c25c86570eb636044c789b182a63c624ccc7390a2a200478a89a090031ce462688e5024220044c7807f0de61ba470d82ed1b2a261a400c739100620041ae8e42853f13241ca843f07560a7a471c799184a15d42d5488783360e1a39cc9990e721e3a3cdcec70ea91e3e64086ee8f1b3d645904047808e0e8a152c123054906660cc8c810f1906660cc879a8f1b26640cccb5b03320d9462683068333066443986ef189a145c45e8e6f0a6e1e3c1eb86890f1a3b0c03e88e3110e239e35388e691c72394443c88716011e363ca89a30a2e39bc4c486890a6e31344398e8d11c61a9c47289a700d61e324d1c9b10d4e26ca4c4c9a10d4e268a471cf05135122fe4c386a713111e3e0cc85170a6e1e3c28b84151ddd1e3e37788bd096622fa3c6c39516ba039c03e41998f1a06640cf86ee83331e345ad836503320c1a3c6cb950f1e1e343cd837900051e3e3c786ef032e239435488e28f1b239c3c681970ddd2e5609b8b5b060e0df41bc80031eaa26625adcd95136e0c043774b1d80ca054c79a49b78d5e1ad44dc49b5833a2c423cdc7390ddd1e3e35886ab13691e364db86b713711e1628485188e731ad435c89b48dab16dc3c745ab87a216aa31dc4110f3518e62ba8e768c4f04e4016806e85ab130c16a85988bab010c6be8744873706bc040804d0d75042e246856701f2042c2ea839a831300e4072808309be094c0c48f4701550fa61dd80310ba606b2002c5cb17fa369c1f48004882f00d42e8878a87d3088c10b8db90c223012002cbfd042e2edc20b83b50e722f540028bcf17a208a45e5863b05662e52002cbfd176e105c1da873917aa159c5ad8bdd042e2f440208db904521a140e58bd917961514330863b172a0abc5e686270c721e143c687890d9a1cec1f48bc50ba60e5c00280310daa2bdc1628b1c8c7736e45ec80350c752d6e10b86c48efb00d45ad473997fa2edc31ec2171b65105e5fe8bb7042e105c6dc8bd8882f105c57b8bfd176e085c6d98bd50b960eec31e82b917ba0acc5e88bcf0d0a080c34589788c7b105c57b8bfd176e085c6d98bd5077600c478e8b950c7736cc5ea85670d7e2f742468b5b0e721df45e886850c7a18ec3308627179e0aa45e64417882e3c765e5822917a1105e5fe8bb7042e00ec5e385810b062f745ea80e51e3a01f4055813702320fe45ca8417006a12347a5414180aa050403a4189849e06227bbc3d3023601da6d3cbb71786088c5de4bdb97b62ff61158da697b72f6c10f8c0697f32fe45fe866318212fe632f865d17f13d762a985ee9c073dcc337c66f1eba086c7014f4b9e96043a7bac3b500ed19be7b98bcb176e08945e840858bda17ac291866f01093dce7b78f71842e0cca7b7cf6f1ee22f6c10d8c069ee308a410e8bd09edf2f2c5f4822317c10436246803502193db601c80769ed73724261442b8756112c2154ae98c0618545744f69955e1a1455e42a18cda0a827a6c0711ca5397e18c8e5e9d9317ec267cec9099d1cb60d18f4c86eb0dd4396807e9ecf019c70d837301ad22b6291866b011a22b434745c1823e2d021fbc5c107ed3d961ca85d51815370605d8dc09ec70d4c1c14f61833e1e527a0c4b5120136ae2bb8f4085bb06e40da82dc8b6b058433b835f0645001e2c485b5000d1de611d823718e914fe3c4870d1b5614fc3bc4b3199b60eec5984f5f877631b27aecbcb17c2087c5dc4f398ae2179a724c363018e1a9427e8501087612fc0c3464b8d66192a047c79d0b7a023c10a412d832e04b26c0c341067e26fa193c1b9036e0c9a43bce490dde09e413f8876985b3cb4281411b82360e8a486c5451e710c0e6c08d530bfa35520bfc0e901ba05fa172c2e51c1e243465942e5987a318410e8c2c825b04b4182830309ca12cc172431f80ca133418f8bf09eb7046435f82ba9eaf198c7ab4f5983ee07ac60e4ddb8cd6376a7abc65f1ab9109e1ca8426811b19ac2918155031e375c25784b3096a1a74046867a9c4b145c0ce853291830a247aa48bf8a2a3892450c8bf11422302712c66b1be638943cb48bf8d4e22fa0c0c355031a05540c0817101f7047407d4f55833e0e12721cdf30a2a19c434785791c3a390c6c849018a2e063c29a48ad82aa36d2450c8ad19022282456c6b5117d1c4e71487968d8f1b1c389487d868e08523b3c485090e13dc27c87668f1715ac3c5486790ce21f403580651159219e433890092ab15d41d345b38b6625527a9c3fd07720e5a7a8c3d107413d3e38686589e9b138c29c4f49842e17aa3c5c48d16b61e2c31e458f8b1e16ba086c62701f20432189cbd317fe0c2c1898bd09e8b08ac3b24bd386160c3c5e94f438b66082a795ccf110bb20cc42e86ab10b126f64de81c29e4b0fe4055462f806e088431743bf87560efa78ec019002201e2785cbe103ba2f22770c019002201d2317c569038a1bec38685b30ef118a6314862f0581062677f8053031203221ebc3d70b5d1b5631382988adb15b401981c2816b020438380b50daa1c4a768c56503853a460ef81c2800f074c00382089c37135c70d44598a1211642964e8b816605d478e494f834a253a349caf90c3e2c02085c0f9091a) (ReplayFast.packedGroup 6 0x265c0e0420798ae07bc60d41a7834e081c62181e918e5081e0f181dd1a2d069e6548c8903ea30820d2c207034a180c3048c0c834b2fa42fe8be68323360c2608dfe82eb17ec72440278ffe05d40134173802e0094792412b89661e5a013c12b004e05cc35a881082e706440b9812b004e1f14012801f0692040c1a788131e0e1354224859d0ffe069c06487a9016639d40d28b7a834f204c26a83ab034e0c7c76188170f0620521a7c12b0742320a1a4c12b1906009c0c8812b0f8a0e3462888170a2e313445e819f0f7e138429b88131e0e10f42ce8c0908620e543d480a1102906960d287be832304ac01383490fce20640c885171b520d64408866b069d0d660c880270fce0d240c98818869306441ac818d06910d661ac87e7192621721acc1911e8206441af8524869f1aac40f41a38c9e048c3af4191825606443ea80270f9e20ac3ea8ea70d6e1f4a0c8c0270f9e064464987da832306443e986ab0255064601384eb0f9d02e610b80b882570644050812a83231ffc0c8812b03462c5c42084e310920e342aa854b1bae218428885e70b9e36b442a41919092009c40e812b069e21641ac819b03210d663e48027103a06443e284d30f0a1dbc374876d0e96110428483eb0256009c40e8dc10fb20a341a3837f05d238fc08188cf013e21847548802869f21241c685550a96324c04f819d1a56218442888030bde21047b28854825704ac013881d02eb19dc3f6412b82561f14013881d10b205d40c8cc9319e105d63dc87c902b6113c33b8ea71d3a218428285210a5a21243b683eb0e963aa404e880282571ee4013881d0f8a0e3409587d90166313442c844f003a21543fc876b11a205d40c8880d1e7e383441b41918be60d62095c027103a1f9c42c81910255009e1df8c810ffe31341df819f004e1f1400b8025003e1f241a788df1082064c3ec8ec30f7201dc064806701662bc21a7c027077e214442a819f0a2e21843e285550a9621242f385cf071a39bc78388410e8a0e543028d6e863f069c3ca412d82420c7a013cc83004e0efc2ac854b0a2e067c4288e6f1e0e04b41a7864d182216742cf87e8869f32041df412d8a2e067c29b8e6f002e007c31a865d00f62c04096868b082a308c23b412d8d4e1f2c422806b0fed009e1df812d0612009c2ac82a7032e0c1408c82bf1eb6385a096c34f025920ae35487da9017333465b8225186516b628b8e6e877f0efc35a85ac8ca7018c32945ad8ffe0efc2d68b170f721f14228828509c224043ec833f02a61fc60598f188fcf14ac3ff45ad8b5a1ffa3a3c2ed1c3516b61df85ad0d6a21022d6c3bf0b5a1d1c28b866b18461a3a3a3c6af0d931ad443045ad8b5a0d8c7a085248b5b31343e285ad0d6a1f222d6c5ad00fe1bcc37a86e90db61b2435a87b88d93112c41545ad8d6a1f622d1c11f1da50efe1df87af0fce1f1441b8833104638dc3a386c900d2152c2a885ad0896168c00b801f00f22d843f8847b0d4e20ec71c8d950f863b0440548338fe220dc64184e112011fc63e985550ab2156c2a8854b02ee20dc3f383bf0f5e1f14059884d09b20bf458e43bf8fce20dc3e280170aa2152c00f87f110660efc3e182fd1a56208c2d6807b0b4601ac5a483070d4e365441d487380d62d723f8c8370a56320a396c06b16010efe3f8882709c6068c3968ec50f2a375c21e8823105e20ec2ce83be90a7314415c8c2490a3136c685484d989a1f0a425cbff17a62fba16cc15305b120f61a98a12894b0484252478588821e12415c12101663d9a3f6c51702b63a723e2c7c510561ad442844eb833e13aa288c51119151f16640885310a21aa44268c8110a621441c68cfb109618dc2ac854b0c9a145c0cf80170aa2007c62687c51cde20f43f685ad00f6168c0358b6c90032f6c6d347ff8ab2156c2a585550aa205da261c4f909851ff609088008f1f1454298478786ce37ea2b0c56107761df23a2c3ab072a1e1a08dc41102351ce657b8afb061e2bf2373cb0b03ce3072344c50308121d12150c641054113ae28b8e18825704ac6c1443180ce13540908e710cc610c20ccc0ad1e31053e26b8e10808f011c377878f136d052673f814f1c35011e45f878f0e72066402389b9029222240d38ec30bda39644d34149808e1ce40c98925117e0d940a48513129e1ff44728467135610c43a889a0886302cc09084611cba386a0a4c0470f1e26e445f8739033217b44d385cf033e2fea023c8bf0e72064c3c78927008e222c34489890292239c0908e1b0dce234471d84eb08621ffc25988bc8d130e8439c44318d4e26b21d0c4e1117905263c789890e7222fc0cc81a5129e10c428989a313520e541d040478f1e1ce40d38ec31d8a1e544d4898913460e5443988e70b5e066439c81a71d863b143ca8047117e1a246a04047808e387c0a448738f1e1ce40d38ec513121e544d18ec313520e5445f819910e616bc344806b1dd50e865fb8e93074215d45fc48bf8e72067c45f488b8d4e222a45fc8bf0e722d6c27188e5133206645ca898705e221ca5cac4b509660d3c6f78efa96b722f439c48bf8f1e06645ad8ca7117d2d6e39c878f05ea313447349a98d4e26a24d9c4b30d39266639c819f03320e1a4c7c513129d249e35389268ffb1ce43cc87fd0a6d200626b80671ce11e3e3c7866b0e7214544008dd3033a)) (q (ReplayFast.packedGroup 6 0x14120e2c1bf042e0054241853d153e00dc2b781c50e061cec08182c900022a6418f805309f613bc01c84eb02e10c7e21e8a9f09ee12dc277843504762a9420f83fd072e0ed43b742c98a76005207ac3b500f90056198801501ea2a8451c82c91492033c02684b709ee10d43c1802f0f1621ec43f8703088e3c4200ac1bf002a0a2c54a42c99472005454a824b15120784017860281eb005454a8a39005e03d41258a8903c2180a07ac015152a000454c85a51472292402682c9002a2a543c1802f037e085c07a833114de1e2c38186d30b562a7c18f83b5015211f218fc02f09f613dc25b84bb00de0c7c09b83f9035211e40c38251087516ae27b84b707a215d42d5847b0b1610ea07ac01501ea2a52198ca39002a1cac54a42c994722a8c1988aa30592181455342c995460b240658a39005e07ec3c587030da6005454a878300022a6427d84bb0dca2924026806f14de04dc1be81a904a2061a372c015152a2a8c51c802f03f6180e3c586fb0f121e12164ca39005e07ec3c587030da6005454a82c9066228e2164c06d009a013c524824b151100561648aa1002a14163078aa6802b0b2455080150c422a8a00aca3905922a84069802f03e61e2c38186d30906162c2828721036a0054544804f00da0ed41dc8955153d141651c82c9154200bc0f9878b0e061cec0df8483096e12bc5528505153e15d402183a701520f9a164ca3905920ed419886030f9e2a8c2c58f128c0728e4164833115460ed43018aa6859328e40f9802f0f161c0c36982c914921e0c06f87bf1d9e1b923dfc1bf042e1f4a3d4c2650c122a9a3c1ca390f061ea4551861f15291ea654a87a90f8a1f5455387bf08e600bc0f9878b0df61e243ea8aa71e7a2a242c887030da60b24524805d036a1ea42428489010600a401f87ca8f7f2a5401781f30f161bec3c48f3d151216443df47d583e600bc3c587030da60b2452487a90b160994544804f00da032c537816b0f971f2c52d47d387f2104418f8a9e8f9700bc0f9878b0e061cec3e583d1153e10146e58aa88f9707cc017878b0e061b4c16487ca8f8b0ed43e247cb94921f2c3e7c61915491f2e20a8477085e1b923e2ca950c062a9c2c587bf9e2606fc0dd823e8c0700bc0f9878b0df61e2479e8a890b223c4c3018aa48f5313bc25785308f07000454c878309de12bc1be85348f071e0c51c478b837e085c0de478584a6092c553880515111e0e0df84f909de1cac11d8a9b154a1a3c34189710bfe0da4553825115391cae27c84b903c21c5e7238a888663120c198470589d629ba0d6c3bb035906fe0df8001153216940df8287052206fa2d2c37d14dd0a1e0748a6e839f051c53741bf952a2a6c1128046800300045448a9b0b4a2a541b7822503e2073c0df86fd0e2e1c141434721890e12142b88ea28e0b2a5417f8a4904ca1b963068aa685ff032c06680d114722a8401c8057177506fe2d28a9503e22a6c11281bd037e0bfc2b48aa4839f169454a8a9b044a06ec0e7823f008d073e0e78a6e85ff120c01b86e4839f120c1d482ff14722a8c54f80011512015c2d28a9503e22a6c1128565037e1c04390803901c605ac52d8705076a01dc09b81ce8e0b169454a81f1153608942b281bf0e061cec0008a89036a121c2428609080a2a9c55485951d490bfe55185a5152a2a6c112848305fe0eec372c3a9153d03d607a8a6e8b4b0004544834f89f212e4723407b807212dc257807b00ea039c1ef4331876a0eec1de8a9f1e622a8217fc02f03e206f438186d300022a2430482c9154e099452442c9809a03340364299877625da0e7c66306e60bfa000c483059200041a7824f0532073c1638a97090e0b1424482a715360c243808727066114ee0718a6e869f0a640e782c7152e121c1628489054e2a6c18487010e4e0d3c198ca9506de0894198434f83be0a641a78a9f006e29244de8aa704a200020e7c2990df61e2400081df0dca073c2c48051154e099c524434f8e0a1cac38186d303be120c02185a5154214ec551853d12aa28e41da802f009e0d3c0ea45a58086120c31d841115463a041d1858715520ed433085a48a77120c1d4861315490a6614c8483059100062418001059315bc2b48a9f07522a92000c0010e121bf414cce910066075652d800982d629ba000ca9d0592077c24180090d9a1bec000899303aa2a8c29d8e91006e00bc54f853d147100060ef84830002013c7488ed1147215bc551853d153d002654e82c903be1b9454e82c903be15043c18a97053200240e74783953a0b240ef81b9039e01440278a4914721df601c84850912020c799476f88ee0bec550476d94c604e4520474594ba04e451d46ed895e140a2f7c4c912a5171e2e3845b08ae22ba2e3c8a908c628522d9c6b512790cd65118a250d5627ea18bc1cf066a196218ac317062915ae2b58d1f0c22348a2b5c5ff0c0a3472296c06716b914961dd8b628a3b0eec1cc4511806a1e2a284c6771dc906b601881ac86b30eac1ac431f806e0c7a086c56b02190a7e286829e8a0b159c7a944eb81de382a011c0250045135610e85b2889308cc37644418b6e37ea202c56b0ef902f605e8026866708f419940918122171a16eccaf004d076616e81d8877f13c4794437f84fe10121acc4c90f05008e0118e54869f04e403743498a42147457f431f8ade) (q (ReplayFast.packedGroup 6 0x1e163de8a1708a6287a3c1c453116d1dbe449806b10e91d7649a85cf12751d660a98f16886f1d6421b8a248eb317442e789a48a9315242a985e88eab00145cb463793ba277c31b89e08ea714a436086f10ea63a0a397c005180d1cae2a48f5c8e5317442e989068e0b17442e989fe8c77168458044258eba1e6c21245638ade070a1fac06700d2234a08dc04302350efe27f83be86cb19fc1fa42ef86ca0bba28ec5630a39111e017844689b3010c31d4085812e02121dfc4f7077d068e26c81a28beb167c29d4391943a3744513435b9c06011a193c91705da2752185c38f07221c120b0c30b0be9030e0b0835b064e030a389c4831bf2122a358c3670bd1178e73e84768bbb119c6cf41858d5e231a0bac5e30bb904be28f866b0e521a3c34685d91e1a1c4a063c6b1118502fe1b180c7025e009c05f40c786c605d406384c103091c863578a328e331e5c2ed8e28882703ac1f042e58812104c281423f847e0b9236ec5fb004e37b22e4cc9f0c2232821f9c3f30b9110de2e98046885710dc23c43c389e213f434640d788c2135c03380b30ffa181423083ab08561d543ac872f0dba0f0c30f80d68e2f34dc1138c528e0b10ec013444b8a2e063c29b4431889610c229dc53b13090c560f18b1e8123024418a46ef88221e62372c80b0dde087c37246ef98ba202c10d8c428dcb333410c8cfe8cff0e3c1c88433004d0b9602382e50cfe1b9410d8229186d1b966238223184d19fe1728e0f045632ea33ac2a30e3119860438603910a3bd434745ef810e08522d5c08710f9057e28685ee817f02fc0af45a988a60e5420145a58a2a1bb46eb42e1897612e4170420d841a011a2c3c5770b5104ae0958dd68a7716744bc45058576370c0b8801b12c50c4e43c85cf11050b26425831305920c345e644eb89d626040018e6289d7000c73186a7130513462a2854f1dbd1266182807c85df12141778498898f332432e8cc489330bdc17588ec8783135c39786e91cda0f02242c48511aa0bbc46d4485890a255c17a896e890b0bb4177895c888f15940fd8d7a841f151410743a7804e3b72198c90f09a2131c2668912863f1ab4489430b8ce619d46f68ede85ff2d5433f8b5085930c4c5f641d583aa2c8214cc1fb17790a1e35389fc83ab075464f421189e614d20f5c23f05ca011a0eac1fb1839073e2fd847681870d6c06141c9828e01f20e3c5751ea106fe0df8ae6838b29a4577848d15c106fe577866115a506ee119804683431a1457541878422011a0a6c1e90ff5043627c8f20821707240234015838e011a004c685148100060048187021a2a6c00a8a9509f213bc0a68aa50452042c54c836f0dde1a3c00a8a95000229f40d98485091225c40ff81e503fa2a8c5448a3900ae1df404a8a4905fe229a085ca5b029a2a9400a8a95153608a40008a7d05522a5c15a8aa9008e00040858a7c829b00041998a7c821b000453e833314b6000453e814d05622aa408681bb037e071454f848d002a2a5427c848309de1a444888e2f03422284141897e838b000453e8015152a120c74383a908222a9430d8aa0837f2aa454c8015152a000453e81b309f2120c2778139147229bc3be80e3149206fc54f8777075214f41e9869115462a8433080d1118d06fe53781391472038c09b8aa9000229f40208015152a13e424184ef091a06fc348807512fe015c0f28a88837f005454a800114fa06cc09c8a390efa292453780e30906123445080d1154204dc11e841517d6393455183b50cc214420ddcaa90d022a6a0c3ca9b000229f41998683154905360008a7d09f213bc199868f14b604342438483093104360008a7d05520ad454b8aa9002a2a5454d800114fa0ccc55282290d0a011c085c483021a2a7c0548e8680f71a04086405183ca0b1c4ab4015800229f411b800114fa1afc00a8aa900a2000453e8045155228e425b84af1b660acc0e58a9f153215dc55183e50cc2080c14c4051800229f40288db91545014652d800114fa014454c8db3153e123400a8a39005a120c25b84af0b360eec1f2899f00f604dc1998aa50552042c54b407b896e12bc00a859b07ca28e4241828710cd014600a8a5b097612bc174814d002a28e409c800114fa13e424184b91b662a7c24688d903d61c5a00ac00114fa06cc3be80511532000453e84fb09f213bc03d82b9155200545e38beb0a8a15f41578aa315361a445528a97064a1984342898513de011c0f6832906162a245088a9d00ae0d340ed407b800229f411b8a5b1492014454c800114fa13ec27b8483096e12ec5e38beb1b6616045518a9f15521234330897d03da2a241268c19087638bc1248a2901c6061c45080b3128101460008a7d056a2aa41598a5b002a2f1c6d9857d05522a7c5528a9b152e1a140864015800208dc53e400183aa29bc03d8a49006606ec5518001069e2a240f1858700a23b5c3c5400180022a6400a814700f6292401981bb15462a540fa803901c61e2c37d87890ff6304c544407b837e29bc0008a99002a051c02981bb00f506fe0008a99002a014c019803d0e0a06ec5518a9503ea1e2c0df87a9151106fe0dd8aa30b0e078c00a803d0df61e242418a95100e29240df83a707a6188455041bf8a9a1df20ddc00914b60b2400a8001153206ec55083db039e01f20ddc1bf0376071454a823f1a5e) (ReplayFast.packedGroup 6 0x2bf414c8c0488f72e2c10e8b7c86db0db467f447590222f8202ac0550f25105e3cb8e7a85b71b9c23a8c3c83eb2ef45e481df17e903be0ea80ef11b107a6311837d11b105164b686b312dd00760f481f51b760f6412681e903ea36ec1ec801d015215d40508145048e104402382510bf61afc275847b076a1cbc2e4878d11c60e0c0f68f5702d635645d884171ab907d60f481f5048207a40fa824d003a02a402381e9014207d414883d9049216446e58eb30d46200416d816b06fa0afa1ecc4cf07b111f63b68aca83eb05140f4801d013202a42bb81f487b335642ff8d5a83eb07a40a283d9003a02a402388610aea181430881f508fa357a1ecc14503d2007404c80a907b215de12382431d6615da1ecc14503d20074054804707b2094427581f50c2d0f6648782bd0d860f6412784ea88fb0944275401d803a01040f482370e4203b423e847901560eb42fd8d968f1b34dc3088d348e4307a400e8dbb0ae9133e30286111abd00760f4872101da11e400e824d0492092c2674721803a07a4126890e8443330c69b822118a5007600e81e90e4203b423e8479075a1e34454c35309d51e3614480ed1152091c0fac289008e07d43c682bd10c218440f18c608f1b171c3c648a99b2e254436148398f1a0df441c489391be2d3241ccbc915fa07845de47d38fa61acc35388c48fa7141c4614721921e07a4123801d0512094402384eb0c2f10dc0fa861718c2077c69b85c786fa20022c2c247010e3acc10a43f386fa05c21ecc7d304e505164ba8141915205043908a0c82831ad444940f381e61abc35c885a81e720c43568838818f11842e3401d818e07a4076847d08f203cc0f480ed0522029404b88e712ea17ec73d8f2b105604340ea862307b205041e983071ca201cc00e81450caa19444728585058206e47148e0107e5239632682ad0a9a00a46cd810081e711e40f480f311c91e36492878d1929249649281e11eb2314a492cb0b03be2d12472cddb1cf617ec361c62f0bfe318465081e116a118be6518c6303c22d4a063c0c70aeb15d46aa86111aa515d630b861d1ab10cd60a28170818f07a447388e5013e25d448785fb03d2094c06386c3066a15d4317490f921e355c2ff8d54866b116c19a490f8c16185c6af48e583d22394473c247045a021c12186a11b223bd2317cc5d193a35546668d4d0c5e2e22472c047052203a440047d386f62002311c6230fa634d40ef8c5e91bf31740f08c9c889f237c6a783bd16950cd619a844f13f21adc51048e39a9e326c0f68d3091bf0edc1dc8b4e90c321846ac48d9977a2f240f18c04917f2c2c5a8822116591f4e3e98622886f10dc6aa488b9116317c585820318a5222e44581f703f22d3a445cd3503f62d12444cccb18b608846a547d383da078c62941d58fa60752268c82b049213440ed41f583ea3282430cc5f0442333a3e9c7d303c607bc585472f86fa1cba3e9cc5f169e078464f4623993e30740fc8c948aef3bd43504437999a088462e41f5983a088463f41eb82ce16fc40641e983d21f4c0f584371a0607d42fc83530bf60e9c2bb86111a0107ae21b8d0303d630f412c825d190e184430b8d0119fe13ac15e847583c22cda21bcd0303ea184430b89751a0233fc795858b08ea15dc70085fb0c46027c0508047086e1ae43824623955e11e4290886117c111d668186111a0225d430b8cff03d630f42fd8259190e11d41ed8b3703c239ea23ac475014211ea1b6c0cf16fd07d60d981b703d507a64ba836c83bb07d40ee81e918bd07d660e81f5193d0db61b680a10c46192c054804704fa09fc43dc8a50d4e229a311c0a9008e188c1a9827909d5188e13f80c686db1f4c1b6888910f50efe0cd8cd686db0efc0f5864b0c32188c43d8d550b16372c15e825904ba238c6b086e71a960db461f464b833e335a1dfc1eb010e170c445809f008e085412e85fb189e19dc1df833909721f9c1b683850c9609e44b6488b8c32188c4458d5491531ae432548938d4e283a445c5fb08f122262bb86c290f7186443cc61f1ab119ee6e4867a901b05b443c40c7818e203243ccf2d0fcd1fa63f48b4d01a22bca408c81116f1219e12f806090c3010405481670d11217615a8cf490b304d4171484d856233b202fc5dd096234b202dc0c900b6017a425c19d1d8521160548db89067027c023482b86c23bea40fc4b10875206662683a100f9205e1a9838080b7016c064481595be2b5c2468a6290271c340034811819a2bf2063c0c7118e1adc46240c78d56031a406c8a7114a1aa4451420184022d3c0fe8d34840308040ff8b449017089c6ac407980ae00e40738078900f201c585820118bd201e0fa81f3169d1b9e37381f303ba2c82401c3b508ed1ff612d8d4a8ff3051c60347f78152011a1d2c3b507491fb63048d588fd3034c0668b888fcf05b40b385028cf306dc33c8ef48fa71f4c68187db8bfe34123eac1391d111f4e30c860d1abd1f3e67a813917c205ac5d34141807203940a047cb81ca0a440c4837704e51f1602b87be8e7b098c1d3456187a22d9216ac56d0e7a1582079c3db01e501e60a0807907960f6416a47bf8072039c5dd445788c6115a11cc57d04722f1a29fc1e308bb14fc37d81c088af115c22e40f381e611f222ec45d11511ef610b80aa8f5300e477f479b842e0a423c5c5151ddd))))) (q (q (q (ReplayFast.packedGroup 6 0x4b475e806b05d207d473f86f10de6047c3a586e90512230c70d8a1b056e262c511839308b6173c20142899cfe134c28585190a0d07d63b889ea825b0c7c48b40a9813e01ac7b084df00d63d843598e5b0d6602a404e86a7024623146c389ec81530c1435986a7122901ae04f80a9051e0c1404e82e9025a01ac4c2894913de231c5188585122d04b604e82e9111e274447689cf137e2574495812d06762302035c0a9051e0c1404e82e91d7a127c0cf85170a6a14dc2d6881909660f5c035891f119621bc0fa85b105062d3c59e868106ee2db434f8501129501ae0cf85170a6e14d41eb84c5103216b404e82e9093201ac1448da30d2501ae0358ead0c76278a24cc8f70686236c4348283093201ac2d7851d1205127e4618913145a26044f58585128902a604f828f060a02a4274819f0a2e14d429b85ad10321a9c1eb85f51392257c39688ee81530a3c18280a90d4e251c4388921119a067c28b85350a6e206403282830b3e0f5c648433185120e12054c305051e193c0938331013a0ba435380a9033e27b44628a2f0b0a260a054c6a701520c14147864f024e0cc424f89831106145c29a85370b5a20641eb85f51c5a25e224fc305051e193c0938331013a0ba42cf84ad093e28ba256c5170a6a14dc2d6881907ae3a344ac88b910e622ca24fc5770b0a2312198c33102061a9c48a886b11ba2444278819f0a2e14dc2d6859f08fe132c233843d120a12b448543318d4e245443588dd033e145c29a85370b5a2064141859f02e212cc1eb89050a021a7c034850e851f0c1404e86b306620a3c1df4331893e14ac1988771084e1f4c28c8e7f1cf11466468876b08c614622c2c343025915de4f586a713d914762d08b590a1f0ddc59e45058d062dc2278c19f10d6241c48b83a10f2a24146b9891089d3274426fc42713a5134626186a4894706e472044278d5a128a15fc5fd1a3508ce18382be8323064411985b4884b1434213437f887e109206ac44301a90bde01e8f76826f0bdc09b4273845a0dfa063c0cb018d037e06f827287bb12241ee40db81b61ea2252c99b0a09021604c808489471acc4ea44558d6620d2227cbad1a261234692437f810e15da06ac27f01660fac06a837f0dae13a457a42f185e227da220c6b5118d0dd619f837485e3229c17888fe884b0e5426483ab0849105e1ae8ee2827f1c7409f440187d60eac21f875f0e9210021e0c02d0fa90c8e1e086f28617019c22a42f98a52049c32787611cfd017e2fd805e85e32844503843112750b6647e86a711fd0a4616c8d3b05210a6667b8d3f0c2a34f2148c4511bb109ae22d846113e109962878153094909860598928826f04dc17c82f1138508ce12f8ed883eb24f4033886e81e72be45f283bb17cd032617c84848147145c0c78daf0a6501ae035806500d2240a035c8b100d621a200ec0a30192092c00e80a30192099413080f304c207d41c080e10c2d007605180c904ca20ac00e833301460324119826500ba3cec5ce85970b92105a119c0a3019209841c083010192028c13081b51e7615142a8816083eb09841c241e9889e08ca0eec15b0645032606481f501460324126830b036a077402b84d083bb0324148801d066622a4445837d053103260f481410522007419981e9028a1724051801d03ba15f45e380c904d507a60f480a3190211041a983810c2e0e12220c1e9003a1f4c1b68353082a3b2423c4291803a1c3c05141e983d20a340fac0a3049a092407941e9803a0ccc00e818903bb028c640866b0fde0774086882b0f2e05146ed84b30b92015c2cc41dd8cd63204051826301921a7c75781450cae2efc2e440ef80621472064c595036a17ec39e40a3803a07a405180c90e4207d2064c0c903ba110400e40a383d2077473d801d014607d419980ee83eb07a40ee81f51cf5028e064801d014607760f4801d0666376c0a281dd03aa08ec14844418b6e3ce40548440831302840c440a38b6e3ce4051844087bb148c0ab8502874f0e9c35984a2874f228c35a88c283d300740648c8106a617ec2fc83a707ba0a2422081e911510f7600e80c906a617ec2fc84f1074f06cc2be83a68467354c5a683bb1a9907d60fa81dc845f17943c240c9803a03242de822f07ba3acc26f823306a61a8c32a84f189d637340ee44df86a6373a1eec0c901e6096c00e80c902820c2c0db87970d86194432a8d8907b908be00e80c90b7a08bc2c280c9048603ca1eec8850b7a17ac1e6c5791c110a460728290866b021c4a84273847a020c730426b82821e5c32a86510afa06cc2ed817683eb0ccc00e40c9803a0ccc0644189813e17b2079c9950281032606488a901e503260c482db04d6062416d81dd01e62e1c3df80c883130074079823b10721f2c0c4827306f607d2135c0e31e162ef2064c03904da09ac1a88b870106137c77f80c9079a3aec27884ff032e0cd41c340f3828a18bc1368083003a0b6c0ee8039170e1efc33f80db09be3bfc1ee86e701e61df401481290b1a3732373cddb03bb077464387df1a010b6e16d86e7190d1b0e2f087188c5f18bc0a2c1450d6a1ae44c0462f8e5e0394317860b01da1b0a397c01d0e4308ec14846c381ca224a311c3530d4108061008d0119ea080c59b4617828e3aaa2e4c807187a2cdc0fd8d008aeb33f41dd8d0086db1fa41b68b368533) (ReplayFast.packedGroup 6 0x19e403542ef8a4e10020f5c16d03d504de2c683ae81930324177813709091c6600087178e2e086c1118ab88e2f2abc10e8adc8b4f078c5914137826e23f22c5c061005110c61db83bd165e087c5874221844210c4615822b198d10c610f822318b10bc62c582f1065224c444c89ef11f227a421889e48b170cbc19689db13be24b444889d7086223c21abc30706ae37aa2a1c46314fe141654382291501118e231822504562ae2231cadd044e2aba216c5a70ba90bfe5488a930d0a2a320d0c4f909ee10b40d08ada852b0bfc3408504823b0a5468c4115823a04540144297853a0c1a105c29708c6082c5834463844e08a45854297967e2c541128b50852b08ac621420b84562cda005c70d0d9a0a5414b800b0a86082a02ec08300ba00a2216cae70a050fde55b85028513162c14442d3885a0fda137c2d304dd11362268a0308a2228a226c463089a227a169c2d304d91bde2e182148baf15f42f444998afa1bda22bc5670bad0afe15f84570c2a1262387c2b905620572304c55d1be5085e10b86088c07085c30145ef842e17ba055c21701551bde10b8b468a57085c39544df842e14aa023c4df008d005e00b804686630cc4023406b80d6011a375c2171ce51b9e10b890c801f085c0074335842e0cd235ec2170d79152610b85488b4f085c2d3417582ea011a358c2170d6116562ca80468cc3085c330420f842e083a047c217011d1b5610b88768d93085c3c34689842e1a22362c21716ad1b0e10b877e8d4b085c5e3467f842e1b522eac2170ba919ee3bc80468cf3085c43e4657842e3bd232ac2171e05194610b8ef6812b0254023455b8ab6011a327c21717d5191610b8db883af075c023463f842e393231dc2170f39152e2a580468bb7176c023423d847a011a118c231008d08de11b8046847708ec0234235846a011a052c0a5008d08b611680468397085c0e5428b8516011a2f6c2170bd9085610b82148bc3178402345e9842e17a2319c6330c8a309205bc0b706c918be07d899c83bb19c41a381dc8c433b9c703401f832e007a30bc33f0dee378a304ce09187215e43bf810d0eb508660008609043608645404609955e087c53f460791ee0cb448b460194660cb44f5435b80d60d6a012c15b02ae00922fac27f1101161e2c885868bcb01ac36285e4813f027c47a45eb90c6234c03488f28bcb0ccc34545dd8bca177468e45e5843608a467245dd844632e2055c0e71dc202aa2dac789102516c66aa8c5d044e33fa0fbc13903ee263403743d787ae301c5de822717c10a262e1852c802f005c1444331802e0cc2060c01701810e7600b839c8b57005c37545a7802e19e22d0c01710b1166600b8f6a8b2f005c33d40c3802e030a0bac01702e904be00b812e8b2b005c3614161802e058205bc017016d161600b8f4c8a13005c2844181802e06022bbc0171ca5157600b8f0c81f7005c07d4095802e02522adc0171b8904d600b81348ab3005c3a14111802e04422aac0171c51076600b81d88aa3005c6cd454b802e3612296c0170ab900a600b8028856f167c15b452b8a9a3cda28ec51d18ee087c672451d8456088c61a451b8a36317c4058d008a37146c112822b1a39146e63b82291889146603585aa8a1f088c65a450b98ca31f41148c488a0f2ac47278a5c89e33bc448a438d8ba20e32272c7710aed0e3e2e985d113cd0e362e9893e86ab22ec1aa844d08a222da1aac8bb116a118c50f4323917a067c40f835485bb19dc6fe40a381ba03b405141778dda14ca04bc097008d05ce28b818f1da9027604e8046817b13cc76d4027802e06dc758401f860a01ac2918e2109ca04642808039094a072c1998e34802f005c2aa85590ab615442a5885102ed005e00f86af003e005c364401f8ffe009c62a801f002e20ec03587ff0aaa152c2f482dd1d09007e05e801f0d4e212200fc01f0ffd02f605e86a7106d02f63ff80bd00d605ca012c301054d007e01385590ab60e3c2a586dd0bb9005e00f85510ab615642a5855502ee009c1c78017004a17ec2ee402590921ad44134017804e315400b802500d6067c58884670155007e01380170aaa15642ad80250aa2152c1fc81770a2a3c542d38c55189a007c278806b0155007e2a8855b0ab2152c2aa8177004e145478a8c4d002e007c62a807719260e3435a88410f7220743e4885508a60e540338c8f16961f641b8832300fd13c600b801f00ee0e3441b882f10461f0c3d7859d072a14b21f8c3f106ce107a274c35d1d6d0d7e7438e81058506460c7835f0321115e13a84570931137e28d8f08898b17fc3028d68895b32ac0f08b68893f11dc3c742bf857e345c68e86011a3d0afe15f86130c0e348a15fc2bf1a31126663c860f0c3635da22bc6090c4235d2213c60d0c3235da201cd111756123469043d787ae08941158be887af2ee41148bc287231c5c67a40c7818e115c3c188ae86ab14546c78e6f08ed0cc628d863e863f384c10242b78b422872147c13b144d0a260528f1a820f041c082800c83eb14a43ac8bf0825b184c68040a9884e13a2035c83d190201aa04fc6b311ed01ae035818d06aa0cc2035c301013e02a4035812d084e3d844e8412d80d63d840548e15013a0c14054812d1d7a01ac17481f5146627bc4638df51cfe040c37988d10dd21dac70d8459072107d604e83050152)) (q (ReplayFast.packedGroup 6 0x19141f2404b802a011403984b7095e36ec1f283df023202aa01dc679002b030c2c086bd002a017403580c3056a12ec01d8d9d002a0ac427d84f9053a1afc0008325155a29745558a3b0e8a0c3c47888d305d602541e0403b807608f406185810d4900ee06185810d4a00ec14e80008077030c00a805d00760ac40d98489035e1afc3be8a5d15622aac55c8a4b01f200d41c4830f01023d0c388800d009606fa04ac00b0dbd017611b8aae802b030c15a82b1076a06cc27d84f9091209d400a829d00020c943be83330e2e025402e83db0272298c56b8a5115ba2b6401a856709aa0ff474c87108273000413a871700d60ad4158807302720c3c5608ac7149a2b0c55f83fd01a20dbc44e4139800209d438b806b09f213ec1588325056a01cc09c836f159a2b3c5278ad307fa225209cc9610506224202ec27506661c5c035805d029a299c5308a5f061e04e20a6c1b30efa07140a68ac50c2a2b1a0a6c06b096e12e425d84af061e053452981391bd10536187806b1d721c4438d870b0362079c09c814d1515079e56882c7151d07160d9803b0912015c0dfc097005104e61b781ff12c1017656d861515b9005614e80c30b02005435e8a41056a2b2c0fe847d09763674035837311a90056000821b002a01ac27c84fb01860ac419282b5097636740d98489097208f441981390106017401485a1009606fc064821b00d62a2c55f81e7061e0a0443a41bf843628f45218a3f146e0c3c0f282c7062d04e625784b707ca000410d81b3002a025c2c3858a818706fc0618139070e03ac53d4139837e030c14e8001157a2b7c10d823d15de13e4277869100d62b8c1c48a6b006a010403984bb038a291411c82a91b3a2b540fe813906de235211cc00115be086c03584fb09f212241928ac9061e03e411c8a5500ba2a4c0f3831305030a144b04239835e020426a804d0d8d07160df80c315c60a740008abd15be086c11e8aef0ace29ac01a83b503661df452a84d50e221cdc1cb83fd15ca0f6c30a8aea837f0a74000804100e60ed427d84b709de12bc6dd823707ca0f7c11c80ab02e21dcc0a3801d0446125a061c29d076a030c2838ab1064201ac52e8aaf09f2120c277823d0d222ae43428a0b0d6a1442061c29d000201cc0d984f909de030c56b821b00d608f43488ae10d0a06fc1798e9705020a0c4b840c3838a2054061838701d629ca1c3c1b3091212dc25783e107be193c04a40c38906228414e80c306430ccc38c40c3890601ac06141c5853a00040208073036613e4277821b00d608f40df8691038a123434282f306421df452384d50e2a1b2c22b83fd0c2a29941ed8a668643122451a8281019a291c02e8a5903ce3a5c4b8428186260a0445342f3891212dc257809507c203ac397429d80e606cc27d8489096e13bc2578f2302e21614209409580e202520dfc06b0906030c41988a081870a0c142896a80e71fdc322841f082a01041c387f708da11bc1da81b309f613e42418489096e12ec27784af07ca0fcc38c808702e200a403986bd0a8e16042f78f1f018606a41d7832105520a740df84a3102a2abc5658adb05e607fc4be41bf95722b4c0df8ae703fe17d2251c48304523da42838a5d15622ab4179851087e713ec27786bf0f3600741f98497044609cc000449795c22bbc0df8a690d0214421c3c2b30fee0ae420f846d08de13e427784970d2205ac25184eb070e0502275c4eb0f35128e3fb841f08da000400e822314f1125e20a841f89ee13bc199841e88571a84539435b84b21da20e5c1cb00d50a86372861d0fb9004e00982a0841f2c4c10f8b328027083c009800386ee000a009c01302d60e14625835a8027004c625888502b60a8429186211d95050e4c1832d12c9004e199806b0856066c009820f06f205b424b84a30a560c04475814289473824346866d0602050a24bc42b02ce05b4035821906ce16a2215c06b06470ccc337420f80d610ac2f685230646128c107868d0ab215f42918e09069a0c7a215c323070605ac19982c2868b197c674432380d615e415085230d0e0c8c1c38887070237940b38c4b0d863d241e183450dd6010410c8502868b0f0c215872d003a0d9c000821b15690c8e150857900d61b0c191837b13290c8e1508523068a05c427f84fb0706312c2bc806b0d861a1c146874f049e0104191842b0e5a1caa1a2c2a10706312c2bc806b0d861a1c291803f02d20ae424b87410b760d9c2d286ed096e0074000821f0e860394076834507c208bc54247438dd61cb42158a848e8316a403542a18bda01aa0ecc2a103b11cf65b48b4f04462cca07fc0ff054d1cbe53a8a57091a29ea396c43d06aa364c063472b97ae300c10f8bc08e43195c281458b897612dc244858a80c312c425a8060892312444444437886e1c84111822b18651c86671821f18e91c76582822316291a8610f8a6c8cf315f402281ca8a7314e429b84b31d7d073e2d681cf1621196e400806a84231a8c35084b3042103ee07d8172878717b42dd83c30b5315e47a4451d8a3a2182177c7410cb60bba29dc5150dda1e3a293cf571a6a197469c44eb84860e0a009c02100261ef2248c4910446087c6354491985e08ac66c448589221d342d44401801e395a15bc2b70a7505162758144836b00dc797405d836a0172144c1b70511037e02080de875f) (q (ReplayFast.packedGroup 6 0x380c2ed43138b7a176c06f807101da0c8a06fc0710bb2004c2ed85bd0a4603ac0b3836701be1e6c10c40df896e16dc06f80090bc501c62dd85b905fe01c20bbc16902d605da17fc5230a6e059c29d406181ba0394030407185fe16e42dd85d900260f742db8e8f0bb616f42ab85470d7a0c4c2bb80711b6e3a82189c3550f361b9217fc3330bb2155c2db85b90b76176c2de83dd018e04343f3872a818f02dc04d80c6816f08bc05b80c685f703ac1eb420788f62dfa0cac1a1032a198c11184c6834726043568c81130905960d18165040e0c54584420783f6081a025c0390106012a17cc0e50f350b4e20482d285eb2eb45d3822b173102e6208804301710bc62bc82f085e7019c14842f18b7a17a2175cf5f12450b9e31d872085c72bb45748ab70bfa2aea170c22b18750b7e2a386bc858f32dc1118cfe856f08a41118b9e855f0adc15742c584362cd215ccba504362eb2096c2b90c3604b215ccd530c2a33fa157ccd3055e349215bccd30452086c67542af844632f214ecb85170212345b9428b910a0c6c6da408f8a0213ec27a8319011d00960128170844f139c285822b044e341a0d1c16503f2068a13cc28b033609e414e86b30be90a76145819f033609e413f887e851709d414582af053a059c11f82950cee0b9408e816d1c66028413e844c855f067436a429d84ea0a2c11f816d052a059c1ae84171ba90a56043863b0cae1f9a145c4630a0909c62ff860518ed09a6029805704d21bdc1384135826a0b9a141c1b3036e08fa0e5cf270a0507160e581c4823b16c408e8229044a31d2140c45108c227ca131c5b70aa9098606083b3005108e610a828a842303041b241ff80821baa0fec6710cad07be0b683671b6a20320f6c8bf0e3a08ac10f8b3483cf27c422289f2818b28bc062894283cb05b434441d783de305a0e7c1cf190a078459941cf83f6078c58c41cb839632940f08b58839707ec2d341c598d2307c0f78b0c8377148c61c8602834707b41018b02805700ac0d180ab08e21e6a0d1c02b0a2602ac29b80e90f3500ae0dd8d7f09661384271802b034609d4055844b162225d40ce8c4f04a217ec17882fb1aaa351c382836b038900ae0dd87991afe138474684e3096612c40d180ab0d461e5c4b9869d048613cc27e8537086603a417d863f0896092421b802b05e236ec6aa8c9d1a9a0fa46a941a38bda068c335878f0d8626ca0e2c705071e1ca41c6832906e906ee05580ed0f35068e2f681938af237ca055c1930156192c1bb837d0422068c07681ce8347064c325837d06ee14e2055c64b032602ac0d181b100d60df41398800834701040e540ab837611c428981b10f16064c03581c506ee0df413985351c3212bc25984b50b1e20044c7875100fa01ac15a81a305520b2405541c58a8e144c0d8806b033e38642f78f6e8377144c0d8819300d6363429b84af09660df41bc8ddd0d3e140405e85830ca208fa0d8c19f035b004c28984150a6d068e14a82b70e790686293819504460d142634195832a351432e8d42832b198c32f8d7883270d4c0a6c19f070504e613089c0821715ac30f8426815702ac2f540e799fa2cdc68081ad190d030e2e185b7047d02ae3b783f5032901ce195837480bb1abc220405190d20144353886a80a321a464086b510c9012e0298028803f0144055804b00ba38ac00f404b80a2012c3dd86a90f6d012e03987a500a2012c3d084d309020e2c06187ad1d4e1e9c17c87b680e7014403980ab81561eb202ec05d0f75012e02587ad01870144055c6b70f6d012e3d187b700a21e7c1a8862f009501463db80510d6a1eb2028c0510f4a01ce02e8e2b0f75017635387b680a31ecc1c484810716145c0cf87b71ec222842658193129e1e8c3d083a1162214a40d187b1087a1cfc16f404b8d521eea022c389006a03bc1cd87328013002400ac63d0906005201dc9c505ea23fa00ac7f71d0d002e24183a8801313ec27c801505660ae4157803b00d6012c0288045018600245578aab1ed208c40008325061e27844b3833705d6002c3914009802a0acc15c82af0076014402280c30b96042c0d984fb090e13bc02e807303fe07f40f281a105fe164429680090156061c3b3400980122912055cb4304c60b82039c051007601ac00a82af057213ec27c848300e608c40008325187e258456f830f159101ce00a82b305720abc01d8051008a039c061405d80e6005415982b9055e00ec0288045018601ac118800100ba039c4b8405d80d607fc0fe80e713fe01740558ac1158a28f41fe83db1585017656b805d14820ff41ed8ad881cf0dbc0b58a7281872b2c56a8abf0d0a02ac118800081570c3c04ac3371e9e1c8a028c03b002a0ae427c84ef047a1a42022c015055e0acc25c84bb008a0b84171805104aa0002028c01505660abc02282c5009600ec15c809500a208f45694095957a2abc555830f00162642028c015055e011401d8051047a2b7202ecadf0906017456d4051858a014411e8ac680bb07fc61f405186de0c3c0058b24808b012c01d806b002a0abc15c82b309f613e4241804500020c9411e8add15de2ae45698ac706de0c3c31b4045809600ec085806b002a0abc159804503762b7455c8ad3158e0dbc02e805115210176243848903ad012e11b803b80e612dc257803b00961c64791838701ce) (ReplayFast.packedGroup 6 0x9fc745402581e208fa002c005066601ac012805b00f6027c1bc866e813f0014012805b00f60c1404f830100d6004c050840f0432000c290838502ce05ac3f382c10c620a9c00d86c90dce051472b8cac813f01ac0098219000614842bc866f02ce1ac203dc025102d016e4428004804b0014442807b1ec60014009805b0a4201ac1bb84e505921524155802480f70df41bd80050026016c035816b1d3e0b0c2bc867f0b550016054897501a20464002811100d600740c6819b032e01ec19686a9013e24bc44b81a30276019420081ec80f700740c6819b032e09d403586b3034601ec303411181a2001408c8975015200746dd818d0336065c1be827500d61afc0ca81a30c0e01ec196877080f7231c4a4806502220a3a002c11900d6046c7b182a9056a0acc31e801d000a1d546058c1500f62fca08dc65b023309cc0684107820e001c5d0821d174d045e08b82c5167d045e11182291655041e15b82b881a3205c068819b00d63dbc068819b00d6041c1eb40d192ea02a403580d1047e0ad411f82af003a398c3e982b30c8a18f434085dd04ee168c32e8611089e28c2088c73108b102a603580a912ea28cc30085d1000d02a605480d10222007403585e50c8a050c2cf85dc82230344054806b0bca36ec35f811105520df41bb82c909c9044629381a10b3e050a083c2df0bdd034603585ef0b86171431140a98152034403580f18bde030c6db810a81a309cc054c06b003a1a9c4ba84e510b6050c1a981810922045c4a3834309e202a417e8301044101de03b8223043633e2067c4b9019d01de6588229198d016e2f280038a3e3bbc001807702d60aec1618167014e026404787f70bb2103c3438db507ba08640ee837b00b501de03b808f000607741c180a70fee147c1a684a5063e05a434380d11b69000e07887f7000608fc10c866b1b6903c63fb81670cde000e001808e81c3354c670821f18e5023e050808f0fee103c335879b062d03462158000816b05cc20a840f02ed023e28f8eee8117022c66f821f18e1022e1158223186101e620a840f05fd01de40087f680b718b41538647055a0762025c4510fe100f6047828a806710fc1f583ab08fe14341ca82ee804f19346fb8c98803f044471e4007868a001c00e85171dde02ac43d801d0a2e3bbc003834500b9001e00e803d003e340c0198b8b180e059c013852f019a2d4401c8c4d000e357c1a28add009601dc23b80550d2a0b92025c0331716009c00f8d03019a2d441ed8878807b145c00f8d0300662e2c6038027019a2d446268f1501e100ce019818f180d00ce01380071abe10bc1a28add01060b4c603852f0fce1a5402d4027803e340c6aa80d101a62e2c5a8801d189a036a00fc36f00662d440038d5f048e33440138ca1068a007c63081e10f36094c37f8b8a8067301c0138ca1068a1e6c00e80071abe091c6688345046e00cc01e81c902da388a01ec0071abe00f41298b8a807b318469b81df0dfd00ce11b8c61000e357c1238cd1068a094c5c5803300fa046c6a8810708b900ce1ed83d31ab214fc6a84027800e09346af4007800e0be200fc79b046d001e0038345046e0dbc3cd400798c2007c0038033004e2d440298add0f7e35640f181f900f23282013c1f303c2009a019cadd068a007c0038033047e020c603803d16a20a0c025808b00a6096c6a580b5194216246818c610fee0bdc6a881c10df61e244ad8d37028e03841ed87ec811700e40b5833502ce0a540f2831b02ba38f4255846501c100f605a8ca1003e00cc681800718c20d140178f3d01161c2401e86fd06e5033e3f3831b052902d600f803304ae08fa045c0331a06001c6308f3d1b7a0af2019cc6100662d440178007003e0d141258ca1100a1c2437e82bd06e600f620880430dd500ce00f8053000e00cc3df8d58806717cc2674007803e02d45a880070ff2036a003c01f18c234dc00381f103be009e681824b1941001e00f80b516a234dc0298c61068a2b7408c8bb30066001c0458303037a15b406781c31ac2157c2b78d5107aa14f401e8e6b092a124c01381290b1a052c0b3842c837b007c12b8ca118c21bec3c481d10ff9001e6308119176600cc05a8b51047e0dac1a280070df61e6c06740078e1a1e2400f834519a208fc1b5824b19421e6c0034119803e02d45a8811901b5033e0de8c60816b02d40678d03003e31841258ca1070e0914668438783c200bc2da86fb037902d606780b51a050dce2b18d50803f007c17cc60d1a050af622381c11ab213646a8407980f234da067c60f1aa9007e5c58c61068a2b7400f8b510072033c1168cd10e0e1c446d8870b0c16355415e8ca10f8a1dd403c8d5907a634dc2b28d5103f200dc6bd42bd91c2041e0f182bd1ab1033e00f8b5106d60be200fc063171631845a8801f019e355405a822d19a21c1c3888db1088e356426c81b51aa102d61b783450f35007e5c58c61068a00746268051005600741a2801f009a06ac11687f719a2020405a87070842108c3888d551b6211dc22384e10b5a35640b584d91766326408388a086df00740cf8c0686d70d1440c801c86a312340224345980e0c960ce801c864719dc28a8df11dde15e428440e180a603847b6432181be3d2218cc487043206dc2de852c862f086418ac7e70cdd037e2ed85d900260c4c3cd85bd01be)))) (q (q (ReplayFast.packedGroup 6 0x381467685730c5a0a244028d04820b082c643804f05b6001c61e8569005e00b40c2823f017233f404383b504d61ef401f8ba7038610141cc8227093607dc37d870307221e2436686d3055a01bc6768105004a0c2414d854103a5070e0038c3d0ad200bc39d8703038509ae01680d388da0072016c185000a0db4135828d02d6001c153820b047e034c12f8ba7187a341412b802d0ad20b6c6438c2910090a9e322863d01450a3657e80d317c109ae0c2800506da001c67f811d043a333412f8d570bfa19146a9421580b609fc2308cfe830b06144da801c840334ac00e41f9966e08745964185803a07e4239805b014203ac0c282fa83f3191417d41f39c963a1a0f8c84b0039037604380dd05cd07a678a805a830b2d9457e8c05077630020c1c575166d05fe2708d7e82b320cc1898f4880e315ec20d8833031201c47a440dd82b2056c16f8214817733f42878d1281470f8c0f4805a812729c4539822914f1004e049809b017606dc0d988330cde05546d081b70366028404d883302fe039407680dd014612d425f818307ce094432a8439002501760cc832d02ed014676285ae800b0a340c2800500a21ad4135405180a2098a002c05d0009079e1d6805a82bf138402d4051867606141b0835d040237cc31a88ad0cd6313402881e703f207cc2ae812f093a1a740f888a1096612f45f886f10de636643b186e902be123c6948d4900b60e4c32942018d6a06161558361054e1ed4100826303090aae1008185111e0aac15387b50ab50aae1538c4d00a2080417687b504fa0aac44b832906ea21bc07dc36301f50aae15387b504021abc19188c6854f230c35c820084c71e2c6f985791c3a098c4ca429781ca08fa002c00510f50a060028280851f001416c4139800a04e2146c005074d0a2e0028356819300140644287800a0a5a119c005046509de002875c84e70014414426b800a1eaa12dc0050fa1091600287e4845f001441a422b800a1e6a0d4c0050351088600287c0843300144e24217800a2022101c0051049080600288a483f3001444641f3800a22420f8c0051139079e002886c83cb001450241e3800a28020efc00512d1077600289da83b300144e041d1800a27720e5c00514110726002882c837f001450341bd800a282a0d8c005142106b600289fe8347001448d41a1800a25ba0cfc00512e1066e00288fc8333001447f4197800a23520cac00513bd063600289ba830300144ec4177800a23c20aec005101d053600289388297001449b4145800a24b20a1c0051275050600288c8827700141834129800a270a08cc00513c102fe324868a816700141938a10811b0f8c02d405f800a0a1a02dc05f013e05cc0c7803f017e017c04f88ad00b6210c355883e80bf016c2d9805b00be027c35a86af116220fc50e819d0251017e02d805f013e313435a890280bf027c090805b050a0234059805f13c6271c41f82ed00e6185c50e83290ab502ce02d86b505ba02cc1918a1c81671abc02d408d80b61abc6ca805b0d6a287202fc6b500b7027c002808d1266313447d805b13e2017c08c813b1136079c09083eb016605044fb866b1cce12cc24f4141800a1a9c4fa413b800a27d4410819d0d4e27dc094c6090255017e002805b011a24cc4fa8c55113609ac35389f712ea37cc2bc88211c6217ec0b089d70f2e165419d8153097a09fc1e181990875016e02f8005011a24cc425889b0a2e208408c828102523bbc2ef85d90aaa1e5c2f9805a8253001445589f480b7016c3fb40b5865a001a046c00513ea145c35389f71dde19ac05a808c823702940df41199432001435a89f28077001401d411182461d1a07fc15b01fd04362f7823e817702ec2cb40f1800a255c35a895c81a32e9c70280f9109901b611f8b37009a02b4036847502d62e9c702862710b9033e15a825905660aa46838cb319da2e9c07c8350818b048470d409f800a027c0a0808f825e00140d981b7011d027e06280cf0d6a027c335852312ea1a342bc80f10c820342078c0c5019e1ad404f801d042e0ca44f540d190ae1b742ca40cf8d72031604f85230cd625d434685790642001404f85230cd61a344ba80c508aa15742ca40c5813e031400285230cd61a34418855c818b001404f85230cd61a344ba857910621a7406f85548157043434e83670aa902a612e823e813f00140a0406b89e62c9a002c005051a0efc0024013845e10da002c0f1000a02a4055837906fa034404f806b010e05ac0098543003a06340b38c3902da09e43e9841705ea39a433b8cc1039612cc2ea8c9918820ab41138681091a0312009c0d1015605ac07880a9013e004c207800506f201ac4a682f10582033c73440f1833e02ae06880ab000a0d1c1c282471d65034606880f1035a0344009852101e202a4002815b133619dc78040f1813e0344054837d0026103c0358219033e1f9c33b800481a302a404f806b0b8e08fa054c0a9000a03441a588ea81a3034405480051b7e26ba068c0a9000a090c4d740a9833e02a404f865b1bca090c0a640a9836203440024077840201dc2ee8203022d027e04f819f000a02a4068c34b1b2223ac12383808153001404f837905523ada04fc06b0d7a151c04f8f230bde146429083830566266a04fc09f1ec60ddc154831d0156001204fcf7300d501ee377885280b7) (q (ReplayFast.packedGroup 6 0x77434d8eec8317167428b815d0d4e04646f9808f00e218d40c085fb0bf207740c5829f03a105d61f78174830f057c0c3418b8c6600ba0bbc00902ee1ad447b41898fee0e920c3c0610a6506160af89008307013429b417f80aa01d20bac1e7086905be1ae815b189e105c25c8dd482db057c026853082d319a413240cb81963dd20b1c0cb100501d6065807482b3032c3de40f5819603d209bc0cb0351001623580048143028400240ed81da0012098c19d0009004e009800480671324019412f82ce07ba016c02d0345007e0ab801e807b00f411a412d803209a202ec00300b9045e08b800e822b000c2ca4031808600c2089c0030931043600185d6820f000c2a54105800617b207fc00309bd011e001804681fb000c2f040ef876a0e8a074c3b50b5d016e1ef805a81cf0f4402d40e587a6016a071c3cb00b503861e3805a81a70e7c02d40d18792016a063c3db00b502de1e7805a8117137402d40818762016a03cc6711bfa0c8a03bc0030ab501c600185951ddd01b63888db10369018602d847300090136236805a805f000c1984023825a001a010c5dd000e340410e8cce802309fc5944009989a027a000c64f096e0024000877d086a016c008827b04360a0456c401189f613e45588ab5076e0fda001c02300220344001868f047e021c0fe4003813e008c06880210cc2000c0c9802e8043027c06886710d1a15e40104023836625d42be812f005d008603c802e803b0f8c02d80210046007459d4023876e0ef459c402187c6016c68b8b3d07723442008c011010e008401184150375008e0108011010e07f40dd840f05fe027a010c011010e06ec0088c97079a2212008c011009a08ac07280a10042037c362815900e215f4036402184560284072804d002210dc0108061004501b600780e107c6016c598821f05d50186071805b16ca0204007403188222bfa011cce11ae2088c6a940219b7610da008c22b01a610f407380110caa00842de80e90046091c0fe82390482090c467877b01fa15dc06380611c490086010801101a6016c01885710af60394007806d00ee0ee4637821f19b901de107800e80db10c4007403180620042010cf710023039c069805b002201b45b2864501ca0082036c05b052e003c0f683b9077a147431c808a8043003c036873d00ee0ee41118cdc8023091c07380d3037606dc21e8011004202dc0ce802281d70ca400740e79096027a071cdbb03e60f8a069c09f087a23a2068c515013d033e1638cee818711a402d407d830e01f205cc2450fc20cac3fa40138316004a042c8330009020e12c886680fb01f42ab854f0aa608fc0ba80df0a8e020c0b4816f010a02e4041816b02de155c2a78553047e01f40ba883302d2029404b85b90b76030c130835508f229da05cc23f0b7616e4041816f02d21bb40b585348107020c051c517013d020e2ab823f0b72030c2a3808302ce02aa042c4890915020e2a9808502e203fc04f8c4d010a020a03ec23f0b7216ec2a7854700f9026e5c38550810b154c2a785470aae0e7203ec3190629006e04f83d700fa006c007823f0a860a540b38c4d1aca13a413c82ad01920b84203407d847e150c14a816b189a0b0c14382c08037006c11f8335189a1d4403e401b804a0a0c00d8577026208fc043811502260a8c041c13b0575006e04d80a10a8608fc00d83d701c60a54075800f0416047410980a3010a016c74683b9188208a40414085847e021c1418b6707ce12cc04240a38a8608fc1eb829502da084c075816b01c6026c0508283189e12cc260862902c604dc787852c810b313c08640839882089463840819662088c03dc5251ad901de5b483b91add01b61de83b716be088c5974051867a0d0c0d1402d92420cac48c401d9a1e0eec68b400f805a01b4007822b001e03a4028801c80df05fc02d406d801e028c026c0ed045501162b78c28807f1d4403d8776805b003c1158043005a08040f883a2805b003c07683250be20072007c00f005a15ec20d802e805b0074007802d006215e46f98188806302840ac8188805b00b4002801d0a2e14c42708214805b0014007802d006209fc0c18cfd001e00c46808c3d166e172420a85ed01be3d242bc8d07008a1ef401f82d5174d011600784150bda037c7a485791a0e19f40188d01000a020c23a816b0cba14445d34031882a15c4017cf4901be17b2016c00f082a01043de857d000a09fc5578084801f0614016802f0c8a039c082818300b600c400780d31e4500c6073802f0c8a04140c1805b005a061406981fe801f039c082802f0c8a060c02d802d01a6039c659820701022cdc0268185000a11d40d7810519fa00bc05c86451a02003c0b5810701a200c403b86bd019e151413781da8063039c59b804d1966041467e8031005e19140c18d0100da01bc02287cf01f20aa467640d1966e33f401883891a021b3c36886bb0e6a034407741058c7a00ba05cc0b9005e039c082863d1a02321c00381f907d233f2082c645005d039e0c2827f000902e6017802d030a001405c8f2307f2191413f80e6805f0614002827f047e150c0c28005005e096412b825508ea364414a402f805a061411f80b9020a016c0c1820b190e0b6c0028007005e05ac23a825f0fb500be002805b00ce2e9c61e802f047e001c24d86fb0e021e24371810f1d12) (ReplayFast.packedGroup 6 0x1dc00e402180620082020c51702620214048827d0a6e001407680931ede016c5f140318d5e017a011c1310a2e02140b8809100c2013200dc579008a120c02b4019803604c40208173189a026400c8075026209fc04880110082026404380cf0e320224626811700620244001806101d6050c0cc801d01aa019c06181be8037145c29a817100d612bc0268157003602440538f6e8037145c29a815f162201046268085047a1a3c07a809b0366008c00d80c108e9008e07486928043027c01086b50045008635a802100ed000600080a8813700040b140998002056202fc00100bd025e0008c2c81230004082408f800207aa03ec00100f901e6000827680df0004389405b800201e202cc001038d015e000848a80ab000479c405380023bca022c0011d35010e0008efc807b000477c40298002179a011c001144d00860008846803f0004101401d800206b2008c09f08c210f4037400f8002154c3188c2c80031fdc0ca80b5001e028413f8001003a118400886111a3100760078001003a007c31e811c803f02d4000801f003a184c31e851a803f007c00780b500020afc0438097003a010c050804d04be05d412e8259081a1064141802304fe023c68c8ab9191a343404c850308a233cc34a82cb026a273419781d8803f003c05a8001014209fc00f401d801e02d400080a104fe007400fc0210c3a033a00ec001001e028413f80b5003a00e405e82bf0506021c04b825d003e0244014401f801e02d400e805900b50006050827f016a003c20d801d003e016402d800f014209fc05a841b003a007c02b80530002023c22484610022310c6878b83034e322401b80450ff5007e00780a104fe02d420d801d0072000404380ff0052122402a80cb007a007a02dc18b00b5015620d80b5001e0634244800100aa013420e803d020205ac0c14001801e02d4150800f014209fc05a841b003a00e4207841d01fe0434089800101360fc205ac09f0a4203a40b6403180620462054c1330231029e18480dc813b064408c40999cbe046204bc3090ded024633a81188117105c08c40838612081203ecdd5023101e6048811880d301e408c405d9cd2046202ac309110901360ad811880930d7408c400f801e1fda012c0250d5e1ad44c24025833e1a9c0d0401b80ce01a40cb400f813e006c0ca80a1014e013420a809908ce09fc626828301f6003c0658049004a04b432781768093313406580250c9e012402a852f034a1bdc7b740498e321bdc171401b8142006c04f804d189a03d200dc415032a006c02e8845082a06540858049014e02640ca84150506102412f82590b1600c2024c4150822065408b8021009202ec1dd819c80bb211404f8411032a0284026827f01e5003e0078003023203ac196814300ba0bcc0df40618ba202d2024c27f014100c633b87e6805b1fdc04f8043001600c41d280ef0afe00b42f84031813e057c0058d7e805b05ac6e3401784a202a2005c00b0012012404f806101ce039400a8017005a00c4028824904820f6403e80830c222dbc0fd8c7a810735dc6b58b6b19ce1a0c1b4830d00ca066461c811880fb18142ff84c519ca0c34039c09d023101463f186050bfe12b41384031805a0934128824702ca07540e2808b061a0a2c08c402d82160d6c11f40178106002c0048049013e030c02680e701c202dc00a8517120214d4016807d0506042c11f880d041a097434a81190986005c07880510276068a016c049013e002c073809707b209d405b85170a6a2404004806101860134116816b006202e408c80bf0f1600b40a9835f01a620ac0b080c90676012c46b81df00e625ea05fc009105604ea05cc049013e145c026816e8063153474f8031017e0a2c05c409784ea012405b809f12020184061843d0be6094404b87cd1d161faa04bc04901c202dc04f85170a6a01340618083002a07ac34a84c30012005c04e81610ce604ec2bf82048107012424484bb0016039c07080e5002a025c141810b047e020c08d4097890612e425d804901c2039405b834f0086025c018854d0b16093c12984d08017012404f804d0016145c06180b707521e541d4816b02ce04bc5a086870e2504ce0ad8dd48117073c58281d718690126024809e805f00bc2fb80708103010c0c440498822010c1d280ef0afe362a01fc0c3013d005604f8c4d007e3a1c2c18049074a022c00a8349010204cc2b085350b82190c0d9823d046e059c08585bf0bf214b2099c0810b0601241a4803f1d0e0e940458530810300fc743858300920e9404585c10c860d240d48015036604dc0aa870f047a08dc08d8097026602042cc81b71b56042a0dbc5bf0b2614b20bbc69b021504de01f8e870b0601241d2808b0b820ac409b8da5047a08c411b811902ee061c26c87f3036e099c08541b797be1ce4066847516ea0c3c5bb41a9807e3a1c2c18049074a027c0308798807f00fc04f419791ba0cac0cb41a381920a620cec04d013d0656015809e832700ec059418d896a12fc02d418b82be027a0c1c183013d061e588809e8303378404f417785920c7408c415d8262027a0a2c5170262061a08cc1190d6a046404f881b0d5e01dc4f74119832a05146ca86a7023105160c68177024606540ae809f0a2e062c0af86a70a6a05b44808531023204c40c08145087a030c131866b00e2))) (q (ReplayFast.packedGroup 6 0xb6142800080570ca4000402984fa0002013c33f0001008e1b4800080430dc400040178ba6007200ac00b1455004e0058916801f002c4a44005807e001404f800f0026061c00687d70f1e37cc3c5891d0c8217dc08340138896027a007c09f0896002c002800d12910016002815d030d003635a8000800b061c0b58013000a00340ca8236801b000400e800b08b60a1467f8ab31a322ea42e980151a1e0e241fd83ff006a08c465b8095003a00040d785d30a52054c188800f0d8202c405786f11636378c38881250019004e1998004801f0004294815302f20c4478b4005801e06540168004801f0074002845b001e00b2002c00b0002007422d8187050a14a40028cff1a1e310c00783890ade06ac01b8013002e32dc0b58ba9036a1bec38087030e1a1b8c393873b066e0cfc0a983111e3202bc0be8209024a0fb46f186f10dea379c36d83990616043a00bc01d08b6003c11a4013803a002c000845b050a00146878c43006e06ac1c4800f19fe061c68c8283014a05ac5d48f450df61c043938337067e054c6848f19002e05f407b8210800b0654009823b0009006e28b81e8800b007422d8195000a353462e8b89000e02bc2e6822d199a01b41044005803a116c0c38195000a31b45c78d6d015e00742e6816b045a2ed466d82cf0ec900160ca800500160cdc39287231b621c340da801a800b000400e845b050a0cfc0a98f1900420074000845b18ea00dc0d58389032a06d437d817d024a378c37a87810db61c3414280d9045a018c01180050e0e1892010c001067e0084121801d00020ffc1fd80af02a60cfc22d8187032a14a40b5802316360c443888db10dc206d45418b9b09da07d401a86f9021204946f14023803a000422d818702d60654052833f00420e246198ba3035600dc0da86fb02fa03dc07c8cbf0372005c1b24021803a116c0ca8b8d18ce359c05781b50df61c341168b1b19a9004e000801d08b602b41428013067e26c2009c01d0002116c12780211a9a31746a3834100262d341258c9d03c2013c60781c08027000400e845b030e093c0098d328043002c00e800108b6093c19b87250e4636c4386801b036a0da46b1401b803a116c33d822d0cb230ca009c14701b5003e048811c80171abc00040058b3601ec04640018002022c0028975000a000404f800f003a002c22985cb000a027c6f98635081619ac00180fd0102148c000816b02ce31440e485fb0155003e2fd812a80170014291800103d2027a002c001013e145c0f480130012002c00786a703260864722828f013e00140a48130800b0074007800b0002027c353828f1c8a064c5888795000a06f41ca83c4801f003c009c45f0001003e000809f0a2e07a4626819b001604a4093822f002617ec04580711cfe1bcc374814f0206003a009c1310041003e0d8802309ae0a940d0400b813e145c000800b09b624040a6825b0d4e050c3358047005d002e00e80010a2e07a4007814d039605cc4568103001606c2007c51703d21a9c007801b00ce004c0a588ad0379006e6268141115a0662009c01d0b3a114c6ef8425020618d40b98df30285003e0098131000a363c0a1400b8b9e1212000c02b003a0004014809f008a009c0078517189a1a9c1478535024204c400581bd08fe143400d815102a600cc03e401b803a0fac22184290ea617cc333400b803a145c2988535026203540058cfa8003003c04f804d008a31340a681b103ca066c00080230036047c0e54001803a145c0b48001006712e402e400f809a011404f8c4d001e136c0af8029029a06c40f2819b0396035c00d4029809a0114014801d013e0114013815f09b63134353828f037a04841bf85ff0065009e35381be801f0074013800f015a0cec04f80450a2e3134147802b0a6a14c40908131087a05ec37986f506c201243b186e90e3e1d5c01c8e6502d23b3425084a70362086401d8605027a199416881030c6a0a4c1194039808a00e2013c09f008a145c62684b909f20a3c29a8531026210f40158027007306fc35381e480570134022814d00531a9c0a14027803a0fac0908ee880370074011814502060d62007c049013e060401e816b02ce04c40228517189a14c404d801b001e00ac01480e70ae631440138eb50c56025a015c531013600e40728c511d6a025c34b817e801f01140268181013e04c4021801b0a2e14c404d8c4d051e00f40b581671b8e018401580e3018e003c085402b9b8e14c401480590055010e00e845b0c32173c03c85ff1d1606fa01ec699011d00ae298809b00520344007844f0c1a2dbc0668b92801f00ac11b82c105ae003c09d80828053042c015823704920144012401b813e3134022828f030205ac0b381310676013428b809100a60d9c014857b007a010c11a801b00de04bc02a82c10d320a4c03084cd00ae017c1b0826d010604e40e682e9024604fc1664061803a052c0de816903c5017e02b80cd080618146938baf091a345202bc29d0c1a187c5c8404d813e063c00985170a6e026c0c24045813e22b4001809f008a375c6c7815f01360212022c01d013e37cc31a80691b2a3134098845b008a0fac03b825b0442085c117815302422bd421487910c0a34a2022c09f04e601da018c01d07d6116c0a9842909523a52010c005030d007e456809e803b027c010801f0062) (q (ReplayFast.packedGroup 3 0x27c0008003189a00343c587c701fa037c08a8555000a021400085f30cd600c42fd8908800b01a4000400380060006008800b0122005c003802b0052027c0028023004202740078001018a1b6400e400b813e31340028085005a00340088067005e03ec039800f00660a4437980150dd2117c00580c4800b004400280248023027c626800d0025001604f8145003200b4008806501b21b5c4688005001e00cc039400f801a003a00cc185013d001604f8005032a145c0488017000e00ac0148be9157205ac01180190672016c11f40018082000201ac1110001002e00580b2803b0c2c00e403380fe0002017c00b10bd) (ReplayFast.packedGroup 2 0x1c04f8001000600343eb80768007000c039809f000200140a2801b001a002442780768013054c013802d009500160018009010a0014051800100661bcc3748121001a035c0a78e1b006a040c1748e9f00e236542fd89ca8013000c0394005800e0024002800d1195001e00f8000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20907 : (runProg 6 (evenMask 217) (s20907,get4 s20907 0) p20907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h84 h87 h90 h94 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4358 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,Z5768,Z1008,Z1008⟩,⟨Z1964,(R (R Z7363 u16 16) u94 94),Z1964,Z1964⟩,(R u56 Z2843 56)⟩,⟨⟨(R u1 Z206 1),(R (R Z4796 u84 84) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1219 56),(R Z6314 u94 94),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7493,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u64 Z3171 64)⟩,⟨⟨Z455,Z5023,Z455,Z455⟩,⟨(R u90 Z1440 90),(R Z6774 u16 16),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2327 109),(R Z7655 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3493⟩,⟨⟨(R Z773 u111 111),(R (R Z5409 u84 84) u124 124),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R Z1673 u94 94) u128 128),Z7111,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,(R u113 Z2557 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4554,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R Z5820 u124 124),Z1102,Z1102⟩,⟨Z1996,Z7405,Z1996,Z1996⟩,(R u56 Z2859 56)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4862,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u90 Z1284 90),Z6426,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2212 43),(R Z7535 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R u43 Z519 43),(R Z5206 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1515 u94 94),(R Z6797 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7680,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3585⟩,⟨⟨Z820,(R Z5478 u124 124),Z820,Z820⟩,⟨Z1778,(R Z7218 u94 94),Z1778,Z1778⟩,(R u56 Z2647 56),Z3975⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4612 u124 124),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1175 87),(R Z5994 u94 94),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2051,Z7427,Z2051,Z2051⟩,(R u90 Z2979 90)⟩,⟨⟨(R u87 Z342 87),Z4892,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z6506,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2240 107),Z7583,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨Z599,(R Z5300 u124 124),Z599,Z599⟩,⟨Z1578,Z6833,Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z7749,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3653⟩,⟨⟨Z906,Z5665,Z906,Z906⟩,⟨Z1859,(R Z7301 u16 16),Z1859,Z1859⟩,(R u113 Z2719 113),Z4082⟩⟩,⟨⟨⟨Z139,(R Z4724 u124 124),Z139,Z139⟩,⟨(R u87 Z1191 87),Z6194,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2068 56),(R Z7457 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3067⟩,⟨⟨Z384,Z4960,Z384,Z384⟩,⟨Z1409,Z6638,Z1409,Z1409⟩,⟨(R u107 Z2273 107),Z7618,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3415⟩,⟨⟨(R u109 Z660 109),(R Z5363 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z6869,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u49 Z2524 49),(R Z7792 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719⟩,⟨⟨Z992,Z5715,Z992,Z992⟩,⟨Z1885,(R (R Z7334 u16 16) u94 94),Z1885,Z1885⟩,Z2778,(R Z4270 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4474,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1065 u23 23),(R Z5776 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u70 Z1973 70),(R Z7378 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u56 Z2847 56)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4810 u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1229 87),Z6350,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7506,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3201⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5039 u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,Z6783,Z1466,Z1466⟩,⟨(R u45 Z2331 45),Z7661,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3500⟩,⟨⟨(R u78 Z804 78),Z5452,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7139 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2588 49),Z3845⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R Z5840 u124 124),Z1110,Z1110⟩,⟨Z2020,Z7412,Z2020,Z2020⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4868,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1335 90),Z6442,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2223 43),Z7552,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u107 Z542 107),Z5248,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1521,Z6803,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7689,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3609⟩,⟨⟨Z828,Z5486,Z828,Z828⟩,⟨Z1782,Z7232,Z1782,Z1782⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4640 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1179 87),Z6118,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u56 Z2055 56),Z7432,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u90 Z2991 90)⟩,⟨⟨Z348,Z4927,Z348,Z348⟩,⟨Z1365,Z6526,Z1365,Z1365⟩,⟨(R u43 Z2244 43),Z7595,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3326⟩,⟨⟨Z612,(R Z5310 u124 124),Z612,Z612⟩,⟨Z1601,Z6843,Z1601,Z1601⟩,⟨(R u113 Z2508 113),(R Z7771 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3671⟩,⟨⟨(R u90 Z927 90),Z5678,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1869,(R (R Z7311 u16 16) u94 94),Z1869,Z1869⟩,Z2731,(R Z4112 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4748 u124 124),Z160,Z160⟩,⟨(R u87 Z1195 87),Z6218,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2080,Z7463,Z2080,Z2080⟩,(R u45 Z3115 45)⟩,⟨⟨(R u70 Z393 70),Z4992,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1413,Z6678,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z7625,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3434⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5375 u84 84),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u64 Z1629 64),Z6874,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2529 49),Z7808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3756⟩,⟨⟨Z996,Z5736,Z996,Z996⟩,⟨Z1889,(R Z7339 u16 16),Z1889,Z1889⟩,(R Z2782 u120 120),(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4516,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1072 87),(R Z5786 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u70 Z1982 70),(R Z7390 u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨(R u65 Z239 65),Z4849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z6386,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2177,Z7516,Z2177,Z2177⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z486 78),Z5045,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1475,Z6787,Z1475,Z1475⟩,⟨(R u109 Z2356 109),Z7668,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3521⟩,⟨⟨Z810,Z5464,Z810,Z810⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7164,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2605 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1127 70),(R Z5860 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2038,Z7416,Z2038,Z2038⟩,(R u113 Z2937 113)⟩,⟨⟨Z305,(R Z4873 u124 124),Z305,Z305⟩,⟨(R u90 Z1342 90),Z6466,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2228 107),Z7568,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u107 Z554 107),Z5266,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6812,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7734 u94 94),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5496 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),(R Z7260 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4015⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4664 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1183 87),(R Z6134 u94 94),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u56 Z2059 56),Z7439,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z363,(R Z4940 u84 84),Z363,Z363⟩,⟨Z1383,Z6550,Z1383,Z1383⟩,⟨(R u43 Z2248 43),(R Z7601 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3352⟩,⟨⟨Z618,(R (R Z5324 u84 84) u124 124),Z618,Z618⟩,⟨(R u87 Z1606 87),(R Z6852 u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2513 113),(R Z7778 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩,⟨⟨(R Z958 u23 23),(R Z5699 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1875,(R (R Z7323 u16 16) u94 94),Z1875,Z1875⟩,(R u56 Z2749 56),Z4214⟩⟩,⟨⟨⟨Z174,Z4782,Z174,Z174⟩,⟨(R u87 Z1199 87),(R Z6246 u16 16),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2090,Z7470,Z2090,Z2090⟩,(R u109 Z3141 109)⟩,⟨⟨Z397,Z5002,Z397,Z397⟩,⟨Z1421,(R Z6732 u16 16),Z1421,Z1421⟩,⟨(R u109 Z2315 109),Z7638,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3462⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z5380 u84 84),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u64 Z1638 64),Z6879,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2549 113),Z7833,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3761⟩,⟨⟨Z1000,Z5753,Z1000,Z1000⟩,⟨(R u109 Z1924 109),(R Z7348 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2786 u120 120),(R (R Z4302 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z5799 u124 124),Z1096,Z1096⟩,⟨(R u70 Z1987 70),Z7399,(R u70 Z1987 70),(R u70 Z1987 70)⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4857,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1278 u26 26),Z6410,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2202,(R Z7531 u94 94),Z2202,Z2202⟩,(R u127 Z3252 127)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z5197 u84 84),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1509,Z6793,Z1509,Z1509⟩,⟨(R u109 Z2360 109),Z7674,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3553⟩,⟨⟨(R u78 Z816 78),Z5468,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1755,Z7190,Z1755,Z1755⟩,(R u113 Z2617 113),Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4582,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1134,Z5978,Z1134,Z1134⟩,⟨(R Z2047 u111 111),Z7423,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z2968 u26 26)⟩,⟨⟨Z333,Z4881,Z333,Z333⟩,⟨(R u90 Z1353 90),Z6478,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2233 107),Z7573,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z579,(R Z5274 u124 124),Z579,Z579⟩,⟨(R (R Z1545 u14 14) u26 26),Z6822,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7739 u94 94),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R Z7295 u16 16),Z1850,Z1850⟩,(R u113 Z2712 113),(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4700 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),Z6178,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2064,Z7449,Z2064,Z2064⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4946 u84 84),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1399,(R Z6578 u94 94),Z1399,Z1399⟩,⟨(R u43 Z2252 43),Z7608,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3394⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5357 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u127 Z1611 127),Z6858,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2518 113),(R Z7787 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩,⟨⟨Z982,Z5709,Z982,Z982⟩,⟨Z1881,(R Z7327 u16 16),Z1881,Z1881⟩,Z2768,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4791 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 Z1214 56),(R Z6278 u16 16),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2099 u120 120),Z7480,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u1 Z414 1),Z5010,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1431,(R Z6767 u16 16),Z1431,Z1431⟩,⟨(R u109 Z2323 109),Z7648,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩,⟨⟨(R Z748 u16 16),(R Z5388 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1657,(R (R Z7059 u16 16) u94 94),Z1657,Z1657⟩,⟨(R u113 Z2553 113),Z7844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3800⟩,⟨⟨Z1004,Z5761,Z1004,Z1004⟩,⟨Z1943,(R Z7357 u16 16),Z1943,Z1943⟩,(R u127 (R u87 Z2831 87) 127),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4360 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,Z5769,Z1009,Z1009⟩,⟨(R Z1966 u6 6),(R (R Z7364 u16 16) u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R u56 Z2844 56)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4797 u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u56 Z1220 56),Z6325,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7494,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3173 64)⟩,⟨⟨Z459,(R Z5026 u124 124),Z459,Z459⟩,⟨(R u90 Z1442 90),Z6779,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7656 u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3495⟩,⟨⟨(R Z774 u111 111),(R Z5410 u84 84),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1674 u94 94) u128 128),Z7112,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,(R u113 Z2558 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4556,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,(R Z5829 u124 124),Z1104,Z1104⟩,⟨Z2006,Z7406,Z2006,Z2006⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨(R u70 Z289 70),Z4863,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u90 Z1286 90),Z6430,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2214 43),(R Z7536 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u43 Z522 43),Z5212,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1516 u94 94),Z6798,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7682,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3598⟩,⟨⟨Z821,Z5479,Z821,Z821⟩,⟨Z1779,Z7221,Z1779,Z1779⟩,Z2648,Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4614,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1176 87),Z6014,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u56 Z2052 56),Z7428,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u87 Z343 87),(R Z4895 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z6510,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7588 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3322⟩,⟨⟨Z602,Z5301,Z602,Z602⟩,⟨Z1584,Z6834,Z1584,Z1584⟩,⟨(R u49 Z2499 49),Z7759,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3654⟩,⟨⟨(R Z907 u26 26),(R Z5669 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1862,(R Z7303 u16 16),Z1862,Z1862⟩,(R u113 Z2720 113),Z4084⟩⟩,⟨⟨⟨Z141,Z4740,Z141,Z141⟩,⟨(R u87 Z1192 87),(R Z6198 u94 94),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2069 56),(R Z7458 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u70 Z390 70),Z4961,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1410,Z6646,Z1410,Z1410⟩,⟨(R u107 Z2275 107),Z7619,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3417⟩,⟨⟨(R u109 Z663 109),(R Z5364 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z6870,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u49 Z2525 49),Z7797,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3721⟩,⟨⟨Z993,(R Z5722 u124 124),Z993,Z993⟩,⟨Z1886,(R Z7335 u16 16),Z1886,Z1886⟩,Z2779,(R Z4272 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4476,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1067,Z5777,Z1067,Z1067⟩,⟨Z1975,(R Z7379 u16 16),Z1975,Z1975⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨(R u65 Z232 65),Z4811,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1230 87),Z6362,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2155,Z7507,Z2155,Z2155⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z483 u26 26),Z5040,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1467,(R Z6784 u94 94),Z1467,Z1467⟩,⟨(R u45 Z2332 45),Z7662,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3501⟩,⟨⟨(R u78 Z805 78),Z5454,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7141 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2602 113),Z3847⟩⟩,⟨⟨⟨Z35,Z4564,Z35,Z35⟩,⟨Z1113,(R Z5850 u124 124),Z1113,Z1113⟩,⟨Z2021,Z7413,Z2021,Z2021⟩,(R u113 Z2924 113)⟩,⟨⟨(R u70 Z296 70),Z4869,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u90 Z1336 90),Z6450,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2224 43),Z7557,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u107 Z545 107),(R Z5255 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1523,Z6806,Z1523,Z1523⟩,⟨Z2435,(R Z7700 u94 94),Z2435,Z2435⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5491 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),Z7233,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2677 u84 84) u120 120),Z4010⟩⟩,⟨⟨⟨Z88,Z4652,Z88,Z88⟩,⟨(R u87 Z1180 87),Z6122,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2056,(R Z7435 u94 94),Z2056,Z2056⟩,(R u90 Z2992 90)⟩,⟨⟨Z353,(R Z4934 u124 124),Z353,Z353⟩,⟨Z1371,(R Z6534 u94 94),Z1371,Z1371⟩,⟨(R u43 Z2245 43),(R Z7597 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3328⟩,⟨⟨Z614,(R Z5317 u84 84),Z614,Z614⟩,⟨(R u127 Z1602 127),(R Z6849 u94 94),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2509 113),(R Z7772 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3672⟩,⟨⟨(R Z932 u84 84),(R Z5690 u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1870,(R Z7320 u16 16),Z1870,Z1870⟩,Z2734,Z4116⟩⟩,⟨⟨⟨Z161,Z4749,Z161,Z161⟩,⟨(R u87 Z1196 87),Z6226,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2084,Z7464,Z2084,Z2084⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u70 Z394 70),Z4996,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1418,Z6682,Z1418,Z1418⟩,⟨(R u45 Z2310 45),Z7628,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3436⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z5376 u84 84),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u64 Z1632 64),Z6875,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2530 49),Z7809,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3758⟩,⟨⟨Z997,(R Z5744 u124 124),Z997,Z997⟩,⟨(R u45 Z1892 45),(R Z7340 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2783 u120 120),(R Z4286 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4520,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1083 87),Z5789,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u70 Z1984 70),(R Z7392 u16 16),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R u56 Z2852 56)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4850,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1254,Z6394,Z1254,Z1254⟩,⟨Z2195,Z7517,Z2195,Z2195⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u90 Z488 90),(R Z5048 u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1477,Z6788,Z1477,Z1477⟩,⟨(R u109 Z2357 109),Z7669,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3524⟩,⟨⟨Z813,Z5465,Z813,Z813⟩,⟨Z1731,Z7167,Z1731,Z1731⟩,(R u113 Z2612 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R Z5866 u124 124),Z1128,Z1128⟩,⟨(R Z2043 u111 111),Z7417,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2942⟩,⟨⟨Z309,Z4874,Z309,Z309⟩,⟨(R u90 Z1347 90),Z6469,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2229 107),(R Z7569 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u107 Z556 107),Z5268,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1541 u26 26),Z6813,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R Z2483 u111 111),(R Z7735 u94 94),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5497,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z7261 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2688 49),Z4031⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1184 87),Z6150,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2061 56),(R Z7444 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3041 107)⟩,⟨⟨Z372,(R Z4941 u84 84),Z372,Z372⟩,⟨Z1391,Z6554,Z1391,Z1391⟩,⟨(R u43 Z2249 43),(R Z7603 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3357⟩,⟨⟨(R u45 Z634 45),(R Z5325 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z6853 u94 94),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u113 Z2515 113),(R Z7782 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3682⟩,⟨⟨(R Z959 u23 23),Z5700,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,(R Z7324 u16 16),Z1876,Z1876⟩,(R u56 Z2750 56),Z4216⟩⟩,⟨⟨⟨Z176,(R Z4784 u84 84),Z176,Z176⟩,⟨(R u87 Z1200 87),(R (R Z6258 u16 16) u94 94),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2093,Z7474,Z2093,Z2093⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z398,Z5003,Z398,Z398⟩,⟨Z1422,(R Z6739 u94 94),Z1422,Z1422⟩,⟨(R u109 Z2316 109),Z7639,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨Z724,(R Z5384 u84 84),Z724,Z724⟩,⟨(R u64 Z1643 64),Z7041,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2550 113),Z7834,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨Z1001,Z5754,Z1001,Z1001⟩,⟨(R u109 Z1930 109),(R Z7349 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,(R (R Z4304 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4542 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R Z5808 u124 124),Z1097,Z1097⟩,⟨(R u70 Z1988 70),Z7401,(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u56 Z2856 56)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4859,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1279 u26 26),(R Z6414 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2203,(R Z7532 u94 94),Z2203,Z2203⟩,(R u127 Z3255 127)⟩,⟨⟨(R u78 Z498 78),(R Z5198 u84 84),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1510,Z6794,Z1510,Z1510⟩,⟨(R u109 Z2361 109),Z7675,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3557⟩,⟨⟨(R u78 Z817 78),(R Z5470 u124 124),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1756,Z7196,Z1756,Z1756⟩,Z2628,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4584,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u70 Z1137 70),Z5982,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2048 u111 111),Z7424,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u87 Z334 87),Z4884,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u90 Z1354 90) u94 94),Z6482,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2234 107),Z7574,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3317⟩,⟨⟨(R Z587 u16 16),Z5275,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,Z6823,Z1572,Z1572⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩,⟨⟨Z883,Z5653,Z883,Z883⟩,⟨Z1853,(R Z7296 u16 16),Z1853,Z1853⟩,(R u113 Z2713 113),Z4043⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4702,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1188 87),Z6182,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2065 56),(R Z7453 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u64 Z3057 64)⟩,⟨⟨(R u70 Z380 70),(R (R Z4949 u84 84) u124 124),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1401,(R Z6582 u94 94),Z1401,Z1401⟩,⟨(R u107 Z2269 107),Z7612,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3395⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5358 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1612 87),Z6863,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2520 113),(R Z7788 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3708⟩,⟨⟨(R Z986 u84 84),Z5710,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1882,(R Z7328 u16 16),Z1882,Z1882⟩,Z2769,Z4248⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4792 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1215,(R Z6286 u16 16),Z1215,Z1215⟩,⟨(R Z2100 u120 120),Z7483,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z434 65),Z5012,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1432,(R Z6768 u16 16),Z1432,Z1432⟩,⟨(R u109 Z2324 109),(R Z7652 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩,⟨⟨(R Z749 u16 16),(R Z5401 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1659,(R Z7063 u16 16),Z1659,Z1659⟩,(R u113 Z2554 113),Z3811⟩,⟨⟨Z1005,Z5763,Z1005,Z1005⟩,⟨Z1949,(R Z7358 u16 16),Z1949,Z1949⟩,(R u127 (R u87 Z2833 87) 127),Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1063 u23 23),(R Z5771 u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1967 u6 6),(R (R Z7365 u16 16) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4803,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u56 Z1221 56),Z6326,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7496,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3176⟩,⟨⟨Z463,Z5027,Z463,Z463⟩,⟨(R u90 Z1451 90),Z6780,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2329,(R Z7657 u94 94),Z2329,Z2329⟩,Z3496⟩,⟨⟨(R Z775 u111 111),(R (R Z5415 u84 84) u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1675 u94 94) u128 128),Z7116,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,Z2574,Z3842⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4558,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,Z5830,Z1106,Z1106⟩,⟨Z2017,Z7408,Z2017,Z2017⟩,(R u56 Z2863 56)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4865 u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1287 90),Z6434,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2216 43),Z7541,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u43 Z525 43),(R Z5219 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1517 u94 94),Z6800,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7683,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3601⟩,⟨⟨Z822,Z5483,Z822,Z822⟩,⟨Z1780,Z7223,Z1780,Z1780⟩,Z2652,Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),Z6022,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2053,Z7429,Z2053,Z2053⟩,Z2989⟩,⟨⟨(R u87 Z345 87),Z4896,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1360,Z6514,Z1360,Z1360⟩,⟨Z2242,Z7592,Z2242,Z2242⟩,Z3324⟩,⟨⟨Z605,(R Z5304 u124 124),Z605,Z605⟩,⟨(R (R Z1594 u23 23) u63 63),(R Z6839 u94 94),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u113 Z2506 113),Z7764,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3656⟩,⟨⟨(R Z908 u26 26),Z5670,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1863,(R Z7307 u16 16),Z1863,Z1863⟩,(R u113 Z2725 113),Z4096⟩⟩,⟨⟨⟨Z158,Z4741,Z158,Z158⟩,⟨(R u87 Z1193 87),Z6210,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2076,(R Z7459 u94 94),Z2076,Z2076⟩,Z3076⟩,⟨⟨(R u70 Z391 70),(R Z4963 u124 124),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1411,Z6666,Z1411,Z1411⟩,⟨(R u107 Z2277 107),Z7623,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3418⟩,⟨⟨(R u78 Z698 78),(R Z5368 u84 84),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1625,Z6871,Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z7798,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3735⟩,⟨⟨Z994,Z5723,Z994,Z994⟩,⟨Z1887,(R Z7336 u16 16),Z1887,Z1887⟩,Z2780,(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4504 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1070 87),(R Z5780 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u70 Z1976 70),(R Z7388 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨(R u65 Z233 65),Z4839,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1235 87),(R Z6366 u94 94),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2175,Z7508,Z2175,Z2175⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5042,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1468,Z6785,Z1468,Z1468⟩,⟨(R u45 Z2334 45),Z7663,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3517⟩,⟨⟨(R u78 Z806 78),Z5459,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7146,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2603 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1124 70),(R Z5854 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2025,(R Z7414 u94 94),Z2025,Z2025⟩,(R u113 Z2928 113)⟩,⟨⟨Z300,Z4870,Z300,Z300⟩,⟨(R u90 Z1337 90),Z6454,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2225 43),Z7558,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u107 Z548 107),Z5258,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1528,(R Z6809 u94 94),Z1528,Z1528⟩,⟨(R Z2457 u16 16),Z7707,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5492,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z7234,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2678 u84 84) u124 124),Z4011⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1181 87),Z6126,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u56 Z2057 56),Z7436,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R Z2993 u124 124)⟩,⟨⟨Z359,Z4935,Z359,Z359⟩,⟨Z1381,Z6542,Z1381,Z1381⟩,⟨(R u43 Z2246 43),(R Z7599 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3339⟩,⟨⟨Z615,(R Z5318 u84 84),Z615,Z615⟩,⟨(R u87 Z1603 87),(R Z6850 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2510 113),(R Z7776 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3675⟩,⟨⟨Z936,Z5691,Z936,Z936⟩,⟨Z1873,(R Z7321 u16 16),Z1873,Z1873⟩,(R u56 Z2737 56),(R Z4190 u84 84)⟩⟩,⟨⟨⟨Z164,Z4774,Z164,Z164⟩,⟨(R u87 Z1197 87),(R Z6234 u16 16),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2086,Z7468,Z2086,Z2086⟩,(R u109 Z3137 109)⟩,⟨⟨(R u70 Z395 70),(R Z4999 u124 124),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1419,Z6690,Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R Z7634 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3439⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z5377 u84 84),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u64 Z1634 64),Z6876,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2531 49),Z7819,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3759⟩,⟨⟨Z998,Z5745,Z998,Z998⟩,⟨(R u45 Z1898 45),(R (R Z7344 u16 16) u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2784 u120 120),(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z5791,Z1093,Z1093⟩,⟨(R u70 Z1985 70),(R Z7393 u16 16),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u56 Z2853 56)⟩,⟨⟨(R u70 Z276 70),Z4851,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1275 u26 26),Z6402,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2198,(R Z7522 u94 94),Z2198,Z2198⟩,(R u127 Z3248 127)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5049,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1506,Z6789,Z1506,Z1506⟩,⟨(R u109 Z2358 109),Z7670,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3525⟩,⟨⟨(R u78 Z814 78),Z5466,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1742,(R Z7175 u16 16),Z1742,Z1742⟩,(R u113 Z2614 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4578 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1131 70),Z5962,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2044 u111 111),Z7418,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2946⟩,⟨⟨(R Z323 u23 23),Z4876,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1348 90),Z6470,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2230 107),Z7571,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u107 Z558 107),Z5269,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1542 u14 14) u26 26),Z6814,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7736 u94 94),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5500 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z7272,Z1837,Z1837⟩,(R u49 Z2694 49),(R Z4038 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4684 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),Z6162,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2062,Z7445,Z2062,Z2062⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4942 u84 84),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1395,Z6562,Z1395,Z1395⟩,⟨(R u43 Z2250 43),Z7606,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3388⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5352 u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u127 Z1608 127),(R Z6854 u94 94),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2516 113),(R Z7783 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3683⟩,⟨⟨Z960,(R Z5705 u124 124),Z960,Z960⟩,⟨Z1879,(R Z7325 u16 16),Z1879,Z1879⟩,Z2754,Z4236⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4788 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1201,(R Z6266 u16 16),Z1201,Z1201⟩,⟨(R Z2096 u120 120),Z7475,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z399,Z5007,Z399,Z399⟩,⟨Z1423,Z6758,Z1423,Z1423⟩,⟨(R u109 Z2317 109),(R Z7643 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨(R Z746 u16 16),(R Z5385 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1646 u16 16),(R Z7055 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2551 113),Z7837,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨Z1002,(R Z5758 u124 124),Z1002,Z1002⟩,⟨(R u109 Z1931 109),(R (R Z7353 u16 16) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 (R u87 Z2828 87) 127),(R Z4306 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4544 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,(R Z5814 u124 124),Z1099,Z1099⟩,⟨(R u70 Z1989 70),(R Z7402 u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R u70 Z285 70),Z4860,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u90 Z1281 90),Z6418,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2204,(R Z7533 u94 94),Z2204,Z2204⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5199 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1513 u94 94),Z6795,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7678,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3572⟩,⟨⟨(R u78 Z818 78),Z5471,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1768,Z7197,Z1768,Z1768⟩,(R u56 Z2645 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1140 70),Z5986,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2049,(R Z7425 u94 94),Z2049,Z2049⟩,(R Z2972 u26 26)⟩,⟨⟨(R u87 Z336 87),(R Z4886 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6486,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2238 107),Z7576,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3318⟩,⟨⟨(R Z588 u16 16),(R Z5282 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1573,Z6824,Z1573,Z1573⟩,⟨(R u49 Z2491 49),Z7743,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩,⟨⟨(R Z904 u26 26),Z5658,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1856,(R (R Z7298 u16 16) u94 94),Z1856,Z1856⟩,(R u113 Z2714 113),(R Z4058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4704,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1189 87),Z6186,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2066 56),(R Z7455 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u70 Z382 70),(R Z4950 u84 84),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1407,(R Z6586 u94 94),Z1407,Z1407⟩,⟨(R u107 Z2270 107),Z7613,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3399⟩,⟨⟨(R u109 Z657 109),(R (R Z5360 u84 84) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z6864,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u113 Z2521 113),(R Z7789 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3712⟩,⟨⟨Z990,Z5711,Z990,Z990⟩,⟨Z1883,(R Z7330 u16 16),Z1883,Z1883⟩,Z2770,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4793 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u56 Z1216 56),Z6298,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2101 u120 120),Z7484,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3158⟩,⟨⟨(R u65 Z440 65),(R Z5018 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R (R Z6770 u16 16) u94 94),Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R Z7653 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩,⟨⟨Z750,(R (R Z5405 u84 84) u124 124),Z750,Z750⟩,⟨Z1668,(R Z7098 u94 94),Z1668,Z1668⟩,(R u113 Z2555 113),Z3817⟩,⟨⟨Z1006,(R Z5765 u124 124),Z1006,Z1006⟩,⟨Z1955,(R Z7360 u16 16),Z1955,Z1955⟩,(R u56 Z2841 56),Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4472,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1064 u23 23),Z5772,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1969 u6 6),(R (R Z7366 u16 16) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4804,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1222 u23 23),Z6334,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7503 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3189⟩,⟨⟨Z474,Z5034,Z474,Z474⟩,⟨(R (R Z1464 u84 84) u124 124),Z6781,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7658 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3498⟩,⟨⟨(R Z776 u111 111),(R Z5451 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z7137 u94 94),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,(R u49 Z2579 49),Z3843⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5835 u124 124),Z1108,Z1108⟩,⟨Z2018,Z7411,Z2018,Z2018⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4866,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1306,Z6438,Z1306,Z1306⟩,⟨(R u43 Z2222 43),Z7547,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u43 Z531 43),Z5220,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1518,Z6801,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7685,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3602⟩,⟨⟨Z823,(R Z5485 u124 124),Z823,Z823⟩,⟨Z1781,(R Z7229 u94 94),Z1781,Z1781⟩,(R (R Z2675 u120 120) u124 124),Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4638 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1178 87),Z6102,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2054,Z7430,Z2054,Z2054⟩,(R u90 Z2990 90)⟩,⟨⟨(R u87 Z346 87),(R Z4901 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1362,Z6518,Z1362,Z1362⟩,⟨(R u43 Z2243 43),Z7593,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3325⟩,⟨⟨Z608,Z5305,Z608,Z608⟩,⟨(R u87 Z1600 87),Z6842,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2507 113),(R Z7770 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3660⟩,⟨⟨(R u90 Z926 90),(R Z5677 u124 124),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1864,(R Z7309 u16 16),Z1864,Z1864⟩,(R u113 Z2726 113),(R Z4110 u124 124)⟩⟩,⟨⟨⟨Z159,Z4745,Z159,Z159⟩,⟨(R u87 Z1194 87),Z6214,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2077,Z7462,Z2077,Z2077⟩,Z3105⟩,⟨⟨(R u70 Z392 70),Z4964,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1412,Z6674,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z7624,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3432⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z5371 u84 84),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1626,Z6872,Z1626,Z1626⟩,⟨(R u49 Z2528 49),Z7804,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3741⟩,⟨⟨Z995,Z5730,Z995,Z995⟩,⟨Z1888,(R Z7338 u16 16),Z1888,Z1888⟩,(R Z2781 u120 120),(R Z4276 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4514,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1071 87),Z5781,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u70 Z1979 70),(R Z7389 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u56 Z2850 56)⟩,⟨⟨(R u65 Z237 65),(R Z4846 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1241,Z6382,Z1241,Z1241⟩,⟨Z2176,Z7512,Z2176,Z2176⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5044 u124 124),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,Z6786,Z1471,Z1471⟩,⟨(R u45 Z2337 45),Z7667,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3519⟩,⟨⟨(R u78 Z807 78),(R Z5461 u124 124),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7152,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2604 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z5855,Z1125,Z1125⟩,⟨Z2032,Z7415,Z2032,Z2032⟩,(R u113 Z2934 113)⟩,⟨⟨Z302,Z4871,Z302,Z302⟩,⟨(R u90 Z1341 90),(R Z6458 u94 94),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2226 107),Z7567,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u107 Z551 107),(R Z5265 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1534,Z6811,Z1534,Z1534⟩,⟨Z2479,Z7718,Z2479,Z2479⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5494,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z7235,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4012⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4662 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1182 87),Z6130,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2058,Z7438,Z2058,Z2058⟩,(R u43 Z3009 43)⟩,⟨⟨Z360,(R Z4937 u84 84),Z360,Z360⟩,⟨Z1382,Z6546,Z1382,Z1382⟩,⟨(R u43 Z2247 43),(R Z7600 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3351⟩,⟨⟨Z617,(R Z5322 u84 84),Z617,Z617⟩,⟨(R u127 Z1605 127),(R Z6851 u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2511 113),(R Z7777 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3679⟩,⟨⟨(R Z957 u23 23),(R Z5695 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1874,(R Z7322 u16 16),Z1874,Z1874⟩,(R u56 Z2748 56),Z4212⟩⟩,⟨⟨⟨Z165,(R Z4781 u124 124),Z165,Z165⟩,⟨(R u87 Z1198 87),(R Z6242 u16 16),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2088,Z7469,Z2088,Z2088⟩,(R u109 Z3139 109)⟩,⟨⟨Z396,Z5000,Z396,Z396⟩,⟨Z1420,Z6694,Z1420,Z1420⟩,⟨(R u109 Z2314 109),Z7635,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3460⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z5379 u84 84) u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1636,Z6878,Z1636,Z1636⟩,⟨(R u49 Z2532 49),Z7823,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3760⟩,⟨⟨Z999,(R Z5750 u124 124),Z999,Z999⟩,⟨(R u109 Z1918 109),(R Z7345 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2785,(R Z4294 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4532,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5797,Z1095,Z1095⟩,⟨Z1986,Z7398,Z1986,Z1986⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4856 u124 124),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1276 u26 26),Z6406,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2201,Z7526,Z2201,Z2201⟩,(R u127 Z3250 127)⟩,⟨⟨(R u78 Z496 78),(R Z5054 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1507,Z6790,Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7673,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3546⟩,⟨⟨(R u78 Z815 78),Z5467,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1754,(R Z7184 u16 16),Z1754,Z1754⟩,(R u113 Z2616 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4580 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1133 70),Z5974,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2046 u111 111),Z7419,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2958⟩,⟨⟨Z330,Z4878,Z330,Z330⟩,⟨(R u90 Z1349 90),Z6474,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2232 107),Z7572,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z565,Z5271,Z565,Z565⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z6820 u94 94),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7737 u94 94),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5501,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R Z7294 u16 16),Z1849,Z1849⟩,(R u113 Z2708 113),(R Z4039 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4698 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),(R Z6170 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2063 56),Z7448,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R Z378 u16 16),(R Z4945 u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1398,(R Z6574 u94 94),Z1398,Z1398⟩,⟨(R u43 Z2251 43),Z7607,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3392⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5353 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1609 87),Z6857,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2517 113),(R Z7784 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩,⟨⟨(R u87 Z981 87),Z5708,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1880,(R Z7326 u16 16),Z1880,Z1880⟩,Z2759,(R Z4242 u124 124)⟩⟩,⟨⟨⟨Z189,(R Z4789 u84 84),Z189,Z189⟩,⟨Z1213,(R Z6270 u16 16),Z1213,Z1213⟩,⟨(R Z2098 u120 120),Z7479,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z406,(R Z5009 u124 124),Z406,Z406⟩,⟨Z1430,(R Z6766 u16 16),Z1430,Z1430⟩,⟨(R u109 Z2322 109),Z7644,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩,⟨⟨(R Z747 u16 16),(R (R Z5387 u84 84) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1656,(R Z7057 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2552 113),Z7843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3794⟩,⟨⟨Z1003,Z5759,Z1003,Z1003⟩,⟨Z1939,(R Z7355 u16 16),Z1939,Z1939⟩,(R u127 Z2830 127),(R Z4308 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,Z5818,Z1100,Z1100⟩,⟨Z1990,Z7403,Z1990,Z1990⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4861,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u90 Z1283 90),Z6422,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2206,(R Z7534 u94 94),Z2206,Z2206⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5205 u84 84) u124 124),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1514 u94 94),Z6796,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2363 109),Z7679,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3575⟩,⟨⟨(R u78 Z819 78),Z5475,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1771,Z7215,Z1771,Z1771⟩,(R u56 Z2646 56),Z3895⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4610 u124 124),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1143 u94 94),Z5990,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2050,Z7426,Z2050,Z2050⟩,Z2978⟩,⟨⟨(R u87 Z340 87),(R Z4891 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z6494,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2239 107),Z7582,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3320⟩,⟨⟨(R Z590 u16 16),Z5290,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,Z6825,Z1575,Z1575⟩,⟨(R u49 Z2495 49),Z7744,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3652⟩,⟨⟨(R Z905 u26 26),(R Z5660 u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1858,(R Z7299 u16 16),Z1858,Z1858⟩,(R u113 Z2718 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4722 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1190 87),Z6190,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2067,(R Z7456 u94 94),Z2067,Z2067⟩,(R u64 Z3065 64)⟩,⟨⟨(R u70 Z383 70),Z4956,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1408,(R Z6594 u94 94),Z1408,Z1408⟩,⟨(R u107 Z2272 107),Z7614,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3412⟩,⟨⟨(R u109 Z659 109),(R Z5361 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u127 Z1614 127),Z6865,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2522,(R Z7791 u94 94),Z2522,Z2522⟩,Z3716⟩,⟨⟨Z991,(R Z5714 u124 124),Z991,Z991⟩,⟨Z1884,(R Z7332 u16 16),Z1884,Z1884⟩,Z2777,(R Z4268 u84 84)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4794 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u56 Z1217 56),Z6302,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7492 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u65 Z449 65),Z5019,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1439 u26 26),(R Z6773 u16 16),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2326 109),(R Z7654 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩,⟨⟨(R Z772 u111 111),(R Z5406 u84 84),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1672 u94 94),(R Z7109 u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u113 Z2556 113),Z3823⟩,⟨⟨Z1007,Z5766,Z1007,Z1007⟩,⟨Z1960,(R (R Z7362 u16 16) u94 94),Z1960,Z1960⟩,(R u64 (R u56 Z2842 56) 64),Z4352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20907 ok20907)
