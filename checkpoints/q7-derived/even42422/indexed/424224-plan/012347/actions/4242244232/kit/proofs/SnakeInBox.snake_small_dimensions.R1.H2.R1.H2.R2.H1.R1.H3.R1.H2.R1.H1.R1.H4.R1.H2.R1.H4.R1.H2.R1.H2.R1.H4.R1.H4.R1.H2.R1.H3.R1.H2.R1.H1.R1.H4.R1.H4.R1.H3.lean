import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s30469 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213265) (lf 13079545936938) (lf 3589)) (node (lf 30241275537) (lf 17479754382394) (lf 30241275537) (lf 30241275537)) (node (lf 33738290859) (lf 7895065817026600) (lf 33738290859) (lf 33738290859)) (node (lf 38427) (lf 16383604743228) (lf 38427) (lf 38427))) (node (node (lf 4757210232804084740) (lf 205117) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14105727497) (lf 8948394743058448) (lf 14105727497) (lf 14105727497)) (node (lf 8740696625) (lf 7472306008916026) (lf 8740696625) (lf 8740696625)) (node (lf 64342693) (lf 13490529011724) (lf 64342693) (lf 64342693))) (node (node (lf 41754251) (lf 205711) (lf 41754251) (lf 41754251)) (node (lf 12942525941900) (lf 7261195211407384) (lf 12942525941900) (lf 12942525941900)) (node (lf 8177095005538440) (lf 15343538936844) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 122603) (lf 7331425980283924) (lf 122603) (lf 122603))) (node (node (lf 8139287) (lf 28496930844) (lf 8139287) (lf 8139287)) (node (lf 49112723) (lf 17484844941340) (lf 49112723) (lf 49112723)) (node (lf 109141) (lf 15349719267364) (lf 109141) (lf 109141)) (node (lf 31773241) (lf 25543366718) (lf 31773241) (lf 31773241)))) (node (node (node (lf 75399) (lf 215325) (lf 14317562916914) (lf 75399)) (node (lf 84643) (lf 17069324955720) (lf 84643) (lf 84643)) (node (lf 50690747) (lf 8949360573836332) (lf 50690747) (lf 50690747)) (node (lf 48719) (lf 6624300948789256) (lf 48719) (lf 48719))) (node (node (lf 27022140041) (lf 209221) (lf 27022140041) (lf 27022140041)) (node (lf 15966585310344) (lf 7472300371771408) (lf 15966585310344) (lf 15966585310344)) (node (lf 25953394848) (lf 7895069038252096) (lf 25953394848) (lf 25953394848)) (node (lf 60657319) (lf 11701129860108) (lf 60657319) (lf 60657319))) (node (node (lf 9573450028423176) (lf 219513) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 62750379) (lf 11840967949340) (lf 62750379) (lf 62750379)) (node (lf 54629516) (lf 15348102881294) (lf 54629516) (lf 54629516)) (node (lf 62496944) (lf 12116950016038) (lf 62496944) (lf 62496944))) (node (node (lf 7656975881) (lf 15415081746462) (lf 7656975881) (lf 7656975881)) (node (lf 32798492820) (lf 6556821374921758) (lf 32798492820) (lf 32798492820)) (node (lf 45591) (lf 15349988228134) (lf 45591) (lf 45591)) (node (lf 128699) (lf 11704337454116) (lf 128699) (lf 128699)))) (node (node (node (lf 18098693) (lf 200999) (lf 18098693) (lf 18098693)) (node (lf 60119717) (lf 17484844941347) (lf 60119717) (lf 60119717)) (node (lf 17062723103) (lf 8950597524426796) (lf 17062723103) (lf 17062723103)) (node (lf 58981) (lf 16789062871048) (lf 58981) (lf 58981))) (node (node (lf 40704651) (lf 210263) (lf 40704651) (lf 40704651)) (node (lf 6588487181) (lf 17062862796824) (lf 6588487181) (lf 6588487181)) (node (lf 101959) (lf 8951425916250184) (lf 101959) (lf 101959)) (node (lf 61196969) (lf 21512089614) (lf 61196969) (lf 61196969))) (node (node (lf 28093784717) (lf 12528860032016) (lf 28093784717) (lf 28093784717)) (node (lf 10700453749739536) (lf 13217241782300) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 7825252091006094) (lf 14525081352212) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 25579782195284) (lf 22859012138) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 14864921995400) (lf 12530072972332) (lf 14864921995400) (lf 14864921995400)) (node (lf 16930540709014) (lf 8950595645378590) (lf 16930540709014) (lf 16930540709014)) (node (lf 114327) (lf 16383600024618) (lf 114327) (lf 114327)) (node (lf 33354337) (lf 6909078220601380) (lf 33354337) (lf 33354337)))) (node (node (node (lf 18619911) (lf 197939) (lf 18619911) (lf 18619911)) (node (lf 7661178405) (lf 12801165244432) (lf 7661178405) (lf 7661178405)) (node (lf 34276212383) (lf 7472305472045110) (lf 34276212383) (lf 34276212383)) (node (lf 8530729332999330) (lf 8386818101245960) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23257750149) (lf 202083) (lf 23257750149) (lf 23257750149)) (node (lf 14641547789) (lf 6415395885439000) (lf 14641547789) (lf 14641547789)) (node (lf 11964549641) (lf 15346490689544) (lf 11964549641) (lf 11964549641)) (node (lf 61707947) (lf 12116141563924) (lf 61707947) (lf 61707947))) (node (node (lf 7400970914441363) (lf 13216056901656) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25950509737) (lf 13769684058140) (lf 25950509737) (lf 25950509737)) (node (lf 54894225) (lf 29979918396) (lf 54894225) (lf 54894225)) (node (lf 65400563) (lf 15966851354674) (lf 65400563) (lf 65400563))) (node (node (lf 9998691925764108) (lf 14592999467062) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 10985779033821208) (lf 7893141671663656) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 59093717) (lf 28369254456) (lf 59093717) (lf 59093717)) (node (lf 222127) (lf 8175715893671974) (lf 222127) (lf 222127))))) (node (node (node (node (lf 5639) (lf 202005) (lf 14317294481456) (lf 5639)) (node (lf 30249665177) (lf 14182435036224) (lf 30249665177) (lf 30249665177)) (node (lf 8809175004832922) (lf 7895890450753576) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114331) (lf 28369803326) (lf 114331) (lf 114331))) (node (node (lf 4758337233298133510) (lf 209815) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 22726658697) (lf 7893138450438160) (lf 22726658697) (lf 22726658697)) (node (lf 17070649) (lf 8739493169369146) (lf 17070649) (lf 17070649)) (node (lf 27577895) (lf 16789063919628) (lf 27577895) (lf 27577895))) (node (node (lf 7258857692533894) (lf 199029) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 46487183) (lf 8950045084254232) (lf 46487183) (lf 46487183)) (node (lf 104011) (lf 15347297047564) (lf 104011) (lf 104011)) (node (lf 66969295) (lf 12116681580580) (lf 66969295) (lf 66969295))) (node (node (lf 14433815) (lf 33337176092) (lf 14433815) (lf 14433815)) (node (lf 64322227) (lf 6555859302240286) (lf 64322227) (lf 64322227)) (node (lf 6128983214411523140) (lf 15972892200996) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17144231350488) (lf 16793901000772) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 99979) (lf 213279) (lf 25261275192) (lf 99979)) (node (lf 84517) (lf 17070121873486) (lf 84517) (lf 84517)) (node (lf 96955) (lf 7894104281216044) (lf 96955) (lf 96955)) (node (lf 114383) (lf 7328125834763272) (lf 114383) (lf 114383))) (node (node (lf 7048438653193348) (lf 216393) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 10492234943190562) (lf 8950593766330384) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 102083) (lf 7895481355115584) (lf 102083) (lf 102083)) (node (lf 12674634408839240) (lf 12113446723596) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 9575653213214728) (lf 213919) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 62738063) (lf 17063668104220) (lf 62738063) (lf 62738063)) (node (lf 10892383759) (lf 14525348215822) (lf 10892383759) (lf 10892383759)) (node (lf 30729779) (lf 13491339560998) (lf 30729779) (lf 30729779))) (node (node (lf 9857679021583380) (lf 17063668123166) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 7664854551) (lf 8949358694788126) (lf 7664854551) (lf 7664854551)) (node (lf 60951) (lf 14523476500522) (lf 60951) (lf 60951)) (node (lf 65661116) (lf 11704351085604) (lf 65661116) (lf 65661116)))) (node (node (node (lf 43324037) (lf 208167) (lf 43324037) (lf 43324037)) (node (lf 10351222039006754) (lf 17488075881592) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 17062194719) (lf 7895890987624492) (lf 17062194719) (lf 17062194719)) (node (lf 58987) (lf 7329775102217224) (lf 58987) (lf 58987))) (node (node (lf 53302923) (lf 212315) (lf 53302923) (lf 53302923)) (node (lf 14641550885) (lf 6766277536267288) (lf 14641550885) (lf 14641550885)) (node (lf 60658375) (lf 7895895551027278) (lf 60658375) (lf 60658375)) (node (lf 61182633) (lf 6625951021549582) (lf 61182633) (lf 61182633))) (node (node (lf 28097979017) (lf 14590444349456) (lf 28097979017) (lf 28097979017)) (node (lf 20899323727888) (lf 15416273426460) (lf 20899323727888) (lf 20899323727888)) (node (lf 107089) (lf 15971277393940) (lf 107089) (lf 107089)) (node (lf 65399509) (lf 23664291888) (lf 65399509) (lf 65399509))) (node (node (lf 15482395) (lf 13767023562796) (lf 15482395) (lf 15482395)) (node (lf 8739122713) (lf 7895889108576286) (lf 8739122713) (lf 8739122713)) (node (lf 8670640303869078) (lf 14525088692272) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 51572699200) (lf 8386821859342372) (lf 51572699200) (lf 51572699200)))) (node (node (node (lf 43848327) (lf 208179) (lf 43848327) (lf 43848327)) (node (lf 6587436553) (lf 17061789054992) (lf 6587436553) (lf 6587436553)) (node (lf 50165407) (lf 8950598866604086) (lf 50165407) (lf 50165407)) (node (lf 27576901) (lf 14311933124616) (lf 27576901) (lf 27576901))) (node (node (lf 11839114384516) (lf 204137) (lf 11839114384516) (lf 11839114384516)) (node (lf 23801976461) (lf 7470927055968280) (lf 23801976461) (lf 23801976461)) (node (lf 5911824443228325896) (lf 18275397640) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 25028547102764) (lf 13490531108884) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 11416121877) (lf 15419375140888) (lf 11416121877) (lf 11416121877)) (node (lf 46488209) (lf 17068231524380) (lf 46488209) (lf 46488209)) (node (lf 59089553) (lf 31193907304) (lf 59089553) (lf 59089553)) (node (lf 66973427) (lf 26348652600) (lf 66973427) (lf 66973427))) (node (node (lf 10069198377858062) (lf 17066889348662) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16525326907) (lf 6767928951204904) (lf 16525326907) (lf 16525326907)) (node (lf 59093705) (lf 31193878584) (lf 59093705) (lf 59093705)) (node (lf 201993) (lf 12117459623978) (lf 201993) (lf 201993))))) (node (node (node (node (lf 34323) (lf 211225) (lf 6909079831214128) (lf 34323)) (node (lf 15418974878872) (lf 17068231524387) (lf 15418974878872) (lf 15418974878872)) (node (lf 96829) (lf 8952246255009832) (lf 96829) (lf 96829)) (node (lf 128715) (lf 15971289976900) (lf 128715) (lf 128715))) (node (node (lf 27015844487) (lf 217409) (lf 27015844487) (lf 27015844487)) (node (lf 31317118601) (lf 7893825645210640) (lf 31317118601) (lf 31317118601)) (node (lf 25954187937) (lf 7895892866672698) (lf 25954187937) (lf 25954187937)) (node (lf 62771943) (lf 6625950753114124) (lf 62771943) (lf 62771943))) (node (node (lf 10876100109) (lf 207221) (lf 10876100109) (lf 10876100109)) (node (lf 62743207) (lf 8951007156935704) (lf 62743207) (lf 62743207)) (node (lf 120523) (lf 15349712975884) (lf 120523) (lf 120523)) (node (lf 66969295) (lf 13078754262052) (lf 66969295) (lf 66969295))) (node (node (lf 48050839) (lf 13423424854046) (lf 48050839) (lf 48050839)) (node (lf 49629845) (lf 8948396622106654) (lf 49629845) (lf 49629845)) (node (lf 32939281045) (lf 14522670142502) (lf 32939281045) (lf 32939281045)) (node (lf 33484820696) (lf 16798732839016) (lf 33484820696) (lf 33484820696)))) (node (node (node (lf 3412485) (lf 220447) (lf 13081961856060) (lf 3412485)) (node (lf 5263725831013024772) (lf 15421659725908) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50690733) (lf 7261197895761964) (lf 50690733) (lf 50690733)) (node (lf 12391577405141072) (lf 11428943645704) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 71179) (lf 213327) (lf 71179) (lf 71179)) (node (lf 49109675) (lf 8741136799678480) (lf 49109675) (lf 49109675)) (node (lf 5840189336398889988) (lf 8740318608402496) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408824872) (lf 8175712404011020) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 21647138441) (lf 221567) (lf 21647138441) (lf 21647138441)) (node (lf 16378902432910) (lf 13216704909340) (lf 16378902432910) (lf 16378902432910)) (node (lf 14918915599) (lf 16383592684558) (lf 14918915599) (lf 14918915599)) (node (lf 65922739) (lf 12117486886954) (lf 65922739) (lf 65922739))) (node (node (lf 20574972553) (lf 11842341328936) (lf 20574972553) (lf 20574972553)) (node (lf 8470160935) (lf 8949633572697118) (lf 8470160935) (lf 8470160935)) (node (lf 111303) (lf 29975146538) (lf 111303) (lf 111303)) (node (lf 130687) (lf 8174890991509540) (lf 130687) (lf 130687)))) (node (node (node (lf 51714693) (lf 203051) (lf 51714693) (lf 51714693)) (node (lf 48059047) (lf 6062176698642448) (lf 48059047) (lf 48059047)) (node (lf 50691771) (lf 8952246791880748) (lf 50691771) (lf 50691771)) (node (lf 118501) (lf 7330462296989704) (lf 118501) (lf 118501))) (node (node (lf 6047408653) (lf 211297) (lf 6047408653) (lf 6047408653)) (node (lf 8200149541) (lf 6063277284020248) (lf 8200149541) (lf 8200149541)) (node (lf 8106588688450694) (lf 8952251355283534) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29153899) (lf 12938336301070) (lf 29153899) (lf 29153899))) (node (node (lf 7330463521249416) (lf 17068640497680) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 46488209) (lf 13218583964700) (lf 46488209) (lf 46488209)) (node (lf 13040390673) (lf 28363014180) (lf 13040390673) (lf 13040390673)) (node (lf 64342741) (lf 14317315465264) (lf 64342741) (lf 64342741))) (node (node (lf 49100435) (lf 15416291016748) (lf 49100435) (lf 49100435)) (node (lf 16255315481) (lf 8952244912832542) (lf 16255315481) (lf 16255315481)) (node (lf 31765077) (lf 29976746032) (lf 31765077) (lf 31765077)) (node (lf 201607) (lf 12116922753062) (lf 201607) (lf 201607)))) (node (node (node (lf 43855495) (lf 201017) (lf 43855495) (lf 43855495)) (node (lf 14103629321) (lf 7892176377756688) (lf 14103629321) (lf 14103629321)) (node (lf 66944695) (lf 7895892329801782) (lf 66944695) (lf 66944695)) (node (lf 28625445) (lf 11015017211916) (lf 28625445) (lf 28625445))) (node (node (lf 9505142734590982) (lf 200045) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 25413638821) (lf 6767926803721240) (lf 25413638821) (lf 25413638821)) (node (lf 31327621829) (lf 14525346642952) (lf 31327621829) (lf 31327621829)) (node (lf 122479) (lf 16789066016788) (lf 122479) (lf 122479))) (node (node (lf 40184467) (lf 17480959458328) (lf 40184467) (lf 40184467)) (node (lf 91699) (lf 17481623703580) (lf 91699) (lf 91699)) (node (lf 54891153) (lf 14522132745252) (lf 54891153) (lf 54891153)) (node (lf 64868023) (lf 13081975487548) (lf 64868023) (lf 64868023))) (node (node (lf 7821947101064334) (lf 13426116558906) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8471209515) (lf 8949360036965416) (lf 8471209515) (lf 8471209515)) (node (lf 56988313) (lf 32804497464) (lf 56988313) (lf 56988313)) (node (lf 199949) (lf 12942094397482) (lf 199949) (lf 199949))))) (node (node (node (node (lf 75397) (lf 218393) (lf 8386823469955120) (lf 75397)) (node (lf 18979) (lf 17480559688768) (lf 18979) (lf 18979)) (node (lf 8740166173) (lf 7049404466883628) (lf 8740166173) (lf 8740166173)) (node (lf 25475669) (lf 32804497516) (lf 25475669) (lf 25475669))) (node (node (lf 22722974341) (lf 200005) (lf 22722974341) (lf 22722974341)) (node (lf 31319216777) (lf 7894100523119632) (lf 31319216777) (lf 31319216777)) (node (lf 25953925296) (lf 8952248670928954) (lf 25953925296) (lf 25953925296)) (node (lf 64872167) (lf 6204150601765900) (lf 64872167) (lf 64872167))) (node (node (lf 6581131785) (lf 213369) (lf 6581131785) (lf 6581131785)) (node (lf 50157223) (lf 8741137873420312) (lf 50157223) (lf 50157223)) (node (lf 53316237) (lf 14521858541582) (lf 53316237) (lf 53316237)) (node (lf 61186737) (lf 22053705764) (lf 61186737) (lf 61186737))) (node (node (lf 48049799) (lf 13216058474526) (lf 48049799) (lf 48049799)) (node (lf 25279678612) (lf 7048715393062942) (lf 25279678612) (lf 25279678612)) (node (lf 8599858840176788) (lf 29974097958) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33355323) (lf 11429459545124) (lf 33355323) (lf 33355323)))) (node (node (node (lf 5511685) (lf 204069) (lf 14318912446524) (lf 5511685)) (node (lf 30781297317) (lf 17483244043348) (lf 30781297317) (lf 30781297317)) (node (lf 8740697631) (lf 8950047768608812) (lf 8740697631) (lf 8740697631)) (node (lf 30257291424) (lf 21510516744) (lf 30257291424) (lf 30257291424))) (node (node (lf 11279883) (lf 211285) (lf 11279883) (lf 11279883)) (node (lf 8245948021818506) (lf 11840162641944) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 52791941) (lf 8953898743689280) (lf 52791941) (lf 52791941)) (node (lf 61197993) (lf 11291506264078) (lf 61197993) (lf 61197993))) (node (node (lf 21647137417) (lf 11566787350544) (lf 21647137417) (lf 21647137417)) (node (lf 8737020457) (lf 17065010286620) (lf 8737020457) (lf 8737020457)) (node (lf 6020685853485730830) (lf 14522128550932) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25579782202468) (lf 13079559568426) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 11015690987656) (lf 15415754145832) (lf 11015690987656) (lf 11015690987656)) (node (lf 5588619561984085014) (lf 8738939655454750) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126675) (lf 14526160865322) (lf 126675) (lf 126675)) (node (lf 17557085600958) (lf 14315683868708) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 69127) (lf 198961) (lf 69127) (lf 69127)) (node (lf 60649127) (lf 8947295231422480) (lf 60649127) (lf 60649127)) (node (lf 25954184863) (lf 8738530559816758) (lf 25954184863) (lf 25954184863)) (node (lf 118467) (lf 6697968228399112) (lf 118467) (lf 118467))) (node (node (lf 9432439139080708) (lf 218465) (lf 9432439139080708) (lf 9432439139080708)) (node (lf 14645748269) (lf 7470652178059288) (lf 14645748269) (lf 14645748269)) (node (lf 9816541705) (lf 8953901428043860) (lf 9816541705) (lf 9816541705)) (node (lf 28087851) (lf 8386818906552334) (lf 28087851) (lf 28087851))) (node (node (lf 75283) (lf 11841667356696) (lf 75283) (lf 75283)) (node (lf 90793) (lf 13219120837660) (lf 90793) (lf 90793)) (node (lf 54894225) (lf 29975199786) (lf 54894225) (lf 54894225)) (node (lf 33354359) (lf 23932727346) (lf 33354359) (lf 33354359))) (node (node (lf 9996488740972556) (lf 17477875334188) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16255308313) (lf 6767241756432424) (lf 16255308313) (lf 16255308313)) (node (lf 25473561) (lf 14527773581362) (lf 25473561) (lf 25473561)) (node (lf 206083) (lf 12941557526566) (lf 206083) (lf 206083)))) (node (node (node (lf 5509489161) (lf 212283) (lf 5509489161) (lf 5509489161)) (node (lf 7661177353) (lf 6415119933788176) (lf 7661177353) (lf 7661177353)) (node (lf 98881) (lf 8952248134058038) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 12116139466764) (lf 64344805) (lf 64344805))) (node (node (lf 38084231) (lf 209261) (lf 38084231) (lf 38084231)) (node (lf 6626779844921484) (lf 6768201681630232) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31327621769) (lf 14527762571272) (lf 31327621769) (lf 31327621769)) (node (lf 25168269071438) (lf 6626776460582932) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 55913093) (lf 25812566044) (lf 55913093) (lf 55913093)) (node (lf 10774259677545490) (lf 15421642156060) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 109267) (lf 15348108648484) (lf 109267) (lf 109267)) (node (lf 16271594041) (lf 25274931260) (lf 16271594041) (lf 16271594041))) (node (node (lf 21650813585) (lf 14594750326842) (lf 21650813585) (lf 21650813585)) (node (lf 5660817893911712794) (lf 7261197358891048) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 47691) (lf 25261286972) (lf 47691) (lf 47691)) (node (lf 197903) (lf 7331291494119466) (lf 197903) (lf 197903)))))) (node (node (node (node (node (lf 5637) (lf 215313) (lf 14316496527402) (lf 5637)) (node (lf 30249665183) (lf 17480968371258) (lf 30249665183) (lf 30249665183)) (node (lf 25684698795) (lf 8739490753450024) (lf 25684698795) (lf 25684698795)) (node (lf 6237280849675981850) (lf 16385215355964) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 4758336132710927364) (lf 201023) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14107824649) (lf 6415394811697168) (lf 14107824649) (lf 14107824649)) (node (lf 17071673) (lf 7894518477127738) (lf 17071673) (lf 17071673)) (node (lf 60132005) (lf 14315162738700) (lf 60132005) (lf 60132005))) (node (node (lf 27824823947) (lf 207215) (lf 27824823947) (lf 27824823947)) (node (lf 12942929381516) (lf 7472301445513240) (lf 12942929381516) (lf 12942929381516)) (node (lf 8177644761352328) (lf 29972568076) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 66969319) (lf 8599300335509524) (lf 66969319) (lf 66969319))) (node (node (lf 14430743) (lf 30107549724) (lf 14430743) (lf 14430743)) (node (lf 8527424342803602) (lf 17488066179100) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15727897157) (lf 14525353983012) (lf 15727897157) (lf 15727897157)) (node (lf 6777679273082794040) (lf 16793095694398) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 99975) (lf 217373) (lf 13081949796408) (lf 99975)) (node (lf 85667) (lf 17481633430600) (lf 85667) (lf 85667)) (node (lf 25953662637) (lf 6768204365984812) (lf 25953662637) (lf 25953662637)) (node (lf 65119) (lf 7327988395808776) (lf 65119) (lf 65119))) (node (node (lf 27022144137) (lf 211273) (lf 27022144137) (lf 27022144137)) (node (lf 15966585309320) (lf 7894512839983120) (lf 15966585309320) (lf 15966585309320)) (node (lf 35395) (lf 8739493974675520) (lf 35395) (lf 35395)) (node (lf 8671741968485542) (lf 12113433092108) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9575649051678728) (lf 221561) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 62740111) (lf 13215362726940) (lf 62740111) (lf 62740111)) (node (lf 53053580) (lf 28357193742) (lf 53053580) (lf 53053580)) (node (lf 32004743344) (lf 12254388970534) (lf 32004743344) (lf 32004743344))) (node (node (lf 7656974857) (lf 15419376713758) (lf 7656974857) (lf 7656974857)) (node (lf 93751) (lf 6767927609027614) (lf 93751) (lf 93751)) (node (lf 42567) (lf 15971282112550) (lf 42567) (lf 42567)) (node (lf 66975419) (lf 6626366291203108) (lf 66975419) (lf 66975419)))) (node (node (node (lf 18106885) (lf 202023) (lf 18106885) (lf 18106885)) (node (lf 8033879178167428) (lf 17484854656096) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471211551) (lf 7895478670761004) (lf 8471211551) (lf 8471211551)) (node (lf 51779) (lf 6625950216243208) (lf 51779) (lf 51779))) (node (node (lf 44898955) (lf 214359) (lf 44898955) (lf 44898955)) (node (lf 14642600491) (lf 17475181230104) (lf 14642600491) (lf 14642600491)) (node (lf 20746823) (lf 8741144315871304) (lf 20746823) (lf 20746823)) (node (lf 33481411241) (lf 12940773718030) (lf 33481411241) (lf 33481411241))) (node (node (lf 28097979021) (lf 13424763366416) (lf 28097979021) (lf 28097979021)) (node (lf 20899323729960) (lf 13766999693340) (lf 20899323729960) (lf 20899323729960)) (node (lf 8389164252632206) (lf 14525349788692) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65399539) (lf 16378094476330) (lf 65399539) (lf 65399539))) (node (node (lf 79387) (lf 13424770706476) (lf 79387) (lf 79387)) (node (lf 16929599868054) (lf 7895476791712798) (lf 16929599868054) (lf 16929599868054)) (node (lf 126663) (lf 16385210637354) (lf 126663) (lf 126663)) (node (lf 33354305) (lf 7331290688813092) (lf 33354305) (lf 33354305)))) (node (node (node (lf 18632199) (lf 199987) (lf 18632199) (lf 18632199)) (node (lf 5513169417) (lf 13213483677712) (lf 5513169417) (lf 5513169417)) (node (lf 50165431) (lf 7894517940256822) (lf 50165431) (lf 50165431)) (node (lf 117349) (lf 7331424369671176) (lf 117349) (lf 117349))) (node (node (lf 38083205) (lf 199017) (lf 38083205) (lf 38083205)) (node (lf 14645746189) (lf 6556133374842904) (lf 14645746189) (lf 14645746189)) (node (lf 14112033289) (lf 14522662278152) (lf 14112033289) (lf 14112033289)) (node (lf 17211874710698) (lf 12253580518420) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 76309) (lf 14182424550424) (lf 76309) (lf 76309)) (node (lf 23801975441) (lf 14182002491420) (lf 23801975441) (lf 23801975441)) (node (lf 107209) (lf 29980442686) (lf 107209) (lf 107209)) (node (lf 66974455) (lf 16791485081650) (lf 66974455) (lf 66974455))) (node (node (lf 81439) (lf 14594749278262) (lf 81439) (lf 81439)) (node (lf 95803) (lf 8737566608087080) (lf 95803) (lf 95803)) (node (lf 56994505) (lf 29979867192) (lf 56994505) (lf 56994505)) (node (lf 211867) (lf 12941570111526) (lf 211867) (lf 211867))))) (node (node (node (node (lf 9735) (lf 205077) (lf 15966568214576) (lf 9735)) (node (lf 30249665169) (lf 14594341644352) (lf 30249665169) (lf 30249665169)) (node (lf 8809175004828826) (lf 8740315387177000) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 108235) (lf 29980416062) (lf 108235) (lf 108235))) (node (node (lf 4758337233298133508) (lf 211265) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31317118629) (lf 8737563386861584) (lf 31317118629) (lf 31317118629)) (node (lf 17070641) (lf 8950599403475002) (lf 17070641) (lf 17070641)) (node (lf 29150791) (lf 5992632050796556) (lf 29150791) (lf 29150791))) (node (node (lf 74257) (lf 200053) (lf 74257) (lf 74257)) (node (lf 62743211) (lf 8739488605966360) (lf 62743211) (lf 62743211)) (node (lf 28089931) (lf 15348102357004) (lf 28089931) (lf 28089931)) (node (lf 130799) (lf 12254120535076) (lf 130799) (lf 130799))) (node (node (lf 40185491) (lf 34134096924) (lf 40185491) (lf 40185491)) (node (lf 47008405) (lf 6766965536346142) (lf 47008405) (lf 47008405)) (node (lf 6128138514200037396) (lf 28362987556) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33484826856) (lf 15970877886544) (lf 33484826856) (lf 33484826856)))) (node (node (node (lf 99987) (lf 215327) (lf 16380497262648) (lf 99987)) (node (lf 6050564613) (lf 17070130262094) (lf 6050564613) (lf 6050564613)) (node (lf 49641133) (lf 8738529217639468) (lf 49641133) (lf 49641133)) (node (lf 130783) (lf 11015016163336) (lf 130783) (lf 130783))) (node (node (lf 7048439726935172) (lf 221513) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 10492233063875594) (lf 7895887229528080) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 104131) (lf 8739906291539008) (lf 104131) (lf 104131)) (node (lf 12674634408839208) (lf 12938067865612) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 19499129481) (lf 210303) (lf 19499129481) (lf 19499129481)) (node (lf 62750351) (lf 17475986537500) (lf 62750351) (lf 62750351)) (node (lf 10892381711) (lf 15349981936654) (lf 10892381711) (lf 10892381711)) (node (lf 64349875) (lf 14315973287974) (lf 64349875) (lf 64349875))) (node (node (lf 5047131659050690568) (lf 17068644167710) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 15986880051) (lf 6768202486936606) (lf 15986880051) (lf 15986880051)) (node (lf 6165082517612825622) (lf 15348110221354) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128188) (lf 12116654317604) (lf 128188) (lf 128188)))) (node (node (node (lf 51712645) (lf 214313) (lf 51712645) (lf 51712645)) (node (lf 10351220159693830) (lf 17488084270200) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 11197297584796726) (lf 8740315924047916) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 54851) (lf 6626362533106696) (lf 54851) (lf 54851))) (node (node (lf 7118946179815563) (lf 215387) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8199099917) (lf 7892177451498520) (lf 8199099917) (lf 8199099917)) (node (lf 52792967) (lf 8740320487450702) (lf 52792967) (lf 52792967)) (node (lf 33481396905) (lf 6626088460504078) (lf 33481396905) (lf 33481396905))) (node (node (lf 28097987217) (lf 14594739316752) (lf 28097987217) (lf 28097987217)) (node (lf 10700453749739536) (lf 17065547159580) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 13040393801) (lf 28358793236) (lf 13040393801) (lf 13040393801)) (node (lf 127733) (lf 12942925920304) (lf 127733) (lf 127733))) (node (node (lf 41760403) (lf 13770112929836) (lf 41760403) (lf 41760403)) (node (lf 16257413687) (lf 8740314044999710) (lf 16257413687) (lf 16257413687)) (node (lf 111193) (lf 15349722413104) (lf 111193) (lf 111193)) (node (lf 197891) (lf 13078740630564) (lf 197891) (lf 197891)))) (node (node (node (lf 52236935) (lf 210231) (lf 52236935) (lf 52236935)) (node (lf 14105727527) (lf 17474107488272) (lf 14105727527) (lf 14105727527)) (node (lf 66944699) (lf 7895480012938294) (lf 66944699) (lf 66944699)) (node (lf 27576869) (lf 8388192490790920) (lf 27576869) (lf 27576869))) (node (node (lf 73231) (lf 207209) (lf 73231) (lf 73231)) (node (lf 25412589221) (lf 7893139524179992) (lf 25412589221) (lf 25412589221)) (node (lf 5912387943877872648) (lf 18278543368) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 48883881004) (lf 14315164835860) (lf 48883881004) (lf 48883881004))) (node (node (lf 11416119813) (lf 17064347627544) (lf 11416119813) (lf 11416119813)) (node (lf 50684585) (lf 17480549957660) (lf 50684585) (lf 50684585)) (node (lf 107153) (lf 31197053032) (lf 107153) (lf 107153)) (node (lf 64874167) (lf 27959271480) (lf 64874167) (lf 64874167))) (node (node (lf 10069198377856014) (lf 17068650459190) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8202774059) (lf 7471616398224424) (lf 8202774059) (lf 8202774059)) (node (lf 65389273) (lf 31197024312) (lf 65389273) (lf 65389273)) (node (lf 206089) (lf 6626779413372970) (lf 206089) (lf 206089))))) (node (node (node (node (lf 4650039322884967428) (lf 213273) (lf 7331292299425840) (lf 4650039322884967428)) (node (lf 15418974878864) (lf 17068242825280) (lf 15418974878864) (lf 15418974878864)) (node (lf 8740173357) (lf 8953895522463784) (lf 8740173357) (lf 8740173357)) (node (lf 104091) (lf 31193880680) (lf 104091) (lf 104091))) (node (node (lf 22722974343) (lf 219457) (lf 22722974343) (lf 22722974343)) (node (lf 23800924809) (lf 8738250581634064) (lf 23800924809) (lf 23800924809)) (node (lf 25954181793) (lf 8740317803096122) (lf 25954181793) (lf 25954181793)) (node (lf 64869095) (lf 6696319497816076) (lf 64869095) (lf 64869095))) (node (node (lf 6581132809) (lf 209269) (lf 6581132809) (lf 6581132809)) (node (lf 50160271) (lf 7895888303269912) (lf 50160271) (lf 50160271)) (node (lf 104075) (lf 15349981412364) (lf 104075) (lf 104075)) (node (lf 62771921) (lf 13491071125540) (lf 62771921) (lf 62771921))) (node (node (lf 41758355) (lf 12528863702046) (lf 41758355) (lf 41758355)) (node (lf 64322213) (lf 6415396690745374) (lf 64322213) (lf 64322213)) (node (lf 16796599297220) (lf 15348109172774) (lf 16796599297220) (lf 16796599297220)) (node (lf 33484296408) (lf 32791128172) (lf 33484296408) (lf 33484296408)))) (node (node (node (lf 5509637) (lf 198949) (lf 8386962519522364) (lf 5509637)) (node (lf 10280713976038404) (lf 15421668114516) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 96941) (lf 7472304129867820) (lf 96941) (lf 96941)) (node (lf 30255981217) (lf 11703821554696) (lf 30255981217) (lf 30255981217))) (node (node (lf 3938827) (lf 215375) (lf 3938827) (lf 3938827)) (node (lf 45438603) (lf 8952243033784336) (lf 45438603) (lf 45438603)) (node (lf 11406619796866052) (lf 8951424842508352) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 12674634408300584) (lf 12938080450572) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 23794622089) (lf 201089) (lf 23794622089) (lf 23794622089)) (node (lf 16380783056014) (lf 13766462820380) (lf 16380783056014) (lf 16380783056014)) (node (lf 6020685853485732934) (lf 16385203297294) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8813030826419378) (lf 12254925841450) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 21649239689) (lf 13423427475496) (lf 21649239689) (lf 21649239689)) (node (lf 15988452903) (lf 7050089782607902) (lf 15988452903) (lf 15988452903)) (node (lf 126681) (lf 14525087119402) (lf 126681) (lf 126681)) (node (lf 33349183) (lf 12116667949092) (lf 33349183) (lf 33349183)))) (node (node (node (lf 43330181) (lf 204075) (lf 43330181) (lf 43330181)) (node (lf 44387975) (lf 6765864145661968) (lf 44387975) (lf 44387975)) (node (lf 25954186911) (lf 8953896059334700) (lf 25954186911) (lf 25954186911)) (node (lf 120549) (lf 7330599735944200) (lf 120549) (lf 120549))) (node (node (lf 4829408839209325572) (lf 213345) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 6588484109) (lf 6415121007530008) (lf 6588484109) (lf 6588484109)) (node (lf 102985) (lf 8953900622737486) (lf 102985) (lf 102985)) (node (lf 28628523) (lf 6909075267811342) (lf 28628523) (lf 28628523))) (node (node (lf 7330465535302796) (lf 17480957361168) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 90797) (lf 15417615608860) (lf 90797) (lf 90797)) (node (lf 54894281) (lf 29973626916) (lf 54894281) (lf 54894281)) (node (lf 125669) (lf 15966582919216) (lf 125669) (lf 125669))) (node (node (lf 49100427) (lf 15419380383788) (lf 49100427) (lf 49100427)) (node (lf 8739115545) (lf 8953894180286494) (lf 8739115545) (lf 8739115545)) (node (lf 23374361) (lf 28366630962) (lf 23374361) (lf 23374361)) (node (lf 201987) (lf 6626778876502054) (lf 201987) (lf 201987)))) (node (node (node (lf 52252295) (lf 205113) (lf 52252295) (lf 52252295)) (node (lf 7663276581) (lf 8736601314180112) (lf 7663276581) (lf 7663276581)) (node (lf 34275683999) (lf 8740317266225206) (lf 34275683999) (lf 34275683999)) (node (lf 30722629) (lf 11291505739788) (lf 30722629) (lf 30722629))) (node (node (lf 21378702987) (lf 203117) (lf 21378702987) (lf 21378702987)) (node (lf 23801973389) (lf 7893826718952472) (lf 23801973389) (lf 23801973389)) (node (lf 28104297097) (lf 15349980363784) (lf 28104297097) (lf 28104297097)) (node (lf 17074804303) (lf 6625951826855956) (lf 17074804303) (lf 17074804303))) (node (node (lf 55913107) (lf 21918923804) (lf 55913107) (lf 55913107)) (node (lf 10770410849977362) (lf 15420836846620) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 59089553) (lf 15346766466084) (lf 59089553) (lf 59089553)) (node (lf 8953906156129462) (lf 13494292351036) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7824008820896918) (lf 13770116599866) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 7932237339) (lf 6768203829113896) (lf 7932237339) (lf 7932237339)) (node (lf 65385113) (lf 14525360274492) (lf 65385113) (lf 65385113)) (node (lf 203021) (lf 22845354026) (lf 203021) (lf 203021))))) (node (node (node (node (lf 83589) (lf 220441) (lf 8597929704060976) (lf 83589)) (node (lf 20003) (lf 17480969944128) (lf 20003) (lf 20003)) (node (lf 11122667829090332) (lf 7471616935095340) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 25475613) (lf 32807643244) (lf 25475613) (lf 25475613))) (node (node (lf 27017941637) (lf 202053) (lf 27017941637) (lf 27017941637)) (node (lf 12117354301576) (lf 8738525459543056) (lf 12117354301576) (lf 12117354301576)) (node (lf 25953925280) (lf 8953897938382906) (lf 25953925280) (lf 25953925280)) (node (lf 62770887) (lf 11701116228620) (lf 62770887) (lf 62770887))) (node (node (lf 10876099081) (lf 214393) (lf 10876099081) (lf 10876099081)) (node (lf 44912271) (lf 8952244107526168) (lf 44912271) (lf 44912271)) (node (lf 54889101) (lf 15346492262414) (lf 54889101) (lf 54889101)) (node (lf 62509264) (lf 16377289169956) (lf 62509264) (lf 62509264))) (node (node (lf 78361) (lf 13426109218846) (lf 78361) (lf 78361)) (node (lf 32798500004) (lf 7893140329486366) (lf 32798500004) (lf 32798500004)) (node (lf 16796195850388) (lf 14525086070822) (lf 16796195850388) (lf 16796195850388)) (node (lf 130811) (lf 6626091413294116) (lf 130811) (lf 130811)))) (node (node (node (lf 9705989) (lf 207141) (lf 15968179900476) (lf 9705989)) (node (lf 44386949) (lf 17483252431956) (lf 44386949) (lf 44386949)) (node (lf 17062723131) (lf 7261747651579948) (lf 17062723131) (lf 17062723131)) (node (lf 15491735330976) (lf 12940772145160) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 19668491) (lf 212309) (lf 19668491) (lf 19668491)) (node (lf 88621) (lf 12802238986264) (lf 88621) (lf 88621)) (node (lf 60140229) (lf 8951013599386696) (lf 60140229) (lf 60140229)) (node (lf 33481412265) (lf 11428945218574) (lf 33481412265) (lf 33481412265))) (node (node (lf 23794621065) (lf 13422884311056) (lf 23794621065) (lf 23794621065)) (node (lf 6588486161) (lf 17477328719900) (lf 6588486161) (lf 6588486161)) (node (lf 32132931215) (lf 14522665423892) (lf 32132931215) (lf 32132931215)) (node (lf 25579782202452) (lf 13491876431914) (lf 25579782202452) (lf 25579782202452))) (node (node (lf 14864921996436) (lf 15419379335208) (lf 14864921996436) (lf 14864921996436)) (node (lf 25683650215) (lf 8950045889560606) (lf 25683650215) (lf 25683650215)) (node (lf 108183) (lf 14527771484202) (lf 108183) (lf 108183)) (node (lf 17557083503806) (lf 15964957601828) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 3936775) (lf 201009) (lf 3936775) (lf 3936775)) (node (lf 8104935117636742) (lf 10877012555792) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34276212407) (lf 8949636793922614) (lf 34276212407) (lf 34276212407)) (node (lf 118435) (lf 6909074462504968) (lf 118435) (lf 118435))) (node (node (lf 23257750155) (lf 220075) (lf 23257750155) (lf 23257750155)) (node (lf 14642600461) (lf 7892864646271000) (lf 14642600461) (lf 14642600461)) (node (lf 14112034313) (lf 8953903038656608) (lf 14112034313) (lf 14112034313)) (node (lf 65920747) (lf 11291507836948) (lf 65920747) (lf 65920747))) (node (node (lf 13380115) (lf 13423423281176) (lf 13380115) (lf 13380115)) (node (lf 50684561) (lf 15418152481820) (lf 50684561) (lf 50684561)) (node (lf 54894281) (lf 29976772656) (lf 54894281) (lf 54894281)) (node (lf 31780407) (lf 12943194355762) (lf 31780407) (lf 31780407))) (node (node (lf 9998687764228108) (lf 17480964701228) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 10981929802813464) (lf 7048716735240232) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 31765065) (lf 15971285258290) (lf 31765065) (lf 31765065)) (node (lf 207763) (lf 15965226037286) (lf 207763) (lf 207763)))) (node (node (node (lf 9804456457) (lf 198973) (lf 9804456457) (lf 9804456457)) (node (lf 14107824677) (lf 6766963657297936) (lf 14107824677) (lf 14107824677)) (node (lf 8740698681) (lf 8953897401511990) (lf 8740698681) (lf 8740698681)) (node (lf 61196997) (lf 12253578421260) (lf 61196997) (lf 61196997))) (node (node (lf 41755279) (lf 197999) (lf 41755279) (lf 41755279)) (node (lf 12942929384612) (lf 8738526533284888) (lf 12942929384612) (lf 12942929384612)) (node (lf 31329718921) (lf 14311929716744) (lf 31329718921) (lf 31329718921)) (node (lf 25168269069390) (lf 12939141607444) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 14588969297028) (lf 26222821404) (lf 14588969297028) (lf 14588969297028)) (node (lf 49114803) (lf 17070915889180) (lf 49114803) (lf 49114803)) (node (lf 108227) (lf 28362960932) (lf 108227) (lf 108227)) (node (lf 31779433) (lf 16380510395452) (lf 31779433) (lf 31779433))) (node (node (lf 25946308249) (lf 15418170064954) (lf 25946308249) (lf 25946308249)) (node (lf 25685227187) (lf 7894516061208616) (lf 25685227187) (lf 25685227187)) (node (lf 63069) (lf 28369279036) (lf 63069) (lf 63069)) (node (lf 206095) (lf 8175716430542890) (lf 206095) (lf 206095)))))) (node (node (node (node (node (lf 9733) (lf 216337) (lf 6626917657633840) (lf 9733)) (node (lf 25946305169) (lf 13769707917376) (lf 25946305169) (lf 25946305169)) (node (lf 6697975103968410) (lf 8950596987555880) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114379) (lf 16795921606716) (lf 114379) (lf 114379))) (node (node (lf 4758337232222555140) (lf 203071) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5335924988247820296) (lf 6767238535206928) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 17071665) (lf 8738943413551162) (lf 17071665) (lf 17071665)) (node (lf 118375) (lf 15964430192652) (lf 118375) (lf 118375))) (node (node (lf 41754247) (lf 209263) (lf 41754247) (lf 41754247)) (node (lf 46487207) (lf 7894513913724952) (lf 46487207) (lf 46487207)) (node (lf 8177645701663880) (lf 15346491738124) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770895) (lf 11429486808100) (lf 62770895) (lf 62770895))) (node (node (lf 8138259) (lf 30115938332) (lf 8138259) (lf 8138259)) (node (lf 49637029) (lf 6063278089326622) (lf 49637029) (lf 49637029)) (node (lf 15727897109) (lf 15349987703844) (lf 15727897109) (lf 15727897109)) (node (lf 33485089513) (lf 15969267273796) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 75403) (lf 220445) (lf 13494268229688) (lf 75403)) (node (lf 87715) (lf 14596229081166) (lf 87715) (lf 87715)) (node (lf 50690747) (lf 7049679344792620) (lf 50690747) (lf 50690747)) (node (lf 48671) (lf 11014210853896) (lf 48671) (lf 48671))) (node (node (lf 5921439234722948) (lf 213321) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 87595) (lf 8738937776406544) (lf 87595) (lf 87595)) (node (lf 38467) (lf 8950600208781376) (lf 38467) (lf 38467)) (node (lf 119401) (lf 6626775386841100) (lf 119401) (lf 119401))) (node (node (lf 9575653213215756) (lf 199555) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 50155151) (lf 13765120637980) (lf 50155151) (lf 50155151)) (node (lf 54626444) (lf 29967806478) (lf 54626444) (lf 54626444)) (node (lf 60924080) (lf 22322114598) (lf 60924080) (lf 60924080))) (node (node (lf 9855475836790792) (lf 17063668106782) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8470687283) (lf 7893827524258846) (lf 8470687283) (lf 8470687283)) (node (lf 48711) (lf 28363511846) (lf 48711) (lf 48711)) (node (lf 65923773) (lf 6696735035905060) (lf 65923773) (lf 65923773)))) (node (node (node (lf 37032581) (lf 204071) (lf 37032581) (lf 37032581)) (node (lf 85543) (lf 17484844941379) (lf 85543) (lf 85543)) (node (lf 17062196791) (lf 8739903607184428) (lf 17062196791) (lf 17062196791)) (node (lf 54887) (lf 7329637663262728) (lf 54887) (lf 54887))) (node (node (lf 53287563) (lf 221527) (lf 53287563) (lf 53287563)) (node (lf 8199099941) (lf 6062590089247768) (lf 8199099941) (lf 8199099941)) (node (lf 19172871) (lf 8952250549977160) (lf 19172871) (lf 19172871)) (node (lf 65393353) (lf 14315163262990) (lf 65393353) (lf 65393353))) (node (node (lf 23798817417) (lf 13425300239376) (lf 23798817417) (lf 23798817417)) (node (lf 20897309151248) (lf 14179318126620) (lf 20897309151248) (lf 20897309151248)) (node (lf 8389164252630158) (lf 14526155098132) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 125683) (lf 16790411339818) (lf 125683) (lf 125683))) (node (node (lf 8141339) (lf 13217267744812) (lf 8141339) (lf 8141339)) (node (lf 16930540702870) (lf 8739901728136222) (lf 16930540702870) (lf 16930540702870)) (node (lf 102039) (lf 16795916888106) (lf 102039) (lf 102039)) (node (lf 33342017) (lf 8175715625236516) (lf 33342017) (lf 33342017)))) (node (node (node (lf 37556871) (lf 202035) (lf 37556871) (lf 37556871)) (node (lf 14103629349) (lf 14175560022032) (lf 14103629349) (lf 14103629349)) (node (lf 25684700831) (lf 8738942876680246) (lf 25684700831) (lf 25684700831)) (node (lf 28627557) (lf 7331836686534664) (lf 28627557) (lf 28627557))) (node (node (lf 45425293) (lf 201065) (lf 45425293) (lf 45425293)) (node (lf 23801976485) (lf 6767239608948760) (lf 23801976485) (lf 23801976485)) (node (lf 14114132489) (lf 15348101308424) (lf 14114132489) (lf 14114132489)) (node (lf 48883881060) (lf 21513662484) (lf 48883881060) (lf 48883881060))) (node (node (lf 11416119827) (lf 14590446446616) (lf 11416119827) (lf 11416119827)) (node (lf 46488233) (lf 14594320924700) (lf 46488233) (lf 46488233)) (node (lf 54891153) (lf 27959273040) (lf 54891153) (lf 54891153)) (node (lf 65400551) (lf 25274906680) (lf 65400551) (lf 65400551))) (node (node (lf 10069194215795726) (lf 15417633194038) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8471737907) (lf 8948672842192936) (lf 8471737907) (lf 8471737907)) (node (lf 65385173) (lf 28369779768) (lf 65385173) (lf 65385173)) (node (lf 198921) (lf 8386822127777830) (lf 198921) (lf 198921))))) (node (node (node (node (lf 9739) (lf 206101) (lf 23650660400) (lf 9739)) (node (lf 13215790084240) (lf 15418975371328) (lf 13215790084240) (lf 13215790084240)) (node (lf 8809037429298330) (lf 8951421621282856) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128723) (lf 16383605267518) (lf 128723) (lf 128723))) (node (node (lf 20573393543) (lf 213313) (lf 20573393543) (lf 20573393543)) (node (lf 23800925833) (lf 8948669620967440) (lf 23800925833) (lf 23800925833)) (node (lf 17068593) (lf 8739905486232634) (lf 17068593) (lf 17068593)) (node (lf 29150759) (lf 6203738284902412) (lf 29150759) (lf 29150759))) (node (node (lf 2285640201) (lf 202101) (lf 2285640201) (lf 2285640201)) (node (lf 50160295) (lf 8950594840072216) (lf 50160295) (lf 50160295)) (node (lf 11618137542525962) (lf 29967282188) (lf 11618137542525962) (lf 11618137542525962)) (node (lf 122575) (lf 22053679140) (lf 122575) (lf 122575))) (node (node (lf 41759383) (lf 34142485532) (lf 41759383) (lf 41759383)) (node (lf 64317093) (lf 7892865451577374) (lf 64317093) (lf 64317093)) (node (lf 6128983214411523092) (lf 29973600292) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484826840) (lf 16795511613520) (lf 33484826840) (lf 33484826840)))) (node (node (node (lf 6836920372497540) (lf 217375) (lf 16792815695928) (lf 6836920372497540)) (node (lf 10276865685341188) (lf 17482438736974) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 50690733) (lf 8949635451745324) (lf 50690733) (lf 50690733)) (node (lf 114335) (lf 7328538151626760) (lf 114335) (lf 114335))) (node (node (lf 7048439728771718) (lf 203083) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 5372024290913567754) (lf 8740312165951504) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 100933) (lf 8951012525644864) (lf 100933) (lf 100933)) (node (lf 12673603213496360) (lf 18818822156) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 21647138445) (lf 211867) (lf 21647138445) (lf 21647138445)) (node (lf 13080367549582) (lf 11842310131740) (lf 13080367549582) (lf 13080367549582)) (node (lf 14919441935) (lf 28357220366) (lf 14919441935) (lf 14919441935)) (node (lf 65924851) (lf 15965240741926) (lf 65924851) (lf 65924851))) (node (node (lf 9857679021583368) (lf 17476666063902) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8470687271) (lf 7894102402167838) (lf 8470687271) (lf 8470687271)) (node (lf 111315) (lf 14523744937002) (lf 111315) (lf 111315)) (node (lf 65661116) (lf 6626778608066596) (lf 65661116) (lf 65661116)))) (node (node (node (lf 39131781) (lf 197931) (lf 39131781) (lf 39131781)) (node (lf 5299825683971458054) (lf 10464695169040) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 11197297584796702) (lf 8951422158153772) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 58947) (lf 7330049980126216) (lf 58947) (lf 58947))) (node (node (lf 72205) (lf 221531) (lf 72205) (lf 72205)) (node (lf 14645746219) (lf 8736602387921944) (lf 14645746219) (lf 14645746219)) (node (lf 60661447) (lf 8951426721556558) (lf 60661447) (lf 60661447)) (node (lf 8741766846058664) (lf 6626363338413070) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 6203464102779016) (lf 15415078076432) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 46488233) (lf 17477865592860) (lf 46488233) (lf 46488233)) (node (lf 10892382737) (lf 16383594257428) (lf 10892382737) (lf 10892382737)) (node (lf 33484557013) (lf 13080364874800) (lf 33484557013) (lf 33484557013))) (node (node (lf 41760395) (lf 14591657289772) (lf 41760395) (lf 41760395)) (node (lf 7664849433) (lf 8951420279105566) (lf 7664849433) (lf 7664849433)) (node (lf 25473621) (lf 15349990849584) (lf 25473621) (lf 25473621)) (node (lf 199555) (lf 14315691221028) (lf 199555) (lf 199555)))) (node (node (node (lf 43851399) (lf 214327) (lf 43851399) (lf 43851399)) (node (lf 7661178377) (lf 6766276462525456) (lf 7661178377) (lf 7661178377)) (node (lf 34275686047) (lf 8739904949361718) (lf 34275686047) (lf 34275686047)) (node (lf 30726757) (lf 8599298724896776) (lf 30726757) (lf 30726757))) (node (node (lf 10611335695) (lf 209257) (lf 10611335695) (lf 10611335695)) (node (lf 23264578189) (lf 8737564460603416) (lf 23264578189) (lf 23264578189)) (node (lf 5912387943877871624) (lf 29966233608) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 25028547102764) (lf 15964432289812) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 9712814068605956) (lf 17068642594840) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 46486161) (lf 15420031537180) (lf 46486161) (lf 46486161)) (node (lf 59089609) (lf 55394412) (lf 59089609) (lf 59089609)) (node (lf 66973415) (lf 31180509240) (lf 66973415) (lf 66973415))) (node (node (lf 5155429569463331854) (lf 17479217511478) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202769947) (lf 7893828866436136) (lf 8202769947) (lf 8202769947)) (node (lf 59093657) (lf 55367736) (lf 59093657) (lf 59093657)) (node (lf 208137) (lf 6697148158074922) (lf 208137) (lf 208137))))) (node (node (node (node (lf 69253) (lf 214297) (lf 8175717235849264) (lf 69253)) (node (lf 7894515137982608) (lf 17068231525952) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8740173341) (lf 6556823253969964) (lf 8740173341) (lf 8740173341)) (node (lf 128667) (lf 16798746208360) (lf 128667) (lf 128667))) (node (node (lf 27017941639) (lf 222127) (lf 27017941639) (lf 27017941639)) (node (lf 31319216805) (lf 8949356815739920) (lf 31319216805) (lf 31319216805)) (node (lf 25953657505) (lf 8951424037201978) (lf 25953657505) (lf 25953657505)) (node (lf 61198023) (lf 11288812996620) (lf 61198023) (lf 61198023))) (node (node (lf 10876100105) (lf 203659) (lf 10876100105) (lf 10876100105)) (node (lf 62750385) (lf 8740313239693336) (lf 62750385) (lf 62750385)) (node (lf 61710027) (lf 29967308812) (lf 61710027) (lf 61710027)) (node (lf 62771889) (lf 14315704852516) (lf 62771889) (lf 62771889))) (node (node (lf 41758343) (lf 13424767036446) (lf 41758343) (lf 41758343)) (node (lf 64322197) (lf 6556134180149278) (lf 64322197) (lf 64322197)) (node (lf 14872050501780) (lf 14523743888422) (lf 14872050501780) (lf 14872050501780)) (node (lf 128635) (lf 16799538145390) (lf 128635) (lf 128635)))) (node (node (node (lf 9703941) (lf 199973) (lf 13494278719548) (lf 9703941)) (node (lf 10280714512909316) (lf 17070927179860) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 97855) (lf 7894516598079532) (lf 97855) (lf 97855)) (node (lf 30257295568) (lf 12116138418184) (lf 30257295568) (lf 30257295568))) (node (node (lf 7084555) (lf 216399) (lf 7084555) (lf 7084555)) (node (lf 61692587) (lf 8953892301238288) (lf 61692587) (lf 61692587)) (node (lf 55939781) (lf 8741143242129472) (lf 55939781) (lf 55939781)) (node (lf 65393383) (lf 13075519405068) (lf 65393383) (lf 65393383))) (node (node (lf 28089589385) (lf 21915252752) (lf 28089589385) (lf 28089589385)) (node (lf 16380783053966) (lf 14178781253660) (lf 16380783053966) (lf 16380783053966)) (node (lf 6020121941324106766) (lf 29972572180) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 125557) (lf 22858985514) (lf 125557) (lf 125557))) (node (node (lf 21649238665) (lf 13216730873896) (lf 21649238665) (lf 21649238665)) (node (lf 5588619561984091158) (lf 7472302250819614) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111255) (lf 14525355555882) (lf 111255) (lf 111255)) (node (lf 6885977045520137278) (lf 12941289091108) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 51718789) (lf 207147) (lf 51718789) (lf 51718789)) (node (lf 24606232199) (lf 7891764060893200) (lf 24606232199) (lf 24606232199)) (node (lf 34276212411) (lf 6768205708162102) (lf 34276212411) (lf 34276212411)) (node (lf 117443) (lf 12937530994696) (lf 117443) (lf 117443))) (node (node (lf 9432437527680004) (lf 215393) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14642600485) (lf 6766964731039768) (lf 14642600485) (lf 14642600485)) (node (lf 10890808901) (lf 8741145926484052) (lf 10890808901) (lf 10890808901)) (node (lf 29152843) (lf 8175712672446478) (lf 29152843) (lf 29152843))) (node (node (lf 7330465535302792) (lf 21917349912) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 50684585) (lf 17066889341980) (lf 50684585) (lf 50684585)) (node (lf 59089615) (lf 29974151206) (lf 59089615) (lf 59089615)) (node (lf 125653) (lf 23664318512) (lf 125653) (lf 125653))) (node (node (lf 12803069781130) (lf 17065558470700) (lf 12803069781130) (lf 12803069781130)) (node (lf 16257413673) (lf 6415398032922664) (lf 16257413673) (lf 16257413673)) (node (lf 25473609) (lf 14525357653042) (lf 25473609) (lf 25473609)) (node (lf 203659) (lf 8174891259944998) (lf 203659) (lf 203659)))) (node (node (node (lf 6977933276680327) (lf 208185) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6587435529) (lf 8947707548285968) (lf 6587435529) (lf 6587435529)) (node (lf 66944671) (lf 8951423500331062) (lf 66944671) (lf 66944671)) (node (lf 30722597) (lf 11428944694284) (lf 30722597) (lf 30722597))) (node (node (lf 38084235) (lf 204141) (lf 38084235) (lf 38084235)) (node (lf 25413638797) (lf 8738251655375896) (lf 25413638797) (lf 25413638797)) (node (lf 29178038921) (lf 14526151952392) (lf 29178038921) (lf 29178038921)) (node (lf 25168269071462) (lf 6626089265810452) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 40184453) (lf 24445217820) (lf 40184453) (lf 40184453)) (node (lf 10774259678340642) (lf 17070110579740) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 108115) (lf 14522669618212) (lf 108115) (lf 108115)) (node (lf 127609) (lf 14318926078012) (lf 127609) (lf 127609))) (node (node (lf 7824008820894862) (lf 14182433463354) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 5660817894048293914) (lf 7894103744345128) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 48733) (lf 15349993995324) (lf 48733) (lf 48733)) (node (lf 204045) (lf 6697972791801898) (lf 204045) (lf 204045))))) (node (node (node (node (lf 99973) (lf 211229) (lf 7331429738380336) (lf 99973)) (node (lf 22051) (lf 14183106911304) (lf 22051) (lf 22051)) (node (lf 21723960603692) (lf 7893829403307052) (lf 21723960603692) (lf 21723960603692)) (node (lf 24422941) (lf 16799551514734) (lf 24422941) (lf 24422941))) (node (node (lf 22722978441) (lf 204101) (lf 22722978441) (lf 22722978441)) (node (lf 15966585310372) (lf 8949631693648912) (lf 15966585310372) (lf 15966585310372)) (node (lf 13288409751712) (lf 7261750335934528) (lf 13288409751712) (lf 13288409751712)) (node (lf 62770855) (lf 6626363069977612) (lf 62770855) (lf 62770855))) (node (node (lf 10884489741) (lf 215971) (lf 10884489741) (lf 10884489741)) (node (lf 62740135) (lf 8953893374980120) (lf 62740135) (lf 62740135)) (node (lf 54629572) (lf 14522663851022) (lf 54629572) (lf 54629572)) (node (lf 62509232) (lf 16789606033444) (lf 62509232) (lf 62509232))) (node (node (lf 3361483273) (lf 14182426123294) (lf 3361483273) (lf 3361483273)) (node (lf 32798499988) (lf 8737565265909790) (lf 32798499988) (lf 32798499988)) (node (lf 48729) (lf 15349719791654) (lf 48729) (lf 48729)) (node (lf 128755) (lf 8174203796737060) (lf 128755) (lf 128755)))) (node (node (node (lf 18094597) (lf 208165) (lf 16380497287228) (lf 18094597)) (node (lf 60117669) (lf 17072537792608) (lf 60117669) (lf 60117669)) (node (lf 8740695583) (lf 7895066353897516) (lf 8740695583) (lf 8740695583)) (node (lf 52837) (lf 14315161690120) (lf 52837) (lf 52837))) (node (node (lf 19682827) (lf 214357) (lf 19682827) (lf 19682827)) (node (lf 6588487205) (lf 13214557419544) (lf 6588487205) (lf 6588487205)) (node (lf 60131973) (lf 7895894745720904) (lf 60131973) (lf 60131973)) (node (lf 65393381) (lf 11703823127566) (lf 65393381) (lf 65393381))) (node (node (lf 28089588361) (lf 11841665259536) (lf 28089588361) (lf 28089588361)) (node (lf 8737020433) (lf 12530044393500) (lf 8737020433) (lf 8737020433)) (node (lf 32132402831) (lf 14523739169812) (lf 32132402831) (lf 32132402831)) (node (lf 13096848487663700) (lf 14316510158890) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 14863981684872) (lf 17068646789160) (lf 14863981684872) (lf 14863981684872)) (node (lf 13081309170838) (lf 7895064474849310) (lf 13081309170838) (lf 13081309170838)) (node (lf 114375) (lf 15971283161130) (lf 114375) (lf 114375)) (node (lf 17556546632894) (lf 22040047652) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 10228231) (lf 203057) (lf 10228231) (lf 10228231)) (node (lf 86569) (lf 11564209944592) (lf 86569) (lf 86569)) (node (lf 50691743) (lf 7050093003833398) (lf 50691743) (lf 50691743)) (node (lf 124611) (lf 7331286930716680) (lf 124611) (lf 124611))) (node (node (lf 38083211) (lf 197987) (lf 38083211) (lf 38083211)) (node (lf 8199096845) (lf 8737289582694424) (lf 8199096845) (lf 8199096845)) (node (lf 14114132549) (lf 28364553770) (lf 14114132549) (lf 14114132549)) (node (lf 62772907) (lf 11428946791444) (lf 62772907) (lf 62772907))) (node (node (lf 13383187) (lf 13424765463576) (lf 13383187) (lf 13383187)) (node (lf 98993) (lf 17067426214940) (lf 98993) (lf 98993)) (node (lf 59089615) (lf 55394360) (lf 59089615) (lf 59089615)) (node (lf 33353319) (lf 13492950173746) (lf 33353319) (lf 33353319))) (node (node (lf 9998691925767188) (lf 13425310200886) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 10985779033828392) (lf 7259822969346088) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 23368217) (lf 28366657586) (lf 23368217) (lf 23368217)) (node (lf 208131) (lf 6909078489036838) (lf 208131) (lf 208131)))) (node (node (node (lf 9808650761) (lf 199997) (lf 9808650761) (lf 9808650761)) (node (lf 7663276553) (lf 7892863572529168) (lf 7663276553) (lf 7663276553)) (node (lf 8740698673) (lf 7050093540704314) (lf 8740698673) (lf 8740698673)) (node (lf 61196965) (lf 21511565324) (lf 61196965) (lf 61196965))) (node (node (lf 27824824975) (lf 201071) (lf 27824824975) (lf 27824824975)) (node (lf 12117892221068) (lf 8949632767390744) (lf 12117892221068) (lf 12117892221068)) (node (lf 8177645701663940) (lf 15352396292104) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 66969323) (lf 14313536385044) (lf 66969323) (lf 66969323))) (node (node (lf 77335) (lf 26886311964) (lf 77335) (lf 77335)) (node (lf 48064147) (lf 17483234322460) (lf 48064147) (lf 48064147)) (node (lf 124627) (lf 29973573668) (lf 124627) (lf 124627)) (node (lf 31779385) (lf 16792827258940) (lf 31779385) (lf 31779385))) (node (node (lf 30241275545) (lf 15419384053818) (lf 30241275545) (lf 30241275545)) (node (lf 25416263339) (lf 8738940997632040) (lf 25416263339) (lf 25416263339)) (node (lf 47643) (lf 25261293116) (lf 47643) (lf 47643)) (node (lf 208143) (lf 12942106982442) (lf 208143) (lf 208143)))))) (node (node (node (node (node (lf 17925) (lf 198933) (lf 12942899703856) (lf 17925)) (node (lf 30241272465) (lf 14182024780864) (lf 30241272465) (lf 30241272465)) (node (lf 8809175004832938) (lf 7895478133890088) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128735) (lf 15972899016766) (lf 128735) (lf 128735))) (node (node (lf 4758337233296296964) (lf 205119) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 23800925861) (lf 7048713514014736) (lf 23800925861) (lf 23800925861)) (node (lf 8740172337) (lf 8950049647657018) (lf 8740172337) (lf 8740172337)) (node (lf 29151847) (lf 21511591948) (lf 29151847) (lf 29151847))) (node (node (lf 54345359) (lf 218023) (lf 54345359) (lf 54345359)) (node (lf 50160299) (lf 8738938850148376) (lf 50160299) (lf 50160299)) (node (lf 8177645701662856) (lf 14522663326732) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 122599) (lf 11704364717092) (lf 122599) (lf 122599))) (node (node (lf 8138247) (lf 33328787484) (lf 8138247) (lf 8138247)) (node (lf 49637013) (lf 6415121812836382) (lf 49637013) (lf 49637013)) (node (lf 15725791765) (lf 15971281588260) (lf 15725791765) (lf 15725791765)) (node (lf 33484559065) (lf 26348673092) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 83595) (lf 210207) (lf 15968178829368) (lf 83595)) (node (lf 91811) (lf 15420862808142) (lf 91811) (lf 91811)) (node (lf 49641133) (lf 7260785578898476) (lf 49641133) (lf 49641133)) (node (lf 115423) (lf 6624438387743752) (lf 115423) (lf 115423))) (node (node (lf 7047339141565572) (lf 214345) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 10488934528992266) (lf 8950044010512400) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 101059) (lf 7473268886903872) (lf 101059) (lf 101059)) (node (lf 16267907625) (lf 6697144131543052) (lf 16267907625) (lf 16267907625))) (node (node (lf 9575653213215752) (lf 201607) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 62750375) (lf 15414394371100) (lf 62750375) (lf 62750375)) (node (lf 14919441995) (lf 15349713500174) (lf 14919441995) (lf 14919441995)) (node (lf 31255155) (lf 12941583743014) (lf 31255155) (lf 31255155))) (node (node (lf 9857674860046344) (lf 17064349200414) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 7664854567) (lf 8738252460682270) (lf 7664854567) (lf 7664854567)) (node (lf 36375) (lf 16795915839526) (lf 36375) (lf 36375)) (node (lf 128244) (lf 7330053738222628) (lf 128244) (lf 128244)))) (node (node (node (lf 39129733) (lf 207143) (lf 39129733) (lf 39129733)) (node (lf 10347921624810502) (lf 17484863044704) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 17062196767) (lf 8951009841290284) (lf 17062196767) (lf 17062196767)) (node (lf 58983) (lf 6626087655197704) (lf 58983) (lf 58983))) (node (node (lf 44906123) (lf 210267) (lf 44906123) (lf 44906123)) (node (lf 6051088909) (lf 6555171302161432) (lf 6051088909) (lf 6051088909)) (node (lf 54366919) (lf 8953899817431112) (lf 54366919) (lf 54366919)) (node (lf 65393321) (lf 16789064443918) (lf 65393321) (lf 65393321))) (node (node (lf 28093784713) (lf 13216054804496) (lf 28093784713) (lf 28093784713)) (node (lf 20899323729936) (lf 14591636559900) (lf 20899323729936) (lf 20899323729936)) (node (lf 8389164117101710) (lf 14313537183764) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65399525) (lf 12255731147824) (lf 65399525) (lf 65399525))) (node (node (lf 15481371) (lf 13426112888876) (lf 15481371) (lf 15481371)) (node (lf 8739122729) (lf 8951007962242078) (lf 8739122729) (lf 8739122729)) (node (lf 126615) (lf 29976719408) (lf 126615) (lf 126615)) (node (lf 31769153) (lf 12941301676068) (lf 31769153) (lf 31769153)))) (node (node (node (lf 39654023) (lf 205107) (lf 39654023) (lf 39654023)) (node (lf 7663276583) (lf 15412515321872) (lf 7663276583) (lf 7663276583)) (node (lf 34275686071) (lf 8950049110786102) (lf 34275686071) (lf 34275686071)) (node (lf 30724709) (lf 8177086256685064) (lf 30724709) (lf 30724709))) (node (node (lf 45423237) (lf 202089) (lf 45423237) (lf 45423237)) (node (lf 25413638827) (lf 7259820821862424) (lf 25413638827) (lf 25413638827)) (node (lf 5912387943877872708) (lf 14523736024072) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 25028547102764) (lf 12940775290900) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 3898878469) (lf 15415080173592) (lf 3898878469) (lf 3898878469)) (node (lf 50684589) (lf 15418957791260) (lf 50684589) (lf 50684589)) (node (lf 115409) (lf 29985161296) (lf 115409) (lf 115409)) (node (lf 65400503) (lf 25543343160) (lf 65400503) (lf 65400503))) (node (node (lf 10069198377858070) (lf 15419383005238) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8471737899) (lf 6556822717099048) (lf 8471737899) (lf 8471737899)) (node (lf 56994457) (lf 29980392504) (lf 56994457) (lf 56994457)) (node (lf 200969) (lf 8597928361883686) (lf 200969) (lf 200969))))) (node (node (node (node (lf 34315) (lf 208149) (lf 6697973597108272) (lf 34315)) (node (lf 15414813339792) (lf 15419385626688) (lf 15414813339792) (lf 15414813339792)) (node (lf 8809174868251802) (lf 8741140020903976) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108187) (lf 16797532743742) (lf 108187) (lf 108187))) (node (node (lf 22720877191) (lf 215361) (lf 22720877191) (lf 22720877191)) (node (lf 31319216807) (lf 6767925729979408) (lf 31319216807) (lf 31319216807)) (node (lf 11263474171670576) (lf 8951011720338490) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 27037223) (lf 11288799365132) (lf 27037223) (lf 27037223))) (node (node (lf 6581132813) (lf 205173) (lf 6581132813) (lf 6581132813)) (node (lf 46485135) (lf 8739900922829848) (lf 46485135) (lf 46485135)) (node (lf 106187) (lf 14525079255052) (lf 106187) (lf 106187)) (node (lf 66969323) (lf 12941315307556) (lf 66969323) (lf 66969323))) (node (node (lf 40185479) (lf 11841668929566) (lf 40185479) (lf 40185479)) (node (lf 64317077) (lf 8737290388000798) (lf 64317077) (lf 64317077)) (node (lf 6128982939130169364) (lf 16383598451748) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 17144231350488) (lf 31180511336) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 68101) (lf 218399) (lf 15968447265848) (lf 68101)) (node (lf 10280714513697314) (lf 17482447125582) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 99005) (lf 7050091661656108) (lf 99005) (lf 99005)) (node (lf 115297) (lf 11291504691208) (lf 115297) (lf 115297))) (node (node (lf 7048439728771716) (lf 210255) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10492234942923786) (lf 8951418400057360) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 11406618186253316) (lf 7895893671979072) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 6489412817325690920) (lf 6697968765270028) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 23794622093) (lf 219519) (lf 23794622093) (lf 23794622093)) (node (lf 16380783056038) (lf 12529507520540) (lf 16380783056038) (lf 16380783056038)) (node (lf 14918915655) (lf 29967833102) (lf 14918915655) (lf 14918915655)) (node (lf 64874163) (lf 16789874468902) (lf 64874163) (lf 64874163))) (node (node (lf 9857679021582344) (lf 17480961031198) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 15988453943) (lf 8738527338591262) (lf 15988453943) (lf 15988453943)) (node (lf 114393) (lf 28364533802) (lf 114393) (lf 114393)) (node (lf 125116) (lf 6697147352768548) (lf 125116) (lf 125116)))) (node (node (node (lf 43326085) (lf 199979) (lf 43326085) (lf 43326085)) (node (lf 10351222038742022) (lf 5921439209238544) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25954186935) (lf 8741140557774892) (lf 25954186935) (lf 25954186935)) (node (lf 6381115388755739682) (lf 6626774849970184) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6047406603) (lf 207763) (lf 6047406603) (lf 6047406603)) (node (lf 14641550861) (lf 8947708622027800) (lf 14641550861) (lf 14641550861)) (node (lf 54365831) (lf 8741145121177678) (lf 54365831) (lf 54365831)) (node (lf 120427) (lf 6626775655276558) (lf 120427) (lf 120427))) (node (node (lf 7329364009621640) (lf 15419373043728) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 50684589) (lf 12806265531420) (lf 50684589) (lf 50684589)) (node (lf 13040393745) (lf 16795911120916) (lf 13040393745) (lf 13040393745)) (node (lf 65399509) (lf 13492681738288) (lf 65399509) (lf 65399509))) (node (node (lf 49102491) (lf 14594746656812) (lf 49102491) (lf 49102491)) (node (lf 16255315497) (lf 8741138678726686) (lf 16255315497) (lf 16255315497)) (node (lf 23374409) (lf 15972895346736) (lf 23374409) (lf 23374409)) (node (lf 199939) (lf 6626366559638566) (lf 199939) (lf 199939)))) (node (node (node (lf 52240007) (lf 198969) (lf 52240007) (lf 52240007)) (node (lf 14107824679) (lf 7469963909544976) (lf 14107824679) (lf 14107824679)) (node (lf 50163359) (lf 8951011183467574) (lf 50163359) (lf 50163359)) (node (lf 28625477) (lf 6624438924614668) (lf 28625477) (lf 28625477))) (node (node (lf 9501844199707654) (lf 199021) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 25412589197) (lf 8948670694709272) (lf 25412589197) (lf 25412589197)) (node (lf 31325523593) (lf 14525078206472) (lf 31325523593) (lf 31325523593)) (node (lf 48883877932) (lf 21513689108) (lf 48883877932) (lf 48883877932))) (node (node (lf 9716662359303172) (lf 17476664491032) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 50684561) (lf 17069305270300) (lf 50684561) (lf 50684561)) (node (lf 30253879953) (lf 58540140) (lf 30253879953) (lf 30253879953)) (node (lf 66973367) (lf 32791128120) (lf 66973367) (lf 66973367))) (node (node (lf 25677872783) (lf 13219146793018) (lf 25677872783) (lf 25677872783)) (node (lf 16524801579) (lf 8738253802859560) (lf 16524801579) (lf 16524801579)) (node (lf 65385161) (lf 31999188024) (lf 65385161) (lf 65385161)) (node (lf 198925) (lf 12117473255466) (lf 198925) (lf 198925))))) (node (node (node (node (lf 71301) (lf 217369) (lf 12942912288816) (lf 71301)) (node (lf 15418974875792) (lf 17068653080640) (lf 15418974875792) (lf 15418974875792)) (node (lf 8202770973) (lf 6767929488075820) (lf 8202770973) (lf 8202770973)) (node (lf 17209720673434) (lf 31999188076) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 20573393541) (lf 198981) (lf 20573393541) (lf 20573393541)) (node (lf 31317117577) (lf 6768200607888400) (lf 31317117577) (lf 31317117577)) (node (lf 13288409751712) (lf 8741142436823098) (lf 13288409751712) (lf 13288409751712)) (node (lf 61197991) (lf 6626088192068620) (lf 61197991) (lf 61197991))) (node (node (lf 10884489743) (lf 211321) (lf 10884489743) (lf 10884489743)) (node (lf 62743183) (lf 8951419473799192) (lf 62743183) (lf 62743183)) (node (lf 54892173) (lf 29972569102) (lf 54892173) (lf 54892173)) (node (lf 62759601) (lf 15964972306468) (lf 62759601) (lf 62759601))) (node (node (lf 48053911) (lf 13425303909406) (lf 48053911) (lf 48053911)) (node (lf 64309909) (lf 6767240414255134) (lf 64309909) (lf 64309909)) (node (lf 16796599297172) (lf 28363485222) (lf 16796599297172) (lf 16796599297172)) (node (lf 33355371) (lf 6203878945082404) (lf 33355371) (lf 33355371)))) (node (node (node (lf 18092549) (lf 202021) (lf 8387374836385852) (lf 18092549)) (node (lf 45437605) (lf 17070935568468) (lf 45437605) (lf 45437605)) (node (lf 8740697655) (lf 8738941534502956) (lf 8740697655) (lf 8740697655)) (node (lf 30257295520) (lf 12253577372680) (lf 30257295520) (lf 30257295520))) (node (node (lf 11278859) (lf 221519) (lf 11278859) (lf 11278859)) (node (lf 49108619) (lf 11565283686424) (lf 49108619) (lf 49108619)) (node (lf 60134085) (lf 8952249476235328) (lf 60134085) (lf 60134085)) (node (lf 61198025) (lf 11015017736206) (lf 61198025) (lf 61198025))) (node (node (lf 23798817423) (lf 13421542128656) (lf 23798817423) (lf 23798817423)) (node (lf 90673) (lf 15415736553500) (lf 90673) (lf 90673)) (node (lf 6020685853485732878) (lf 14521860114452) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16271074901) (lf 12942120613930) (lf 16271074901) (lf 16271074901))) (node (node (lf 29167530633) (lf 13426111840296) (lf 29167530633) (lf 29167530633)) (node (lf 5588619149531696150) (lf 7894514719031326) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 108231) (lf 15349989276714) (lf 108231) (lf 108231)) (node (lf 17557085609182) (lf 13078728568868) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 51726981) (lf 208171) (lf 51726981) (lf 51726981)) (node (lf 48057991) (lf 8736188997316624) (lf 48057991) (lf 48057991)) (node (lf 50691767) (lf 7894105623393334) (lf 50691767) (lf 50691767)) (node (lf 120551) (lf 14311925772296) (lf 120551) (lf 120551))) (node (node (lf 9432439138292740) (lf 217441) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 8200149517) (lf 7048439709847576) (lf 8200149517) (lf 8200149517)) (node (lf 14112034373) (lf 8952252160589908) (lf 14112034373) (lf 14112034373)) (node (lf 29152811) (lf 12938348886030) (lf 29152811) (lf 29152811))) (node (node (lf 7330465535301768) (lf 13421544225816) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 46486161) (lf 17479207775260) (lf 46486161) (lf 46486161)) (node (lf 107215) (lf 28364587050) (lf 107215) (lf 107215)) (node (lf 126583) (lf 16791216646192) (lf 126583) (lf 126583))) (node (node (lf 8194894349) (lf 17068647837740) (lf 8194894349) (lf 8194894349)) (node (lf 16257413657) (lf 6556135522326568) (lf 16257413657) (lf 16257413657)) (node (lf 31769177) (lf 14526162962482) (lf 31769177) (lf 31769177)) (node (lf 205711) (lf 6626916315456550) (lf 205711) (lf 205711)))) (node (node (node (lf 70153) (lf 210235) (lf 70153) (lf 70153)) (node (lf 14105727525) (lf 6063276210278416) (lf 14105727525) (lf 14105727525)) (node (lf 8950050334534814) (lf 8741141899952182) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 26511909) (lf 11703822603276) (lf 26511909) (lf 26511909))) (node (node (lf 21378702983) (lf 207213) (lf 21378702983) (lf 21378702983)) (node (lf 25412586125) (lf 8949357889481752) (lf 25412586125) (lf 25412586125)) (node (lf 31325522569) (lf 14311926571016) (lf 31325522569) (lf 31325522569)) (node (lf 25166254492750) (lf 12114506833940) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 55915157) (lf 26221245468) (lf 55915157) (lf 55915157)) (node (lf 10774259140674578) (lf 17482429013020) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 43603) (lf 15347303339044) (lf 43603) (lf 43603)) (node (lf 16271600185) (lf 15968193531964) (lf 16271600185) (lf 16271600185))) (node (node (lf 7824008685366414) (lf 14593536337978) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5660817894048289818) (lf 8949634914874408) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 47699) (lf 15971287879740) (lf 47699) (lf 47699)) (node (lf 206093) (lf 6909079025907754) (lf 206093) (lf 206093))))) (node (node (node (node (lf 71303) (lf 212253) (lf 13080351243312) (lf 71303)) (node (lf 26147) (lf 15420057501768) (lf 26147) (lf 26147)) (node (lf 21723960596508) (lf 8738254339730476) (lf 21723960596508) (lf 21723960596508)) (node (lf 49759) (lf 11013942417416) (lf 49759) (lf 49759))) (node (node (lf 27017945737) (lf 206149) (lf 27017945737) (lf 27017945737)) (node (lf 15965644998792) (lf 7261194137665552) (lf 15965644998792) (lf 15965644998792)) (node (lf 25953919136) (lf 7472856570040384) (lf 25953919136) (lf 25953919136)) (node (lf 64868007) (lf 6696731814679564) (lf 64868007) (lf 64868007))) (node (node (lf 10884489737) (lf 217465) (lf 10884489737) (lf 10884489737)) (node (lf 50157199) (lf 11566088993820) (lf 50157199) (lf 50157199)) (node (lf 27970341004) (lf 15347297571854) (lf 27970341004) (lf 27970341004)) (node (lf 32004743344) (lf 11704633152550) (lf 32004743344) (lf 32004743344))) (node (node (lf 7656975893) (lf 14594742986782) (lf 7656975893) (lf 7656975893)) (node (lf 32795871380) (lf 8948671500015646) (lf 32795871380) (lf 32795871380)) (node (lf 45639) (lf 14525354507302) (lf 45639) (lf 45639)) (node (lf 128747) (lf 6204153822991396) (lf 128747) (lf 128747)))) (node (node (node (lf 9710085) (lf 197927) (lf 9710085) (lf 9710085)) (node (lf 45435525) (lf 17072546181216) (lf 45435525) (lf 45435525)) (node (lf 17062723127) (lf 8739491290320940) (lf 17062723127) (lf 17062723127)) (node (lf 54885) (lf 15964429144072) (lf 54885) (lf 54885))) (node (node (lf 37558923) (lf 221525) (lf 37558923) (lf 37558923)) (node (lf 8200149547) (lf 15413589063704) (lf 8200149547) (lf 8200149547)) (node (lf 8036632260609156) (lf 8740319682144328) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197001) (lf 12116139991054) (lf 61197001) (lf 61197001))) (node (node (lf 23798817421) (lf 13423421184016) (lf 23798817421) (lf 23798817421)) (node (lf 8737018385) (lf 12804923349020) (lf 8737018385) (lf 8737018385)) (node (lf 8389164252632262) (lf 28358766612) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 25579378755668) (lf 15965777612842) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 14864921996424) (lf 17477338463272) (lf 14864921996424) (lf 14864921996424)) (node (lf 16930540709030) (lf 8739489411272734) (lf 16930540709030) (lf 16930540709030)) (node (lf 126687) (lf 28364560426) (lf 126687) (lf 126687)) (node (lf 8989227831901374) (lf 6697971986495524) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 10231303) (lf 208177) (lf 10231303) (lf 10231303)) (node (lf 6587436581) (lf 11839088900112) (lf 6587436581) (lf 6587436581)) (node (lf 66945727) (lf 7261199237939254) (lf 66945727) (lf 66945727)) (node (lf 100003) (lf 12937543579656) (lf 100003) (lf 100003))) (node (node (lf 45423243) (lf 200035) (lf 45423243) (lf 45423243)) (node (lf 14645746213) (lf 8948395816800280) (lf 14645746213) (lf 14645746213)) (node (lf 10890807817) (lf 29972566024) (lf 10890807817) (lf 10890807817)) (node (lf 65918635) (lf 11703824700436) (lf 65918635) (lf 65918635))) (node (node (lf 40708755) (lf 13425302336536) (lf 40708755) (lf 40708755)) (node (lf 90769) (lf 17479744648220) (lf 90769) (lf 90769)) (node (lf 30253883025) (lf 58540088) (lf 30253883025) (lf 30253883025)) (node (lf 33353271) (lf 14317583900722) (lf 33353271) (lf 33353271))) (node (node (lf 9998691925767180) (lf 14182432414774) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 10985778093510680) (lf 7470929203451944) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 31765017) (lf 16795918985266) (lf 31765017) (lf 31765017)) (node (lf 209815) (lf 7331290957248550) (lf 209815) (lf 209815)))) (node (node (node (lf 9808654857) (lf 203069) (lf 9808654857) (lf 9808654857)) (node (lf 14107828777) (lf 8737288508952592) (lf 14107828777) (lf 14107828777)) (node (lf 17071677) (lf 7261199774810170) (lf 17071677) (lf 17071677)) (node (lf 64342725) (lf 12940773193740) (lf 64342725) (lf 64342725))) (node (node (lf 54338191) (lf 203119) (lf 54338191) (lf 54338191)) (node (lf 12942929384588) (lf 7050088977301528) (lf 12942929384588) (lf 12942929384588)) (node (lf 7614145052117128) (lf 16795907975176) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772943) (lf 6909076073117716) (lf 62772943) (lf 62772943))) (node (node (lf 6565395) (lf 27700010012) (lf 6565395) (lf 6565395)) (node (lf 63794867) (lf 17072526508060) (lf 63794867) (lf 63794867)) (node (lf 108179) (lf 14525085546532) (lf 108179) (lf 108179)) (node (lf 16271069753) (lf 13494560786494) (lf 16271069753) (lf 16271069753))) (node (node (lf 25946308241) (lf 17068651507770) (lf 25946308241) (lf 25946308241)) (node (lf 25416259227) (lf 8950047231737896) (lf 25416259227) (lf 25416259227)) (node (lf 42571) (lf 29979891772) (lf 42571) (lf 42571)) (node (lf 211217) (lf 8386822664648746) (lf 211217) (lf 211217)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43e9cda711807285aa10e73289463398b0e85fc966855c2b6394843e44b913a3e68fae4309016487a1561bb616b1c29ca643e9cda10f85d67269cd2369816e33685564268f9a477a145855ce7a1e882dd851cdd273454f3369843a85f50fb85aa15685185da71194f21b99ca21cb871a7169cae72983ae01c890e10f82b620d90f643e90fe3e68fa23ea90c242d901284586861e682d953ce15685185da71186e6728871a72b9ca624387ca731863e18c9c520a89c9208784ce1d394f222b94f5858d24e42d61473408442851615734086e67288442726843a85584861cb871a1c9809e7169cae7299cba711890e1f5a161855dc9a10e9cd2369872672ea15685b909a428872e1c68f9a3ea9c5a72991de43282b61bc8c82374615772687d6855617f05b8dd247791f33e6909a1554d373ef91f129ed24a41f49a33ea9085037c9520378a7a34d89a185ecda6154616f15da16d85dc68641f924a42c61730cc878985bc55284ccda6734501b493909d1b9d01a84c901a1b9843a44261231f387e272991ef1c29cb91b9e12247b901a143a10e73286e67369cae110a16e027848633e9cce3bf9c5a2c38ce602089463a0921e3eb913a259615f857883985bd1ee406850e8438a491b9d01a143a12271691ee72b84423408486027871a1c99c467299cba0eb82b61f2874a23d86e64308f9a43d8836165910b1829c99406d01a736910a85ac72672e61170ad86e5442e116731901a736910a1f2a1571c69ca5442dc928459cc68559c9a72b88f61d6843618586127359c5234680be12790863ea910a859cf6622550cf3eb90cd855d1ee72ba11673188f6724875a4069cda34084368489c5a11087ce8589c46027848612e852a1c69cce7298d120ada155858c3ae05b859620da15f153a15b85090f5845d01a7369c9210da1227169cae734872672e860e726859a856805e02780ae7119cca0eb816e337a11606b9ca63f782b61d387d63e690c21b9615b4069cda1c99cba1839c9a3409c9210da12271691ee72b844212184ba14a871a7339ca634482b61d387d6855c6e64318fa24208491854c626714614f430a14b49290dd474c6b21ae97b1406dc9247b844240691d2733852a33ea147843a145474dcae3bf8cce1378d124748d5584ecb022c39cca83ac94e02b8d0625f51d372b8efe333875a731a13a72991ca3e891e24858e72324870a72e9cd2376859a1839c99406dc9284e9ca68489c5a72b901a12e852a7338cce3bf8d128528b022c39cca25380ae341897e269870a35791d23eb90e683a87b9852dc92406852a7338d1272b8efe12e8436853a1492cccbca2cc614b33392123a0501b8489c5a47b9cae8439cca3398b0e8529cce3bfa1523a04fb73ed9019854c4de3448436484a14f3e6907e124614b47ba10e1108cfa851c4860278a49850d24a426613b10da12271691ee72b82b6394874e1bb90c23e6921284ea10e7328ce62c3a13f3be8e7984edcae1d38436394a12271682b61bb90c63e8908212e852a7338d1212461238489cd184dd08284ad24e431612302991ee72b84428489c461c887161cb9cba7299cda10f8e52336a12a1218ca633e9cce3bf8e724848f9a41f90c22839c9284d86ea1f187d6726818615c61371d2a1331869cc584bc43e00580b21bb874612d4a0f10f84de1d38a0d84ace5210fa12a72b612347b9cae1c5872e7299cda10f8e52336a122843a12b12e850e14a9c92733874e3bf8e724848f9a41f90c2283ca0e849c0161bb61230668a49847c60a724611b2898a4147bdcd21789cba1799c461729c9a05b8da615da11a716a11e729871a7368cda71680720eb816e369857637681ae47b8fef4678fed847c0720eb816e10e87d6156909a3e68fde06b611b369843a1c5872e72b9ca673687d63368e52156909a4288f9a3ea90f648490ca20e8e721e586e9845c07a25187161c69c5a73683ae2c381ae2598fe6844d22a44d610f11080ae3418485842cf0272b61071d39cad840d1e683fd22a41b4dc3338807e11a4193370819215c51c33ea91c232760fb14587267339cda3338d0e35560f710e80be12560f3496904d83bcb56415923a46155a71ea87961eb95a583adcba2449cad839c0ba3448495838cc4e3198f6e3088a7d837d23e836d20e45460d73138bd631b60d33138aaa2878a81833e0960fba0cb0e68059283cd121264a032838b6228060c72f88379830cbe20df4d674949175358cd6631e8d6182fcc3a2c583b682ed17a48e904182dcc360ed8c6282cd03e49491a582bcf3e33060ab314898e2878aa62a060a73d085622158815828c98e2a2609f3d18f75826ca1e28e480f0d68803413925a40847ff41791b6497438306385722008c2d0dcc3822da8371063c7fe0638571202c80e30a8809825c3260e583ed824e0925ad88265a4609320a8832614608f312838a2fa608b0e783e52fac87a8214b3b2bb8b3a2fa8b19821c3120f3608330f8c426674183060818a30b607f10c8461) (ReplayFast.packedGroup 6 0x1f5c00672b8692726843a00384ba1b99ca2240a1221d285521eea14a426401f1f59cba1c2801e7294cc71a49c9a10e87221c99c5a73682b63948cc6841401f0018b321459cce1a49c9a10e800e1c887267169cda3948cce8418f9a42691ba155801e32761070018b3272b85167338efe33384ba47192123578e7a269a1391f5c0062cc85167339cae00384ba1b99ca224387d61c69cda3338efe1a18d5642e99ef48a91cd47bc64e2cc417b1a49c9a84881791f5c6927269ca61f5817b1b99ca205e9cad431c3a60e880593e8c0b20164b331a49c92726843a003800612e9cae8418b32729874e12490823e8909e43191ee72e87d667d8c9215451ef1a49c9a10e872271682b61bb8e521c99cd92ccc6e672b9ca22cc890e47b4b3367ba1062cc86921b99c92726800e00184ba728870a72e84761c59c5a7348da68498f9a42c90f61a0a13220f612710e907e426849600485553f8d24e3f86107001846e001847632380061a49c92726843a12ea1068519cba1c287227299c5a84982b6004a159851dc923469cd63228692726843a003a1461548556848817285b9cc5851c6e67289cae243a1060019c921a49c9a10e84ba426909e3e68fa243790821ee848e004a126729871a3be9cd9841c69272b8c8a7248d1a735875a7319c9a10e800e8418f9a426855605ca16d841c6e67289cae0019c921d39ca61c29cba243a16a7168b3200384ba42c90f61a0a10684cc2160eb81d2711417b2438692726843a003817a1544b33003a1864268f9a477a18e2cc8c7a85161071b99ca2243800e20f4b331b99ca272ba10672980061c29cba243869200384ba861909a3e690f61c59c5a84c9c922cc9c99863c0061b9a1864268f9a43d9ca272ba106729870a72e890e1c59c5a84c86927249c9a00384ba3228b3383d9c5205f8b31861e13205886927249c9a10e800e00184ba15385568488c8a36b9cc683da17f735a16f1959c5184cc1621a49c9a10e800e4208fa2427a132155610705886927249c9a10e800e84190823e8909e431854e15587d63249cba1c89c5a72b82b61d386ed841c162849869284161271a49c92726843a003800612e8c8a323855642790a23e88faa72b9082432874e849848d841dc92726843a00184ba841849185ac7168419ca5856c6ee84d848d3e5cf96009469300184ba1b99ca272ba15a243890272e9cc61c887261c29c5a7369ca60ad8e5210fa16a724874e1bb90c63e890821a4849185adcae1b99ca2856890218c9cc5856e16a731a15a10da16a7319cae003800612e86e6728863e714a176487616b85a8f9a41f9cae00184ba1b98382724851618e8e4585ac00e00184ba1b99ca242c8685732c21e1a059f710d874e1ba59ef11b8005487c38202f9cc61a484953e7cf9e00950c348a90fd28cc43612484961d880be731863e714400f1b99ca20039cba16c9cd11a4cd1a1909cd50e0c4361d684921238d1a02f9cd61919c51003c5761b99ca21c89c5a487800a003805e01c80827119cca73485867268726736870a7298e5272b800612e86e6728844267c99fa06181d20858a3273483823678dba73599ee67d869242c8f9a43086ee1d2874e731a15b18c9c91487c5761c89c5a1b99ca273485b61619c46726809e06181d2085870a72982b61c99cda7348cda72b818600184ba1b99ca211099f267e921e2c39cca28c83823678dba73599ee67d869242da0fb3e891e237259f7394843e3368dca39c91de1e58cc567bc726736870a7298e5210f9cae00184ba1b99ca248492163e68fa243090b647286ee1a4874e1e5a0fa724521f3949cd2336818611099f267ea1564049cca28c83823678e7e47acdca48690fb48a91e540dd21649391c9404c9463398b0e2594fc72f18b2d331cf9a43086ed001c6e67288442001857633184860279c4616d9cd1331c00615da10e73289461b99ca23318d027349cda16c9cba1c8870a7169ca672b8b0e020a17d3f0d24a4304fb73f09035001c00672b4faf3088a41376cfb64884b337119cba0eb883d001c6e67288b3272e890e43e9cda7348cda0019c463eb9ca61c59c5a0eb883e37691013ebd0fa7369cd23368e523eb91e63ea921a2c24faf43e9cda7348cda3774ddb3eb91ea3774b0b3be8e711f7d13a1f6d20248740071b99ca22cc9cba243809e85a85da726843a0019c5a1c59ca61f5a16e05ee15a20e40071b99ca22cc9cba243809e85a90fa7369cd233685da7268da610e819a67d99ee0018b0a37691de4788f9a3e8909a42da16e15587da1f7817a05c8c064638fc63ff82461a340071b99ca22cc9cba243809e85a90fa7369cd233685da7268da610ea18637391de4798f9a3ea909a404921a1558e82001801a1ec82dd862c64e731618743e9cda7348cda36986e6728a183373868685891e185ac6e6110848633e8e492ccd0fa73686e6728844267c87227169cae85a809e17b84868438cfa7329cce2c384fe3bf97be2cc97c585adcae1c29ca61c89c5a)) (q (ReplayFast.packedGroup 6 0x3ea9c9a18f921e7144fab20d9cc63709c922cc8552419924a72b800672280e272884e6849a14a85f4e5f2f78f19370c8367318b321549066492909a0019c8a10c8632193864a8639c992ccc0e23ea9ca120ddcae0389ca2240800672284e610c9cd233885aa1a1845e1ade16241a45cf43f909d154dcae0019c8a0389ca2139817914fcf0235540e30388006722860e726a186038860e726853e0019c8a1868626724a14a714453f038838372b800672284c21869c91038c3820388006722853e72e87fa8619c9914fe106038c3821bd80e1039d0c241b40e303886aa03888f20e087c6039884272e8b3205e40e71f185ce72b844e0019c8a13084f67249cce34b84b618286b600a803e7268e5e428909a48a924a41b90f623c87c60019c8a10c884272e88360749c4601d83ae11aa14671640e373185ce72b844e0019c8a67c99fa14f8552370870e72e88f660b97b21e6875a1e784f65729c9261b9cce2f98d2e12d862203980e27358b923b18f6661c4dc30019c8a1739cc614f85523709cda33a83821f19cae10c9c5a1d0807e1fe846a7269066492909a39797b25ea879621e87925f1970a568831a438cbe60de4e5f72b800672284321309c921879c5205c854d370dcae113800672287121c79cba23d982e5ec879a1d6879e13d95ca724986e7338be60de8d2e0c784b5154c6f60e0453f0e09cc61739cae14f9c921d686f672b890660b453f12ea13a72683821f1800672284321479cce33586227358dae15490a248a906e117438373185ce72b8dc212e838272e88f6841817a419924a41f86aa61187ce854438314f8dc273183821c49cae7339cda3bf85ce3c5890661b892a71e453f0018dc2731838214fa10a734438312e9cae0019c8a1479c921d6a15e0e09cba24187ba3be8712736438372b875a0019c8a10ca10605e9066492907e48983827264dc33979cc61739cae0019c8a10c90e2130a11e7249c9a1879c5205c8dc272e88f684187ce571854e1e6909e188924e73591068594dc33709cd1438dcc6173800672290e2726910a72ea15a861c592734615b1739cae71e892a24197b1442e1061f397ad438dcae856a13a8419cba41f924a419800672284321c4870e7369c5a33a807e1194e5f73190e272ea1064428e5e726a13a847dcae0019c8a130a11d397e10672b88f61738006722843267c99fa1f397ae13084f67249cce34b861e714817215386224279cd6493910639787468594e5f5eb844e60a84b61e7804203980e261587062f98e5e2e4510b1aa90e272ea10672b9cc623d85ce61187ce726910a12ea13b05e9066492907e84e510b72b85ce84188f60019c8a5ec984613087ce4429c91438d0e2734615f10c90de439924a480907e41c84921238c7a0008465438dcc672b800672284323388dc243890de439924a480907e41c845e119a10a0009c921d6848d370c0067229cae10c84c2724861e714a10a1829c9a369817215590a248a906e370870e716610b0019c8a1649109438dcc64389cce84280067228ce20cd9cc672b84321179066492907e426a13a7268da6857875a724861e85b9c51857c9061ed613b8569cad842c0067229cae1649c9a856860a4219c9248a91fe84e50e30cd9cae0019c8a13d90e21649c9a856860a41f9c92492875a437a10a1ef50e372b800672284f6338833610c845e419906a492924e41f909a438a10a1f087be21ba17a854e15a72646931c38379173e1521738692726615372ba1527268006722843215d9cd233885d2711807611a9066492907e856615372b800672285768579c92130a186852a151849cdae849615f72b80067229cba15d8432187861a7149cc605ca15d863dcd6714a18b36ba16d05ec006722843205e615f23d87ce857614b02f8432862849631e8c8a117a14a85b618b10c907e420924a4939066427845e31fa16d861c00672284c215d8432731875a1a49cba489924a419817b05e845d1a4c5760019c8a10c85ea734869271161471c7a145440d202440616f05c8555849cd1a849616b3b38bde3658f1d856c006722860a1839c9273184c20e0522741f909a48949672518965852e142419513f467913d851ccea73651f329e90651a4cda605b91f21a4613b38a9cd67348d1a368a1333d98de9848cd1235761070019c8a16f9cd1489c7ce154854e322801212751ef2518b0e25851cf41a90ff85886853efc3ae3314fab0019c8a3e6c5aa7344f273688dcd331c16608781a52ccd06e48a90fe20e47d71309cad1a4d0660019c8a01d86911b9dca21399cad1a4c006722843211a817b3389cd1007c74a72b40072cc8692726801e36b9cd63229cae0019cba1c29ca6331874a862400f3ef9225001c6e67289cae2438b320078c8a31f80061459cce72b800e12e86e6728868642e8faa3c091ce355401f0018b321459cce0078d0e73587d672e817a47b9cc51f5c0062cc9cae1459cce1c99cda3bf870a729801e3439cd61f5a1893c5cf162d98f25) (ReplayFast.packedGroup 6 0x474a2224d897c63888b5e2d98b9686f94ee863970a312838a0c4a22a5f08bd22f68bc25ed95a25ef80f61e88c3a0b49ca288c8359863d3625f184065f08f8286397c986fc3fe86f9709388e22e5c2a1be53ba22a5f0841256893625f187a22efa22a5f08c4e0c4838a3128c6a89097ca3cda23a0d49022496904e82183ca21a81da3888f75890d3625f187a22ef83123128892821904e2b6925a5ed902288fc0f60d661bf4d897c6105840a5f095a23e087a25f28f36315a23a86f97ae22aa21588ec2d25ef885e88dceaa3d4622f4d897c631684065f08f825f28f36230a215888d65a5ea97b288ba2225c28b664d897c65ec8f8605797c988bd3625f197b23e397c2822cc4e86551d359697aa4d897c6822970a312838a0c491d22e5a2225eca22e5f08bda2f095a25ef87a20b48c3a0d49ca288cd02239a925a413a08672488865eb622f88897b288ad3625f18f825f2a2273cd885e3d562232e583124d897c61e5a08e413925a4088f8e5f08bda2f095a25efa21f0b48351882cc4e31b51d388291d288297b2883c85e250620b4d897c688197ca3158f8e88262074d88f865f1608b59693625f197aa8818b6a2e5a20e5f08bda2f095a25ef83061e88c3a0b49ca239aa1e25ea95a20c193625f187a20d49026494903e5eca19a5eba08a3e197c9883cb6a2d993625f1a20e3e0a1c65f262132b98c71881e21288197ca886c8c23168f36885ce163dd6213316a20a883d3625f18f8e5ec6207316a206882cc6e5f062074d88f825f162034d897c63e197b1822cc5a236a08987fc2ee2cb4a8b2b08a8987ecece3c65c932129c9182bcd7a82b61f73c58d7a35aa1f387b8cc23ce8f4d87bcf3e3d361df316a1dd87acbaa2a88c614d8d362879ce96878c85e3d761df229a08943fcaf243f57bb0b88059418d12a418536723787814d8d7b23a58f165ee97ca4d893663e297c22f58d7a35a8f1a3b0a0af82b8f4d876cc2a3d461d7415876a874d23a43661cf46aa1bb48e902986dceca3b08cc1865cace31a5c933d08f51486d22a48657bb5968e9686597b23b18f1a2f597c230f8be65688b622f797b65ee8bca5ef8c3272497ae42691a6494903e0e3a1b686e83b95eecc562a48a965ee8a1e872ce1229f61c731588c20f98c2a3dc61bf0c1888686f61c3318a14b852904d86fcbb230f839285783cd86ece962088f5d86dcec63a58f1a2f98bca56882d25ef61b32bc8b2d2c9c96a2c961af0c49ccd86ad12667c83d17a6dece2439e99869c19a0ef429b0668299868caf22c9619f46d91b1865ce963b1a1963c6619b0e3882a0ee61973b18c563a58b962f98bca2f595a25ef97c230c8c3e3cd8f523dc882221a965a0b491ce5c288e623697aa5eb87920c1838e0d4a1930eea1674899025473c38a0c091ce0f3615f20083513a3c302733415f31588ea859415b056802a057424f075824d3a1cec63158e863a38f36857618f230a165388ce225ee61870b49c532bb9c5185fcec685ecc56859cf363dc61631bd8811857cf6e856cdfa3818cc1854cbe60dd614b49691a1851c39a07983e1728cba62bb9ca184ed1b2849d1b6449611f2f78d8a3c8610b4969255841c21a0ed5cdb3d08f55735c8ca0cba08941fc8ce41f5ccf31288720e483cd72ed176494914945ed23a45e5ca32c68352726d1764949025724cf463b18c5622a8f71714cb1a45e923a41083b9711c3220dd59fb3a18e8e33059f346d905d489d25240f521f413925a44551ff21e87967b351fb0e2a08e473c3ba442d04e4969039441c31a82250ff2f28b2d43dcec6430ce9e427cbca3c6509b2ec8c61118c086118508725a8b29350c7ae2ef835934fcd4234f8b9141fcf463e6cede3dc43833338ef6355401f0079ca20019c8a3e6838141bcce23744fab15a8cc1370d1b640c43830079ca20e09cc60019c8a72b84e624091ce05e4b3306181d128ccfc241947d741a924e42d8689177d06e48a91e6373455f11281861778571007c01e322855e7358b32734455f3689cd1007c38273180e27298a32007838273180e2729800672284323709cd6185862218b9c9a7249c521f880be05c855e428922a42187d61234dc3323838273180e2729800672284323469c92182861e7269c521f8817215790a248a90ca1ba4a337348b3228c9cd52ccc38273180e272980067228432185862218b9c9a7249c522cc876202f90a2268849d28cdcd20e09cc60389ca60019c8a10c8a32493909e2cc9c9a184860a7149c9202f8762154849d2ccc4321f8859285e4a330e09cc647ea1311b9c25e07445534218f6648a91fe37a4383154800672286e60e085530019c8a10c8552724861a18c864e1929ca27269cd6714857a86290a220dd22a41b8179154c00672285527269cd216485527268006722817a8529066714924a195a12673545530389ca60019c8a18386427289cd63468a3241f924a4198f9a05e40e30019c8a10c9cae0389ca21398b321549066492907e3709c9220d9cc6))) (q (q (ReplayFast.packedGroup 6 0x1df95ca611838e49598723158f363b18f6e38498626758bca2f798666178a9645d59d73b1938e4e299d5495d5ca2ec838e495982e8b98bca2f798666178aee0b491762a48a966188a1e28e8a42256819a82f51770b48aee2ec8c3630f909a469925240f91760ee8b1a20897cb39a8f5d495cf325728bb230d8c3e222879a3af83065f2902240a925a48e925646a8f6a4268de22a4a2d61af950a87a985e3628e35832cec6828cbe68b859d73a18f19454d1520e659d3362918146ccece3c851833a58f15454cbe64e2938e40cce9604be2023c68f163b0a0ad046c3f20c68c5a1af81f60aa83e2046812e0e5a0c90e6c77e89f986e0e691b261a8c4e57287b22ef97aa61780fe82898723cd90325cb8f9a596982e542815a3ad830667599d25f29c72408902e496920e46091522d5a2ee897898231a98622d98e1283860a389f986e0e691b261a98460e38c463cc95ca1df97aa61780fe1ec8bbe2b38c4e31a8bc26198aee30e82d20d29022409925a494918e40f917630183b62c58a12066895a28f565b313840288451b35728bbe6118f8261c8f3630d838e388cf563d3882239a8eaa86198650e6c39a61ba27e1df8e228a69869388d8460e38c365cb8f8261c8f362eb8c4a4e2938e46c950a8ac985e59698622a7a1c2388565b3158e122638ab63db8f768288a7e28a86268638d7e39151b33cd8c565cb8c4a4e2938e2679862388904e49691a23188a966178f5604f8f4e3a28ea61caa15a8318b8e3db4e233cd8c568ab982e2a2cede596499f3158e123db8b8607f8a890e6c39a88b98690e6d86e38898723cd8f9a60b8eb61df879e2eb8c3630f938a4e3839a542a292617899e6188a9e31891b246d92423d38e6a3a28ea63c1a15a3528ac638d499f3848ab626762932eb8c3e3cd8d4e87aa29246c515f3528f050e6c31a0fca0c20fc986e2eb8c3e0c6985e0e68ad645762bb2f3a2cd457cf3661b8f9a60b8eb61df879e8c5915d3e6cc5a2398f99457cf368c19862617898661b877e353a3123788a66457925a48ba2b98c5d38e2848a4228e8f4e0718eaa3a9897d8c4cf36316a30f23a8f758c2cea63d363073168e1207e8f6e2e18a898bfc24a13e8245267cc5a8bf439b2a48c5a4e2938e2a5986207e8a1e0f88a8229083960e6899e8c0c1c601662ff083a0a18becaee2c54e2361ba22e38848d72358f718bdcc4e31b8c6a2b984198a9c7aa1e995d98a1c2d27286283489911986ac67e076a1aa247503357283020e28c4a0f18bbe8a99022409902e40c925a494920e46d904e40f915249083ce21a95ca1ec8bbe8a18c4e8bd8b662f08f72619987230e82d28a088220ee62f75728c4e31b8c6a1068a922b78abe617986203fa2f326189d58bbd7aa2ae985e89798618bac2c65eb5c5330e9c518b9cece8b8ce963c662df3b18f198b6c0a60bd62d72a48e418b4d05687487713ecc0264678fb18b1cf428b162571bd88c685883a20e9a2558b3ceaa53b62cb0c083518b1c8d688562c33128892821507f315907d8afce163db62bb3c1a2b739a8f4d8abcc4a8ab62b32eb8c4a35380fa87a8aa246891aa496923a413914e2758b4e0f3886a885a1fd8abe0868aac86a88562a70c087b25f262a306683b5872c98e872629f48990018a6cc4e2f6a1958a5d25a45761633d08852858629346d8f4e490a28f39a8f058a2c08a074435f3d08e963d3434b0d78b420d2628735397aa61762833ac8f5239a97aa3c18d4e617622f31383fa88b6217315a21589fc852736627b86e911d2cbcaf22cb4b272bc8b25421caf2421625f3538bb603e89862a689d5893cf86628622b3e3a21f3e298a5881cb6a2e38f19880ceca35a8f1187fcf8261c57cb0d4835a0b182d203f98666178fc72bc8eaa3f14b2f3a48b2d5f1c1f610b57c32e9a21d5c2c31a31683f20f8837e0dd81e65c257bf3a58f5d5edcd6a3a58f115ecd9fa3d757af3a590fd5c2c2e28914e233e098691dfce22217877d388d7b25f08c4e388a2065f28ede3cd965b2388f71568c2d20ee54ef2bca1fd1dfc77e5f293633cd8f551dfd7c25ef93625f18c468808412105840659695a253b970a2ef83020e29cda5eb888e0f3904e49690225ea97b603d834e0b4877e89757c35f0a22a89342e70bc82e60166277316832e0e783ed89ccb8a2e1878189bc6ba24c62570c8877a1e08b6689184ae0de82ea01657bf5ef885e89557bf895893638888ae895477f2f097bd1dec77a2e3877d89acc3a0b4a2670c09ca1898cede85e625f0b182d25efa25b2bc8eaa2cb5cd73169cd5895d7b24d897c689595a21eba24e89694ee8828bd25ed815a03d9c71896e24a8936257893a253313a22d893d7b24d897c63e397c1830c13e830624b313a211891c12e0468059890c6de25048b73158f363b788b63dc623b2f8837588cd25243c50d749690d588bcbda31b4e1f387a18d888c98686fd25a4608b55863ced23b68cc15eacc4e2b68bd231a516b4839169474cad62904e235ea965a) (ReplayFast.packedGroup 6 0x3108a6529bcc4229b446710c8465116c4321164fa748a8fa53f4d22a3f4518f493918d3e7d24e3e751bb493921544cd24e44c506b4939069467d24e478500b48390093eed23a3ee519b48e9235456d2524565187496918543bd25a43b51134449209465d112476514344491413fdd19e3fd4fd74678fd5443d20244350e748090e5405d2024054c9f4928c9d3e5d24a3e5519349291f53fcd24a3fc4c9f46e8c9d463d1be3274c074668c05462d19630151874638c05456d1923014b574628b553eed1862d54a1b4568a19009cfba0094fa73e980258c7cd12126c436126631b0c483cf31283cd8c3cbb2318cc3e3184b272f18b252facc4a2fa51b32f991b18b5cf3688562cf105a24931bcc5631b50130209011862c43a862609f315a09d25fc94e25f4e672be8e65063c44a06342c32bf82c1121c44212144b711184b531ccc4e31c4c6b3138c692cdcaf22cd4b2b2bc8b292a0cc522a04c773138c7515cc44a15c4a873148a8529fcc5229f4a8f3148a8d3dfcc563df4f6f3158f6d3ddcc563dd5c8b0019c89729c0e2729470711387050facc5a0fa43e331683e10f9cc5a0f94f733158f713decc563de6277232a275064c44a0646097316a0958afc1fe83462af3528f150fbcc5a0fb62a721a91b58a4c3ca3008a69873c306426cbb230f835a873909988aca1e290621f0228149870cf363e661ab3498d99865cea63d7614788c9051849cec605760e3316a145277c9de2e4513737490fb43e913582fce6a3c560bb0c88379235cc563d188d5733e1920d2587b0fe9cd5441cc4e0fe910546dcc4a0c083cd44acc3a0b4a199436ca968bc4a8b3cf8f3a330450b0e6a27e1df8a8a1428b5e2d98be62f28bd62f7912a83890d9453d23a4534b172bb82d2866a0ba2c5512b61e985262495d643cc0fe1e9a085436d0da1e98f8a57750db44a8f8a887450b2a2850a413cf3640fcec6870502b3628ae21af8e492cbc91e89e8359142c50a6748a89142ca8a0e6a27e1df850a43c904e46d90da0e68a8a1df8b2e8bd8c5a8654b2f21d882a0e390f261e95d603fa0866248e922cb82c60d2902640a925248e903e44783b2247819a19f9512675cf4e2b58fad46dc39a2a2850a1dfa27e43c99d6413d04e44a50f31e387a68b995c1413cc363e29882577a21e03f8b2e0b19ccd142ca8a0e6a27e1df904e142878e822a2e660e450b1dfa27e0e68a8a413850a436e08a628450b1dfa27e0e68a8a41399d6142a08a21d8c4620a838e5cda2e660e90da2fa866e417d05e849891d436d73621d8f3231188ee60e8ebe2fa83124149056417925248e91b643c90da49787ee1dc8f6a15290971228de2197450b0e6877e89f8a8a41399d621d8f3220a838e88b987a4e893a6495951219f80fa2479116446911e496925248e90ee40f90961fa86e23a5a2ce46098923528c3a142a19a11482c61cf59d78229851413d04e1e38f8a82f504f44aa22a20a8c3630f99d63e298825cf8baa86a951a1afa2928b58c62468925a413a08e82f62932ea93b24ed8c3630f8e023868e0e62399fa2a58c62468925a413a08e87e984188ac87621ba0bf8b99841675e0be20a8c363e293b64ec99d686acc3e19fa1ea84e891d44acf8a6164a8b0e6a27e1df8a8a2d78b6644aa0e33cda2bd454e282247512b4548bd2612504b44a9049454d15288aa2928388bc28a9a21e3e195da61fa1aa625621f5779882626a1ab03fa08730e82d2733c34a859a199454cbda6124a8b0e6a27e1df8a8a8a991525eaa0867339852824838e8bba21d733e0868a98c3e3e398560e3882a8bb973a21ca30d543c8223d451531df839a2a2a2a689f950e86a91528bd987a61497365758bba03f83020d6880273361ab88aa2f6838550f8bb839a88a8c5a865a0e12a2c39a89f877e543a08686a8a8a5ea9852824838e88787aa627621f5ea98525cd88723128f363158e163db8ede60ea2ae2fa9512887904d2a2cf363158c3e3e398565ce838e20a88728c3878e2a2983d8c3d73a3cda21638588e260f8bea8ab904e545a21f496867e88762af2b8a24f1af8e41887d11624761ab0e6950e8bba0875ea984b6129877887989d612cf8e893550f0e6a27e1dfa0868ab8c568c3987a61f984a31b8c6a88b87aa0e3882a1038aba5cc950e61d8c4a21ca1a98c3e2ae315a1968c362ab3cda2a98c4cf36870630f8ab8f36315877e89f839a8219852824989e1ea8bb68bb973631288723858f6e3ab8ede60ea1ae0c4904e415925a48e9116461891e19f95128b3899e62498862bb89862d562ef3cda2118b8ce8a8accea685662af89f839a821839a822a0e18a4d8563e19859838e24e627608788a91533cd91523e3987d454cf8e454838e8708ede30d8c3e60f886e884973a821904e49691a287aa0e22679515884cc56385a30d870cc568af60e32ea8c3630f8f8e3188a9662260bf3e29881675d51a495cad604650cb48a90c9454cf8e615439b0e6915261a91772f5a089454d1520e6a27e)) (q (ReplayFast.packedGroup 6 0x3c7433f87a985d0b3d5ca61a8bb230f875e001839a0d1833e71e81426178a3e1e896828c882ce468898a42e821612e86da1a59ea1262daca12ea0fe268845a78a852e1449f167958ef28c7898a86f4a3f0b187ba61997ae61b47bb61a95ca2ec8a3e1ee875e30c8c624698d6684c47bb61a986e1ee8a3e30c95ca2ec80060e69c7a318814246991aa6178d77359914e86e8b1a0d38e6a2d3a16d1eed86e28f986a30c8aee5728bb230f875e001839a4e2938e03b83423189dd646891a63598b1a8be8e6a2568ce6839985e26c89c686f9f163938d763618a8a1ee87567af870e3d447bb0e684ba39c87ba00390e90a7c38a48a83ca06681d60a74eef2878a7d39bcbd631d4a3f57282d25a047d33008a691d7c0067b5433b0c982c1079dcba274417b0b1a259001cad65a095ca1d7986e2ef839a0798006100972e0e2830205e87a260b833a46d905686e834e0b182d261981ef2f0a25905ec0065a081e61d7986e8c984025cb838a57283022ef835a408a0f20f383ca4098d66489a1ba31282160e68aee30e82d28be9cce07b83b6256807a09c816606a8a3e3fa8a12440918a1f48839001c1e65a095ca1d7986e2ef839a61a842230da32246891a646aa2964898d66453a1ba3bb87a260b9a8e0d38b4e0bf817a6198af23aaa276611838e0ee8822001814261780e33c089d5001c0e2001873505ec4ba2c68e6e3bf89d66178142729817a28c86ed6a3d5ca1d7986e61a96828c891aa45384220798bbe0b182d26198eaa86c8b362f1895a617a1ea2744eef57296828c891aa86e914e30d81e61d7986e2ef839a426834a2d382c60b498663aa8b3672b895a05089d261741e75a0875e61b81e6100972e8c995ca0c0838a31280ee2ef839a2bb8c3a0b481ee5f087a260b88e6617833a46d90524188d668be8b1a26c8eee2d5433b21a833a8989871239cbd231a433b21a888e8ab984507bc38a408902683c922684541e75a095ca1d7986e0e6938a4e3986a1088c3e8c89f7261981e61e8982e3aa81ee0bc82a3239a1fd07bd5ca0d083464688bbe6a38fc6781985e3bba1ea86f41e70e686da7dc98662bc95ca5a0986a8c891a28a5842203b875e61b8bbe4e2938e8108b4e0ce830660ba276611838e48a819a0a89dfa07b81e589dcc5a0e78f4289d8c2e07581fa2848a6a61860437dc9866572968261aa32246aa1ba468a296108875e61b8bbe0d482c63f18eaa86c8b666178f8261c8f368c18f6e6188de2261a31629948e70cb88e63b784aa48d81e707982e57dcd5ca5a0986a8c891aa86e91a635991a230d8c3e03b875e61b8bbe085839a2bb82d28be8b1a256806e39b86da7dc83423bba1be26c985e3648a017dcd5ca0b4839a12e97c20c182fe77ea0121a590ba83f90ca11686ee7dc8716810632b726834d8c9e2926196173128878912ac4aa85c43a70e982e58a4cbc231a61333be8b1984bcdba15c4acb3cd8f6d267cf36267475f84ba2922b2875e5a095ca2eca32246a914e86ea2ea84c632330da30d84bc75e2f2a12e8c862af128a16b1bd877984bd6821d7a3262b295ca2eca30e46a914e86ea12e84ce16a0d3612f8ba875d365c142365a1322824acb84b8aca8a4cad261a616b0e695ca2d3830660b8e9e85aa2ae6174acb5a0875e84b95ca2ec8c368c391aa4538bca2b28ab26179862261a2918abcbca3b38e9e8688f1e2568d4a273612f5a0875e8c980ee0e695ca84b985e2eea2ad8c9cbca30da3218abc75e2f2a2ae8c8cc6a61a62af03b839a1d7a12e6178c5e108a1ea572a30e46a914e2f2a2933a7a1a225689ce352a18587ac982261986207ea1cf2878a81861ce923c5612f25aa0e51d7e12e0a5828e1d7968257298660b48c3a2e9839a2b48aca2ac986a61798628c3898646a914e86e89d60d38d4a0c18542128982d84be18684b61cb1288779861c75e5a095ca61982d230e8ba60e6a30e46991aa359914e86e8b1a0d38e6a2d3830660ba16a617a16f8ab89d584ccb863c761170f283b6075819a845475f2b5875e84bd86a780cbd631a475f03b968257298660b48c3a2e98aee0e68c3e317a30e10891a246991aa359a1ba8be895a839985e26ca12e06681c6096922a0e3984689d982e0c197c286f875e3af9872236a0960bd9e0184bc39a03b8c5e10881f6845c6ae0a860e73658a01833c98e27e439b0e6968182dc79a87360af0358b91496c976868525335aa0ad493cc428a451cf31291cd492cc3a861523b111a12d48dcc5a833522b30fa0b5485cd0e84c520f16794f1482cab6872520330fa1e9118ccee11851f710da16d478ccde25951db10fa11546fc4e283943d331283d1123c43612346ef10f86ed1bac43e1ba46f310f86f1125c436125449f10d849d124c436124455710e8555153c43a153455b10e8559257c946257496325189612c7caee2c7445f10c845d11ac43211a4a6b3108a692c6caee2c64b132bb8b110f6cc4a0f643cb31283c90f5cc4a0f54f6b3118f6929ccc4229c4a67) (ReplayFast.packedGroup 6 0x83c91b682f886a0af98515a1d1aa86e91a648982d230e882221283ba0e39685541d5061e895155a1d856839982959fd8a68399841590c8c285f525f0838a8d0aac2aa3574dc3001a34e105840652f964255c968e2bb8ba65ea968645d9696370967a22d969a3ac925e8c1967d497cba62bb83023128f3282f888e41599f23ee925e26089863da968a378a3532ae8eed370d7aa5a180f60c08c4a3ad8dc21d78d4a35390221dfa1be1b589865a28aba3868e458c1c8428c1634f0019692879a2268cd634b3a1a17e2488f5d8d1caae390633b8ce98998d0cc222a2898e3828a7d8cfc8ae89b4d774698d7646a633b3e098958cdd6963e096998ccce1a8cbcaae2a1621f034a21d8cac95630b49af26b8f058c9d19600963170f3886a24c63071aea2db22889318b0cc3231862af3848a7d490cc324804dc31e88eb61d79022370a0f249084aa3c1967e39a9c9189dc8be3dd626330c908612a625b3488cf233061630e7a1610afc6f6858873a1cd82be8b661ff128853987ac47a14e61b31298535869e0f282f46ab1aa8931863c60a202439b076839a29b618707683c982fc39282f60b70c1830254183fe5c955d382d95d22ec989182dcba62e695d545bc0f282d42cf4509079001c0068a682cd3dccf6e3dc8de221a916e29c60cf0e2a2c161cc38a0f3516f45b90620f442cf0b3a2ba001586f0c7815161ac17e0744f473d18f7d619c98e29f58630e283b9617cad639258472e383754e2cc2629042cf0b3938a61a568336391814e2d85e6198c322e69682833938a4698c622a48a966188a1e5728a42028938f33f897d4e2ce6a30c8b9a4e2938e4898d662c4895a3a58e8a3a9986e3e098723cda15a3d58f6e20888528639846288838e8698a45833c0064e2938e3d38f3661c8f8261b8be604b609b07683d160bcbe63638f21080c2020828059572caae826550b4718d55421e14a3184a033cd8ec63db42cf61a98665a0850a28082ce00181460dc4a035a0850a3648006051986a619908657282cf0b18d9200181462f88c322e68ac62828a02263895a618a2fa35991a63188a9e0b39509572c006426c14683150872f88b8a0c68a0a2b88425300cc022c64ed78be8c0335991a63184bc720883c1276c47601644ab22183928c6439b30083c905ec86a3dc400712a8006038cace31c4007001950a61a982e61980e22a8a0ce2f1985d038c39a61b968261a95ca2ec8006542a32246a914e86e817a276985e03d834e0d28b4e03849db001982e619896b2f18ac6421896a3b5417b5729682001950a61aa32246a914e0e6986e60b986630d8bb20b1817a2f18eaa6178b3603d895a27489da2d38f02426439b60b98660e68d8e861582f61a8006542982e2a48aa22a7985e618a0aa2878a4228ea16f05f9acb25c81d160bdaca61b9682572a32246aa1ba839982e87fa1333cda1173b788e23dc5acb5a095ca0b48c36001950a0e68d8e6b2900646aa3224808a922a7985e6188bde263a0aa2878e4a2908a0a075866e06680ee09060e70c187a25f060cf001950a0e68a922a88a9e6179862364896a83360bf22391b5361e1ba36160432e383e57dccd8e3c549d726181da2758d85781e32a2c649d745389d5734cbd288244ab00184aa2b3842d72ecb4e0d65ca73088a456b2d5ca2e9917a82f8b1943ae1320d24a3f032814d20dca8a30b44ab0018a3e43a8c6a2d9a29261995ca54297aa61780f6780986e0e684ba6b2968230e82d2729982e20d84aa025808a29244ab001839a05388de12a48377229cd23388dde20d91e5729cbbe0c187a21d79ca24098e6a3598f4e8be8c22714c95a28e5acb00184196a3cc22290972f28e80a225f50eb31a8b625ea985e5428a9a6188a1e8348a4228e817e02881d13bcd50e0ee4ed728e8a4a289809a0744e9f237a171393ced61bf8e65388c56e2054d970e783ed361d056459924d28fc00610b49cf8638f6d1eeca8a3d5475f0c187a20d6433f2618a690b9cd560aad18e47240070aa80062a48c720aa80062a4839a572938a4e384025cb96820e286da780986e2ef8e4a31a8d8235c8bc22a298663d58f4e0b4882239a9c510aac39a1b682e661b986a0018a92572833e6178a966188a1e1ee96820aa8a42095875d262c3020e283c90aacc362ec82aa07e972e0e28f8261c8f3638847bb001986a0cf985e2a5986228782e661b8a9210881fa1d7ca86384a1fd0cfc39a1b680062a48d9239242f3468a0f20f242e70018a920e68d8e0b3c6da39242a32f0a2090a7c32601640072b5800631c82ce1ee9866572986a2ec875e001839a77582e661b87a260b96828c891a246aa0f286e82a25cb83020a780ee0d342a30bc938a4e382a10b9c2ce0019dd61ee9866572986a2ec839a4e2938e5a0a32246aa1ba0cf9c7a0d3811e0be83025cba0e20b9433f572986a001875e1ee98660b396828c891aa45391a283c8bb230f839a03b83420a7972e2f28e9e365985e6b2a1a2256833e86f89ce3ab8d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x84b62777599f8e1639ff9899e26616585ba7d46267750858a74a404300a80420bd5d5f757a266800859675a626716685c674f5d5f8189fea1679d5d898c36a0526223888a2627e585b27df626316885aa81862237d7a03e16fa01d1b0c6c224c620b217869e24c4c032e68c01871cf0275542372e68235857caaa31a6147104a20984bc5c27d1611f061a12d82dd6ba0689535781e0b20ef418f0648dba0638c2d0f0c59277743b30ec8bfa0f05ca33498ee53a8cea23d34a6f29b9acb2fc8c613f7cd923f74a773928a7638e476f2b18e4910fc43610f876d2ffd05a45a905631281da2618fba2ff8a690d4cbbe0d441eb07a81f20164e1f3878f75391cab63848e456a3cd5a465907967ce326356515f39a915d60ccc2228e57cb28e8c223d3573316a9f495a2e1461fa56870e583260f942cf0b3895d0cec3960ce567f3f591d5202cf8263a432b15888090a7c32a0a755d303d83494e0c2d22e9838a4e055cf8828b662daa1c5571cc42888558b3858e39541cc3a0c1a2854e5cbbe03d875d4e4c98683b53830c4a15e8c6522f15e85aa1689ff92cec58a164a02d26dcc3289949af2eb93810d5caee26b917245f8d6686f8fb648c835626d8f052c7c30285791b526bcaee2ce8b1e48b83564088fb686f924626b522f26c89c686f922e3c153870c4830656653832e88bbe589532334a8d262e4531f58a8bb266a483f33c8f5d039c45e039883d4adceb23ad95294acc3060d4527f3ac8eb657b527b3ac8eb663c52672ae8c71228c8a215888153fcd01a42d4fdf2638ab62824d771de871614d40c300180c235d8bc60014dc33a58bd604b4d77624a1e66258d763e0989935dcf364e6939e21799f23b48f5e3a9a15a89d40c300180c22f1c85e26ae19626a4a572ae95cd26ad7aa2b39a8e3d548ab0c0a0be4158efa86e97c10edc85e8cf40c300180c22178f5e57495d60ed95c222d95de22a95d5249cd6a3c543b721783b65778f5e22acf823a595d90edc85e4ac92b63cd99f23b48f5e8ac8f76230892622a958a39095c62a4a26108de14a8b040c35748dc200180c208d83b68788e6a26a8822212924a0e3985126ac2d230e95d28788e6a2c6917e3ed83b6229989e26a83fe22c95121aa877e1ec80f20d249ab0ed88a662795d210797361b7968a3bea2a5229ce964e893a687d43b70b495d230ea1e60ed83fe2178f5e39a8b1a35991a63188f822a493ae4ea95164808a9e3d5987e622a1968d043b7879841e1b7885e3d78e6a8a98f825ce42370b48c3a00183b660e8306229823662748a70c188a61e696821df48a74e893a60b48c3a7288e6a87d43b700183b626a83fe35d82d230e8f922958bc61e687a2878877e39a885e1b58b1a781893245f8d66229904a46998568d78c61295c2d230e97c22958f82409882221292260ee838e6154f933e0951535dc3062f1cf8260f49ab00183b610782161b7a0b626a8bc68a9973a1e897252f1cfde00149ab5f08f82408983e5cea0f283343b70b48c3a0ed83fe26aa0b635d8e962f149ab0b48c3a26a8d762f18e6a2c69e0635980f2469877e31886d63638a923924bc73c58d8a35a8d7a4e5939287c49ab3a5927e49ea1f50edc41e085a0b63a58f163638d6a35e877e0ed879a26a43b70b48c3a2bb97c2408902686e8d6646aa2fa31883b626ad3824e1a1f10ede0f23118ebe833a1be26a902a5cc40c337082d25748c3a0018f9203088b662898a60ed83fe5468fde2c68d664698c624808a922a798826238a1e82a95ca29082066b243b7107973e1b7838a0c083b68a940c30b48c3a030983a627830608dc7a23fc40c303082360c1a2ee610423730e82d2499931e2c69e0645f8d6603c8fb641291a61df967e31886d623082362f189314c7ce6a590984262987a22178a55499c3fe82d95063fcdca23f7ce6a8784a570b48c3a5f29ca1030c2d230e841e08586de82d80c25cf973a5c98f361e8a2b672840c30e2a2a6030983e0edcefa5f0885e4999021030cc3a4c78c628a98e6a590838a30f82d230e8aee59f98a640890264c88eb683ca1be4898fde0f280c229583b63fc816607856433cd8f4d4c7c38a4689686499e0f28c54f930018dc257482d230e8eea60c964222d8ece847988235d951a0ff86de4c783028a98f9239a92663c58fe236393228d858334e993a28d298a1590c00637095d20b48c3a60c83fe590951a35d99d262058330018dc25748eea0b4841e08586de82d931e8a98f9239a92663c58fe23638d8a1df93220d397c203f879a60c53230e28c3a408902683c922635983ca0eda2fa059807a06a531f5cf931e4c8a3498d8e3621df4d7703d92022a88d758d8c0fe0d3635f08d838e0ed62a70e282d230e8b1a4929172208a0f28a989318d6cf362128f558d5c8ae24c61070c0838a2e982d230e9e062c6917245fa0f2412a1060f2634f461903967cc8be85e4ef34098f3639a92263bc402745080255a3c09e074568b0c0838a0b48c3a5f09ca24088e6a) (ReplayFast.packedGroup 6 0x33e97130278485563cf5223c870a563428b6c29b9a13c828a679558f3158c5a6b19aa66af88ee13087766aa4f5309b88f22df8c4e2e08c5a21aa3ca1e28782128870e5c495123d487a61089abd544cc4e2e08c5a2d7a41e0dd4f533158f52220887257e4f533158c5a5638876567469323ca3d50a2c8f28fe426f3d4826e8d2826e68686923d488f29108c1230395120a2a3be6e3a3710a2cc4e2e08c5a2d78722108a3ba109426f6868f5223c8c4e316828a09b9a010a2da1a23c8c4e316826e68686923d488f2692828a2419a550a2da160a29a35686e43a1a4cf52686869268b9ac66af86262469ab51a4c8f23138c5a6d5869209bc26e10946936d59a3e6868f5223c86926955b5768f9a1a3d49b568d2da4a2469a416d5c8f23138c5a8d29b9a10982626d5634b23c8c4e316a34a09884258d2c8f28d29b57214a3da3158c5a23ba3b61dd870a6b99aef14d877d68fda1a3d488f268f9aee8efa3728e58c123039b566e3c7168ed863e2065b578efa3da670877e19285356bbda4a693890e6905a3f23ca3c63d4826e69289126935a1b3d4a43e6e38c4e31688f2109826e2419a49685c58e1839a3d684ce521bc55135449a1268d9af2160863e6bb5a13169858e690863e6d555136809a16682857a18f9a113d4d5123d49a1a3168c5623c8916915a3aa21488ee2df8b8212887861c2a45214d63ab23c8c563138c5a2d7885223ba2e68ea8f86916cf8a60763ab3158c4e6088f8e6094f5354488f28e888f25449a1a1a48f51707dc1e1194f5323c9a1a303a3728ea871e3d463ab23c8c12303a4590a2cc12303a3aa8f1828a8dc8716916dace1838819915e36a686a45623c86918eacc4e2e08c5a2d787228ea645768688f291584ba3158c4e3168b5e214842610888ee8b9a45a6b999c234b8776913813e1cf8cf2366645b8f68b822d787229128379915cc0e6c487263d351b70e491b5914cc4e316842604e8421912ccfa912644f3138c5a0da84218dccc4e2e08c5a2d7a371912c52e911c0921216407148a405676d9da17085ba6ff46933138b823168b5e21484228e886926b363ab108a3a20de5acf2df8c562e08c5a8ea5a1b6b39a262419a196b3dace910db8e6e6a34b2469bcd6e3c90a2419b8d707c0b66b5e44241d5acf23ca3c623c8c4e2e08c5a2d782160a29ad66b38076707a3726b588f22df8b821c38782214a3c9707dad66b388f23138c5a6f399e613c80b68d29c1e33a846610890760cda4433f581018d2cc4e2e08c5a2d7872a8dc5ad76b59bea2449bcd6b5c8fe2419bc56b3c8f22df8c4e2e08c5a2d78852108837a1c8870e6c287828f259db6c085c66c6551354486be6769ab561dc5828d2551368199da6ada43a54482226b3a3da38c9ad62df8c563138b5e6af8f223c0987590eda068f099da6ada43a6b1a43f2419abd90ec8f22148b7e3158b8231688ee183861a6ac858e6a9870a1e159db2469abd544e3da3158c4e5468f8a5444fbf01c8fbd670d9da6709af213c99c9670c4fa13999c1676db8e6be84ea676643727c815190cce8a330642f53494d690acf8253364276f384e66c264235b396d23e096d58efc2628f14917245a3bd907c42609c8379906cd2e12d641703480ca1986413219856217d640f3ea85f5902c1da68b63cb3158c5a8f2a40a8eca3af8eb9775902e3ca3158c5a6ccd7466339b2722398a96b9dae66e39af21309b256b9e40a6b984e66cc640b13384be6be520f337920d901cd2e900c0d212d63ff36985558fee3a26b163f7453a2f18fccb7e2e087898fbcc4e31684213fccff21a363771cba3758facf8259b63e7086a3e302d81011ffc7fe3da63df47ca38d8f6c8668da63d78f19ac58f4ccea8f3ce5239c63cb316a3ca5d0c88221f88765d063cb3158c5a8f298b621c97518f2cc56316886e21e97618e5e3966e6491724489166e363c73138c5a10963c36b089126af63bf6f1891a6e557133158c5a5c48c56316a3be5c5888e5ff63bf3158c5a21c88765c863bb09883798edcb7e3158b8231688ee19287858ecc89222297558dfc0ba8df63af221990d8eac8ee18687858e9c7e21d286e98e8cc4e316828a109639f05c85558e6c0ba12663972459be96f5cc52316817e6f5506f368906d8e4cdae1555bd70959bd56a3ccd63439a8e117638f02fa37d8e2c0be12357135f9971222097ed8e1c0be125617785d84958e0e176124637f34684958dec0be34484958ddcc0e3d463730de84218dbd1a28b0cb9a8b0636b3038f558d9cd5a8d8d1964245bd703282116e7ccda3735b136c49bd66e384ee6be5b136c49b9e13d9af16c4c4e613f9b118d7c06a81f634b05b8dae1a28ff2155634331e8c8a374632705b85558c5cbca3a4a1a1266ce0a2668a7d25dc97628e62b327b8cf6025897d852cb3e2d38c6285283cd353ceb63538f058a9dd4a7d685c280b59f739499f58a1c03601381d189dccfe3d741570238155387e17a3cd8e1d84be27684b9d3a1649d2184bc59e)) (q (ReplayFast.packedGroup 6 0x80dcede3db5e9b220887a63c5d471289b0170dc6be1985c1f3ec908d705dc16641888264c5c1721c888e65b4ee703f835934fcd3e12d41c332c8cba3b981c1703c6ba2505c071499b856ffc3160165beb3ee91896f3dbce223888663c5bcf64c889262b5ba32d98b6a1e15b9b1b389416e3c0ca0525b8734085e65c45b6f0c0a1856d8cba22ed9979273ce12273520b34391c1391ce1a07f8a85273d20a3918c2228a8d7e2735b5711f86056d0c46e87f493b1ae89396c6c4b23515ac3034815135dc4a235d489f22786f624ca18e1de473311087315d0c87a21c98b5350d7426b09761200c8720c091b62008d416c4c8c685a5b0b7d98b3a7f75b0311b8535070c9522bd8b9106dc1b607080593dfc6221868f7d265c1f212b89956bec60e18287891c0c7020b0c3160b05af32d68b760dd58472d9984503ac31e03a5ae711384461e15adf808a0362c39df1265c99603a5ac321c9ac1045c0ca0228151044c11200081156b3c8e23b7832285c532b1d0873239587054c9d3264ca80596b1c87621b96ad31dc32e23783e92afcabe31d8b622da8a8230983e16b0c86e21d97516a3c4ee6a34d4f1e78d4d618c87e8ec531f160a32533fc08e89846c321686c1300cc323004b3b15e8b39228c9ae4c7484721188a11d7cbbe1d74a1b30d9861252c94a2864b2333f8b211ddc51a1dd48cb232a161482cc56482446310c84616afc07a4784ed72e68c323b55a6b0c69a692cacbc22ca5ab72f6a145573c4065735aab3d0885288d5a6b0fda1dd681c39e3169a05699c39e0f8437f0fc831a0dfa0e28915a5f7a688f623e9e91695cbc28685a4f00e8caa692c5261215a4330a8f5566fcae266f469f1a7a35568fcd9238e5a3700e80520749a2f2b599c145ce1a645c5a2b0c493cd689c45284b85be8995a236829fe616a9fd1682c57a164a019681cf4230b59e7223a099676caae67059cb2a499c3253895628e59bf253895204f8be227f590f6438f8e3e29495643d42e50dcf8250d57f3253895629157277519d5a1619d355c5c8663d7558f30c9e068b0524b2b581d136dc52a6804c532f98af62548ece0c88b9108dc2360f34c1321789350d4c7ae0d44b232c8897d2e0cba649246933488db6330428b089a3e109bd8425c9888e60a415709ba3da05580060a286926e59af216f9ba11a4e3da05580060a286926c085b26c6469309ba3da05580060a285a21a4411f047a1b12dfce0e3808cc11f3d4365078f8250b428b0a287ce8dda4528dc4b7b12887851f3e3da055800609b9ab66b085b26b7456f659995e3e099610a2e3da055800609b828a121809e02980928dc9ab66b085ae681428b3038d023d6426f1af86ba8f6826e1838156001a3c61f39ac109bc26e6f3a3da05586ba001826e31686b21af828a2de86121829a566d0856e5c581da53d4b7b8f681561ae800609b8c520a297f2182856e6d0428b6fa8c123039b6e205828a1659a251f3dab21669add15bc4de13084da7039b0a91299e509bc15631586ba314826e6568c5a5dd87ce1af954e8f1990d09bc7ce66f86ba21a81563048c0e3168b7e670a3ca5d188122058702184856e09b86be3168c4e10a958d09bc15631693364cca3da0018b7a2e099ca0ba871601680ea89181d209b59cb2e08b5e0dea3a20dd59c321aa3f12dfc6ba21a81562df8b821e2889221a8c523048c0e8f298be205861618486be54781da3d99a6566fc6221828f666e1590f90286126ac558f6af875a6aa47cf1ae8c12303886a15288162df8b828f287ce1e251bf64399063e099091f3e3da05580063048c0e21a854a205862218791be56387ce70186be3d98c523158c5a5dd995a076954d563cc5231695135d598fe07686be54b51bf693859a697426f6769a2268285be68a4157055a3c2055826d3d4c44e1128819399ce6633041572148155302cdc63304a3310d91bd245ca321bc477709da21d1a4dbfe6e585aa6c04157055a36909bc91623c826e09fa3c50a2dc1616685be6db9b0a06185720278ca6121415709b88f23d481560cd95121c8872a1dd9bce6c286920a29a360859ac609c825a679958e695477709b88f205595121c387226b38776670a44e6af9aa61399ab51ddcc5a31588f223b8b822df826e05595121c3878612886328ed9ace1ca87220cda3da313877e1dd842609c82163029afa2469af1302da3630299ca690958f01a9c1d302c57a2469b611ddcc0a6a941573d4826e23c8c563168156563870a1c4870e8fb9ac623b87761d19a6a6a99aaa01f9a36119906629e848e02e80be66f9bd668b5a3733a8ce270d558f0558f5223ca3da2df8c563138b8231684226b19ace23b878612886321df9ab66ac85866b74c0b6ad857a6ac41573d488f23028c563138c5a12e958e1c8870e1089abe0a29ace23b9ae66709b1212b8156685c9ee27c8a390a2e4260a2558f12e826e23c8c563138c5a108958e6af87aa1e99a16686d63a3e29631685e3da2df8b5e3a58f1e1cf9a03) (ReplayFast.packedGroup 6 0x7d8c754e0c87a1e4938193dcc3a0b4887220a91cd091c0f62a68245417c8721e5905e12a43db0c48ebe22483d929cc9862a68a71441c8d24414e4f3ce8e4d93cc2d28be64ef3a48f4d92dcc3a8f55a573aa9a5507bc2c607b4d972348d9592acc4630e8aee0e3912a3cca34d699c31a0fc9a650dfcbe60df624704c8379838c31a0fca0e292aa245904c5b672f417b3cd8179853c13a0de60af371a169829c91e4878e8d2f7cbde2825b1311384461de570b3349709204cd1a36ba4b5203ca7a850a0f632291f51bdc4968d88d550e9c38a076880d0afc8523d086f62319b12204873a0af84ae0e948db236a17d6e6d68214258b321e887262c5867113844a207555f3ad83122218bb607683920f6cbfe0f6555b0c7a0ad33ac59e7cf470333a8701555caee44a95434128b554a5c27e09783e12ced29648b8b3a7f552977d69f8e1619f4537fcdfe61947bf1efa14e931489f0198cce2718b0e258a4123574843210889d370c85a6e6493b22e89392f1cdc255092962f195554a5d2965578dc28899541537cb668c4529737095423e0a1e655652930e7a0a5370cdc255592964a48f8a3e3955e45a9559370cdc2537a4e793980e193ac8664d860a7234a0a5215cf422158f55939c8f20f1a29a1064dc39398dc255664e73e1a2ee5574dc34a5929237064e32dd8b5a0de64df06f81ce01664db0cb97c70f997c60fb64d71a190ba268a38d8fbc82a8fb491731f8c922458469302caf62be8c163068c091f7cce61f74cf733d897d8e7cda68e764d326f895d1f7cb0e47b87de3a050d3434800e39c61ff428a0fe432a1fd2b7c9ee2b763df8f78465933dce23769cf5899d9422a6995184bc03e00b815177fe12e89985c61669d15779dde601f808677f5de777980827e064cb0ad82dd931ce521bb64c33358465927c74e92764bf130846592ed09242ba4b7125801215564b330a83ed92bc88247352b31e492b12b7ccf636648e72b788e5894c40e894623f2eea23d92ac26a0e583e161bc37661b8371929c5ee6804ddb0ad8b0e39482de3768e7d0b6c2b60b664a3110844614d649f29e8fc28e68c8e1bb649b7b39e6a1f89eb124fc8ba24f64970e4831222183d9924c0b6018821a04262a73328d122728d59748e2a674854ef2f394ed45cceaa87848ab2e98c3a22a91728f54dbf36f8571923ca9208d493722c8935915ceca3b08cc267ea455922ce1228041a701c83ae069648705981a97dddf567dd84d67cc62a7921a2a616885a675962a79219d5216ea2a5921c5be17085aa7525d239219d2274685c68a95d2316c9d21921df6674a85ae7e3648378e9db62c39e2591fcebe1dc647b1a98b7e38e4b4721997bd297cb4629791592afc1fa2af41ff38681fd2cfd1a22cf64770188cca5c2c9c62574e6f2b98e6d0dfd70a0e5837d647c2d22c757430b491cd496c3223b39ae545ace865904bfb2fe888e21c99592fed8fe220991d2cfc3d60f48b422fe439b8a5a0f20e64a6f4168a6e45a8b3e29c4e9b3a68bca4964d435d08d412afc4022af4d4f2ed8d4d885c8be8854c332e68c316d8cbae6d8411709581150d5cbba0d54bff2a68bfd679c88e0e481da2a799e68529ac991acbaa2a881da91a64733a48b2591bcbca3a4a1f98dbca9e919a36d91ac9866b264672a7a451918cd8a3c5524f2a781da2ea920226191a26b2a2964935d2316d9d21917c0f66024a672848de22994c9f3278e71047c6ae047479b03c879a0d6645735e8f15914e29683c81da1f4c3d60f48b4e1f44b8b2e28789913cd7e35b8cc18cacaf68ca593b2a79939910c3222de643f049a0b92accac628e4733113873104ac12a83141ff07f8ab22a1ca1e2a143530c0835130ccc322c444a712980e990eca1e2ab8a4190cc67a19f877d909cd9227e632f287a32d907c1d68ccca1e8cc641344c91c90e6c1da0e68b4e29c4aa72878aa6619640b22b86a96b2d05a83c916a4689aca29a597765d8fc66664bfb2fe8c6129bd05a83c916a4688a6d8abca1e2aba2ad8fec28209f8e49562c6be56263f32388f7e1e250c712b80e9388d0c638880598fbc82e00163e33cd96428b88f6d8f5c2d22c663cb06683b11b1c1ca21986c58f1e2321fb63c35fd8f825ff63bf1649e6d8eec06a33884652c8c0aa2c863b7341897d8ecd11242463ab03f88010e8c2e20e862371a8a2355d0c8825d063a31af8e168e5cad6390432b1bd8329265c4d28df4333075a0a9048c1220cc899546be0da46b637702682f51b1c46e1b186058dcc46e90461cf2aca1cd8d5c1b617c634b5c9859e16d9fd1203c30220383c98c9c0ca01662638a083bd88dc56217c470301a84650e8c3a21c04c9f3279211887cad629261ff1bc8c8211a61df0e499e586cd57211b956d213c1a20ef432b231884e0ca61a73f091d96c9c8926c94fdf0518fdd863e2ba66b61871ea87965f64f4719d8249233cede2338f4585acea690c61632aea291851ce1a2a1609b2ae988d6d0c69a6d05d471a69d45))) (q (q (ReplayFast.packedGroup 6 0xdd9e76337800e269803e78389ea00f9e0e00389a60dd9e76337901e43f9e8a15da51279b809e68085b21219e7e7988ca23bf850276f87167998e5239c92124888a7a3f0913e2839e3e257800a01ba4c6719874690045036809e7e020850143fc57634089ea121809e944501f0dd9e7600389a600f9e0e12e901e79b85b279885261439c6678f806e02e9ada3d7901f0dd9e76337800e269803e27a9e0d39ec08247b49eb27a87220209dbd0ddc00e269803e7838576341a10e12e9e6a0dd9c669129a4a1449e7e7989e3e3328d1216c8d5a79b91c61c9870a29e8fc27a29e663948a0d0ddde6a00f9e0e15da10e12e800e26983767a2872e1c9871a76f9e6e79980660d185b20ad9e621439e3e02e95ad0ddc03e78380ae15da10e12e800e269837678f850e145a50a7989e7e94185b23bf9e6e35887224759dbe3f580660d1a5390ddccda00f9e0e15da10e12e800e26980ba0dd9dbe01983460438fca3f691962c89e661c29e6e16c9e6214a9e7e3bfa1212c8c2b69274377336803e783857684384ba00389a61c8871679b9e6616c874e798852a79f8efe344a3628c7400f00f9e0e0dd9c660038e7a12e852a1439e7e78f9e6a3328d124079e7634180ae25f8b022c89e8a3bf90fe1c59e661d38e828e68a7a48450ff02b8d062c89e8a3bf897e53b9dbe43f834658589ca79e8a36944870a79982b684f4b2302b8d0625f8b022c8871a76f9e6601983460ada4ca927900d407c00e00f9e0e39e852a79f850e78f8d120dd9c6602e9e6a12e806e271901e7a29adb1cb871a76f9e660d182b656bc10e9278fc9407c9c63328efe2278d5e76f91ca1c591ba8f39e6527ac7221c99dbe7a289ea47b4e7b0dd9c6600f9e0e15da10e79d8cde01b8e7a79f8cfa680848694480a61c99dbe7a289ea4044e7b00f9e0e39e872e1c88f5d39ec376719803e78385768439e76271806e337800e76f85029449cee91d89eb1c99e8a2c39ad9140e10e79d8cde6e19e8a2c391ee44e87da9458e81003c376719803e78385769429e6294185b279b800e929a10e79f9e761c889c61409dbe79a83720d195ad003c03e7839e6216c9e6e1c884ba00f9e0e942a5060279e6216c9e6e1c99e8a33683767199dbe01989ea79da3b62c0870a7999e6a0ad8e520d182de403901e927800e78f8e7a145a50d6b6de6a855870a79949eb019803e7839e6216c9e6e1c99e8a3369e6a1c283463769e650ddc03e7838576024a44a79f8cca0dda50a798a50616c9e6e1c99e8a27a84ba1449e3e79a8d123bf8d564718a7a8e19d7a6acc25661a49eb15d87267a2a10e79d870a1c89e6676f9e6a115c0822c383c385590110ddc03e78385769129e7e332809269285263408d067a29e76051a51273b870a1c8a51d051c2767a1403f16a859279885c273b83c271982760229ab26b6a3be114857694c8376002808601f84567c39dbe1ca870e074a52a799803e0128e526859f1e3bfa3d22698b2627a8d620bd91c60cd83620518a7a3f087be283874634f9e3d8f4c03e84b814e146833678fa13f1d387bd685c53227ba12d0ddc5aa1649e621709cee0f09c6609d808a15d81d2289837679f8532685a12d0dde3be164837676f872a94a870e799845294c8ce213d8efe11990721f6a3d127dc9a684b4377114a53216483c271985c273b85aa7988ce215d82c60dd906641e8a7a46589f67c784f695189a684f8d59951e54694d654b00f81d1951c51a78f8d1209d808a074817e8e19d79950c7461c1653709da4070229e8784b81d127dcce216485aa79885c273b83c2719845294c837641d913e09d808a14c89f605481160349d7a78f84c28f78e2a7a149f716483c27198ce211489a627b895e94d437709d808a119a4be12e84f678f9e7e90180d21dd832205489f60dd653f3d28182074613f3448d0e78f86227a15e7334486f702f86f50f0c45294c84f20f0a53601a859216a9e62338a3ba41d913e9349e7a5c28e3279f43c3164a54294f9e720f0834679a5a130ad9a1179ce3be16a85921709cee950a53e028806a7988ce2114846641990721f6a53279c872a7a25e733f083361c39e6684f8b020bd82b2927a4c678f874a1869e7184fce5284f653f16485c273b85aa7988ce2028806a15da53e119654313c9e6994fd0763f5a53e0408216028986a28d9d7a08a9e7994fc0b675e86e705f86e594ec10e04480b6085986a75e65377c39e2594cde1a1649e69944e51273f9cee1669d0d94bde0e78c859a787652b7a285927c95adb6ab85926b65f0f7c3859279d43c30f09dbd7c7de7e1649f1d8efe52a16fa3bd94ade821629ef1949cd121bd65232c08e79947ddbe7999e6a946cb0e01ea1566af5a4b0249a4959fcd5e59f810d8d8e36235765173bf9e69944e5127a085967bc6513171859e79b650f3bf9e7d942e50a16d859e798650b7a085827aa650773c9d0e1619ced940c20248d627b3fb81a9458e27a24747d345890521f4645b916982593fc8623d564fb) (ReplayFast.packedGroup 6 0x788dee4448ff9003c14603b800e140800a00f816294c9e2e009837276d8586784806e3378946041871278582b6097912e9348e3278a425f0979d721879e0a136a49d041c95a92082b2256a48278e9db60d18cde2cd8586784913a1f6912e29e885e3a08e7e5818c8e1e587aa12495b21479e09009c00e00f816278ba5320028146140870e1ca9e3a15d8586784859e739809a1b99d7202d80267858e5204181d20628e327144107026806e33782160a19e2a26fa4d244e91421f68fda041810a0cd87b294882f50acc06e478425f10e817202d8f95009c06e337894610e804a0ac81d2097828675c9e2a05c80b6009a4d1058c146003850205887221c99f227b6806e77683460d8870a7b043633378dd9058c14601b8502337800a16785861c8816273e9ce20d187261c2a4ce744416315d872201b8cde680872614a870a7a49dc27ab9e8e0d18dd9051c00e140800a167858615d81460589c6a70f8db671f416315da44a7b687267c887221c29dda0f09ec1051c03e717803e0039e2e15d800a1619e121679ce605189f2022827625681d20628a39051c53294d400f1408cde251800a1678da6161803e15d800e26989c626e814610e87226a89aa67849ce6717836202681d261aa12e75c84ba53b80be3448496420918e94f9e3a394870e785414700389c62698502002859e161803e0519db67159dca7389dc214980927018276056815261b870a7789846034831e2f99dc63bf9dba1e184de1d397dd051c00e26e89c626985022568946002859e161803e02081467849ce6717a5320d8808a0589e161c49e3a9208b363bf849e056815261b80d22f98a0e782449f1679ce6717808a1619e1215d84ba53b90fe3448cde1bd416315d82b6717808a10e81d261a816284b9d7212e94ee02f8d123ec908e83d42ab29e84ba53b8d120a4c74e124414700389c62698502002859e16185761c982927ab9c820519d110a4c00e27189a6002859e16185760a49c727a49cfa051c52602481450a4c5021c2808200389ba27189a6337800a16782aa1279c3e74185260a4815a0cda4cd127cefe2c3809e0d883c271b8526054815a61b80d20c7a1522f38a0e79143c32c3808233783c10d8c2760a19c790aacb0e0208cde00285860f09e8d003c502002858600f800e78487261c89eae77089fa7a4400f40d85020028da610e85760d89ada0279b8612187221c28ca200391ee46e817267c9ab234480be0aa9ec67b7874e137922212742ab33789460aa808239e87de44b8efe3e582b67ac42ab7719dca3948efe0aa59f309d80d21dd84b6054832288e42ab34484de0aa400f0d8850240d9ada1c287226e199f271c800e72059f30d8850240d9ada1c89b8667c901e6ac59f340d83626b69b8614087221c29c4a18699f27189f067b1874a7b75c6340d83626b69b8614087221c29c4a337800e39ea49a7ac912e3f09a11712dde20039dc967cd0360d89ada6e185021c8861e46e80b60028172188861a01b870a337894610e9c4a7b19ede7ca82b61418d0e67c5c4b0d885021c28722337800e39ea49a7aca1a644b5adb00285020d8859e1c887267389d1227e9cf9003cefe1f79c567718e520035ab37929dba27e9e5d46edd8e75b9d8227ecefe1f7436300f85023529036002859e73991ba7829aa66a88cde256861a1889e2278d9ab2257805e01b80827179db609d80d21dd81520d88be234f870e89c8ac627e5ab3369919344b919248551bb00f91ba717901f138901d46ec03e002859e7398276786859e739808a3448576137922283d90ff61a9d7140dc502337800a167803e15d84ba40d805e01b808246e94ee34490fe7399c5e76d827694c986a75ca0f642491963578efe1ca9e3943fd1ba53b8d1212e8cde1678586149872671c90fe720a0f63bfa36146ec4ba337859e1619e1271a872614491ba7ab9e427a48efe344a36283d5037140800a161803e6ac8c8e34490367849e4214487267a49c4a71a50376ac8d12323850200f94ee40d850e79287260039e5d40dc03e002858616785026ac903634494ee02d8c8e12e8cde94c895e4508fda043834676d872a0039e3940dcd127189ada34485761439cea40d9d75718cc8e78491ba43f87267a49c4b0039ead6b6dd721879e096acccde6ac91ca44c895d6acc4ba3378d5956bc50e7928efe1c99e5d53bd4ee718850e71754ef14685267825223337a36547bc08a09d986946ec5767849cf275f80926ac50ff15d9c5e71a9c3e712903702786e5140c00a161859a00fa52e7a5850212e852614a850e71d9eee793901f34489c633789eb8d98a31140c03e94ba512027800a16685867a585766809b867bb85027739eca7be85763bf89ea1f7c0821f74a0f1379815140c59a1619e966e19efa15d809e6809eee1c59eca7ad850227ac9a6271814671d45033bf859a1619e9633785023588d521378d0e79386227bd45033948efe337837747291ba39c400f3bf8cde1418e7240d8d61002de6a)) (q (ReplayFast.packedGroup 6 0x39881813b2c18a0f381823b295de3e18e632b38981286c1822569a5606283ce0608eca3988a1a5a64ecb8a68181398c18a0f381823988a1a5774e6306283ce0608e626268a1b3e18a19398cc3a0b48e6203d89be03f877e3b280c23b14ecb06283ce0608f861eb951a2b986da26a965a80488225cf890a4734e6306283ce0608e622a48eca0308f861eba086616885226a4ecb31c8181398c18a1efc2d230e8bb61efa2f23c08ef60d29c9a8f547bf45291563598fb643a418b06087be3988ec610183fa1008006576969654597aa61f8bba03da08a2b38b5a2f098960b48eca6228a9a26181e62568a4a28e818a074808a0269c59079cc3a2ee81e693c4ecb30e95ca287895a6818b166154ec7038818139bc40239b4e7f0cb8ece3a747bf1ef8e6345d8181361cae678047bf060973a1ef82b262547bf0f398a60608d865a587be8a695d9361c0060608d866ad95d9361cb020608336286c0c203847bf30e82d2220a4ae24487bd27ac1da2a689860c08d8688f4983060a2920308c71229c41a038479b111844214e449f537a2f50f5cc3a56843cf06082868c443c31ef89120aa43771e495050d8c38a2e042df0e28a1a44283cd093c1c633d41830dd89ea1e6885e229824e1e6885e27a88a686583760b78e7a1028e6212781823d58c222a283622a48a9e266988a3e0988d0d8c79a27a88a60dda3060b78e7a0fd83620c489820f0838a1028e628b0823646888860f5498322982de8ae837627aa339229e1e61e6ce7e0dd424f8cf824d0ddc79a8c188a6627879a27a98a23b1983a3af8c460b798523cc888a3b297360c4885e0e4a2ba6248aee2e89c0e0dda0ce30e905241590623018fba4988a122608f6a3788a5e6218aae29f4ecb1e682de363c3f624f479b27a93a64e882de001984a1e6982e36386b29158e0238e4ec727a82de0ed800661291b236387992cfc1da91aa4662cf4e873b297b524fc6ba24f42df27a82de001984a3a19b9a5a44e870b78e7f00189ea3e2984a6e696990d8c9ea0d897390b7c8f20b78e7b2179c0d398cf925464ddb217a26d354cbca3a4812d27ec40a52f49eb27e8e1627a4b37840846127ac9ea3e38a023cd8f7621aa03660f88f22cda2c68bb98565ce83920c482365a58a921428bcf1ac8e412cdc9ea2cd96423aa98963e389f92cdcec62cd909e4e7939a45a4b373a4939e4e68e852c7c7922c749eb8bb89e92c7c306283d12a85997c101bc06e5c249eb5cd8f3627a8ec685fa0ca3a5886a5759692427989230e950e5d049eb27aa31127ee22600149eb8b198525cd8ede60e8886627969227d989227e89ea889850927ed5d61e887bd27dceaa59049eb5a48ede60e8b8e2d997368b198528ae989230ea226001a3ee47e82c6611837a04e8425235cec623549bb458a23d230dfb613b9fa10f2c3ca4688b4231847df247921e82347bf0e28ba6647479b14296910f5e0f2616972a224a4660f5a41e61346f72ec85330c18799140c8c2885815e30aa041127d3b63e093ad0f0e3365a4418306093a90eac05201583aa8ca437710496910d8d73e3e097350b7d17203042b32b3a2910aacc3a5d042872d9a089093d83e3e09841060d3a23e093b1041c38a2c7403f2a4824d003c91e84ea2c1002c03e00281061619e121af800d058cf02358400f00f800a1678106739800e78980a294ca52e6a99aa215d816207481823d28efa78e425f34484de1bd416315d803e002810694b8586784859e739a5320039e2605880a26a99aa207481827858da6097872a78e8cda39491ea39c425f3d2873d058ca361c387120589e2e76d844e78a80a22539aa66a886e60749d7268581827178372398834608a925252b416328d9e2a1c49e3a336870e0288da60748dca47999ee486816239c84ba1418c8e71789f635441633588d562728d0a3449c5e53b99f27824107003800a167858615d81620419e9e7409ed21c99f1236d9f0a3bf8722774870a7ae82b63948cda09790d21bb425f1d2874e7bf861a7944107058800a167858600f857602ba10e1c8872612e870a0419cf27a49eae7709e8e0ad8a367a8825e7a9852e1459c6a79083460198b2202e8fca403810e0b789a62c0a3b5097c2b63948cda12e8efe0979c6a1449e42344874e35586ee84a91c9097cefe097410715d8d061c2a10e12e87261c8859e692852a14381060aa8a3670f9cfa7429d127389cf60a19ce90aadf167b59ebe7c69c8a7759e560a1c74e3bf83460ad87bd041c576843850e14a8d06692870a12e87261c88da60419dda7c89ec271f9eda7968cda2c891de372410715da10e1438d06692870a12e8726332810653b95ae7979e46097c9ca3588e520dd410733284ba344810671c9c8271b8efe0aa9509041c1068a94163003800a161859a15da5127b99e967b28d068439a4a12e852a1439c767bb9e4e34480ba28d9eea272a2a647191d629e8fd6126874e7ad87167738346019810d051cd0e27a41074718a7a28c40273468a5a) (ReplayFast.packedGroup 3 0xf389d63e1969a060818a0f389d607b8f866238aba31a8b5a858989a4ec93b626087ae0cd8ec6286951a2af973e4e0a4f689a98426168e6a0af4a1b23c833608580f6106a0866168a1e68149d73bd898307b818a0f38a1a57789d63e18981286c18a0f381822f69ab631a80063e1a099275ca56060435303d8bb60c089d63c089e907bc1823b2833639883522a68a1a261818a2ed8eca03d89d24558fb60f381823e187ae5a687be0d281ee62643530f38f92546969a3b28a1a0628bb60608ae68a4989a30e82d293c917e3ed8f4a0d4965a5cf4f930628f863d2ceca3bdc336))))) (ReplayFast.packedGroup 0 0x7bc18207b83ce5ea988107bc18a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,25814925356),(2,22859012653),(3,896201130673089572912),(7,27952979976),(9,1025706674949235414022),(15,9584530784526856),(16,28494080647),(27,43514104329),(48,7470928281763884),(55,32130567823),(56,115360),(57,1803695848566049308),(58,6977933679333511),(65,1587452352362983956),(68,9293627408785417),(69,13766481484425),(70,7331702757995153),(71,22725862023),(72,27025810055),(74,13833189533831),(75,17143955555490),(81,2003299475243683337),(85,58556604),(86,13766483845257),(87,66972831),(88,24753123389992),(94,66972735),(96,58808364),(98,45150252),(99,2310156275844569979051),(100,27295045803),(105,4830008073718340106),(109,3500891359399975558),(112,4584398230452530326),(121,785430348292074779144),(122,6836920374337156),(123,45153324),(127,106129),(128,6836922119429764),(141,1750392832935080982),(145,4902700979855825932),(147,8212554121028237),(151,4229353632452111),(155,2346093590880569814060),(161,126689),(162,4757527992739828228),(164,10351222444544039),(166,6203464102776845),(167,6836922120737924),(168,59091616),(170,2994940296313369),(172,115413),(176,12252776573075),(179,20148247366148),(182,9714395154229764),(183,1749582213826227220),(185,567737355584182770225186),(188,24262142864398),(202,49114797),(204,54366735),(206,23932512403),(207,11757088458445326),(210,19248976242696),(212,2182562408059122193),(213,293118359199224309131521044),(215,127675),(216,4087236379032089),(220,21515020424),(221,4087237056412185),(223,8774262013637265),(224,24754742676520),(230,14538715573272081),(232,49099411),(233,813081849184508977672),(234,17209716733086),(236,19524392069132),(237,98999),(240,2995146723179033),(242,3805184816374909514766),(244,19662099985422),(245,9998210889430041),(246,600553625773413312766478),(248,11016497343630),(249,13078217176214),(250,13078217174158),(251,13078081645710),(271,10915271776421398),(277,4123452758058517),(278,20072003291652),(279,20079520534565),(280,20075359784997),(281,20079519484420),(282,20079520532996),(289,15691170269828),(291,20210784423430),(292,20217230544935),(293,20217226874374),(294,10351222039006726),(295,17553715969176),(297,6978139837763719),(298,38401764895),(301,15829951401606),(320,34276196511),(322,13217269045277),(332,9857678891561489),(335,12673603213488680),(339,20486200251914),(340,20287171644479),(341,20492642702858),(342,10492234943190538),(343,16105773553293),(347,4584398367353776192),(348,16105367230090),(371,20555726346280),(375,20149464254508),(420,4530145099213014178),(423,25953398445),(426,25953925289),(429,156453),(432,25953917609),(433,45437585),(441,12186470390404),(442,21043475934259),(443,21043474884114),(444,21043475932690),(445,9858297366852113),(448,20081801185801),(449,16655125669522),(460,49366676),(471,19257708261896),(475,60920496),(477,12185801661065),(478,25549431974),(479,23129511976),(486,31184736931),(494,15836132243618),(495,1117562060521145119240),(499,8953903056781376),(500,14642206966562318),(501,20141394907152),(502,204661),(503,600638190021158911517),(511,10106658568592446),(512,4261783715721736),(514,4583128831501838390),(515,13689750181400079),(516,5378642594998538279),(525,2125490676725617083546),(527,61196988),(528,50689719),(529,17205822315162),(531,5119330268141073425),(533,95917),(551,1108916030425909963273),(552,8741145934869076),(553,15487693566096),(554,2292091768809470489),(557,66945719),(560,4185544318647553061),(562,49114783),(563,34288006839),(565,66974395),(566,34290890399),(569,59085457),(581,1929584844704326660),(585,65399015),(589,13288139997343),(590,25953386655),(591,50675871),(594,27227160352266),(599,22278551144964),(600,11406619797654020),(601,22278554290692),(602,28641155216),(605,30791803082),(607,15696547383940),(610,19657938711054),(613,20218437193225),(614,31058927306),(615,66952849),(616,203559),(618,59091132),(619,15421656855129),(621,2093088959872381460),(622,345333391439504313953297),(627,8986266843046050),(630,3500750830217794694),(631,2273154701721233337481),(634,2784589441151505),(637,130773),(638,3482841708711917584),(640,66974446),(643,1533514919464677910),(652,39487557129),(655,7047339143139972),(663,3848347807923899764250),(665,11768031499820614),(666,11757088458443790),(667,10105486972067342),(668,11759150042456590),(669,31192866959),(670,199463),(671,16383207118022),(672,14321487285390),(673,31998451342),(674,17279518606498),(675,16383071587470),(681,62496457),(684,53056196),(690,66972910),(695,8741766837915785),(706,25579378755641),(708,11970670340647492),(709,850138489812765391385),(710,11970670340647444),(711,2995146326817305),(712,7009610039469812233),(713,64072393),(714,30254925972),(715,416168888682548992158728),(716,11842739051140),(717,25091881586725),(718,6626779440642093),(719,1750216843839684113),(721,127661),(725,7786378383466204182),(734,16929599869590),(735,16662251275426),(736,4087236378506265),(738,16931750506150),(753,28491950096),(755,62496937),(759,8776879538801800),(762,19662508932634),(766,4582918421183233567),(767,2649236575264828042257),(768,7984500744212),(769,7786519121491432474),(770,8389716693832866),(772,50691232),(780,23380216818244),(788,17140997254809),(792,24202299093072),(794,59093200),(795,34284613792),(796,59089056),(797,24603868814),(807,1108916347364581606434),(817,4829585862192536068),(826,1626381703966952278029),(829,16040144767620),(831,5922058382938758),(845,208749),(847,2051487103507484191878),(848,8949636802314815),(851,13237654550507049),(852,33476150434),(856,24755145314344),(857,213845),(861,6697630027819656),(865,65389201),(867,50675353),(869,25140472974),(877,16035439790733),(879,17273598334602),(880,50682528),(886,99006),(895,16177048687817),(903,17554119163042),(904,1182384384255812207971460),(913,27971654801),(915,64087735),(919,33484826825),(920,15485007593516),(921,1182864974000693092902050),(923,33479278225),(926,98976),(927,33468273311),(929,65392344),(931,19662509981209),(934,65391317),(935,16929597505174),(936,65653461),(949,6677218756628),(953,5047132831447527958),(955,31998451398),(956,5071026048581514260),(965,65399016),(969,25028816324652),(977,4902734242230049804),(980,17205151221402),(986,13449173917031486),(987,34291182830),(988,1206513730503194565161998),(989,34291178686),(990,34290130110),(991,17557085577895),(997,7009925527627107332),(998,34291150495),(999,7081983121665035268),(1000,6836920372496391),(1001,7154040715702963204),(1002,4367592538999445154),(1003,65904780),(1004,7298155903778819076),(1005,221977),(1006,7588219999861902358),(1007,4830008420404043277),(1008,199475),(1009,55939732),(1012,203529),(1013,207625),(1015,14871242822297),(1016,201485),(1019,207629),(1020,20555726346256),(1021,207631),(1026,217873),(1028,43517250069),(1029,204565),(1030,201515),(1031,7504533933577),(1034,65376913),(1036,33476936866),(1039,66974969),(1042,221981),(1043,130809),(1047,2182033334934986783),(1048,221983),(1050,201509),(1051,25028816295973),(1055,66942647),(1057,19735533105232),(1061,13080367521319),(1062,13835337804948),(1072,65400021),(1073,6979101910438023),(1074,203571),(1075,204595),(1077,211767),(1078,5912388563428479496),(1080,17131724417160),(1081,204601),(1083,211771),(1084,1533796807164049945),(1085,66974421),(1086,187205),(1088,204605),(1089,30248091289),(1090,147229),(1091,204607),(1092,208751),(1098,9998211568384537),(1100,201541),(1101,22348487510060),(1103,207685),(1107,215881),(1108,10032021148561456),(1110,7516303143849202714),(1111,6782050038636392504),(1114,34290893986),(1115,1750639122602799633),(1116,109249),(1117,127713),(1118,215893),(1120,127720),(1121,7444245549811274778),(1122,7570346339377648666),(1124,22348755948095),(1125,208745),(1126,215929),(1127,201581),(1131,181065),(1132,33481125529),(1133,19662107328025),(1135,4584398364667838522),(1136,7155734524663464994),(1139,1659510221278818836),(1140,53027468),(1142,21035958691349),(1148,151333),(1149,10492233063878159),(1150,1659615777616837140),(1151,6696042070568479),(1152,24202299085329),(1154,3663736252825112445986),(1155,14647842317),(1157,25166254494271),(1158,203637),(1159,164639),(1161,213789),(1162,1750498381620848652),(1163,12942091508261),(1165,1792762621681473227908),(1166,5520509916798281223),(1168,24202297250321),(1170,14385493120132),(1171,1750639056296619025),(1172,8777708744311970),(1173,13353363518097),(1174,33468270233),(1175,16383071587487),(1177,59088544),(1182,8952248132759136),(1183,8949357888204312),(1188,49109663),(1189,6238580965450381),(1196,9857680237408788),(1197,8949356814462480),(1223,20492644013581),(1224,8213862748890262),(1225,1681505132091699915806),(1226,6627468246067346),(1240,130748),(1241,16929599864470),(1248,2995145783654937),(1249,8736602387934743),(1250,54605452),(1251,16864778488452),(1252,2649236786990756434454),(1253,9859949053882897),(1293,8950256610099776),(1340,7503856293389),(1345,4087235848452633),(1348,1903479960583683470351),(1360,5138261802572352534),(1365,285751209068872729145651734),(1366,4439367835569164935),(1367,2182526809497419281),(1378,66965649),(1379,1750392832666121228),(1384,5119331988141257753),(1385,6415121025106489),(1393,7444104398663094806),(1394,106180),(1395,34284602015),(1396,9856648229431313),(1424,130804),(1430,59063953),(1439,290638987776135951605304324),(1440,127657),(1441,25543392915),(1442,5174429134292280346),(1443,11841933744778),(1476,15691170269837),(1477,125101),(1481,6204150603864588),(1483,8036633335664781),(1484,1755508912484799240746),(1514,115401),(1515,65383060),(1516,8777019928705186),(1518,3500503713232522372),(1519,127676),(1520,9857472864203286),(1521,4041993743646666902),(1522,64069828),(1532,99980),(1547,33484788377),(1548,65904836),(1553,33193800340),(1559,60907665),(1560,6768202503454263),(1561,17205419656858),(1562,11839114910340),(1564,19662099986966),(1565,3908838338076685),(1566,15487029034649),(1580,4474127646628019743),(1603,17488084303969),(1614,1903624281370101055505),(1629,4582915389474774088),(1647,27028959889),(1648,106691),(1650,99921),(1652,127689),(1653,64037516),(1654,106179),(1657,1173118888356141088273),(1659,203625),(1661,10774465837557287),(1662,8777776389260450),(1664,16034767653517),(1666,12102155916837),(1668,21043878585877),(1669,8211520227972745),(1670,4584398359281828376),(1672,12117459622437),(1673,12942115363365),(1674,7894724098670103),(1675,99985),(1677,51206285),(1679,31996600489),(1680,96411),(1682,15691842407049),(1683,13424099674761),(1685,59091652),(1687,13080364876349),(1689,12871922950798),(1690,25953123993),(1699,3912690523461669),(1706,109243),(1709,59081369),(1711,22279762250253),(1712,7048441742037636),(1713,8949346196026908),(1714,5173551314386062350),(1715,34273579673),(1717,5279627789579062276),(1719,2254040225876890908720),(1721,33065617046),(1723,3176597279148628008),(1724,28361962132),(1726,16929599608470),(1728,12117891959944),(1730,3392911073621336109),(1732,49901219),(1734,8671741968485559),(1737,3465321331036290591),(1740,2346201818696310095414),(1744,31186573993),(1749,12942929369221),(1752,15421669438041),(1755,10068163423646225),(1761,16860072462989),(1763,5921439236297348),(1767,25029621634092),(1768,29173310630),(1779,4583551327031819807),(1781,29968112265),(1786,295536007888346133676176406),(1791,3500503713500957828),(1797,4583551739885551135),(1799,5316572067735800836),(1805,16378096067214),(1809,14868010840724),(1828,64062139),(1830,174873),(1832,8953906156130998),(1833,65898636),(1838,9857681042977288),(1842,5478632319866641933),(1843,849633063622406318088),(1844,59085472),(1845,25146769567),(1846,96443),(1864,12942927009837),(1873,24607281800),(1879,6697972812250157),(1913,6909078241572869),(1919,6626366312176164),(1920,65389264),(1921,12426413599896588),(1948,4229353627995663),(1958,4583551040603061791),(2012,65398953),(2013,4185544333147001380),(2061,34291178679),(2079,10280714513697284),(2080,17072549064799),(2081,1533514919464677896),(2082,115416),(2083,19662508932637),(2084,7894104281219645),(2085,25543124622),(2087,34288008379),(2088,65399961),(2089,600638190227451559449),(2090,54366862),(2091,2310264926561716753570),(2092,181021),(2093,4474125035286059533),(2094,14868009003144),(2095,19670831480345),(2096,13834129845393),(2097,13833189533832),(2098,66974361),(2099,19670830431773),(2100,30253354126),(2101,65389216),(2102,217929),(2103,193353),(2104,3771846210603000457),(2105,9859950664497689),(2106,28506688165),(2107,5174290599591316502),(2108,211743),(2110,52776195172),(2111,203557),(2112,187173),(2113,4087232486191633),(2114,211839),(2115,26486067365),(2116,203589),(2117,66974903),(2118,54597771),(2119,16448964613773),(2121,66974367),(2124,130743),(2125,157479),(2128,199467),(2129,27971654798),(2130,1750639124755791386),(2131,7611458537466001),(2134,8988677133927586),(2135,59093199),(2137,146201),(2138,16867739141282),(2139,7085619650043533),(2140,16930540704406),(2141,1839723820951293446),(2142,66972862),(2144,1967305861525428264),(2145,4041640382981767737),(2146,20493313791503),(2147,8952244241743956),(2148,9893138809500692),(2149,117436),(2150,9998692604721684),(2151,220001),(2152,32805857988),(2154,8742729321386152),(2155,19662509993503),(2156,5815872671201304),(2157,8777913827689634),(2158,215833),(2159,7444104811786046486),(2160,66940575),(2161,6624298947344396),(2162,25549431977),(2163,27835048590),(2164,215863),(2165,5174288396266005526),(2166,64059547),(2167,10071468409634321),(2168,125121),(2169,127681),(2170,15973700686502),(2171,125163),(2172,16798482269346),(2173,33484276898),(2174,33484288183),(2175,5388349358524867588),(2176,33484295896),(2177,65398935),(2178,50691245),(2179,50684064),(2180,66974879),(2182,66945695),(2183,51454604),(2184,6697973623847981),(2185,130753),(2186,54632076),(2187,59063961),(2188,213819),(2189,6627535757582988),(2191,9856648229432337),(2192,25953386641),(2193,7611458537465989),(2194,59064465),(2195,62496913),(2196,59060881),(2197,6838643331773073),(2198,4422058708291650722),(2199,11548799724179985),(2200,11300513693053964),(2201,2069753352429886537745),(2202,4087235842161177),(2203,50691260),(2205,60132028),(2206,14252696503849988),(2207,187),(2208,164637),(2209,23128252557),(2210,11839114384521),(2211,6782042341648674872),(2212,59091664),(2213,211791),(2214,115353),(2215,146193),(2216,10002063475094548),(2218,130623),(2219,66952902),(2220,31328406153),(2221,128117),(2222,109209),(2223,30253354129),(2224,47270111824),(2225,130747),(2226,9857679023157780),(2227,59081361),(2228,5174288396265999382),(2229,130750),(2230,25953400496),(2231,34290919640),(2232,17556412662946),(2233,65384631),(2234,65382933),(2235,130719),(2236,5912387943879447048),(2237,15490923707544),(2238,11969020535539732),(2239,4902735066863770636),(2240,3500503231660102790),(2241,99003),(2242,128229),(2243,24202299088921),(2244,130806),(2245,65383108),(2246,19662106279450),(2247,10351428197436934),(2248,24202295917081),(2249,3500503231390880388),(2250,33612727962),(2251,62496398),(2252,106126),(2256,48883879468),(2257,62496432),(2258,6204150617763885),(2259,5138402540597580826),(2260,32002907846),(2261,469952649345217676698002054),(2262,66945723),(2263,10280714513697289),(2266,114364),(2267,3418735867608593),(2268,25144941225),(2269,14588969297037),(2270,20217629527567),(2271,20218434833929),(2272,1839724165220814887),(2273,20217226874383),(2274,20210784423439),(2275,20218434833935),(2276,20493313791498),(2277,62480529),(2279,20493045356047),(2280,130705),(2281,10774260350215723),(2282,2182315153505402393),(2283,2346201817042747686455),(2284,188199),(2286,20080727443977),(2287,12942120606245),(2288,4583551737476186152),(2289,7516300940524934170),(2290,19535271836180),(2294,114349),(2295,2003119425784651268),(2296,34290107554),(2297,4757210232670917124),(2298,7892861297381404),(2299,13217241003549),(2300,8989227817460374),(2301,7587727005261271560),(2302,31180792461),(2303,20493045356042),(2305,7048716754164361),(2306,25953398441),(2307,1144938178544502016657570),(2308,3391496124143770120),(2309,16378902418055),(2310,16036109831814),(2312,8953903055929372),(2313,7614145052117161),(2314,7891212029933584),(2315,8953903043328016),(2316,11842315641361),(2317,4204719950711295108),(2318,106124),(2319,7612422758410375),(2320,16929599869593),(2321,15691170269833),(2322,31317904009),(2323,8530729728574626),(2324,14536653850295825),(2326,4584398361429312040),(2327,2346345296701549715977),(2328,65398985),(2331,65383095),(2332,65383113),(2334,8530591616686754),(2335,5588936221332884502),(2337,9432437528205828),(2338,66974415),(2339,3768428022059512854),(2340,9293627406424585),(2341,19661703626254),(2344,23666706056),(2345,16037049354893),(2346,2290824376312674841),(2348,17274131786894),(2349,11970669802961433),(2350,7317582353594601511),(2351,10280716258265604),(2352,20080190573060),(2353,21043877537298),(2357,2001853407536631311),(2358,4041993746869204120),(2359,6837678436326022),(2360,28360124552),(2361,30236770847),(2362,130733),(2363,65663701),(2364,6128138514196347417),(2365,2995146320525849),(2366,24603868817),(2367,65634989),(2368,1792762621681474276484),(2372,12942120654893),(2374,1081101620936058874381),(2377,4229353627995654),(2379,6626366317419044),(2384,16655124866103),(2386,11839114382980)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30469,get4 s30469 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30469 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe8c4e3e182a25014107015803a4f88f8e0bb403b0bb805600e93fa3e0a226501403b8b3803a07082ee01581066ad93e64a28a9a0d492bd070c05610485020d593fa07093e210180e1070c1c2015835614093fa0bb84120fe92ee4af95ce4f887ae31689562bd90d23cd8f9a4fc8c2e4ee8c3a0b483868398ef254143fb3e194050d5c35610441c31048c5a0bb8eea0c683fa1ef87fe2f6987a07047ff1ef84120fe9a6a14082ee46e941d1efe2ee10443fb104850201593fa2f683fa31b805650182ee6ad8f864f8450314084111b0ceb60c1a1bd140c2ee3ba91620bb8f8201583568869405104c0564cb84124cd82ee3e1a2c64d74413015a3064cb403b2f4894e00e89520119cd24558ada27f841610481490ffcd8623c841a83543db0e283d10f2c8923af87fe83343ab212a2d90bbd0da0bb42f30b492b10bbda2e24d82ee4d580560d593fd0bbd2a20bb92da51f81062a781da0c093120e282f28c842ef01593fe041805201182ee08489364d583aa8c184250ead47e4c48c364a88a9e0769d8a0ea924e2b194410ead2a22a781da4c483aa378838a2d08b4e0c49aca4f583d22338f6652543ab30d838a2a781da29b839a0f242ef01593fe0bb910651f42ef01593fe0bba2c652542ef01593fe69a8f8a50b405701583aa43681060bb83da4b693120ff949682fa0f2468907e24d947d0ffc3c62ca43db6ad947e0f683fe4f588b6525931230da2ba51b8b9a679918d0ffdab651f8392221831208da2ba51b42ef0ea80564369356363805643683aa04192da14093d60bb88b24c484060ff947e4a88a9e450a20a4eb4503436805604183aa4c4885e24e84060ff947e4a88c362a7914245b93ae4de88ba1b043db2a78a964a899be51043cf30d95a1015c3da24d80564b4930a0ea8106253803a255805268b929e5fc81d26708ab22188f5e2a4943e03d8eaa1ef9465015da2e0ea805688992a5015c50230d8bae0f683aa0418a9e31891a283c8f822d780564b8a21a22d91ee4ab405730d8bae2a78c6246aa1ba4698d66468a0f2450913a01593b651d83ce5c5405700e8056014804688688b64cfa0e64c94b5f30d8bae2a78c62468a0f21f18bb6450913a32f8b5e43aa21a4ed914b3aa971543ac2a24d74bb71f192e2315a21a0a845030ea8f8288993190f6c3da43a83a90f6d22224d85024c2838e4a783aa041894e25593460768b2a523a1de415914e2ac97f250f9a362eda25e21883da47a9375140c3aa0418502488914a21a97f28829a35452ca9e2eb87c649b8c3631891a2914914a478526f1f1914a3e09319140c3aa4a1926e0fd85024a9cf824a952871f183c63e0914a4a9522336383a947bc4aa4ae913a4a151eb90293cd478cf824d751cb40d81810eac3aa25389562ac51bb3e1948d3dcc3f20c6a0c132fccba32f8cb232a8f712ffc3f293e4beb1eb80f673343ab24d83a91f3cad60728a490eac3aa43687ce0ea90da0418bfe46381060ea8c4232e8cbe32c8caa3e38f8650f93465238bb6261839284ca3124f38b663ab83122fa90563ee8aee5198f733aa8ec92ffd1ba3e38f8650f93465238f362ed89862a688720e481da0f48f723ab8ede68a8bfd46ed47e4d594422a788722cf518f68b92a11f3c7ce51f91638bb990d1f3cf8e3e1a2ee52343ab43683aa24d87cd455c94e25491550eac7c60ea51572f48ada90943ab3158f368bb83a929cd1a28a58a71452cf3631583a9450c38e30da322068882e781513b0e49b6d44bc1826899dfd43fc23261d5087421987143ac40a39350db2d1909f68d97f1423cb46060507f672a3212cacf3631587c60ea48ab253a31651943573d08355041d2fe041941222a92c625389365138bb23e28f8e30d945e515a316672944a8c382d246991aa489a1ba86692b24fa907e4ef49372b399c122ac8aa8a6944d22ac10650488aa5158f8a832945d22ac1063e394110d5cc5a0e7a329041c1063d0a1e651583564b188aa4ef87a22ca944a4238e6a24d944e313a32a4bf839e89a9339423dc920414b2b6aa810522ac8420414357041a35a517a1e65159ab63e0944d041c9365138c4e041945e57382a33cd83a9041e1e651589365139ab64b18bbe22a93be0c187a22178eb60158cba1c193ea00e8c4622292fe2ca81064ce84060a89cd251282f650e835639a873924de1e6515a22642348ab22a909e51348ab6ad92c64faa1e651592fe434944a21788b651788aa4ce840624d50d32539a55427e1e622d945e3e09455423cf8251750378efa52d2cac94e0b182d22ca9449403cc1a3038b913f6cbaa4364f933688f4b3388dce840a35d3bddd1e74d85927564df720b884d37ccdf23228df53b2e1ee868894e330402736880253b1c63e24c4e63369931d393c85e8904c9f1e487965764abf2ff84a9295c20e8cc4a1b130a015275ce8a393498392da4f23398c9d0f3ce6a92d42ef21789350afcede8fc41ef0bb97ad062c31a07d83e1060c18206281ee3e180066ad8e61) (ReplayFast.packedGroup 6 0x9b22034808a09c89a6054814e148833604340870069b52671808e0219b7a02589c62729b7228d9b75025c06a139845a41d8fd60009b226a380966e0865268e408f16a9b7d021d9c601a84e60009b221118af62bf845a41d913e3f5808e0259a3a036817e016809a69d80e60d18085039caf62bf8446036817e016809a69d8d2e6df8ce228d86526dc8c0a2588cf22c39b89025c0b60898109023d9c601a84e611690763f580026c8808e69d8c720cd9b7e3e49b82194828a68e408f671806a139845a41d8fd60009b221118b762d682c60d1837a0239b72025822668e86526e08f926df409726f9b760a08af62bf810252880b62169a3a10681ce080401b6d484e60009b222bc9a0e01d85a6116906641d906a3f08fee3f590b602580e6671823215189a60069b7233d80aa05a9a75006c07611690763f5913e3fb90663f0801a05ac346040801206a401b20899ba2ba9a7606c872a1c39b8a6d6801a6af9b7d006c9b22708b0606a8012006816a040a4c60ee83421d59541151c232044810a0d1801669d872a1c39b8a6d6a4c61e48681039db5268385a6114852217e877d025da0e01d9b5213985a611690724399b7a0399b7a6d484e61148af22bf8b6e2dc8b5a0cd809667185460d19a761ca82f66e28f1e02a8efe6dc8a06098c9c660140970cd9a0e0009b221118c1e3058af62bc8afe03485f218a9b72025805a065826228f8bc6279823a6dd462b3359a0e01d84e6169845a41d913e25945f30e09a76335807613985a6116906a42d907a46590763fb80026c882d23319a3a1949b823438d561eb8685088c5fa060410f6de80e73c0891a1f0408f2bc80a233d8a3626980876dd823e044400331e80020218626130808e68380e61d39b5a113808638280022be87462bf87061fd9b6612284526d4853616885f61df40871ba8002039874e6d68afa1d18afe1c187f66d987c641c91020219b5224385a220e408713086ea0439b720219a3a8f79b8218a8001039c6ea4198a7a00084c2124848e34680be6e0865668e408f6ab822213086ea41d906629e8fc20439b7217c882211480e62bf87420238af236d40e711484c21ba906629e8fc241d810e6dc822217c85ba1f69b5a1c79a760eb891203947db208848a3078c1a2bc8afe2dc8b761b8878620687da69d808e0bd836a6ab47db2088afe0b1932917cdb666ab913e0e09a7617c87124049b8917cdb5a1d382b61bb8c8e12443832bc8afe0238db5088c6ea0439b7241d8fee41c87da00084c212299c602e907e0889a760e0872a1c39b8a6d68e522c24383671907e06680861149b6616e8382189a48668e438317c9aed043d0763f5810e683908641e91961308af23bc909e671a2b22799b7a4e38d120e09b89427c07600084c22bc8afe02e907e088810269d83360bd507f086907d421c002130809602a99c669d80ba0d182222b6907f08c9a3a1899b513bcc10e37fcc16290410f41e919641d8fd61308af20288dfe6dea2b233d99c6269806a02e810e104833631c9a7537fcaf20288d123568d562698efe4e39b891bacc7a1ba40030008c7b3389b7d000c002420906a1bae4be017806a01f99c669d8dfe6ab40036da875a1308af21ba8fc241980028c7849a6de8c7a92f808601a9b728ac99c5000c4c22bc800202ea4be93099c633b9b7a8ac9b711badb6a1d684c212486ea6d99b6a1d684c23238ef26d686ee005848d3bccb722dd848a1e28afa2bf88521c146eb6da875a2dc8b76122878a1308c1e3068afa2bf882220587066d684921f28c8e1ba4e0b0228af62bf817e8c94dff2bc8afe36dc36a0bd4d873619b161669ae9361c5be1629b7d31ccaf22bfa37531bda860d199e1088c4c601a83466b5a4bd009c2220094bdf2c88fc92f4c57e7594bb72ed8bd274c859a7524bd3171859e7f54bb77549fde165a02d2d7e34a5c985827f94b4f8d2a0192d2cb4a16985b61609f512d2cb4a74a857a7504b4b16185aa7454b4316985b66c54b3f0418425101c462101a069009c0be0598025297cb4a2974b2b230a3e10b3c0860b34adb018a3e529bca9a2cf44a704984a528acba693c4a1b230916925bc5868e7493b2e9a4b524dca2a37f48cf1798db5230d9da00e48b72209b2522ce44e2b18e3e28e896e2df48932a98e0a287a0aa5728a4225c896e61a8a8a93f488730d9085213c4b21e2484b20c884d211c08a61a47ff74887bf18181811a6c08a061827a07445032428685104c34604342cf33b82ce1184407338a07d0d5c4060d59f7613384de7d8440710188c213984f67ea44077cc9f2e13f9f390d5c4be1328a190bbcce28d742a31a6a371070d3c24f18f8a3e398ea45a98e5015cb862f7403b0708936015803a3d082ee0a8884a10183564e9440700e82ee015893607082a28d683fa3e093b50fec84a3d0835769088450a8d41e8b19435070c576427405724d8055041cc7231a8bda10640570bb80563e391b9015e2c600ec1c20f182ee015803a4f88106)) (q (ReplayFast.packedGroup 6 0x12d8196193805a11d9b05040c58205b8062039906602a9a8269b87260199a9e39499f68e99a721939a85039e1421534063018858205b9a9a70082b60399b1e02a90668508fc21568c921bc40e7160816e1c99c3a036da12019d0ce429854d018c58205b819a3058af28e490a2850a0fe42c891a019806202a9a6e01080a66a240ab01d84e61164063432a0fe160816e10e80720ad9a1247686f21d1874e1d28c82326846a3e980b201884ba906808f6cd9b4e1c99ae1018dcca0189a326b8864a6c14067160816e8e4a14242c891a02190a2432a0fe36b843a0199a926fb9c2a01c82b61c986f26c38c82139a07d021c4fe1a140673949a121bc9a9200884fe3438cce3bf82e5018c0661458061019e41a018db361c99b4d010c95a0668085006c64e1e040032bc80026ba808e010801a912a2b217b87261c8870a6dc9a0e6df9b8a6d79a766d68ce6946401b6de801a6dc8cd20009aea02387266e287221c29b5e69d84566d6401b6de80026ba8042024808e0069b521108af22dc8b762d6a0ea34189e66dd806617b8e0a121872668e870a14481426e28f1e08b8061019caf20009aea83a80422798dfd018db5e6d687866c88efe1d39525010db5e0189b7a67180026ba808e1c89a760d18b5a2dd837a0069b5213e8af22dc87266e28f1e3bf962a56e8b0e11b9b72576a0ea0109a0e16d9b7d018d9c60009aea023872269d83462d68b760de801a6d484fa3058af20199a0e018851656c87266e28b0e6dc80a783a89e229040636c880ba018801a6d4823213e83460408fca0069b5213e808e0009aea1c28b226d640670009aea671801a6d484fa0238b722dd8b5a17ba4a61c885161c29a760de9b221e19b5a01983462c880ba1d38fca43795c2040867a1ed408f3068f5501fc46e06040432db8b5a2818a36282401b0009aea01085e23068f5a6d7801a67180026ba80421799a0e01885e26d985762dd8b5a1cb9a760de83ae0d1a1b21c684da6d69b220b6861e4059a3a3fa821a01f404300699c60009aea3078c1a2dd8b5a010872e3409a7602384861c99b8600a9b66683871a0eb9b5a2069b5e0de834655c956e55d84da14188261f29b226de957a6da88ae906408f00699c60009aea010872e69d806612e850e14a9b226d79b7a02e8d120239b7227184123f28a7a126874e1c69b59023c0ba0009aea1cb9a760198af283a89a61c684122f79b59010c01a0009aea2bc8b6e2d69b8a010808e12e850e14a9b226d79b7a3338efe029a0ea282872228d9b666df9a0e1718181029db7a34499c602e80026ba9b722718d5e4718a7a126874e1c59b59023c0026ba80a66e299c62db8b722d6a10e1219b726d78cfa6de8f1e2818efe1418261010db5e00699c669d80660009aea2bc8b762d683460de804212e850e14a9b226de80ba3448cce3bf889e6dca0ea269967d010c01a67183460009aea1108af28439b722c395b213685066c89b7a33e8d2e010401b0009aea1108c16149801a382808e8438a45023c01a0009aea02a86266da9a761108e0a6839b5e3078c1a2dc8b761789b6620583ae023871a6d687821d287ca5a7408f000808e6ba40ab0009aea00680ca149826633f9aad006c0026ba8c1a00680971cb87223d6408f30685e23d6401b68e9b5e0009aea02484423078c162bd8afe2dc8b7669d801a15d85e61789a0e0659b6605980720eb805a02c80d26c88436023871a1e19b5a1d382b64ba8fa63f981ad023cc1a3d6401b69d9a3a6d780026ba809214984423078c162bd8af22bf8b6e2dc8b762d69a4a912a10e3409b7a6dc9b8a3c78b0e3bf98161379b220348622006805a2a39af2186819666582720fb8bc6076979501fc166069404338a8c09006caf62bf8446034805a3078c161dd814a0998195000db5e0069b660009b5216884e6010906a42d9b526d9890e1a140430009b52139801a6d985a231e845d000c6ba0069b660009b221869b6a23d8c1e30688162dd861e0fb9a3a2db8c161888a8e6e08b723df95120108f665dd40432fe888e6ab8a5a0769b760a5954d006c0026c88c1e3068b722dd801a01085ea01f870e0269b5a1b98f7e1869b6a1e0881e0fb874a35086ba6cc407f6ab801a01080026c88c1e2dd8b5a09f892a187861a0fb841a109837a034808a14697aa054404300680026c89a0e01d807e67184f20109b7a93090763f5808e69d83462b68095023db7a671808e025c61e68e408f2bc8afe9248ada27183366dc80aa0bd404301f99c613c9a0e01d801a0009b222bc8b722dd851e1879a3a02d81660238ada0cd834669d870e010a41a1868781023c4323f28fce41a84661c08c866e28f961c4872a6d682b669d407f2bc807e13d9b7a8ac80873058a4501fda0e3058af201f9b7a8ac8a4501fc0026c8801a1889b8201d8cd69308d0e41e919614f401b6ab9b520068086023838269d807e1398af2116907a46580960369b7a8ac82ce6dc40db1398161025c38269d807e139845a41c90e6) (ReplayFast.packedGroup 6 0x288cf506bce1a8d141ab3e09651069cf8254e41970c08bb2221412b0c7812905acf422148e21059c95a30c41632d29f667f7858e754414f898891d050d152212411362c974e21b975d043c10e0449f4a1679d25044c5c21649d3d043dd6a7e5858e800410359787aa5aa40db03695a6040410b3bd859e1709f41040c7a61e395e9039cbba453a1ba72e89d101eccde01e895d036c0da56a95a656e40db03697d21e897f9036c79256997dd030cf6624198cd02cc00a7439e821639e3102ac8a226b8b9a2e99631029cc2225d408f82c808730d920101dc8e6106407317d8b3a060406719fa00d008caaa287972e88a401b2f9a1f9005c66e0058022006819a1ef40232d08017005802219b8e39008c19a3058022291406336885dd008cc162bc80a5005c02200586460004043135a379008c0660088062010807215d9af669184be08787d611640730188016000863a6cb4043010806700580021128dba01c806269f9bd20199bca01d9bc21c28726191863a6e99be26919b2e0ad8762135a37a84da4c501dc0620199bca69f8016000866e2bc882216b83ae23e80761918006691892e08789fa03040771128afa2bd84822df40670058642000406300580021908016000844a0188afa2bd80663408b7d01ccafa2bd8d2233e8cc1019cb722dd8016000806201985ae16d8076122878a133866e2d6891a3c680727029be624c8efa1d698c901cc6461c28b722d68f1a2dd848a1e284367049a5a6a59c326ee875a8e2816602f80723be82b64f49c1d01dc63a6d24067018801600080661758181019c016000863a01880160008dba1128afa2bd8066330847a1208cfa01d877d019c06606080161588001019c016000864200580021918d223428ca2018844a3078afa2bd8afe2dc8b761e283ee1c1806611ba15a0219b2a6cd9b3e1d287ca60a40872be8afe1c180861d6826d021dbaa6f99a861d383ae59e40672be8afe2dc8b761e287061ce8e6a01d8016000877e11f80861df844a2bd8afe01985663e840872be8afe2dc8b761e287066ca9b366cf874a1f297cd01dc4ce13f9b45019cb7630783ee2bc8496420908a29e8fe243990b201989021d6868259797d61eda1065c340676f99a863ef9a51018c66e06680421818866010c0160008dba1128076018873e18e806619b8b4201040631fe806101dc0160008dba112866e1d0863a019804216985ae6bf40672be8af689640632be8afe2dc8b761c1863a1908789010c53a0d5877d005c016160854a19b819a010870a088402301d807269b40170059a7a0088043160854a19b819a0184023152816e16080221c99ba66ef80660109bad019c0722bca0ea269806606a8fe667b8fd202199ce13e834604440872698af28ac9bb613f8efe358406708e82326ec89e66734017005819a208854a160866e018c5fe06040170058452160854a008c66e0668221005c0161609afe006c866060401702a802200580621f886e22dc8b76021808e006858205b854a10e819a01980b2034864e6a199e231b80720ad84fa2b68fca85080da3e5408f087858205b9a9a01c808e155a27a42a408f3699c2d021c02200580621f88086194864a70640871f89a621939a51005c0aa1b88b722dd8786008808e133874e0398086433a4c600582b61239a96420901a398408742290a60218c8a4c740e71d384ce11080621f887e6160854a19b819a3078c162bd8af22bf8b6e03981021c99be617f967a1df98362e0847619595c206584a601641031d39a9e70c82b639890a243289a21bb8c8e02140e7700872670e408f0239b4a1608cda53c402302a858205b8dae8e490a242b89a234d8022039808e6e79b49039c4ce1d38d1a12440871338291008cde200884820398d2e0408726021816e160a39242b8d3636b9c2a6e79c25021c16e160a39285090b2021410305b85828e4a14242c9bee021c91a02140e7110854a3024023008816e160a39242a90a236b877e84384fe13e80e6912804267a40e705b843a6a49bee70880720ad87260409c29008c4ba145846e144a4e2008872643f99dd008c58205ba39285090b203990a236b843a2dc8b5a3c78c9e00890fe67f40234328e5293180220ad9a923339209039caf203080866b440ab160816e02a9af60398dae8e490ae34d9bc21c99be26e79bd9040ce5243289463398fb24708d0a48e40e701887e26f2864e6f740db325855502adaf601887e21f186e2160816e2dc8b761e19b2e6f280aa8ff9bd902adbc2160816e42a90ae3fd91126ae892202a88ee3d880da6f78dae3468de9036c4422be8af6856848206040ab0f183de691821e02f81dd018c58205b806202a9af669f9bc21c980da6f840ab018858205b807602a82b669f40ab245a1fe15640671118c1e3058af62bf8d3a19484b606589d9018c58205b854a10e819a3078c162bd8afe01880e641980aa04080720ad806668486f24768c9a32487461d3874a15690a23e980b2023844634e8652))) (q (q (ReplayFast.packedGroup 6 0x21d83de63988de197867a0f9465f2f1962a65f80f62b38a566658a9a80e9cc61ac81590f7cf3221d882a0e38ebe0c187920d6902286e90d643ba10a447a47e1fb8f6a247848a1528de219b866219783de038451312886a66d0a1ca35c8d821bf8cc215a85111b7c56e1bb813215b86de21989a91b7cf865968bc65ea998203d87ae060867a5ea99825968bc62b38a566668a9a007815a1aca01115bc1320e9856e18ac49e0a1815d15bc3a6658960604c99663ac856e18a83a65da8f3282f888e41892623da8de215ecace893810515bc57a1b781310f9c1821a988de0cb8c4e27588663d59a428658c1a0f9856e2a246df237832e0e997aa64f96065968bc603d8ace295a08a6538b662a6801e85c815915ec3a604c99625ea993e581965a2f198c215e862b89f990115ed3963ed9246408a10a1e899663ac8c462ef857a3cc8f6a378862a06086c31a997164578e3918ad39640992264088bbe17c8bee1b08a561b7456f91e8456319932104cc3a604c862a04c83a615b41338bb83a604c873b15b862b18a8f8616399ad18ad9aa3e299b104cc3a6385a3a22f1873a8b1a13218a81320708f8e5e4992220a880241780f203d866e6049a3e65e462b18a962504cc13266a473b0e9813265747270c68d951c7c38e20a83bd1c1e2820ec470320c818101dc07673446ef3e1962d1b7c98665341c307098e117ecac2391440b4a48181047c46e047a3550e9e3068798e7a04c83a66ad99aa648946651883f6102885e5e48bc63d584121b7999265e9b621bb83123ad8abd0e9c5fa038a1e60e946ef0ed98e10e9c13258996f2519946217e99aa02a86ee65e8ac63938bc622499921c098121ec80f20e9893e5e4470336486d61db46ef04c85fa2698e4e1bb99922878aae1ae81b11bbc1325898bc666a83525e486eb217865117ec85e26a885e04c85fa19497911b7c13221794625198f563ce8f3e91386ba1db44132ab95ca89d841117ec3c6114841d06cce4a28e81b229042670eca29e09441330ab8132317826688996f9099e1e609945b307e803910ecc5a4968c520df43eb5a182020fa42f729c80850abc43a0bd85b20ab42a70c68ad61f381ca0fc82a516ce2ee16c8f8a230858e51c85ed16ce2ee50588c217b85b10abc2f610e82ad0a9c6d283082a617e42af0ab8c5e192d6424d8a3121caa3a210998450abc58e2f988c240c94163e294710a9c2ae0a9a2b21918e3d15ec88a21b996510ec2f610e857917ee0ea17e443b8898d8e1ae8c3687988c21148bc60ed843a414a0f248991a217c8086060886293f8c223cf8f3a19288b21a0c44211285f5192d97e3e0998110ec43a19284aa202464b63984aa5e545f30e38df50bdc57a19282f638585f28e8a3124d88a022f18b868ab886606091422a799963e3994d0bdc58e17c8b463a581823d38c221a08bc64508a922a88a9e28e8a42028804a61a82f68cc99763e2994d1a0c5ae362824d192c6ba114885e192865322ea26d192cc5e1078941181c1d648d45d73b388c28b989d63a58b6a6b985d517cd60617c8f8e181962918ad62a3e39605181d2ca28641c307098c117cd62e3e2960504cd6ca3e296fa4c08f8e28696f5049e1ca75186fa04c812694045ef2f99031178c1ce6d5424f2b591d20938a39177ca8e00e45d74948f15163c5b23e2858d16cd9623e0996516bc6be61745a706ea301168d292625458f6598f8e66c457f06883b115ec57a15f858e89f99023e39925163c35e4fb8a1a64a457f15e885e8c1936264a457b3e28f8215e99020d7996115ee30687999250d4ca9a0d445670c89af9156c4be7ec455767e812d153c45a91645473e28f8e524453f4da937e3e29371042c10a7f98ef61639f79124e3c25fe445b3e38f8660844531b7845a124886217f85f63d784423938282114825a390826e380a169124c85e124452b09c894109bc95609b44931b7849261744b71cb8f5d124c4b6110883e1249a0268d852735c87b9144c43619744b711686de12644a7254895629f8039126c1822ce849a129857e16c9f51129df661669f3d126cb3a48b85be6c244931b7845a0ebc3ae060448f061848336f8f55116c45a1b7a3062b58192390a11e474447b061857111ac64224c445f3e09761116c8621b78932190a395115ce423488e49114c2828fe8d22390426f254826e00e443b5e68f825e54437386803a2df44333a58925104cc222668a890ebcbb60eb84121608bd1104c3ae7fe85ae75043af16c85b61619d390a5cae20a2426f2b08a81088c2960889f55098c26209b438300283ae0e09ea90ebc00a7a0438315e9e31058cb4a05843570c8837a2d987810d0cb5e2d342e702798690b6c88e0aa42cf0228b31058c1620b385c233a42cf746859274c426f09b9f5d0a5da227d085867de42933cc8392223968a82f428b4c88d99012c04a00c81d109be03e1649fd9099d6f63e096f1098c2627e5857a8004263161973108ec54a8f1422f3e096b5088da0a7f441b3) (ReplayFast.packedGroup 6 0x399b65249496275a27e64d838e11f956a0bc963a05998a6068958e2a48aa22a7998e6698be282a898e24da44e88a884628241672e694925258c3a05942f32e6800e02a8c3a0b48b160bc895a2a795ca669447f02a800e89f99360e381b627599b61af94925258ad60a685ae06b8e4206699a6380958e9138a96663443f219a19610cc4368e541b702a800e10c800e02a81b655a98f666d8b9a524949630ea27e64d838e2c7886e58e843e62981672198f565c58c221048e6a6698a9e318958e469819a3598166291443f00380aa30e81a219e958e0508aa22a7878e66399a66098be23f741b702a800e06d8433208882a736993506dc0aa00398f666d8b9a30ea27e64d838e21b81b65e9a08e0c4905222192260ef819a2a49492525835f1af829b47481f31158c2228881eb85a8f4d06dc00e02a98f664d8b1e58e838e52494960fc811a07d86be2a4a0e20a6958d043cbe63a18e962d191825a0810d058c1f207a81b611fa235013cc22093400f02a800e10f835e2f98b0223c8e962d191825a084328b9850a3628d7a23b8d42013410f7808aba38ca1ee00e8162155404f2308f4e87c8c220138036110844a09381d2043453f82383e348784190f0c2d20f042f32e68c3a3188c023b591a639a895a48987d5003c0aa10f83e205aa22e30e800e3e291828288ec25a08be68b98e961df82f214f93ca4f3903114fc8f21e3937614f92511dfc87e21d98ad0bcc8f25a08b4614281a220ca432053838e4fd93fa40c400f0f888f25a08b4614281a220c9182362a43205a8be68b9a22e30e82f21f9800e1e397ee1f39809003c3e22f9a2e605a918236288f25a08b4614288320688c3a88ba4320bc87e61df800d1f9d8b663487cf0e38aa2563400f30e814e003838e2a899151dfd1828288ec205a8e9621b940650092510bcd82263c993221b878e0bc476b10d895649780391b7c5c273f43e323c96822d1850a2f98b020f896828b98b4623090320138036110844a4a09272074878e04243e34608d8a0c683f207d83e2309824d10fd1761df437719f814d0bcc38e05342bb3118ba62bb83760c182f21e48ebe21f86de408902686ea1be2518ce6435a10a359a47e10f82ba1da477f02aa27e1f38f8a1df47e330a8f3a0f892522da8b8e3c4477f1df8e964b492ce87d47cf1df8e964b892de87d477f1df8f8a1f347d73d38f5e30888221f547cf17587cd1f6ce6a5f247cf2e98c3a3a59f723d38f5e30888221f698b65f88b1643c895a2ac98d11dfc77e17587cd1f6c2d20dd83060bc879239a86de4098f4e256922630887d78f28a451f3c8f23a58b467dca09214287ce62b97da21d912a1e9867245447cf0bc8b1e21fa1ba1f397e91dfd9320e3882a2c78b8263c8e6a3b3877d1f3d11e106474b88187491dfce5e7dc877d1f2e0ea29247c36288672608478b1e4878e56f45b369985b20df42bb34782b91d0e08603ca45d1bcc2d20bca16615f43c30f088fe0e28c3a0ee904286e8ba647389068b2420f0c6820b23787821e286fa12ba501047c6a204ea4a2047416b1c9820e00e820a3d088d20e798660c688520e88e9605a82ea1d0809243842bb3948ba63118c3a2bb898239c8f2e4848f6a3f08daa1bc82ba462457f1c0857e06047bf237a4d91dfd93258d998a43c9821077cff607747773af8c46833831283b42f32e982f11d2c39e23497c502ac74a8a680a91d8c38a823910a21247572198f55192c8f2192474b23c80aa8bb8649106c67210646ef2d98b8e853462b4678dcd044c2ea89140ab02a80db23c862902ae13241381128bb959a02a866e23c95ea21ea08e83c91168b195f620a891e1ac80d902ae13241381128bb959a58c8b0202a95ea4e1887a2218a923858e41044e2ee41381123b7a17a21a83c24d38b29044e2ee413a2c604483c25d387921bb473f5c581811bbd50639a96411b7cc3a5f09c9a28a465f3de8f762e3a4b1168cc3a0ec871e0b495f5058c44a1108036013850a492816115ec57a7b2449b17d849915ec91a7a5456f579878e56d441b1e3891d0f9e00e807875a7e941fb07ea1cd0f7cad231a413304c83de0e986290f7c56e04c83a60f783e658a97aa8bd997e2d98b6a2e5a27e5e599b2220830261ca0f24459926106882a19b86b224787a6605441b66c9796220992620a82921b8841a16887a615e45a35e5830261c905686e835a03f857b2de9815106d92620a99b23cc9796220830261c905288c838a1fb854a415a1d263988ee1e4a47e42583c90f9c56e1bb83de0e983e61068bc615b81321eb97aa4998f865e6998227a99990f9c56e1bb81320f7856e0f9857a89f992915ed79a5ea998251c94761af8ae60e9a3aa60689aa06c857a30887123d3457b2b98c6a2d997aa1af857a61781b21158e023608c2285a8e650f9cf8615b43df15b81321b7962a66c97aa596997e2f18bba03d83de64985a220c867a0f988ca63943e70c1879221f8b2d0f7d65a2f1962a5ea997e03d8bba51b946a)) (q (ReplayFast.packedGroup 6 0x30a8f4d0ffc10e558800e04c87920c1891e447a1ba25aa23e6614377043800e04c947a51f832b3aa82ff1af80a72b58f4e029845687c42f332a8cba1da42e7043800e0aec9f604c416b452818104bc95225585dd043c12e05a83fe23c810d07ece5239d416b04b81fa2f2a2e60ae816a30da31625397ae0b188f22d19682413850a20c91fa3e282f10aec16a43d82ba3e293590aee3162538d5105ae2ba0ae88f210896826aa904e05a9bce23b9ecd0aee316253934235441fb003812e17588f22d1968214282ae20c9792638981221e853d070c8667b241b721e87dd05ac1fa15b41671e68436193a1e904bd17606d800e059816a3e2812e8ae94622f988aa40c412f22a812e070a46e4f28d51070c8f26489626070838e20a847d04bc8f210b82ba22a887e0b9843a1e4812e20a97ae0b196822d1818290c81a21c1891d04bcbca3a593f604b42e721f8e9622a9922518962620a8b465a0989290c9812068841a03c912240282420b98f4d0aec8aa2f1929a354416b05981b6003816a0ae82fe23c842e7358f8a63842ff0ae88f210b8f8a589879221f88d27b3416706d800e0ca81650b9c1d61f84167059a2ba43d83760bf82e68c5894e91b82f10b9d0f630da31625382e62d1838e20a886e5a081821e2a43205042ff30d90f65eb82c654e94b2866904286e82fe91b95290ddd0f65eb82c664c956658da47266280f62ee837691b98f10ddc82a0e3886e1e492b27339022409a1ba2fd90ee489911e1fb83b224785822d198a1059e126059432b00382ba236816506dce6e06d800e0ca83763e2843b8aea31625392ce354437700381b63e2832a2f28cbe91b968207ea3163a497161af8182843812e11282210cac8f20dd81c20ca8f8a10e96250cacf8a0ca992220a838e23c8376070847f21d8f3251894660cb8ece2378e7e1e098121b886fe1e987ea811a2321c4870a4469f6e24784ee494a05d0ddcf8a0dd9466518837e58943773e283061e4887e3af832a648838e20a8f323a597165a08182604841a44590d643ba10a91f87ee3da848a1528de207d9c350cacf420e788523d485b23a588f21d242ff2ec92b10bcce922f293da04b42e73a48bca500812d07ec7921e997d906dc00e39b81b60598bca3a688c23a497ae91c8f4e88082c60ae8c222a291d25009486511819a0e38baa48a8a96430945a2e181f906dce6e06d418b0fc81890aecf4293b41b728690f60ab9461059c2ae66b40ab26aa08a2d897aa2b395ca287a0d288a802225e81b217a9869003c1668a6816623c82f2229a27e02a8c460bc81660038c3a2c08aee2b38a5682297aa2e589aa06d94ae57d961e0e38f3221982e606086b217c832a06c41b705997aa30e81b62c5a4aa099c95a0ae41b70b488220039536644991a21980f62a6818282d867a09940ab89f800e02a963a06d88de0cb80aa89f800e64d816682297aa2d9998e43ca17260942f389f816659682fe0bc800e0f092d64b695f620a8f3205997aa89f965a0bc8c46003824a1af8ae630e8b022bb829a617819a09385a20caca128d342ff0bc800e4d4934a566975e2c7a4aa21d8f320e3882a44a903a43b87ee36c8b821fa8e52410917a8428c3a2e98b163398c4639c89824848eba3f08f6a9318d160bf95550bcc00e02a993658ea4f65e941b700380aa64d81b658e42e756e8216585815a2a680fa007411f15883a204742bb2848a3906dcb1e63d41670598f8a00381b620a992e20c885662741b70598f8a06d426321d88825d7424b0e2838e5d741b709288f20988426003956206d81665e788820ae992e0b9989e21986a615e42e730e85f240ea0f20f6a1de075a33266742bb21488c67b8426306d800e059824a5e788820aa963251e947e895992e0598f321af88820e28c460038c3a2bb8ad6098903a83ca10a46198720f68a122d481d68518f6a298999d098c00e51e947e30e871e0668299092c00e0ae956205981b6232992e21d8c3a2bb88de092826221986a680742632379562232992e3cc838e0cb947a51f8c4662785f2068903a43ba10a46187ee1fa8a1215286e21e0877a3ab8ee23da8de20b983ee18782610b9cc2a82b8f4d098dd4e09882e6199424b19e824a62742bb00388f206d88ca64b838e2ff96321ef8b8230aa2b5092d47a51f867e144981d06dc1663e2816600398ee21f80aa30e88f206d956289f824a5e788ee10987627b88866627424b059800e89f992e0e398ee06d9562092800e51e97163a28ea610d86a6390947e91e8866059887e30e8b023d585e22b18c222a2938e35c8a46607819a1e38375092cf320e3800e558887e3af8c4630e8b022bb989e17c81a219e814240e90461e3a10a461900a6078f6a37886b22848a5668f81b26678a92298824906dc16600398ee3118c3a2bba27e64b838e3cc81b65e7a08e414922645683be284819a47441b7059800e63b81b658c947a51f925506dcb1e0ae416700380aa06d816620a883264d832a629416706d80aa) (ReplayFast.packedGroup 6 0x2159931019c43a0038f8604a8096019883220a807602a80da54c86c682440db0a8818102ac83220a882201d810e23c850a8b195321a88c56385a3128658e422d98b8e2dc82965624067019809620c882a208812a03680760039486523956664c98a23d083a2047816289585621a898f249e9e9a86180aa0ad848a1b88662206a1da031cea63a2843502ac07600398f249e87960c4a2d2823409702aa13201980aa04a80da01d9566031813a1ab84a2150853633e807652394860c88d722a2814e02586ed053c4a21e1870a050c71a3d740c701d9566003807660887aa52394860e288f21af80c666b8c3a275a256705814210f87c1050c14e0668ad60a640c701d8b0286340ab07080660e28c4a04a80da01d800e520948a55998f249e9e9a1e5831282380aa414905619b9226466a1d21dc848a8638aee2e88c3a3ee91fa0ef8d1e03182ca0b5814212e813a6c0849606090820678f9d050d8221f084d68a39715019c07601997a204aa3a2538412b01980da01d800e23c8216109a27e04a814220aa09264ca2ba3cd99222e8819662b832223882be69741970038eb61e5a08e415919a38586c1050c19684c81962758076521948e050866e19f867a60898a26d0846e2198d72360a40d050c076036a18e30e800e2e8a27e64c88f204a9c16065838a0198216109820e06085f205090421ea8efa45e98222c686b20b19e967ab98461c4a441083c8661a99e95065c196070c0da0198076192419704aa27e019807623c8216109800e23b91fe63c412b89f806601d88f20858426036800e5d697a204a974a0c89ace5c687aa19f9e923cd82bd04ac38e20a806601d88f20858426036800e1e5886e8ae979230e81960709735049e2c65e840670038f8601941130c688de85c8b660449b12049820e0bc41270b886fa0ce406710e80da019a2ee01d812655994865239255049c07652394860c6800e068867a04988de232a18e64c8c3a17c9042411914e402820e04a998a090982285ca1ca2d986fa04482f390fa501083c8de0c682ea0b8820e0bc82029408b860da90c5090e25e29599a104ac31a04aa0c603b81361818241049c67a20c807600398f21e5a18e30e812664c838e21b8195049c39e1c988d23d08852205863618483e5019c43a036840a06082fa87082fa2ff807600394865239932559882a1a9812621998221ea80650bee2ee01d800e521948e64c927a63c87962199716863a19639a8e8a2e88c3a91e8d4a3c192324898d661c78b12066895a7298755049c8de0c6812506dcd1a125a3b237a40db0038f8610e8076036a3a258d40db02c843a036807684c9635036c0da10e81b601d95d652a95e6565883219e80a9036c43a01d80d906dc00e3e1a4ea01d800e3e39635036e2ee58d40770038f860ac810e01d80da89481320f080da23982b289481b62b988e6230a1324b782850b9e39606c84563808c2207a41b700382b204388f201d80da89481322e88aee31283c6127927e06d961a82383124158fba26181fe588428716b86be07c824d06dc49e57b40db939807502ac00e1e581b501dc0b202a8ae631a8b668c480da0ac810e02aa24a10381322b98c6a2da8b66596800e23c959e01d82d21eb8b1e0b9a08643c975226f97222de89aa1c39df9036c0aa2b98c6a2d9a31202a965a89f976102ac0aa8a680d9065c67a05040ab8a6a27e0ac810e04c80aa54e94ea52c8b1e54a88de00387ae28382fa2c7952a5ea955243c95020a1a17102ae27e144818219e87020ac810e04c8c3a00397aa065838e17c903a410a296453a1ba02a82d21eb86f22fa834a050874263480ee21a86b235d9ded02ac2b200397aa58680aa2b396222618a9a89795be1ac81b22998e41065c2b2043813200395fa0b487ae15fa166065451321982b226a419706595f90fad19a3c142f30c688de0fa41fb3468ded046c2f204641bb06e81f913bcece15942e730e82e50bcc9520bc44e330e8a2911fc3a65b2443b3e3800d043ceea04343ff3818dfa384803a33043772808dfa381a48a00e99f9051c4e205142ff1368b210b9cba62c542df3f1872a2c94197574991502ccf86003407701d9781003c0b2003810e06540b30ac80b10adc312875a08d065c0b28a6813102cc0b206542931a986e5098c1ae189a33102cc0b28ae800e0ab41fb2b5a119065c10e02c800e8ae99a902cc10e0b99a1a0658f8a04382fe0dd8196098824a23c84220b9800e04c979e64b8e8e20a8f324148292489a2321fb854a3aa9716060800a7bc9f027c988ee07e87464848fc293182b60ec9dde066872202c41970dd82fe0b9800e043813266d97a664d8c360c08e8e21c882a41481960b792262a482c61c78fc6066998e2a5a22a6694377043800e6aa81310bfc2e60439a1a003810e04c88f20b99aaa3aa971606083763e2990e15199362958b26669998e2a591420bf95690ddc10e0b999b6003813223c9aaa64b88763aa971606088320dd956219e83fe63b87be)))) (q (q (q (ReplayFast.packedGroup 6 0x2b382ee25089320c99a423d78f563068c0e308819e29180ae45c897d067c72e33e8d9a34b886a00e84420279a021c681be22e841e0b0805a0c7828a0db819e599966e59a963e29b94b90c9c03a0c942ef3908ad62b382ee0cd9362908867e11696710cdce422ab803a0188e3a0c9ccfa11085250c5c0ce052836625040170059a1d0bed4fe5408f8253e42f37f39fba2c39de90bbd4d25318f8e53342cf0b3863600e823274b9d56134891a18f8e1e12442cf0899c420879c4d0b2c5fe0eb42bf9049c41089c22608c9cdd0aec1520568be6556419f0679c8e099c4ce72a419f134814f13e9fb1034dc967309c8e1a190ba42c89a28508811018c0620539f5a06780d27e984c2803419f067814e0a687fd034c19e03487fe022814e6e49b9601884ba01c818611282ce05281522f897aa2a9803a016831634f863618c9e96825869e109419f0539f5a0189c9e13ca00d053c0621ff814e06782667cd82a31339f69099c4e6156419f38e819e390414f018814e72184fa7da414f01884ea1399ca9018c14e0189c9e0998e4215d87fe1a680710a6c2727a5426739087fe018824380ba0323689f5a3388a363748b36808406339087fe0189f920af8241058cf0281540631ff814e01c806215d81621a69c85058c5761ff807216a869a72f40631ff8a3601c80627e39f823688cde37491de34d8a7a42f85027df863e764a38e18c9f35018c14e1ff8a360a6818228b807238e8aae2b1819e058820e0998ce241b8062477846229ea38e769416300e81ca073818611281626f580ca04582120168d72360839620d429b72f9cb62cd906d090ca3681b846241a90b6090868509adc8616a9cbd099ddae81aa38e47c8461083dfba118906a42d86862469fb1058ce0a677414f390814e7d6a02e80c8da2338a3ba41e8d36372414f1ff8a3605381820af81620999f8e7e09d923688cde089820e7cd899683e9081083cad6083426706087fe28d806a16a829a81a8cee099a3de7f142671ff818216a82a2089820f060807218ca22224c890a531416306082be2a480720589f8e18d8da20ae9f35058c1820af807201a85aa6fe9bf281a8cee18d9fc62658162420913225789b22708996422910e07581821ff818618f82ba8888d9e2858de624285720cf87c6459889a22583121d98fb9053c7fe28d8576053a07a7e4a06e0bb906641e8a7a34da34209a9fca083826676c426b02e8495053c57601c826a7e39f823688cde37491de34d8a7a42f89960539f3618d9d9109ac57601c806a101906641e906a29e8d3642d8996053826a41b86367f142bf81e85aa7e442bb346863e8df855288841630608072058a07a26590924448df218f8f66888416316a9f9236881610adc5760ae82b60af9db27e4814e01a86b610142bf265908229e906a42c82ee0539d910aee07a7e3899601a91f210142b715d82b67e09f923378da2265862a42042b715d807201a8406419906a29e90b6265850218fa0650a5c2967cd42a30a09ef10a6dd9e16a9dad0a5dfa616a9fc509adda676c9dae33b8f25099c46241a90b60534243246a055083c63601c41e302d822a07841fb43e895d07ac08225741c3340843504ec0ca04e419f0348522064419744d806d064c08a09ea435058c9968ec81f9053c2261a2413b09a8151049c8ea385865d047c11e6b196be21f969d047d6b25b5888a5a8410f04396b222396d5043c88221c96bd036c19228e8a42028897e329855d02ccaee138826630140970029ef101ddef21b79e1d019dd567da85c2814400f025870210e80da84c80b2025806600387ae0cd807604388f23e181820f09486523813289f99327058e8e83c8eaa445891e19b814d036c076019833602c810e04783c204c8eaa03693ca05840db02c811e823905686e80d902cc43a02c8f36845807604e934202c80660cd810e5d281265d68b1e04c8eaa058cf368c48ea22d98eda3b48ec9049c07604e80b23d8812502cc43a02c813b02580660cd8076003810e23c8f8e3e1818220c813a0cb88de1ef838630a8f9a521948e06581322e08e6a87b816207a41972758eaa3a8a1ee33081633b8884d04ee2ee047c09606088320038f863e380661eb833601d810e521948e63ca27e64c8b1e21b81323aa811e1ac813a247814f19e80a6559413b0038f8e01d8f86019a27e64c83360438b1e04c8eaa5239486447a1ba2c980a66629396559411f025818220c800e3e18f8e01987ae01d87c2116891e447a1ba1d780fe2c99989036c0660038336043a0e60ae40b301d80b1025c43a019833604380960f080d9025c096275886604e807600393423e197a28658f3604740b302c97a104ec096019833601d88f21ef8866690412b0e38b8204c411f0ffa035025c00e019833601d810e02c8f8e02598f28bb974a0f082b9025c0660cd810e0258b1e036d14a04c40ab0c983965f1409700380660cd80760438f8e02580aa62ba2ee5d693820ae40ab8b1809701d800e3e38f86) (ReplayFast.packedGroup 6 0x1a8282020406b06181d215d8f4a368864280c403301a80320269df20d1846641990720bf90e680287b63958806950414f4d8849101ecf0a3c389de0ae4047053804601e81522b597be00784bd054c272793414f007807a7e9814e723407b13680460078062003840a01e84d6133a04e7daa05291281925ef8151064c57608585da0959fe27688ff225b415312f828e7b240831908e4101ed7be0a684be0a39e95011c2a201e81ea72380926ce9b360079fa67f183867ec84fe7f08cfa91285760208eea362815a05482ba07b80463c2a1b68ac9fce3678cda37391e64868b0a3a08e520bc87167eb408300782a201e81ea7239fb27e984fe0209fc1035c15a0db8289020c08212d9de9020e44a15d8cfa0079fc603585da0649f9e1158da62b78d9a7ee89a602040d733e80926ce9b3600784be27c815a054a1aa79380d60d941eb007807a0539fa501ec2a200781ea01e826607e84d613380922509bc26f1a04e362815a0ae81ee0da8f0a0e9a2b277da05a2c3a04907edb926e58266024894280384de80a8d8a05682ba07b836a3c283a68ac9add01ec1ea0a8801e13681fa13484d6133a04e0b280920c58cfa91285768f6806200389322509d568149bc23b19da208788ba1a3841e42e836e844828a26989ee01ea04907ec1ea136801e0a8833613584ce813801e02483166808cfa15d85da8f68932250a0526f09fe236988ba107836e0da93220a29df62b789a68128083337808207e8dd10cdc3c280b9a021769fd6369857633e8092250a00e0cd84562b78d9a80889a63378dd247791e6850a11247d895e76780826e3836a77c44db007826507ad7be0a8801e09981ea12f84da13584ce813809233ea44a27ca3da056815286a80d66f083667b244db09984d312f83c26e49b960248cfa27c815a054a1aa03584c30d99e9512fc4563928ade29241eb00782a209981ea12f84d6133a04e064c01e6808e2606485da90544bf07a826680ba00e0cdc4de80a8e2627c80ae80c41eb09984563908e4a2b7833668089a615d85da12f84ce7f8a0528128da63379eca374842e0da91e677da11207a44bf3929a021768576269a02e8089fd63378da637491e6844895e02084b677c426712f84d209944bf72784da80342a300782a27e99f361399fb10a8c01e10282a27d6440b13084be80341473408f5d007c6ba0078f5e05185ca340848600b84f9051d362030814613a8e3210244eb3eb8f550fbc31a0fb401f1af801d128d54a5538f82551401f1a981460608526007a2ee030d7be124401f051843e060a10e13a801e189862e14d81821498182757843e84384ea3d7a2ee1c6877a12884da1d680c2730401f060843e843801e14de44a14884de128401f060801e10f4527109a511007e10e1108f5e3408e8a10d84a213784da1489cc27138e3200745138c1848d051c146142c18617484fb3d59cda36f414705184a76e18f5d051c4a60518e2e1a98e0e386a28600e84cb1ee8f5689d9831051c6ba05144c73cf8dc5129c27e1b491c9052caca20fa1a9051c6a61afa286060814638c814a1298d6a35e87b9051ce362b18a3610ea406051414b4d88149122c42640d42630988eee2e1a179052c6a60608e3213d86be0e884923d5800e3088a3a02886e6074a3321229a160528502296822a54f427709d808a6b0445b7f8a0521649f69052dfca7e484c673040cf32d8d3240380ce6ff8149058c50a10e8512271806e44f91d63568d623438161102c45a132a04e1309f89009df921649ffd007c01e72f8026710425f3c0825d051c50a10284fa05189c672f44fb40784fa721443b10ea069148e0767fd859e75845133328cd67e3450b127a075140dc8672f84fb1649c95132c4ca11644f7103a07113cdfea7df859281844cb13784ca7da4493153849113adf9e7f19d2e4839fb9128dfe2755a052483a049102c40a7f1449f7e285927fd414781ea0767e39cbe7f18cd6051448b76b84637648592766445b7f09f3613d9fb110fc60244b443b7e085927fb440f7fc85927e1440b7cd85927e743e73838e1a380803a5ec43c380a84de80340633d783860318061096cf5e0e1825a0ebce1a00e8e0e1ee425b340825a1aa43670db83662e443a3908839f0e78f8e3e297050e7d6fe3e197010e1c44211280710d2ce1a00e8e02348833f85a8f5d0ced6728fa9675096c64201c41c311081c1025c25a02543373488cfa366432732e84350bbcaae045c03a1ee40af3468115018d7be3908ac62ab806238e8cfa02ba02e80ca00e0cd83263668d0a34b9fa60458f5645c8c220bb41173689a0228d8576176a0227f58cde37491de34da14292ea18a1369d9e0459c9d0cdc0ae8038e422b58ac62b3806238e8cfa0cd8d9a86a8d2e3d793627e9871a908a00a15e874e109842e040831a1e143372ab83250c7d90e523941e3e1947d0bbe0ea291419f8d48b6285740af3908e3a01884422ab803a02b8cfa35a87b902bc06238e8cfa3908ad62b18aae)) (q (ReplayFast.packedGroup 6 0x740431119a4e6928ca2329833d00ec6a6005843e0048027143a10e38c8a49005c6a600486220058042004802681d818238da07a28d8ac610e9ffa36b86b2186827613c803a72f4043004844634b8e32016402714384a5005c01218880160048e3600984ba143851a1b2818228d816214040271a9801638d80120608a362b1861a09d84a6127802610e84f21408da200ed19201b40171ae801500ac02a952401700580331a98181005c8ce004862200c80161404033187862204b851e34b844609d8d7e1ee40172338012187846238c840e08a802629680167d181720788ffa4448df23d9861a13c401738c861e005800e00c8a865324017187801600cc27e8ef40178cb953d004d7be0049fc60249fa6018800e00584ba00c803a0b29d2e16d80427f08cca7ec8ec63c09d9673290ba42d99ee467a34235540437f19fa674b85b61ff806200384ba14b9c8e08c805d00ec0320049fc60248062003801612e80420148e4a38e827a14e803a24c86567e99f9e1619d96173896d014c0120249fa600584ba14b9f360a589320148a36083403302480127e98062003801601080320b287fe74b852e7f08e4a38e9fb21918f02765821e2b5954900cc0127f180927e98062003801612e80327f08cca02f806a7e78586369a181017c69642d919e017406b06185da13e405f3758c7e377401301a809238e805e0b2846a004406b0058d72024805e1ff8cfa0e18151017c012024804214a8012010805e0248e3a0968015017c08a0048092018800e00584ba14b807225089320618ec607485760148e2628d824222e868610790ba0daa0fe7798406764a4d67e440530208071010c0920058032150403b06185da5a3401300e80122b584e900ec09200487fe0b28386018801612e80423928e3a2a48dba19180527dc8e6a3408aae00ea1b63c8982e2f2842e7a5806a017821e761405f00395465298bc60b48c01014ce3a0b28e4a1918de2018800e2b18aae014805e01a821e76a9da23c0996a65182f6655406b7589d66737a1c63329e71017d5465528f824d8954d014e02e803a02a01a9d9d010c01602480123608d720e182ee13a401300481ca00480920108e4a09e80c5010c0420058d8235c818200480920e18096014405b68d84c9014c26e1ee404306184f9004c092018800e0e1801612e80323928e3a02f809e0148576176847202b801229d817e0329bd6382803a01682122b18a2e195843602a8396037968630b8e5a0d94013017868642e90b2268a142010880e76b9daa8ff8d120048495010dff60109d9902bce4a018800e02b8a3603480ba1a190ba42d89a24678a32125a34281d40d380b9fd680aa0223328da6065405300c80be027809238e838607480523808e0e0cf40c7024854200540bf024853a00540af7279cbe725868642e90b242d89a2850919e8ff80128d0849500cc01635c8032024c6b2005406b33280be01a401f0079d55011dc421679c95007c59e7f840175ef801e005804638e405f80b9fa680aa00e7678cca09740473d7838603140330e18191005c01e0e1834a00c801e39089f205280320078e4227c804612484523d7883e0568d9a86a8d2a01780ae024a44a1cb813a8daa20e1988366176801502bc83e11487fe0228f560c5a36a30680d6250405f6e59b92130403300c801e01783860f9405f01780323d78e8a070405f00780620e1804600c8f5e017846a01c406b3c0a525017c00e4dba2e2124403300c801e38e40335ef801e01180327239fa60178e267ef823e3488e260e1883e06d9276132405f5ef805e11480327f2801e3909fc67e99c8e01180620038f5e01a872e7ec9dea0d180ae0be949e2b2814a2e3a0c502bcda208c9d2e28d9a027ee8576337a18101adfc60a58f927cd405f5ef804605340335ef8032011805d00cc06a00c8cfa00783860eb406b02b806a00c8cfa011801e0e1806200380d20b281ea24c863e08988be0be41eb4db849253d814a27382cd034c0ae02e806a00c8cfa680857600780460e1806200388c21ee8d0a85d40af01a8032011801e018800e72a80ae3488cfa0e183261ee40af7308d1a02b82ca0afa4d68e09c4e1d6863e72c40af680857617680d101ac06a00c80ae0078cfa011838606dc4521248f5e3a283fd02bc01e8e5406b0079c9e00c804601a80ae24c8e268099c9e1959d9e08a8e160be40af3488386018800e4db84923d78dfa85a406b80380ba80ba0323908da201aa01e02b82ca752863e767821a0be8f6206d40af2b180ad064c83e054c8c21ee406b3688f6606d40330118032017c4520534033007804600c805e72f814e24c87fe01c8386018800e144819201a405f007804600c814e24c801e011814e01c87fe0e18062003845201a805e0548512064c6421ff80a20ad4153721826a338a07e41e8d36377406b20f818623081d21ee8576342863e1a190ba26884968e180ba713403301c87fe727a00e05389322508f5e80b9f5a33880620038032) (ReplayFast.packedGroup 6 0x4b838e036a2ee05ce2ba2178866001802220882ae00d816300781a25638a9e2a8804204695ca82aa16e90e411b6568f826554037230a2ba2198be63a5918240c8f4e3628d7a00da28625f9ca5036c12e3dca2ba217886600188522b580da0fc86be04684420e0412f8bb812e217885205880aa008842e57c8c3621991be3a5968217597e662a916e2a4815d058c85e214812e008816205be2ee46f4163217885204b93e24f7814b3a58ad606e8f4e30a8fae3ce81c6494829e4a5985d04bc12e058814a05b812b219885e208817259089f639a812905ccc36001954e17c91422a890422a4994a45e80b625a996505bc12e058813b2b580d6410917a02d813a27d82ad04ec8c221794320ca9965035c38e30d88220ef80d60668eaa04e416304b885e21980063e0814a053954a4508a9e2959955053cf323e08f622179426008831e0e38c3630f88222b5805a0ca858d052c12e30d885e00888220529226469a30e053842e30da30e2a48e96219815f2308f4e3088fae28ea28601280a208087e1053ce9621781f609b86be3d381fe16ba3963ce8d8a35e86925028a96503414b0e38c360eea2ea035412f217812e8bb961104bcc36217886600188223e0960e3a5812e52985f248991a6021a46257f412f30d814648991a640a95fe2ea812e31841470e383be06699d504ecfae3d341372bb82d2138a1be26c834d04bca9607f9601049cbbe1ec8ee5043d30a003941d042d8c600396a5040d6560039775039c3122bb83922e789863ee9bea4158a6292540e321c83e286b40df21c86721e9a0a5035c2ae0e383cd034e25e8378d4d032c67a41740c717e9955030ce162ab826102cd6e655796d9023c08e17c409324e83a5018d8fe12a98bd017c1021e3879659c40530c882ea04d8379008e29a017a24a0f784162f580520089582003960d008c05201783de2f58b962d8a24a10084162b4a2925ea8852018800e04c959257f95f22bb8c4a008a132578a2be0c484aa3ad939258040230178ad28a483de2f5806204c8aee014a24a10597aa1008b9600395fe4b0959258480928c28022580898602c877657840b327586be10c40933088fae093a3f9018c05e89284160f78b6601492aa2ca80b255e405301783de2f58ad28a4805203183de2f58b668928402105882221480620038c3a0b49772024817a47340630f78bd64c397aa4c48ad28a48285014c05e0f78bd62d9a24a10084162b4a2922088852014800e04c8c3a0b4806285e886a0aa97560e383ba410a1ba839a1325d14063214a24a1058402208806202ec0ba0d8406330e800e2b497565dd838e3118f320164053017885289284160f78bd62e58b661008ad28a497aa01880525ac96465b08aee0c080c285e886a46d9062032899e5b140cb31289862d58eb684c96a1030e24a1008416591830231297aa5b096b20f78b9604396d646d8eb23cc90564188fba49889863da80c25b140630f78b662b4a2925ea80ca8c480623e1931a4c596be8ea96761b681f206c40cb0f78b6689284024b98f862ca9655031c1325bd40c3378819d02fc39a3d9a451017d17601740bb3be8071017c85e01740831e4830621b89b9017d7aa8228ace0388b622f08b3e0178a1e572a43a83481b2028820617a81d1017c0e22b38b3e8228bc22d997aa208805e0148aee0208c3a89f80ba4b094a658395fe58095f2310838e2198b2a001961217c8f3240e9042461914e284a25e06c86b256a40bb0b480b645f904a0f583b20e3819a63e98fe292895a54b898603d8a9a07940b7138893a25687d9020cb6a2d996c255e94c65b496c62a6a27e02087b21e896623a796a1020d4c655e96c203d80b62198006036808102dc0f629081b228e819a19b80b5017c0e22b38b3e8228b6a2d997aa003805e5b794d256096ea2a6a27e02e87a61e496723a796a902ec00e53495825ea80ba5b7405f00380e22b38b3e8228b660178f860579585017c00e8228b6602f926a2ca805d02fc0e22b38b3e8228b6605787ae89f97aa0188f8600396ee2a680bb21980f68228bc22b397aa06080da19e80822908a3a06680b725682520399005020ca2672ba28a0204063003806102ccf8656140af3cc87ed02ad52e00394c1027d4da00394b5025d7660039649024d9720b6990901ac06a8eb98cd01ac8b601a40831f2810901cc3020e28c3a0b4a1925f0406f30e805901ad8625d1405b01695a1018cf865b8405f0038f86535405b410904a45e80b1014c13211f4047003839d010d94a3e09945009c0264c1403b58287a263140270039419007c4a200383a1005d522559a0ce5384013004801e18e801601c8146004801e11183ad007c01638e883e004801638e8d2e1118151005c01218286a600486220079ffa81e8dae0608012005843e009a076759816e1af861a18786ba14980427579dae0f19cbe48580b608681de48140271a98025007c6be1a986ba00e8182005801210f850e1488042011852618781260308506))) (q (q (ReplayFast.packedGroup 6 0x9c82e004400b008800a214802a5ad88665a4885e5b388220098f36413a13288496fe8e8810a59380ca5334027008800a00a885e5b3802600d885e008800a00a96ce219969200994ce19e88525ad882255f842e0e78e965a085d659b810a037808259396da2b1815d00dc0360e740272178022002802a5b3802655f804e0e74027008800a214802a5ad88665a4885e5b3802604388220e79682052966e037964d00ac03e00e800e002885e008802a65ba2ee109806100ac00e2178022002886600f80a2654803a8ae995e00d996a2e8800630e8852641954617c9046402904245e903a842a0f20688aee0e380260438c463cc8eb24618a1287780425db99420c68ac62ac8a422568972012802a8bea5020b1886a4268f6a5fd8a4e2988f45010c00a003885e008803e00e803665a8eb221499063cca2ba6578ba2219800630e954617c9042453903a84290ee83c8aee0e38026043882287795c6897976e5fd86b204498c622280ae1fa8f6a152875237883420888e3a01284761458202198403f217800e002802200ea2ba6578c3a2bb8852641838e013996a06e8ba200f8f725db81fe8e8995265b8f3201098c612a83ca1dd8a5e414404304f8be2008885e0028026043812201497ba82e403f00ea2ba00f403b0038022217800a208960a0108f3640fa1168bb996a00e976e01c89f665740430108ac6010885e214800a008800e641996e3cc8c46582838e20882de01b995d010c00e217800a008996e5828852641838e6508056551842e010976e82f8302031905665aa1ba04983525fd99521ac81ad010c022002885e003960a03d8bba3118852641838e2198006009810e2088a56654898601681d631d98c63af8306010995e3aa806a65a875e408902686f92262fb85f101ac7e23d3405b2a6898606882463ff90028a5922629a8bf217c4057003885e002802265b960a2149906009810e20886be015976e0b68059015c6be217885200280220039906311960a0e3802604388662088ad6052996a3ac80566318306010805b6578eaa029405707d8c5a00887be2378c1e30a83964e285a612b865a0638669010cbba0f5903a410a1ba45e813500fc6be008885e00280260438ad60b9400b214800a0038f8e00f804241396b9010c00a003803e010a2aa3cd88660608f8e20880568aea0ca5bd96aa8848e165948392038831208d96722a48bcd015c00a003803e010a2aa3cd8f8e20880565aa95820c187928848e16594839282989f619b96f69238e41015d04e00f404384c803f21981820028f8a00388522178022208839e4c5931a5af8e965a0967600f811e5ab841a1e380e24479126595a1ba8678042561a2ba674837e5be96e249094d5010cbb20c185320d694d603b80fe5b88e5e3628ae2015403f002800e00885d60e7400b2178022002804200f806a109805a01896d5016c042217800a016803d01ac00a00f885e010a2ee5b5805b3e080365b4403f002885e01094c621496b200fa2ee591a132385a2d65a8886a12a89f683c847e468a2c28db8a9209896c500fc85e008804210b800a21496b25b5803e016964500fc85e00280220e8885e008804210b800a55e94c64bc92f621980063a5968259880f219d85d65a886f640b8f4e057900a00f87e1010e3a20028042217802201383a1010e3a2002885e21496b200896d60109646108805b0e480c63e096d1010c85e00292f24bd802205283a1002c85e219800621480222088c3603680425d5838a002842602a81a20ef903a489a0f2469805a57c806205c405b02198fa0e29b6e262833263f400b8e888522178042002802201391bd002e3a2036802221784220108866001885206e91be3a585d63d388ee01a8dbe0029f01010c0da217802202d8426010805a018d6421ca98468c4405b01080b60e38171010c0423d880b60e380da30d885e2198006214882241389f604a82ae52992c256481a217c8b2a563903a3b780c22a7a0f20184043036802221780b6109838e30d8866001882201680c6035896a007808e01040d70e3800605882ad028d5ca90e80a261aa331031c85e219800621488223a585d63d388ee01a812e3ca9f02414823a002405b0e38c360018c3e53695925dd91423cc8a922a8805a025896a0ab40b78e880b6013a2ba0ab8ad6230838e30d885e20880d6031943204e819a0ef958e40ea0f212a98ce27586be07f85ae390811a10d8a9635f804104ecad6230835d031caee0e38c3630f8f823cc888e04e819a0ef958e40ea0f246183d22848a52031413b2bb8ad630f91d23eba21e2848f4e256918a39a917a30c404f8ae8e9646099d20138f4d035c0da21793325dd8f8217b977102de3a202d80da214885e035903a83c812e175814604e9611051c85e3e0814e583412f12a806a04b40d72b58c36217882203596120518f823a5960d02dcad623080da217933256480d6410917a02d832a0ab412f46d95e1036c12e05e80da214885e008803605b417b) (ReplayFast.packedGroup 6 0x40d407300a800a69086ba00887bd018cb662d89b1900bc02200286be00c86ba00b843e018860e1849a420fb406f2d98b8627fa1a901ac02200483a20119cda01a40670028509018c42601b402f10b806d00ac02a00280321ac802e7368f5e6e180e603f402f01880663d58f5e34080ce3d0802e038402b1ae86b2016802a01c97fa00886b21ae800a5fd8f824d897fd01cc05a00a80721e780221ae96d200c800a02b9cda64240731ae805a00a96a200886ba631803202b80728b198a900ac6b200a40938998aa264e4017005954d018c062024859e171800a7f8409374d800a1668121018dfe67568596002a051013c1861838f7682780e1009c00e00594d5007c01e005a22652c401f529800e52640170058f62008805a0074017018a1e6878812a0088eaa0138bc600594aa5588026024953245f88423eda0e6548412b534802290a40638aea1e66ad80623e0801653380268c19531049cee22e28d45048e0521679d5501dc4f601d859a16f9f4d01de0061629f99019c06601d9d5a16e9f79047c0168c180e61ff41172448011023cad6023403f0cb803d044ccfa38d410f651800e5b740ff11680fe7d085be7f940ff162859a7de400336180026fd85926bf40fb5b4800665a40f7551800653140f315d847902bc57602b403700d8181005c016060408f023818103ac57691140e715d848d038c57636f40b302c8181037c57684340db1798181035c5d206040d315a8181033c57612140cb1ae80160318d0200283aa121802e12080160318d025c4800a0b240c70028f5d00fc8c200f40c3230a16902cc8c291e40a7230a44d028c8c22a2407716f85c6747406f01b8075021d90a00396b9020dba282e406f01b85be16e9d0d01bdce61719e31005c4522d180222188652218869e00597163aa80620e986ce21886823a2a22601583fa10d8e3a3908086029a0823d58f2a01b99b664b979e5bf98ee661999e3af83ca30e80e501bc8621b3a20a5c580a63aa83a621a801601380828db96e9018d4d20139561005c02288997163a28eaa01586ce0fe88621a0869e194843638e8e42021801601882fa0ce804e029971a5fa97da600955e60340631b388621a097163a2805610d8e3a11b8d7217d88c23ea401721880565c58e8a1b3868210d8e3a39080862a4a2261a79ca23528dc2194841e3aa83a62e88e6a882886a69083fa8f684ba0058d9a32c8d2e34a80a63d580363068f2a4e383667298062013927a01b977a5d280d25e1406f066838a01b81d60f69056416919a402a2fe3c1406f19880ea152a4de0b882c21b8806e62b98d61fc81da88c87d101bc3128c6879e8754063028806e01840a71a0803901bc06e02c96a501bcf8201b408735b8ab604540170e98ba2021a42e4ad8f820059522415879e0fa40230ac8021028d65606a964d024ce6a3aa8091021d4d6013956501be36e5bb40635af822e5ae404f1ae81ae230a226879804e0e98b9a2bb800a01583b63768f5621a80620e2a36e01b8f8251698de2a28312923845501bc38a30d945266998da2a287761158a9285240630028f563ce80561ae81ae230a306889a1e601383a60018c5e01b802606080823e0935a5e38a8a91e80622a78d725e0a2c25c891ae89740830028f563ce805606b88c22e6934e5e28a8a91e80622a78d4a35c977e8b0971e46a80fa8fd406f117975d013e306889804e8798452029404f0029362015845201ba1e60e98b9a30d8c5e00981825c586ce8828e6a3a2886a0ed80a212a831241488863598a922c68e420b1804e10d406f879800611494e63e0a22653a405339a873d001e27e001806e0038082317816d001c00601b800e01494263e0a2ee50c40530018e960144007001a2ba02140b72f983768b740af002a3ee004408701b8c5e00280128fb80ae02d80868bb80062f897163a280560858eea002806e6438f562b180623088f3e2a28a421b2a44e26481ce06f8e360338a09021e2ee01b8c5e00280128fb80ae02d97163a280563e08eea0039436652808646a914e00e8f566568a8a897849235ca47902dc00601b800a02b9a428bb8eea317818a00740af01b8c5e00280128fb800e02b8b465c58e8a02d942e1a9806102dc00e2d199622e697163a2942e015800a31799462a8808646a914e93a803a3d599562a2a47a3528d728bc80fa12440af01b8c5e00280128fb800e001806e2d182a65524053113844201440a70699535028d5263e0952901bc8ba00183f630440272178025001c6ea001a2ee317800e0028c362d1806e2ec971639a8eaa04c82d22c68c0245f8a924129cda3d591be3eb838e8a8408f07284e9020cb46001e2ee0029cda00140736338f82632406f5838f82584400700386ea001800a317805a004806b20b91bd018cf561db8f3e913403b00e8f55017c00a4d8405b00297bd015c00a865402300889a9014c00a1cd404f0028731012c00a05540431ac816500fdae6082403b230841100dc00a178402b003805d)) (q (ReplayFast.packedGroup 5 0x21800e025801a01d8031003c00e02e80b600c800e0248bae021a2ee027a132026831200b400f003926a53380b63e38031005c01e005401b007801903cc01e1ce40af00780ad03ac01e04240e70078119038c01e040409f007809d037c01e0e840d700791bd033c01e12440cb007842502ec01e4a340ab0079419028c01e633409b007951d025c01e54b40930079545023c01e654408b0079611021c01e5314083007943101ec01e5db404b007996d00ac04a00a80d63eb407300780460e89aaa46f80ae05a404f308804900cc022017801e0318e6a000a27e021803201183a250a942203e996a65c824a5dc8c3e30d8f3222380563aa8e8a65884362bb8e422a4a2c208d8c024688b520c3830a0b5a0f284291860f48f6a36a81762988fa625240430088072008801e5b080420138096016810e2eb807a62e83123e0994a00be2d621a802e2a4888501ec01e010805a0438f8284c994901dc01e02b908d01cc0423e38f8a007800e4be96e2286810d010c01e0109941013c01e013406b01a80f2018404300396d9007c01e010800201c404300a801f01080c9002c00a0074073002811d01bc00a023406b00287fd019c00a20f40630028499010c00a1aa800a3d78f563ce8ea61b5801e0288d720108e39014c00a054404f65080065b0404b0028f5500ec00a00e402b002802900cd426003930d00bce160008e4100ac0021264013004800e53388d600a401323c80aa0028012209908e00394ce00acf8e534401f110844a126401b007952e531928e55180f65368f82553801a2f180ba20b802a1e8951e2758ede3cd8f6e01583fd00ac2d201489b5006d5463e089f65534003006860a1838002002802a0508779006c01a3838002110800a0158151006c04a000800a1af80321ae86b200a8f5e340872e1c69b8603a801a00b404b000800a00c86b2012802a2f68f5e340872e03aa0b9012c6be1ac97aa056802a0128e32000844200286ba3d78d0205484b20188126237a2f5012c02a1ac803200080de00286be1ae8e360449e0231a8f5e041806e2da871a4d9402f10ba511006c0821868355000c02a00c800a019804e01c802e02280021af86ba1ac832284c806a46c801a012807901cc00a00c86ba00aa13201a806600a83220138032002802200b86be1ae91b22f98d8a38c837a03f807602681160a4848a03da332024404f00a802e00c8616019800a1ae84ee0138069019c02e1ae80221af807200c800a10a8066) (ReplayFast.packedGroup 3 0x3400701180d60018009005c0da00a400b0318e8a0158032011801a013843600280d2131400b0318032011801a0158e8a02c800a03380020128e6a00580a6349804200e8036023a25e451a0da48f8d4e03a80be00f8079002c00201f8d7200280c1001c21603180de3a2805600c807203c8ba230e80460068e6a3e080063188c0203880ca46891aa0b182d283c914e02284aa02880b27118d4a2f8837201080ee3f6803a039401b0208f8202a400b018800a0344017030873d002e27e0024013037804602b80d5002c06a32b8ca60028051003c0220038026005400f004a2c6))))) (q (ReplayFast.packedGroup 1 0x22016a27e0178012017804601780062a4800a0198002392400b2a48032006804e0148a420058455001c05e001806e) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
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
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2969:=zl 57 0 [56,59,61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  intro h16 h64 h78 h87 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u118 := (R u126 (R u120 (R u102 (zu 53 1 [55,61,37] (by decide)) 102) 120) 126)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30469 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 7 1 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),bk1.1.1.1.1.2.1⟩,⟨Z812,(zp true [28,62] [16] 1 0 (by decide)),Z812,Z812⟩,⟨Z1501,(zp true [19,35,47] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk45.1.2.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z162,(zb 29 3 (by decide)),Z162,Z162⟩,⟨Z1008,(zp true [7,19,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1630,(zp true [28,31,41] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z340 87),(m.conC 3 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1146 u118 118),(zp true [11,31,38] [] 0 0 (by decide)),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1886,(zp false [5,6] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [9,30,39] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1286 90),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2155,(zp false [17,29] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R u64 Z3070 64),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 13 2 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u90 Z1546 90),(zp true [21,26,62] [] 0 0 (by decide)),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,5,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z186,(zb 33 5 (by decide)),Z186,Z186⟩,⟨(R Z1040 u92 92),(zp true [7,31,41] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),(zp true [31,35,47] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z374 u16 16),(zb 59 4 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1189 87),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(zp false [6,23] [46] 0 1 (by decide)),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨Z573,(zp true [14,47] [16] 1 0 (by decide)),Z573,Z573⟩,⟨(R (R u90 Z1359 90) u92 92),(zp true [14,26,28] [] 0 0 (by decide)),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u90 Z927 90),(zp true [47,62] [16] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1582,(zp true [21,35,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 42 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1098,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1784,(zp true [35,41,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u120 Z2667 120),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z394,(zp true [7,26] [16] 1 0 (by decide)),Z394,Z394⟩,⟨(R Z1222 u23 23),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2044,(zp false [9,29] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [21,26] [16] 1 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1409 u92 92),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3270 64),(zp false [17,29,33] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 24 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z991,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1608,(zp true [26,31,41] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u113 Z2521 113),(zp false [3,29,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,(zb 48 2 (by decide)),Z285,Z285⟩,⟨Z1114,(zp true [11,21,26] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1852,(zp false [3,17] [46] 0 1 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z455,(zp true [11,31] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1238,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1238,Z1238⟩,⟨(R u120 Z2085 120),(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z697 u16 16),(zp true [26,41] [16] 1 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1439 u26 26),(zp true [19,21,47] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3339,(zp false [18,29,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 2 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨Z822,(zp true [31,38] [32] 0 1 (by decide)),Z822,Z822⟩,⟨Z1515,(zp true [19,41,47] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.1.1.2,(R (zp false [30,53] [40] 1 0 (by decide)) u118 118),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z166,(m.conC 5 (by decide)),Z166,Z166⟩,⟨Z1018,(zp true [7,21,47] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u64 Z1638 64),(zp true [28,35,59] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z348,(zb 57 0 (by decide)),Z348,Z348⟩,⟨(R u87 Z1177 87),(zp true [11,31,62] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1890,(zp false [5,20] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2821 120),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u90 Z1340 90),(zp true [14,19,28] [] 0 0 (by decide)),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2176,(zp false [17,51] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R Z3099 u128 128),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 14 1 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u118 118),bk65.1.1.2.2.1.2⟩,⟨Z883,(zp true [38,59] [16] 1 0 (by decide)),Z883,Z883⟩,⟨(R u126 (R u90 Z1552 90) 126),(zp true [21,28,47] [] 0 0 (by decide)),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z190,(zb 35 3 (by decide)),Z190,Z190⟩,⟨(R Z1064 u23 23),(zp true [7,35,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,38,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2649 u56 56),(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(m.conC 7 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1193 87),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2000,(zp false [6,30] [40] 1 0 (by decide)),Z2000,Z2000⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z588 u16 16),(zp true [14,59] [32] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1363,(zp true [14,26,62] [] 0 0 (by decide)),Z1363,Z1363⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z958 u23 23),(zp true [59,62] [16] 1 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1591,(zp true [21,41,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 44 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1102,(zp true [11,14,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk107.1.1.2.2.1.2,(zp true [38,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2673 120),(zp false [6,17,29] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z398,(zp true [7,41] [16] 1 0 (by decide)),Z398,Z398⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2049,(zp false [9,51] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u126 Z2984 126),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [21,35] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1419,(zp true [14,41,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u107 Z2241 107),(zp false [23,29] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(zp false [17,29,54] [] 0 0 (by decide)),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z995,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u87 Z1612 87),(zp true [26,35,62] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 51 3 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(zp true [11,21,41] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1859,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),Z1859,Z1859⟩,⟨(R (R Z2757 u38 38) u56 56),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z472,(zp true [11,47] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R u120 Z1243 120),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u102 Z2090 102),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z748 u16 16),(zp true [26,59] [32] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1470,(zp true [19,26,31] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3353,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 11 0 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R Z826 u78 78),(zp true [31,59] [16] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1519,(zp true [19,47,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z174,(zb 31 3 (by decide)),Z174,Z174⟩,⟨Z1025,(zp true [7,26,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1654,(zp true [28,41,47] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z357,(zb 57 4 (by decide)),Z357,Z357⟩,⟨(R u87 Z1181 87),(zp true [11,38,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp false [5,29] [46] 0 1 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u87 Z2833 87),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,21] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1350 90),(zp true [14,19,62] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2201,(zp false [18,20] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 5 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.1.2⟩,⟨Z906,(zp true [41,47] [16] 1 0 (by decide)),Z906,Z906⟩,⟨(R u126 Z1560 126),(zp true [21,31,38] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R Z2457 u16 16),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,(zb 38 1 (by decide)),Z194,Z194⟩,⟨(R u87 Z1070 87),(zp true [7,47,59] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1755,(zp true [31,41,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2653 u56 56),(zp false [5,29,51] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z384,(zb 62 5 (by decide)),Z384,Z384⟩,⟨(R u87 Z1197 87),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2012,(zp false [6,54] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z593,(zp true [19,21] [16] 1 0 (by decide)),Z593,Z593⟩,⟨Z1371,(zp true [14,28,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3211,(zp false [17,23,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 20 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z967 87),(zp true [7,11,21] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1600 87),(zp true [21,47,62] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk113.1.1.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z261,(zb 47 0 (by decide)),Z261,Z261⟩,⟨Z1106,(zp true [11,19,21] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1833,(zp true [38,47,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z402,(zp true [7,59] [32] 0 1 (by decide)),Z402,Z402⟩,⟨(R u87 Z1230 87),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2067,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2067,Z2067⟩,⟨(R u126 Z2989 126),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,47] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1423,(zp true [14,47,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [23,53] [46] 0 1 (by decide)) u118 118),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3320,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 27 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z999,(zp true [7,14,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u87 Z1616 87),(zp true [26,41,47] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 53 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1132,(zp true [11,26,31] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1875,(zp false [3,30] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2787,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z488 90),(zp true [11,62] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1254,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨(R u120 Z2094 120),(zp false [17,18] [40] 1 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z772,(zp true [28,31] [32] 0 1 (by decide)),Z772,Z772⟩,⟨Z1477,(zp true [19,26,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3373,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 11 4 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1533,(zp true [21,26,35] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z181,(zb 33 1 (by decide)),Z181,Z181⟩,⟨Z1034,(zp true [7,28,47] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R (R Z1673 u92 92) u128 128),(zp true [28,47,62] [] 0 0 (by decide)),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z365,(zb 59 1 (by decide)),Z365,Z365⟩,⟨(R u87 Z1185 87),(zp true [11,47,59] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z1976 102),(zp false [6,17] [40] 1 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2885 120),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,31] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R u90 Z1354 90) u92 92),(zp true [14,21,35] [] 0 0 (by decide)),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2205,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2205,Z2205⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 3 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),bk1.1.2.2.1.2.1⟩,⟨Z922,(zp true [41,62] [16] 1 0 (by decide)),Z922,Z922⟩,⟨Z1575,(zp true [21,31,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1093,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨(R u102 Z1770 102),(zp true [31,59,62] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u120 Z2661 120),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z390,(zp true [7,19] [16] 1 0 (by decide)),Z390,Z390⟩,⟨Z1212,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨Z2021,(zp false [9,18] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [19,47] [16] 1 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1385,(zp true [14,31,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3260 u128 128),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,(zb 23 0 (by decide)),Z88,Z88⟩,⟨(R u87 Z980 87),(zp true [7,11,62] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1604,(zp true [26,28,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u38 38),(zb 47 4 (by decide)),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1110,(zp true [11,19,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1841,(zp true [41,59,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.2.1.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z406,(zp true [11,21] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R u120 (R u87 Z1234 87) 120),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨(R u102 Z2079 102),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z692 u16 16),(zp true [21,62] [16] 1 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1433,(zp true [19,21,31] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.2.1.2.2.1.2,(zp false [24,39] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3325,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,(zb 28 1 (by decide)),Z158,Z158⟩,⟨Z1003,(zp true [7,19,26] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1625,(zp true [26,47,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 53 5 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1142,(zp true [11,28,31] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z1882,(zp false [3,39] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2811 u23 23) u56 56),(zp false [9,23,29] [] 0 0 (by decide)),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1279 u26 26),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3061,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u118 118),Z3061,Z3061⟩⟩,⟨⟨Z808,(zp true [28,41] [32] 0 1 (by decide)),Z808,Z808⟩,⟨Z1492,(zp true [19,31,38] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,53] [40] 0 0 (by decide)) u118 118),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3382,(zp false [20,29,39] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 7 2 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),bk1.1.1.1.2.1⟩,⟨Z813,(zp true [28,62] [32] 0 1 (by decide)),Z813,Z813⟩,⟨Z1503,(zp true [19,35,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 Z2312 45),(zp false [29,54] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z163,(zb 30 1 (by decide)),Z163,Z163⟩,⟨Z1009,(zp true [7,21,26] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u64 Z1632 64),(zp true [28,31,47] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z341,(zb 54 4 (by decide)),Z341,Z341⟩,⟨(R Z1147 u118 118),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1887,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1887,Z1887⟩,⟨(R u120 Z2818 120),(zp false [9,39,57] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1306,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2172,(zp false [17,30] [40] 1 0 (by decide)),Z2172,Z2172⟩,⟨Z3076,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 13 3 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1547,(zp true [21,28,31] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z187,(zb 35 0 (by decide)),Z187,Z187⟩,⟨(R Z1041 u92 92),(zp true [7,31,47] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [31,35,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2626,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R Z375 u16 16),(zb 59 5 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1190 87),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z579,(zp true [14,47] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1360,(zp true [14,26,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z932,(zp true [47,62] [16] 1 0 (by decide)),Z932,Z932⟩,⟨Z1584,(zp true [21,38,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 42 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1099,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨bk43.1.1.2.1.2.2,(zp true [35,47,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2669,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨Z395,(zp true [7,26] [32] 0 1 (by decide)),Z395,Z395⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2046,(zp false [9,30] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R u126 Z2973 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z618,(zp true [21,26] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1410 u92 92),(zp true [14,38,47] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3271 64),(zp false [17,29,39] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 24 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z992,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u87 Z1609 87),(zp true [26,31,47] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2522,(zp false [3,30,39] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u102 Z286 102),(zb 51 0 (by decide)),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1115,(zp true [11,21,28] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1853,(zp false [3,20] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2731 u118 118),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z459,(zp true [11,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1239,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1239,Z1239⟩,⟨(R u120 (R u102 Z2087 102) 120),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z724,(zp true [26,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1466,(zp true [19,21,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3341,(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 9 3 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z823,(zp true [31,41] [16] 1 0 (by decide)),Z823,Z823⟩,⟨Z1516,(zp true [19,41,59] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [30,53] [46] 0 1 (by decide)) u118 118),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z167,(zb 31 0 (by decide)),Z167,Z167⟩,⟨Z1019,(zp true [7,21,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R u64 Z1640 64),(zp true [28,35,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.2.1.1.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z353,(zb 57 1 (by decide)),Z353,Z353⟩,⟨(R u87 Z1178 87),(zp true [11,35,59] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨bk45.1.2.1.1.2.1,(zp false [5,23] [46] 0 1 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1341 90),(zp true [14,19,31] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),Z2177,Z2177⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 2 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z895,(zp true [38,59] [32] 0 1 (by decide)),Z895,Z895⟩,⟨(R u126 Z1554 126),(zp true [21,28,59] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z191,(zb 35 5 (by decide)),Z191,Z191⟩,⟨(R Z1065 u23 23),(zp true [7,41,47] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2650 u56 56),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z380,(zb 62 0 (by decide)),Z380,Z380⟩,⟨(R u87 Z1194 87),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2003,(zp false [6,30] [46] 0 1 (by decide)),Z2003,Z2003⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z589,(zp true [14,59] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1364,(zp true [14,28,31] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨(R u43 Z2225 43),(zp false [20,23] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 19 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z959 u23 23),(zp true [59,62] [32] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1594 u23 23),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z244,(zb 44 2 (by decide)),Z244,Z244⟩,⟨Z1103,(zp true [11,14,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk107.1.1.2.2.1.1,(zp true [38,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2674,(zp false [6,18,29] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z399,(zp true [7,41] [32] 0 1 (by decide)),Z399,Z399⟩,⟨(R Z1227 u56 56),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2054,(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),Z2054,Z2054⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [21,35] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1420,(zp true [14,41,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2242,(zp false [23,29] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3317,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z996,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u87 Z1613 87),(zp true [26,38,47] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 51 4 (by decide)),Z300,Z300⟩,⟨Z1126,(zp true [11,21,47] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1862,(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),Z1862,Z1862⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z477,(zp true [11,59] [16] 1 0 (by decide)),Z477,Z477⟩,⟨(R u120 Z1245 120),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z749 u16 16),(zp true [26,59] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1471,(zp true [19,26,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3357,(zp false [20,23,29] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 1 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z827 u78 78),(zp true [31,59] [16] 1 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1521,(zp true [19,59,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.1.1.2,(R (zp false [51,53] [40] 1 0 (by decide)) u118 118),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z175,(zb 31 4 (by decide)),Z175,Z175⟩,⟨Z1027,(zp true [7,26,59] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1659,(zp true [28,41,59] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.2.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z359,(zb 57 5 (by decide)),Z359,Z359⟩,⟨(R u87 Z1182 87),(zp true [11,41,47] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp false [5,30] [46] 0 1 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u120 Z2872 120),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1351 90),(zp true [14,21,26] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2202 u110 110),(zp false [18,23] [46] 0 1 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u118 118),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 17 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z907 u26 26),(zp true [41,47] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u126 (R u90 Z1563 90) 126),(zp true [21,31,41] [] 0 0 (by decide)),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨Z2479,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 38 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1071 87),(zp true [7,47,62] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1756 u38 38),(zp true [31,41,62] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2654 u56 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z385,(zb 63 1 (by decide)),Z385,Z385⟩,⟨(R u87 Z1198 87),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2017,(zp false [6,54] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2942,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z596,(zp true [19,21] [32] 0 1 (by decide)),Z596,Z596⟩,⟨Z1378,(zp true [14,31,35] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk107.2.1.1.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3220 64),(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u87 Z968 87),(zp true [7,11,31] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1601,(zp true [21,59,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z268,(zb 47 1 (by decide)),Z268,Z268⟩,⟨Z1107,(zp true [11,19,26] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1837,(zp true [38,59,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z403,(zp true [7,62] [32] 0 1 (by decide)),Z403,Z403⟩,⟨(R u120 (R u87 Z1231 87) 120),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u102 Z2076 102),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [21,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1430,(zp true [14,59,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.2.1.2.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3321,(zp false [18,23,29] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 27 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1000,(zp true [7,14,59] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1617,(zp true [26,41,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z328,(zb 53 2 (by decide)),Z328,Z328⟩,⟨Z1133,(zp true [11,26,47] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1876,(zp false [3,30] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2801,(zp false [9,17,29] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1275 u26 26),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 Z2095 120),(zp false [17,18] [46] 0 1 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3047,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨Z773,(zp true [28,35] [32] 0 1 (by decide)),Z773,Z773⟩,⟨Z1483,(zp true [19,28,31] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk107.2.2.1.1.1,(zp false [29,30] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3375,(R (R (zp false [20,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 11 5 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1540 u26 26),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [53,57] [46] 0 1 (by decide)) u118 118),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z182,(zb 33 2 (by decide)),Z182,Z182⟩,⟨(R Z1036 u92 92),(zp true [7,28,59] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [28,59,62] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z366,(zb 59 2 (by decide)),Z366,Z366⟩,⟨(R u87 Z1186 87),(zp true [11,47,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z1982 102),(zp false [6,17] [46] 0 1 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨Z565,(zp true [14,31] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R (R u90 Z1355 90) u92 92),(zp true [14,21,47] [] 0 0 (by decide)),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R Z2206 u110 110),(zp false [18,29] [40] 1 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [17,18,29] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 4 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.2.2⟩,⟨(R u90 Z923 90),(zp true [41,62] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1576,(zp true [21,35,38] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R Z2486 u128 128),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 41 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1095,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨(R u102 Z1774 102),(zp true [35,38,62] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2663,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩⟩,⟨⟨Z391,(zp true [7,19] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1213,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z2032,(zp false [9,20] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R (R Z2969 u26 26) u62 62),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R Z2969 u26 26) u62 62),(R (R Z2969 u26 26) u62 62)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [19,47] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1397,(zp true [14,31,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3261 u128 128),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z986,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1605,(zp true [26,28,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z276,(m.conC 10 (by decide)),Z276,Z276⟩,⟨Z1111,(zp true [11,19,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1847,(zp true [47,59,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,21] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1235 87),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u120 Z2081 120),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z693 u16 16),(zp true [21,62] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1434 u26 26),(zp true [19,21,35] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.1.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3326,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,(zb 29 0 (by decide)),Z159,Z159⟩,⟨Z1004,(zp true [7,19,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1626,(zp true [26,59,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z334 87),(zb 54 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1143 u118 118),(zp true [11,28,59] [] 0 0 (by decide)),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1883,(zp false [3,39] [46] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1281 90),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z3063 64),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z809,(zp true [28,47] [16] 1 0 (by decide)),Z809,Z809⟩,⟨Z1493,(zp true [19,31,47] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3388,(zp false [20,29,51] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 7 3 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z820,(zp true [31,35] [16] 1 0 (by decide)),Z820,Z820⟩,⟨Z1513,(zp true [19,35,62] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk109.2.1.1.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z164,(zb 30 2 (by decide)),Z164,Z164⟩,⟨Z1015,(zp true [7,21,31] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨(R u64 Z1634 64),(zp true [28,31,59] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2575,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z343 87),(zb 54 5 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1175 87),(zp true [11,31,47] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1888,(zp false [5,17] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2819 120),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u90 Z1338 90),(zp true [14,19,21] [] 0 0 (by decide)),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2174,(zp false [17,30] [46] 0 1 (by decide)),Z2174,Z2174⟩,⟨Z3080,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 13 5 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u126 Z1549 126),(zp true [21,28,35] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z188,(zb 35 1 (by decide)),Z188,Z188⟩,⟨Z1042,(zp true [7,31,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [31,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2628,(zp false [5,23,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),(m.conC 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1191 87),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [14,59] [16] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1361,(zp true [14,26,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.1.2.2,(R (zp false [18,53] [40] 1 0 (by decide)) u118 118),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨(R u126 Z3191 126),(zp false [17,20,30] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 18 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z936,(zp true [47,62] [32] 0 0 (by decide)),Z936,Z936⟩,⟨Z1585,(zp true [21,38,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 42 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1100,(zp true [11,14,21] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk43.1.1.2.2.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2671 120),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z396,(zp true [7,28] [32] 0 1 (by decide)),Z396,Z396⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2047,(zp false [9,33] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [21,31] [16] 1 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1411 u92 92),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3274 64),(zp false [17,29,51] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z993,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1610,(zp true [26,31,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u102 Z289 102),(zb 51 1 (by decide)),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1122,(zp true [11,21,31] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1856,(zp false [3,23] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z466,(zp true [11,41] [16] 1 0 (by decide)),Z466,Z466⟩,⟨(R u120 Z1240 120),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u102 Z2088 102),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z746 u16 16),(zp true [26,47] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1467,(zp true [19,21,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3351,(zp false [18,29,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 9 4 (by decide)),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u92 92) u118 118),bk1.1.1.2.2.2.1⟩,⟨(R Z824 u78 78),(zp true [31,47] [16] 1 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1517,(zp true [19,41,62] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.2.1.1,(zp false [30,54] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z172,(zb 31 1 (by decide)),Z172,Z172⟩,⟨Z1021,(zp true [7,21,62] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R u64 Z1643 64),(zp true [28,38,59] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z354,(zb 57 2 (by decide)),Z354,Z354⟩,⟨(R u87 Z1179 87),(zp true [11,35,62] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1913 u38 38),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1342 90),(zp true [14,19,47] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),Z2178,Z2178⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 3 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨(R Z904 u26 26),(zp true [38,62] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u90 Z1556 90),(zp true [21,28,62] [] 0 0 (by decide)),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z192,(zb 36 2 (by decide)),Z192,Z192⟩,⟨Z1067,(zp true [7,41,59] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1731,(zp true [31,38,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2651 u56 56),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z381,(m.conC 6 (by decide)),Z381,Z381⟩,⟨(R u87 Z1195 87),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2006,(R (zp false [6,53] [40] 1 0 (by decide)) u118 118),Z2006,Z2006⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R Z590 u16 16),(zp true [14,62] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1365,(zp true [14,28,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(zp false [17,23,29] [] 0 0 (by decide)),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 20 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z960,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨(R Z1596 u23 23),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z247,(zb 44 5 (by decide)),Z247,Z247⟩,⟨Z1104,(zp true [11,14,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk107.1.1.2.2.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2678,(zp false [6,20,29] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z400,(zp true [7,47] [16] 1 0 (by decide)),Z400,Z400⟩,⟨(R u87 Z1228 87),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2056,(zp false [9,54] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2986,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [21,41] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1421,(zp true [14,41,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,30] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3318,(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 26 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z997,(zp true [7,14,31] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1614,(zp true [26,38,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z309,(zb 51 5 (by decide)),Z309,Z309⟩,⟨Z1127,(zp true [11,21,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1863,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1863,Z1863⟩,⟨(R (R Z2759 u38 38) u62 62),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R Z480 u26 26),(zp true [11,59] [32] 0 1 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u120 Z1246 120),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 Z2092 120),(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u118 118),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z750,(zp true [26,62] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1474,(zp true [19,26,47] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [27,53] [40] 1 0 (by decide)) u92 92) u118 118),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3359,(zp false [20,23,30] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 2 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z828,(zp true [31,59] [32] 0 0 (by decide)),Z828,Z828⟩,⟨Z1522,(zp true [21,26,28] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk109.2.1.2.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z176,(m.conC 11 (by decide)),Z176,Z176⟩,⟨Z1028,(zp true [7,26,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1665,(zp true [28,41,62] [] 0 0 (by decide)),Z1665,Z1665⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z360,(m.conC 2 (by decide)),Z360,Z360⟩,⟨(R u87 Z1183 87),(zp true [11,41,59] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u118 118),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2873 120),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1352 90),(zp true [14,21,28] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2203 u110 110),(zp false [18,24] [40] 1 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3105,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.1.2.2⟩,⟨(R Z908 u26 26),(zp true [41,59] [16] 1 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1572,(zp true [21,31,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R (R Z2482 u110 110) u128 128),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 38 3 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R u87 Z1072 87),(zp true [7,59,62] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1768 102),(zp true [31,47,59] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u120 Z2659 120),(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z386,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z386,Z386⟩,⟨(R u87 Z1199 87),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2018,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2018,Z2018⟩,⟨Z2946,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z602,(zp true [19,31] [16] 1 0 (by decide)),Z602,Z602⟩,⟨Z1383,(zp true [14,31,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3237,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z970,(zp true [7,11,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1602,(zp true [26,28,31] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z270 u38 38),(zb 47 2 (by decide)),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,(zp true [11,19,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1838,(zp true [41,47,59] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk49.2.2.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z404,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z404,Z404⟩,⟨(R u87 Z1232 87),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u102 Z2077 102),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [21,59] [16] 1 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1431,(zp true [19,21,26] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.2.1.2.2.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3322,(zp false [18,23,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,(zb 27 5 (by decide)),Z139,Z139⟩,⟨Z1001,(zp true [7,14,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u87 Z1618 87),(zp true [26,41,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z329 87),(zb 53 3 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1135,(zp true [11,26,59] [] 0 0 (by decide)),Z1135,Z1135⟩,⟨Z1878,(zp false [3,33] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [9,18,29] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1276 u26 26),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2102,(zp false [17,20] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z3052,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z775,(zp true [28,38] [32] 0 1 (by decide)),Z775,Z775⟩,⟨Z1489,(zp true [19,28,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.1.2.2.2.2.2,(zp false [29,30] [46] 0 1 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3376,(zp false [20,29,30] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 13 0 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [21,26,47] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk45.2.1.2.1.2.2,(zp false [54,57] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z184,(zb 33 3 (by decide)),Z184,Z184⟩,⟨(R Z1037 u92 92),(zp true [7,28,62] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1675 u128 128),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z369,(m.conC 8 (by decide)),Z369,Z369⟩,⟨(R u87 Z1187 87),(zp true [11,59,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(zp false [6,20] [40] 1 0 (by decide)),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z567,(zp true [14,38] [32] 0 1 (by decide)),Z567,Z567⟩,⟨(R (R u90 Z1356 90) u92 92),(zp true [14,21,59] [] 0 0 (by decide)),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨bk43.1.2.2.2.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [17,18,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),bk1.1.2.2.1.1⟩,⟨(R u90 Z924 90),(zp true [47,59] [16] 1 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1578,(zp true [21,35,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 41 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1096,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨(R u102 Z1776 102),(zp true [35,41,47] [] 0 0 (by decide)),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u120 Z2665 120),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z392,(zp true [7,21] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1215,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨Z2041,(zp false [9,24] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2970 u26 26),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [19,59] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1407 u92 92),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3262 u128 128),(R (R (zp false [17,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z989,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R u87 Z1606 87),(zp true [26,31,35] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u102 Z277 102),(zb 48 0 (by decide)),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1112,(zp true [11,19,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1849,(zp false [20] [40,46] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u120 (R u87 Z1236 87) 120),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨(R u120 Z2083 120),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R Z694 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1435 u26 26),(zp true [19,21,38] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3327,(zp false [18,29,33] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,(zb 29 1 (by decide)),Z160,Z160⟩,⟨Z1006,(zp true [7,19,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1627,(zp true [28,31,35] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z335,(zb 54 1 (by decide)),Z335,Z335⟩,⟨(R Z1144 u118 118),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1884,(zp false [3,39] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2815 120),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z512,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z512,Z512⟩,⟨(R u90 Z1283 90),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3065 64),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z810,(zp true [28,47] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1497,(zp true [19,31,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,53] [46] 0 0 (by decide)) u118 118),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3390,(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 9 0 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.1⟩,⟨Z821,(zp true [31,38] [16] 1 0 (by decide)),Z821,Z821⟩,⟨Z1514,(zp true [19,38,47] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.2.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z165,(zb 30 3 (by decide)),Z165,Z165⟩,⟨Z1016,(zp true [7,21,35] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1636,(zp true [28,31,62] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z346 87),(m.conC 9 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1176 87),(zp true [11,31,59] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1889,(zp false [5,20] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u90 Z1339 90),(zp true [14,19,26] [] 0 0 (by decide)),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2175,(zp false [17,51] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z3092,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u118 118),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 14 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [38,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u90 Z1550 90),(zp true [21,28,38] [] 0 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,6,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z189,(zb 35 2 (by decide)),Z189,Z189⟩,⟨(R Z1063 u23 23),(zp true [7,31,62] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2648,(zp false [5,23,30] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z378 u16 16),(m.conC 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1192 87),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1999,(zp false [6,29] [46] 0 1 (by decide)),Z1999,Z1999⟩,⟨bk49.2.2.2.1.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨(R Z587 u16 16),(zp true [14,59] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1362,(zp true [14,26,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(zp false [17,20,39] [] 0 0 (by decide)),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z957 u23 23),(zp true [47,62] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1588,(zp true [21,38,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1101,(zp true [11,14,28] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨bk107.1.1.2.1.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2672 120),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z397,(zp true [7,31] [16] 1 0 (by decide)),Z397,Z397⟩,⟨(R (R Z1225 u23 23) u56 56),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2048,(zp false [9,39] [40] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u126 Z2983 126),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [21,31] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1418,(zp true [14,38,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3283 64),(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z994,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1611,(zp true [26,31,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.2.2.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u102 Z292 102),(zb 51 2 (by decide)),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1123,(zp true [11,21,38] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1858,(zp false [3,24] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z470,(zp true [11,47] [16] 1 0 (by decide)),Z470,Z470⟩,⟨(R u120 Z1242 120),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 (R u102 Z2089 102) 120),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [26,47] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1468,(zp true [19,26,28] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.1.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3352,(zp false [18,29,57] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 9 5 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R Z825 u78 78),(zp true [31,47] [32] 0 1 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1518,(zp true [19,47,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z173,(zb 31 2 (by decide)),Z173,Z173⟩,⟨Z1022,(zp true [7,26,31] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R Z1646 u16 16),(zp true [28,38,62] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z356,(zb 57 3 (by decide)),Z356,Z356⟩,⟨(R u87 Z1180 87),(zp true [11,38,59] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [5,29] [40] 1 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u87 Z2828 87),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,21] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1343 90),(zp true [14,19,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2179,(zp false [17,54] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨(R Z3102 u92 92),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u118 118),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(zb 14 4 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z35⟩,⟨(R Z905 u26 26),(zp true [38,62] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u126 (R u90 Z1558 90) 126),(zp true [21,31,35] [] 0 0 (by decide)),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨Z2435,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨Z193,(zb 38 0 (by decide)),Z193,Z193⟩,⟨(R Z1068 u23 23),(zp true [7,41,62] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1754 u38 38),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2652,(zp false [5,29,30] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z382,(zb 62 4 (by decide)),Z382,Z382⟩,⟨(R u87 Z1196 87),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2008,(R (zp false [6,53] [46] 0 1 (by decide)) u118 118),Z2008,Z2008⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z591 u16 16),(zp true [14,62] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1367,(zp true [14,28,59] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(zp false [17,23,30] [] 0 0 (by decide)),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 20 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z962 u23 23),(zp true [7,11,19] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1599,(zp true [21,47,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u49 Z2505 49),(zp false [3,23,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,(m.conC 4 (by decide)),Z255,Z255⟩,⟨Z1105,(zp true [11,14,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk107.1.1.2.2.2.1,(zp true [38,47,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2681,(zp false [6,23,29] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z401,(zp true [7,47] [32] 0 1 (by decide)),Z401,Z401⟩,⟨(R u87 Z1229 87),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2058,(zp false [9,57] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨(R u90 Z2988 90),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [21,41] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1422,(zp true [14,47,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3319,(zp false [18,20,29] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 27 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z998,(zp true [7,14,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u87 Z1615 87),(zp true [26,38,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z321 u23 23),(zb 53 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1129,(zp true [11,21,62] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1873,(zp false [3,29] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [11,62] [16] 1 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u120 Z1247 120),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2093,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u118 118),Z2093,Z2093⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z758,(zp true [28,31] [16] 1 0 (by decide)),Z758,Z758⟩,⟨Z1475,(zp true [19,26,59] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3372,(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 11 3 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.2.1⟩,⟨(R Z829 u78 78),(zp true [31,59] [32] 0 1 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1527,(zp true [21,26,31] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [53,54] [40] 1 0 (by decide)) u118 118),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z178,(zb 33 0 (by decide)),Z178,Z178⟩,⟨Z1031,(zp true [7,28,31] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R Z1672 u92 92),(zp true [28,47,59] [] 0 0 (by decide)),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨bk113.2.1.2.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z363,(zb 59 0 (by decide)),Z363,Z363⟩,⟨(R u87 Z1184 87),(zp true [11,41,62] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z1973 102),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 Z2876 120),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1353 90),(zp true [14,21,31] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2204 u110 110),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk45.2.2.2.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u90 Z920 90),(zp true [41,59] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1573,(zp true [21,31,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R (R Z2484 u110 110) u128 128),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 38 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u87 Z1082 87),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z1769 102),(zp true [31,47,62] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u120 Z2660 120),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z387,(zp true [7,14] [32] 0 1 (by decide)),Z387,Z387⟩,⟨Z1201,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z2020,(zp false [9,17] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2949,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨Z609,(zp true [19,31] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1384,(zp true [14,31,47] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3258 u128 128),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z979 87),(zp true [7,11,59] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1603 87),(zp true [26,28,47] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z272 u38 38),(zb 47 3 (by decide)),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1109,(zp true [11,19,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1840,(zp true [41,47,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z405,(zp true [11,14] [32] 0 1 (by decide)),Z405,Z405⟩,⟨(R u87 Z1233 87),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 (R u102 Z2078 102) 120),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨Z2999,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨Z688,(zp true [21,59] [32] 0 1 (by decide)),Z688,Z688⟩,⟨Z1432,(zp true [19,21,28] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.2.2.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3324,(zp false [18,24,29] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,(zb 28 0 (by decide)),Z141,Z141⟩,⟨Z1002,(zp true [7,19,21] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1621,(zp true [26,47,59] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z331,(zb 53 4 (by decide)),Z331,Z331⟩,⟨Z1138,(zp true [11,26,62] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z1879,(zp false [3,39] [40] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2810 u23 23) u56 56),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1278 u26 26),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,20] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3056,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3056,Z3056⟩⟩,⟨⟨Z776,(zp true [28,41] [16] 1 0 (by decide)),Z776,Z776⟩,⟨Z1490,(zp true [19,28,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.1.2.2.2.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3378,(zp false [20,29,33] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 13 1 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,47] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [21,26,59] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z185,(zb 33 4 (by decide)),Z185,Z185⟩,⟨(R Z1039 u92 92),(zp true [7,31,38] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp true [31,35,41] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z372,(zb 59 3 (by decide)),Z372,Z372⟩,⟨(R u87 Z1188 87),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R u102 Z1991 102) u110 110),(zp false [6,20] [46] 0 1 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u120 (R Z2889 u118 118) 120),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨Z568,(zp true [14,41] [32] 0 1 (by decide)),Z568,Z568⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [14,21,62] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [18,30] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [17,20,23] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u90 Z926 90),(zp true [47,59] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1579,(zp true [21,35,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 41 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1097,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z1781,(zp true [35,41,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u120 Z2666 120),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z393,(zp true [7,21] [32] 0 1 (by decide)),Z393,Z393⟩,⟨Z1218,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z2043,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2043,Z2043⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [19,62] [16] 1 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1408 u92 92),(zp true [14,35,59] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3263,(zp false [17,29,30] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z990,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u87 Z1607 87),(zp true [26,31,38] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u102 Z283 102),(zb 48 1 (by decide)),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1113,(zp true [11,19,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1850,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u120 (R u87 Z1237 87) 120),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2084,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2084,Z2084⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z695 u16 16),(zp true [26,38] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1437 u26 26),(zp true [19,21,41] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk43.2.2.1.1.1,(zp false [24,57] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3328,(zp false [18,29,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,(zb 29 2 (by decide)),Z161,Z161⟩,⟨Z1007,(zp true [7,19,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R u64 Z1629 64),(zp true [28,31,38] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u87 Z336 87),(zb 54 2 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1145 u118 118),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1885,(zp false [3,57] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2816 120),(zp false [9,29,33] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u90 Z1284 90),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3067,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨Z811,(zp true [28,59] [32] 0 1 (by decide)),Z811,Z811⟩,⟨Z1500,(zp true [19,31,62] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk45.1.2.2.1.1,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3392,(zp false [20,29,54] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
