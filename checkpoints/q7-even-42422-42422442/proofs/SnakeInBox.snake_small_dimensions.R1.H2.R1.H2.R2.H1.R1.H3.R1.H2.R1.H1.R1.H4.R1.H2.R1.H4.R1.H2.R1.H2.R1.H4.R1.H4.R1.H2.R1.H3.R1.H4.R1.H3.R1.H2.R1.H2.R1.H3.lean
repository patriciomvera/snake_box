import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s20450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 92362869407784) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858267791) (lf 1071950177184858124) (lf 114912858267791) (lf 114912858267791)) (lf 7315726385)) (node (node (lf 900812293645844612) (lf 113262784528448) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719405) (lf 139646433460268) (lf 3288719405) (lf 3288719405)) (node (lf 2023635) (lf 6789194543922755797030) (lf 2023635) (lf 2023635)) (lf 114852675792889672658419804)) (node (node (lf 14295408773) (lf 927825091356885016) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 1117005965339246656) (lf 66524279136297) (lf 66524279136297)) (lf 1827023) (lf 3359007)) (node (node (lf 1351717) (lf 1008889887736987672) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 792708304429219848) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 3359055))) (node (node (node (lf 1204363) (lf 107212987269150) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 918826688061112360) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223439) (lf 1071986461069115404) (lf 6510223439) (lf 6510223439)) (lf 13724936101522781798484)) (node (node (lf 3154239495) (lf 139651063988288) (lf 3154239495) (lf 3154239495)) (node (lf 1450152) (lf 9371954891426951331886) (lf 1450152) (lf 1450152)) (node (lf 8120901657) (lf 9002839863767970807850) (lf 8120901657) (lf 8120901657)) (lf 141304358953199)) (node (node (lf 1677893641) (lf 9371729699350954491928) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 1008916276016054344) (lf 16711622809) (lf 16711622809)) (lf 942183) (lf 3162411)) (node (node (lf 100617059377319) (lf 900806791724892190) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302198343) (lf 7674593206973476683784) (lf 5302198343) (lf 5302198343)) (lf 1117020815994978472) (lf 3440987))) (node (node (node (lf 13221666949) (lf 107212987924510) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 95661404307500) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912791199944) (lf 6493992585651732906004) (lf 114912791199944) (lf 114912791199944)) (lf 9372063017957968363702)) (node (node (lf 3288457229) (lf 116561319788628) (lf 3288457229) (lf 3288457229)) (node (lf 16443187349) (lf 8265096208204882935862) (lf 16443187349) (lf 16443187349)) (node (lf 614427) (lf 8707746005082144538672) (lf 614427) (lf 614427)) (lf 70927023808577)) (node (node (lf 1269907) (lf 1008889885857628184) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 1144037459111149664) (lf 35738356211743) (lf 35738356211743)) (lf 8929278100447367282850) (lf 3277107)) (node (node (lf 31339370061863) (lf 8264961087021922041886) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 8560117987306438590472) (lf 128106595131529) (lf 128106595131529)) (lf 8389500973) (lf 3342703))) (node (node (node (lf 13356032135) (lf 927848737836482614) (lf 13356032135) (lf 13356032135)) (node (lf 105015105904783) (lf 4295442476) (lf 105015105904783) (lf 105015105904783)) (node (lf 9003002018649834406084) (lf 7010528450110397169700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303956185305)) (node (node (lf 1220629) (lf 9371657641756916432920) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 123153624596538) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321741) (lf 9445777908613570691140) (lf 6510321741) (lf 6510321741)) (lf 17249059040)) (node (node (lf 6509813785) (lf 9371846792941266337816) (lf 6509813785) (lf 6509813785)) (node (lf 140200551833775) (lf 950356289538883622) (lf 140200551833775) (lf 140200551833775)) (lf 16443547845) (lf 3547567)) (node (node (lf 128104984289447) (lf 7527172388865490616350) (lf 128104984289447) (lf 128104984289447)) (node (lf 51132458639373) (lf 792714901499052044) (lf 51132458639373) (lf 51132458639373)) (lf 140203773485231) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 89620398735384) (lf 155655) (lf 155655)) (node (lf 128654337392778) (lf 954855485616783400) (lf 128654337392778) (lf 128654337392778)) (node (lf 8191291231262545068174) (lf 882802288551657484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577380159482921353264)) (node (node (lf 1006739467) (lf 123156241842240) (lf 1006739467) (lf 1006739467)) (node (lf 4362477615) (lf 95661807058990) (lf 4362477615) (lf 4362477615)) (node (lf 2023575) (lf 8560118003799113007142) (lf 2023575) (lf 2023575)) (lf 14020088513050675347548)) (node (node (lf 3691241495) (lf 83571205570584) (lf 3691241495) (lf 3691241495)) (node (lf 66524279021593) (lf 1117009263874179136) (lf 66524279021593) (lf 66524279021593)) (lf 8657838161) (lf 3522847)) (node (node (lf 10773348923200854310916) (lf 1143997876692549656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 1152996279987568648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121032745) (lf 3490127))) (node (node (node (lf 1089541) (lf 89620801388574) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1116985074618204200) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 6494001589552452780046) (lf 6510223437) (lf 6510223437)) (lf 16712114389)) (node (node (lf 96217938911371) (lf 109964250021960) (lf 96217938911371) (lf 96217938911371)) (node (lf 11289920815357227327522) (lf 1144014369366425654) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14564368537) (lf 8707746001783609655338) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106334)) (node (node (lf 101715094462601) (lf 7527091320773662916632) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 1008918475039309900) (lf 34638576050203) (lf 34638576050203)) (lf 1925349) (lf 3326251)) (node (node (lf 127005875364007) (lf 1008893184392396830) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 7674611221371986198536) (lf 15503794375) (lf 15503794375)) (lf 7449960491) (lf 3408225))) (node (node (node (lf 2617319431) (lf 107214061027372) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 954858784151683116) (lf 97318524510375) (lf 97318524510375)) (node (lf 696403) (lf 8560081965106489327636) (lf 696403) (lf 696403)) (lf 70926621122617)) (node (node (lf 663567) (lf 136352529088632) (lf 663567) (lf 663567)) (node (lf 1098979476094877844) (lf 109955995140154) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1810643) (lf 9003056039848619868208) (lf 1810643) (lf 1810643)) (lf 8658067577)) (node (node (lf 1269909) (lf 900803493190172696) (lf 1269909) (lf 1269909)) (node (lf 34638576148527) (lf 950356287525617672) (lf 34638576148527) (lf 34638576148527)) (lf 7047258149) (lf 3359035)) (node (node (lf 57727112241161) (lf 918821190502924318) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 7674728314962298044424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906717924) (lf 3457393))) (node (node (node (lf 4899151881) (lf 109964249595962) (lf 4899151881) (lf 4899151881)) (node (lf 131404458746023) (lf 113254932676652) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002017000365523092) (lf 6789194542823244169252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445854497302812360888)) (node (node (lf 10182981044251920580612) (lf 7379454317788934766616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322663) (lf 954873077803057216) (lf 135802505322663) (lf 135802505322663)) (lf 8389369933) (lf 3195139)) (node (node (lf 532505) (lf 918817895189413912) (lf 532505) (lf 532505)) (node (lf 139650796011694) (lf 950363986388828202) (lf 139650796011694) (lf 139650796011694)) (lf 7449944167) (lf 3211591)) (node (node (lf 128104447385737) (lf 7822338308443889827870) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 801730896981164044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144045712696983758) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 927848735823216664) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 1144006672784916520) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 1098975073886666764) (lf 44535523156041) (lf 44535523156041)) (lf 16577880243)) (node (node (lf 10403045515) (lf 136350381572160) (lf 10403045515) (lf 10403045515)) (node (lf 4362477613) (lf 954858784151830574) (lf 4362477613) (lf 4362477613)) (node (lf 5973385289) (lf 7010555475006696325162) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186634747998)) (node (node (lf 10268893319) (lf 783709902341521432) (lf 10268893319) (lf 10268893319)) (node (lf 12416639145) (lf 123153624596544) (lf 12416639145) (lf 12416639145)) (lf 1013431976714764496) (lf 3260709)) (node (node (lf 30239724216359) (lf 7527028273677414498334) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 8707502788712033533960) (lf 117111478853765) (lf 117111478853765)) (lf 136904835915945) (lf 3473749))) (node (node (node (lf 2483134469) (lf 927831144039825438) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060971) (lf 7822338313941447966760) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223433) (lf 7231916388498450808846) (lf 6510223433) (lf 6510223433)) (lf 8523817079)) (node (node (lf 113810124955783) (lf 954876383787122766) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089971177395601554) (lf 954863182198341686) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885001) (lf 7010591507102250238000) (lf 16711885001) (lf 16711885001)) (lf 9408965512754617893054)) (node (node (lf 7969822186296669536392) (lf 9150404799263056248856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104751532957909018) (lf 8265096221399022469198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990887) (lf 3506477)) (node (node (lf 8486285992611741450374) (lf 783713200473751582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135754527527676485877828) (lf 8560081958509419560968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906726059) (lf 3514795))) (node (node (node (lf 9597689991) (lf 116561319460908) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155303) (lf 1144009971319816236) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728659) (lf 8781505944386189901844) (lf 1728659) (lf 1728659)) (lf 113643749955258445950943288)) (node (node (lf 663565) (lf 711652308303462424) (lf 663565) (lf 663565)) (node (lf 31339772796951) (lf 123151745286202) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728715) (lf 8707718984583891894322) (lf 1728715) (lf 1728715)) (lf 8658067521)) (node (node (lf 86441664369572064459407374) (lf 1008889885857677336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705583) (lf 1004417075240370184) (lf 69823216705583) (lf 69823216705583)) (lf 7852564517) (lf 3162431)) (node (node (lf 57728185999397) (lf 900806791725056030) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 8781587002582412951560) (lf 5302231115) (lf 5302231115)) (lf 7449960495) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 136352529055802) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715651750) (lf 8322023468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 974919) (lf 8707655926492527198244) (lf 974919) (lf 974919)) (lf 9445854496202495295672)) (node (node (lf 1220755) (lf 9150341748868272947224) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 1144024264971190336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832804045) (lf 3514795)) (node (node (lf 303139) (lf 9150512885654113337368) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 1062965521945559082) (lf 4362592313) (lf 4362592313)) (lf 6912794663) (lf 3457353)) (node (node (lf 8560118009301034123428) (lf 8265096195010743402526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989769924) (lf 1062939679260966924) (lf 990906280989769924) (lf 990906280989769924)) (lf 1144045712428351662) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 1116982327987077144) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 8264961092519480180776) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 1062950674377408524) (lf 53331750412361) (lf 53331750412361)) (lf 68727597867093)) (node (node (lf 909820593553129611) (lf 10939760704) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 532529) (lf 1144009971319963694) (lf 532529) (lf 532529)) (node (lf 8120967257) (lf 8707664936990316838954) (lf 8120967257) (lf 8120967257)) (lf 115457101795695841518534718)) (node (node (lf 10671546503) (lf 7822203197156533583896) (lf 10671546503) (lf 10671546503)) (node (lf 136901614297257) (lf 139646433460288) (lf 136901614297257) (lf 136901614297257)) (lf 843877) (lf 3211559)) (node (node (lf 88859811120685952419553314) (lf 783713199668428830) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7822338331541218279556) (lf 6493992579054663139336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1117020816129425608) (lf 3473751))) (node (node (node (lf 4630814725) (lf 1008913529518686238) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743823) (lf 9150593959243499175976) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573325) (lf 9002803819577788989454) (lf 123709085573325) (lf 123709085573325)) (lf 16712130743)) (node (node (lf 927837190347636870) (lf 1144027568137027662) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 2007219) (lf 1144014369366474806) (lf 2007219) (lf 2007219)) (node (lf 1007709) (lf 8560145030894435418160) (lf 1007709) (lf 1007709)) (lf 70927023841377)) (node (node (lf 3959676955) (lf 900803493190123544) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244527) (lf 9371954912317672259668) (lf 35738356244527) (lf 35738356244527)) (lf 1925315) (lf 3522863)) (node (node (lf 26940786663461) (lf 819741997895434270) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 9445525674049088651272) (lf 128106595147973) (lf 128106595147973)) (lf 16846250155) (lf 3309923))) (node (node (node (lf 10134610055) (lf 107214597996598) (lf 10134610055) (lf 10134610055)) (node (lf 131404458762415) (lf 927841584031383596) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726248130400632900) (lf 8560036937906308562980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303956300009)) (node (node (lf 3422740499) (lf 7822131139562495524888) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 954875276826345530) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 8781713129760258621496) (lf 1663131) (lf 1663131)) (lf 70926620958785)) (node (node (lf 999903581552427150) (lf 7600959361861928157208) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 96111964126363120197550110) (lf 950352989795991572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15638241477) (lf 3408193)) (node (node (lf 97318121824421) (lf 1008893184392560670) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 8781713103371979554824) (lf 1679437) (lf 1679437)) (lf 7449731119) (lf 3424633))) (node (node (node (lf 110512261111941) (lf 109964249595968) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959233624260750) (lf 1117015860944044076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827033) (lf 8707691955289546227748) (lf 1827033) (lf 1827033)) (lf 8523833403)) (node (node (lf 10268876933) (lf 83566776385560) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558569) (lf 112158508154944) (lf 35737953558569) (lf 35737953558569)) (lf 778319) (lf 3178773)) (node (node (lf 1351843) (lf 9150539907251877609496) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 950360688256548912) (lf 581699) (lf 581699)) (lf 16040911047) (lf 3440973)) (node (node (lf 32438747504683) (lf 9371954882630858309662) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465414) (lf 801734195516096524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449944145) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 878288798956634136) (lf 90117) (lf 90117)) (node (lf 95668988559498) (lf 92363272060968) (lf 95668988559498) (lf 95668988559498)) (node (lf 131405666967695) (lf 801737494051029004) (lf 131405666967695) (lf 131405666967695)) (lf 8657936433)) (node (node (lf 900812294652502150) (lf 116559171977280) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719405) (lf 819750793585803310) (lf 3288719405) (lf 3288719405)) (node (lf 1728663) (lf 8560081975002093977638) (lf 1728663) (lf 1728663)) (lf 14020102025499227619436)) (node (node (lf 1745045) (lf 954846689523761176) (lf 1745045) (lf 1745045)) (node (lf 66524279136281) (lf 113258019799104) (lf 66524279136281) (lf 66524279136281)) (lf 2089183) (lf 3408159)) (node (node (lf 10773096719422698307588) (lf 9371954879332323426328) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734412161093) (lf 828737101985054728) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3408207))) (node (node (node (lf 1597579) (lf 819744752982736926) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292772) (lf 927833887450071080) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 663631) (lf 1153051255569743884) (lf 663631) (lf 663631)) (lf 16712114419)) (node (node (lf 3154370575) (lf 954873085252239432) (lf 3154370575) (lf 3154370575)) (node (lf 1466419) (lf 1116988373421981742) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 9445561721537805353002) (lf 15101272277) (lf 15101272277)) (lf 141304358953151)) (node (node (lf 3825410069) (lf 819738698957897752) (lf 3825410069) (lf 3825410069)) (node (lf 136901614182553) (lf 8265096220299510841420) (lf 136901614182553) (lf 136901614182553)) (lf 876611) (lf 3195179)) (node (node (lf 127005338443943) (lf 918821190502809630) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528711) (lf 8560036922513145774088) (lf 4899528711) (lf 4899528711)) (lf 1925227) (lf 3490139))) (node (node (node (lf 13221798021) (lf 1144021518340046878) (lf 13221798021) (lf 13221798021)) (node (lf 91276186993368266130636814) (lf 900815587817930796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329751244) (lf 7231862348601457147924) (lf 123159329751244) (lf 123159329751244)) (lf 2039929)) (node (node (lf 122889) (lf 1117015865977405536) (lf 122889) (lf 122889)) (node (lf 1351829) (lf 9150593966940080570422) (lf 1351829) (lf 1351829)) (node (lf 1007643) (lf 8707800048277673082928) (lf 1007643) (lf 1007643)) (lf 8658083937)) (node (node (lf 1269899) (lf 1116976278525132824) (lf 1269899) (lf 1269899)) (node (lf 69823350956087) (lf 1144050653250683000) (lf 69823350956087) (lf 69823350956087)) (lf 1876069) (lf 3359031)) (node (node (lf 26940786663433) (lf 819742001921966110) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 8707691939896383438856) (lf 128107132035209) (lf 128107132035209)) (lf 7315497005) (lf 3375473))) (node (node (node (lf 1122313) (lf 1008906383028650038) (lf 1122313) (lf 1122313)) (node (lf 131404458746027) (lf 123151745237036) (lf 131404458746027) (lf 131404458746027)) (node (lf 8117540287063797563540) (lf 8707628904894762926116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303956185273)) (node (node (lf 46730922074131) (lf 756688303235072024) (lf 46730922074131) (lf 46730922074131)) (node (lf 100617327796375) (lf 1144037459110920250) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 9445777915210640457808) (lf 8389402717) (lf 8389402717)) (lf 17249009888)) (node (node (lf 532511) (lf 7822338305145354944536) (lf 532511) (lf 532511)) (node (lf 140200551833759) (lf 950356289807319082) (lf 140200551833759) (lf 140200551833759)) (lf 16443547813) (lf 3178821)) (node (node (lf 128104447402121) (lf 8265042151815214858270) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 882786895388639244) (lf 59928551661581) (lf 59928551661581)) (lf 140203773452495) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 107212584779800) (lf 548875) (lf 548875)) (node (lf 1053937981793255562) (lf 1008898681950535720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092566125265038) (lf 1044931877552914444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13577380159482652917808)) (node (node (lf 2885787659) (lf 123151745310784) (lf 2885787659) (lf 2885787659)) (node (lf 401455) (lf 1008901980485533742) (lf 401455) (lf 401455)) (node (lf 9076798002143725928598) (lf 8707691956389057855526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14020102025498824900700)) (node (node (lf 3691175943) (lf 1143997876691894296) (lf 3691175943) (lf 3691175943)) (node (lf 11511056563710617518104) (lf 116556554731584) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 106390194929471084095537232) (lf 3178789)) (node (node (lf 11342749829) (lf 756691601769955358) (lf 11342749829) (lf 11342749829)) (node (lf 97926681115943859833552900) (lf 6493893499862860808200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047028777) (lf 3539279))) (node (node (node (lf 1409359877) (lf 107212987432990) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 92367298756648) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223437) (lf 6494019603950962294798) (lf 6510223437) (lf 6510223437)) (lf 16443547861)) (node (node (lf 113810124955787) (lf 927853686511222860) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920813158002606098) (lf 900819985864589366) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272265) (lf 8781713122063677227050) (lf 15101272265) (lf 15101272265)) (lf 9445881521099733975230)) (node (node (lf 828746454143238280) (lf 7600878297068635340824) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67624193450027) (lf 9371954907919625748556) (lf 67624193450027) (lf 67624193450027)) (lf 1876163) (lf 3375405)) (node (node (lf 127005338427527) (lf 86869740453918) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503843527) (lf 9002776794681489833992) (lf 15503843527) (lf 15503843527)) (lf 16040960235) (lf 3440993))) (node (node (node (lf 2617368583) (lf 10939269164) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155307) (lf 1008901980485435436) (lf 105015240155307) (lf 105015240155307)) (node (lf 1745107) (lf 8707655917696434176020) (lf 1745107) (lf 1745107)) (lf 66528306077753)) (node (node (lf 106505) (lf 1144050657881211000) (lf 106505) (lf 106505)) (node (lf 1499191) (lf 112155286831162) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 8781713125362212110384) (lf 1810635) (lf 1810635)) (lf 70926889590881)) (node (node (lf 14765211796) (lf 918817891968090136) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148511) (lf 936823494854443016) (lf 34638576148511) (lf 34638576148511)) (lf 7852630117) (lf 3391803)) (node (node (lf 31339370061861) (lf 954849988058759198) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 9445615746041636225032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906717900) (lf 3482023))) (node (node (node (lf 4899282953) (lf 113262784528442) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 116553870213164) (lf 131403384938639) (lf 131403384938639)) (node (lf 974937) (lf 7010555471708161441828) (lf 974937) (lf 974937)) (lf 9445854497302812229816)) (node (node (lf 1243039678253408260) (lf 7527028270378879615000) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 7010591510958326464662) (lf 1008916274136809536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305045) (lf 3252619)) (node (node (lf 794649) (lf 9371864807339775852568) (lf 794649) (lf 794649)) (node (lf 139650796011678) (lf 950367284923760682) (lf 139650796011678) (lf 139650796011678)) (lf 7047274535) (lf 3375433)) (node (node (lf 128105521225897) (lf 8265060166213724373022) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114897932) (lf 828752495148040204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1144045712696983726) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 954870333587488792) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 8264925063722461151272) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 1153018270220419084) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056519836713138)) (node (node (lf 11476787339) (lf 136347495456832) (lf 11476787339) (lf 11476787339)) (node (lf 401453) (lf 1008901980485582894) (lf 401453) (lf 401453)) (node (lf 8120901717) (lf 8560081977201117233194) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634616894)) (node (node (lf 12282175639) (lf 7379481339386699038744) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 1144037459110920256) (lf 12416639129) (lf 12416639129)) (lf 1153045214564942040) (lf 3309861)) (node (node (lf 30239724199943) (lf 8264898036627138740254) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377247941) (lf 7674512142180183867400) (lf 125908377247941) (lf 125908377247941)) (lf 136904835899593) (lf 3490133))) (node (node (node (lf 4630618117) (lf 927848736225869854) (lf 4630618117) (lf 4630618117)) (node (lf 34637770743847) (lf 9371864816135868874792) (lf 34637770743847) (lf 34637770743847)) (node (lf 663625) (lf 8560081961807954444302) (lf 663625) (lf 663625)) (lf 8121147447)) (node (node (lf 113811198828687) (lf 1008919579315667022) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515699) (lf 1008906378532094006) (lf 1515699) (lf 1515699)) (node (lf 14564270233) (lf 8560118009296671146032) (lf 14564270233) (lf 14564270233)) (lf 2105473)) (node (node (lf 972878684850667656) (lf 819738703387082776) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11585104751532957843482) (lf 9150593980134220103758) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1892547) (lf 3522861)) (node (node (lf 8486322021408760414342) (lf 783713200876404766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 8707655911099364409352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846282987) (lf 3539297))) (node (node (node (lf 10134560903) (lf 136352529055788) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 100059450884140) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 9445777882225291624468) (lf 1744981) (lf 1744981)) (lf 113643749955258445950812216)) (node (node (lf 401417) (lf 7379409281792660979736) (lf 401417) (lf 401417)) (node (lf 65424767508531) (lf 136347495432250) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 8707908135768241799218) (lf 2056403) (lf 2056403)) (lf 70926889394241)) (node (node (lf 999886538786652302) (lf 1116976278525181976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705567) (lf 116009885581324) (lf 69823216705567) (lf 69823216705567)) (lf 6778560549) (lf 3211583)) (node (node (lf 57727112224777) (lf 918821190502973470) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 9002947931467330224136) (lf 13893214411) (lf 13893214411)) (lf 7449927727) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 13087244346) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781442908838841073806) (lf 139646432968748) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 974871) (lf 9002803831672416895012) (lf 974871) (lf 974871)) (lf 2056315)) (node (node (lf 10268876933) (lf 9371702677753190219800) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 954875276826345536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810645) (lf 3490055)) (node (node (lf 319523) (lf 927825094444171288) (lf 319523) (lf 319523)) (node (lf 70922862583865) (lf 1071972721200316458) (lf 70922862583865) (lf 70922862583865)) (lf 16040927463) (lf 3490121)) (node (node (lf 8560118005452542083208) (lf 954849990743326750) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062970472298815690) (lf 1071946878649925644) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 7449976937) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 9150404808059149271080) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465225) (lf 1062953972912341004) (lf 5436465225) (lf 5436465225)) (lf 68727329300565)) (node (node (lf 5167751181) (lf 8322048064) (lf 5167751181) (lf 5167751181)) (node (lf 11879694504) (lf 8265096203806836424750) (lf 11879694504) (lf 11879694504)) (node (lf 6510288921) (lf 7231952432688632627242) (lf 6510288921) (lf 6510288921)) (lf 141304358985975)) (node (node (lf 12282224791) (lf 8264925054926368129048) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297241) (lf 9150503904843137646664) (lf 136901614297241) (lf 136901614297241)) (lf 876645) (lf 3227943)) (node (node (lf 88859811084653856798556166) (lf 819741997224263710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 7674584199774221926408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1117020816129425576) (lf 3490135))) (node (node (node (lf 10000343173) (lf 1116982328389730334) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 1008898683830009896) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573321) (lf 8707691943194918322190) (lf 123709085573321) (lf 123709085573321)) (lf 17114783987)) (node (node (lf 927837191354310794) (lf 1008922875703066708) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515685) (lf 8265060179407863906358) (lf 1515685) (lf 1515685)) (node (lf 761883) (lf 8707718983484380266544) (lf 761883) (lf 761883)) (lf 70927023841345)) (node (node (lf 3959644179) (lf 918817891968040984) (lf 3959644179) (lf 3959644179)) (node (lf 35738356244511) (lf 1117009264142909524) (lf 35738356244511) (lf 35738356244511)) (lf 1925283) (lf 3162419)) (node (node (lf 31338833174565) (lf 7379517371482252951582) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 7674647250169005228040) (lf 114912455614601) (lf 114912455614601)) (lf 15772246187) (lf 3342691))) (node (node (node (lf 11208351879) (lf 100066497396790) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 1008906378532012076) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762089264516544363790356) (lf 6494019616045590200356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775456441)) (node (node (lf 3422773267) (lf 8264852997332330070040) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680295) (lf 1144026463994478650) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056347) (lf 8781532989073698357310) (lf 2056347) (lf 2056347)) (lf 8657838145)) (node (node (lf 8191210140077751713934) (lf 7822320290746845429784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856891438) (lf 950352990869733412) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 15638241445) (lf 3440961)) (node (node (lf 92919941079177) (lf 1116979577060065310) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 792711602964119564) (lf 59928551710789) (lf 59928551710789)) (lf 69826438094895) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 112161125400640) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 123153624596524) (lf 1450033) (lf 1450033)) (node (lf 1777863) (lf 8707718976887310499876) (lf 1777863) (lf 1777863)) (lf 17114816755)) (node (node (lf 117108257235077) (lf 83567179038744) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 1144026463994478656) (lf 35737953558553) (lf 35737953558553)) (lf 1040479) (lf 3195157)) (node (node (lf 1368227) (lf 954846692208443416) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1062946276331118640) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 3457357)) (node (node (lf 58827831877675) (lf 1144001175227432990) (lf 58827831877675) (lf 58827831877675)) (node (lf 100948774286038799349235726) (lf 828755793682972684) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8657952849) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 878301993096364056) (lf 155653) (lf 155653)) (node (lf 128654538793122) (lf 900812289283031080) (lf 128654538793122) (lf 128654538793122)) (node (lf 131405532684431) (lf 828759092217905164) (lf 131405532684431) (lf 131405532684431)) (lf 13577380159482921549904)) (node (node (lf 900812294652502148) (lf 116561319460928) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416622121) (lf 819750793988456494) (lf 35737416622121) (lf 35737416622121)) (node (lf 2023623) (lf 8707655927592038826022) (lf 2023623) (lf 2023623)) (lf 14020102025499227619420)) (node (node (lf 1237015) (lf 1008889885857513496) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 1144027563506122816) (lf 66524816023593) (lf 66524816023593)) (lf 1826975) (lf 3440927)) (node (node (lf 10773348923201055662114) (lf 1116976278794076184) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 46734412128261) (lf 936823494652559368) (lf 46734412128261) (lf 46734412128261)) (lf 7047274569) (lf 3440975))) (node (node (node (lf 1597587) (lf 878301993499017246) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 954855485616947240) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436448841) (lf 6493920524759159963662) (lf 5436448841) (lf 5436448841)) (lf 16443662549)) (node (node (lf 5301854223) (lf 1008916280780783688) (lf 5301854223) (lf 5301854223)) (node (lf 63225878470707) (lf 100059853570102) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564368585) (lf 8707718980185845383210) (lf 14564368585) (lf 14564368585)) (lf 141304358887615)) (node (node (lf 3825410057) (lf 819738699360550936) (lf 3825410057) (lf 3825410057)) (node (lf 1116994424628641944) (lf 9371900864724097204300) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 106994141370981130044981282) (lf 3244331)) (node (node (lf 100616656707719) (lf 927828389891768350) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 8707610875103090622472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449976939) (lf 3318163))) (node (node (node (lf 882795696851320965) (lf 107213658521640) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 91277957943850287122169894) (lf 918829986595848236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159329751240) (lf 6494019607249497178132) (lf 123159329751240) (lf 123159329751240)) (lf 66528440393785)) (node (node (lf 3288457225) (lf 123156242071648) (lf 3288457225) (lf 3288457225)) (node (lf 2007205) (lf 1008906380411404342) (lf 2007205) (lf 2007205)) (node (lf 104576584825608356753915930) (lf 8707908134668730171440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8658083905)) (node (node (lf 10671579283) (lf 83571205685272) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 116009886015530) (lf 69823350956079) (lf 69823350956079)) (lf 7852597349) (lf 3178809)) (node (node (lf 57727649128487) (lf 9371765731446508404766) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 7674701293364533772296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68726792233005) (lf 3408241))) (node (node (node (lf 4899020807) (lf 1008913531129298998) (lf 4899020807) (lf 4899020807)) (node (lf 131403384971407) (lf 109955995140140) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406036) (lf 8781415881189735350308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136904835801273)) (node (node (lf 46730922074117) (lf 6715371531134182948888) (lf 46730922074117) (lf 46730922074117)) (node (lf 135801968418983) (lf 918844280247222336) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 9445831971600308535400) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 794655) (lf 8265060162915189489688) (lf 794655) (lf 794655)) (node (lf 140200551768223) (lf 950357389318963242) (lf 140200551768223) (lf 140200551768223)) (lf 15369543845) (lf 3260741)) (node (node (lf 97318121808009) (lf 9150485867354883948574) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 765702099425329164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773452463) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 900827138058944536) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 1116985074618040360) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 1062946276330831884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13577380158383141290032)) (node (node (lf 2885804043) (lf 123158389325888) (lf 2885804043) (lf 2885804043)) (node (lf 3288703017) (lf 918829986595995694) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 8707908129171172032550) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 10268893331) (lf 6715398552731947221016) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242404392) (lf 1144030862041055296) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 141302345441489) (lf 3195173)) (node (node (lf 1026913085091496068) (lf 756691603112132638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747322053) (lf 6789041405042750504968) (lf 117111747322053) (lf 117111747322053)) (lf 66527500509225) (lf 3391829))) (node (node (node (lf 2483101701) (lf 900809546275553310) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994347) (lf 1144006672785080360) (lf 34637904994347) (lf 34637904994347)) (node (lf 663629) (lf 6567833601843698991118) (lf 663629) (lf 663629)) (lf 1117027414004498644)) (node (node (lf 113811198697611) (lf 1117004870861127756) (lf 113811198697611) (lf 113811198697611)) (node (lf 11289920815357025861650) (lf 918834384642506806) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950553) (lf 8560090987698906873904) (lf 16711950553) (lf 16711950553)) (lf 9445881521099197104318)) (node (node (lf 972861642219094152) (lf 7822239225953552613400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584834533905444192282) (lf 9372062994310682837068) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1876131) (lf 3391789)) (node (node (lf 6715398561535624495238) (lf 1144001175226777630) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486430125394151096454) (lf 6789194527430081380360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846266603) (lf 3473761))) (node (node (node (lf 4765048839) (lf 13086752812) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510351) (lf 1116988373152940076) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 8707691946493453205524) (lf 1728707) (lf 1728707)) (lf 66528305946681)) (node (node (lf 5435924489) (lf 711652306961285144) (lf 5435924489) (lf 5435924489)) (node (lf 34638441930803) (lf 113254932676666) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056413) (lf 9003074054247129382960) (lf 2056413) (lf 2056413)) (lf 70926889590849)) (node (node (lf 1302559) (lf 927825091357048856) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 950373879711924232) (lf 69823216705591) (lf 69823216705591)) (lf 7315693605) (lf 3506491)) (node (node (lf 26940786647049) (lf 1008893184392511518) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 8560226073697495678984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906668748) (lf 3506545))) (node (node (node (lf 40134926082057) (lf 116561319460922) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458745999) (lf 123151745286188) (lf 131404458745999) (lf 131404458745999)) (node (lf 729111) (lf 7231916400593078714404) (lf 729111) (lf 729111)) (lf 9187586568371679461560)) (node (node (lf 10268876947) (lf 7822176175558769311768) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1117002666804314176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 3293443)) (node (node (lf 6510092313) (lf 7822347312344609701912) (lf 6510092313) (lf 6510092313)) (node (lf 139650795946142) (lf 950373881993625642) (lf 139650795946142) (lf 139650795946142)) (lf 7449927719) (lf 3408201)) (node (node (lf 128104984289417) (lf 918821193724297246) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 855774093314916364) (lf 130306155323589) (lf 130306155323589)) (lf 1076488969238724782) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1008895936929988632) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 819747495453573160) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465229) (lf 1062947375842476044) (lf 5436465229) (lf 5436465229)) (lf 2007157)) (node (node (lf 11476885643) (lf 136352529055808) (lf 11476885643) (lf 11476885643)) (node (lf 4362477609) (lf 1116988373153087534) (lf 4362477609) (lf 4362477609)) (node (lf 5973385241) (lf 8707655929791062081578) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186097745982)) (node (node (lf 10671546515) (lf 7527055291976643887128) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 136347764326464) (lf 16711622839) (lf 16711622839)) (lf 1153045214564942032) (lf 3326245)) (node (node (lf 56628540203047) (lf 9150341752166807830558) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 8707529810309797806088) (lf 117111747289221) (lf 117111747289221)) (lf 136904835899561) (lf 3359063))) (node (node (node (lf 2483200005) (lf 954870333990141982) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 8265096200508301541416) (lf 25841409253391) (lf 25841409253391)) (node (lf 794705) (lf 8707655914397899292686) (lf 794705) (lf 794705)) (lf 8523800631)) (node (node (lf 783713206178758790) (lf 1117005970372755534) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466533) (lf 1116992771199598646) (lf 1466533) (lf 1466533)) (node (lf 16711884953) (lf 8707691961886615994416) (lf 16711884953) (lf 16711884953)) (lf 70927023841401)) (node (node (lf 972878684850651272) (lf 9371765728147973521432) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 1008919574550937678) (lf 1564735) (lf 1564735)) (lf 1892515) (lf 3359023)) (node (node (lf 8486322024707295297670) (lf 8264925058224903012382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877768) (lf 8781442887394336833544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943819) (lf 3162467))) (node (node (node (lf 11208302727) (lf 13087244332) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 100059853537324) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327403610181) (lf 6494001601647080685604) (lf 64327403610181) (lf 64327403610181)) (lf 113643749955258445145505848)) (node (node (lf 10035389090457404407816) (lf 7526983234382605828120) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 34638441930791) (lf 8322023482) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728667) (lf 8707908139066776682552) (lf 1728667) (lf 1728667)) (lf 8658034785)) (node (node (lf 999903581552459926) (lf 83571205734424) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672815) (lf 950352989393338382) (lf 69823216672815) (lf 69823216672815)) (lf 15906709733) (lf 3350935)) (node (node (lf 57728186064937) (lf 927828389891932190) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 9445669789237164769288) (lf 13758980235) (lf 13758980235)) (lf 8523735119) (lf 3375481))) (node (node (node (lf 92919001325701) (lf 139651063988282) (lf 92919001325701) (lf 92919001325701)) (node (lf 8781505959783715651726) (lf 1117002666804314156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038938879508502) (lf 8707664933691781955620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523849851)) (node (node (lf 1253525) (lf 783709901133545496) (lf 1253525) (lf 1253525)) (node (lf 9076653868811560468630) (lf 1008918473160097856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810637) (lf 3244301)) (node (node (lf 352291) (lf 9371873814539030609944) (lf 352291) (lf 352291)) (node (lf 11806492703664705568816) (lf 1098994318964588586) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15638257863) (lf 3375437)) (node (node (lf 8560118009301034123400) (lf 9150593953745941037086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1062970472097464516) (lf 792724797103849484) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8657952877) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 107212585271320) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 92363272175656) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465225) (lf 1062957271447273484) (lf 5436465225) (lf 5436465225)) (lf 13724936103172250681444)) (node (node (lf 9887797121270128132100) (lf 13087244352) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450158) (lf 9150593962542034059310) (lf 1450158) (lf 1450158)) (node (lf 8120901705) (lf 8560118005998136262698) (lf 8120901705) (lf 8120901705)) (lf 141304358985967)) (node (node (lf 12282159239) (lf 9150368770466037219352) (lf 12282159239) (lf 12282159239)) (node (lf 12416524441) (lf 9371864833728054919240) (lf 12416524441) (lf 12416524441)) (lf 942181) (lf 3260711)) (node (node (lf 88859811120682653817520134) (lf 86865311268894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 8560027915313891016712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1049465172316979368) (lf 3359067))) (node (node (node (lf 11074084997) (lf 1116999920575774750) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 1116985074887098408) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 8707718964792682594318) (lf 123709085556937) (lf 123709085556937)) (lf 17114783975)) (node (node (lf 927837191354310790) (lf 1008922877850550356) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515669) (lf 9371864823832450269238) (lf 1515669) (lf 1515669)) (node (lf 680011) (lf 9445588746434104508464) (lf 680011) (lf 680011)) (lf 8658083961)) (node (node (lf 3959644171) (lf 927825091356999704) (lf 3959644171) (lf 3959644171)) (node (lf 69823350956091) (lf 1117015861212676192) (lf 69823350956091) (lf 69823350956091)) (lf 1990851) (lf 3195187)) (node (node (lf 22542605918217) (lf 7527091324072197799966) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 7010591485112017682440) (lf 114912455598217) (lf 114912455598217)) (lf 1941613) (lf 3342697))) (node (node (node (lf 13355835527) (lf 107214598045750) (lf 13355835527) (lf 13355835527)) (node (lf 105015105904807) (lf 1116992771199516716) (lf 105015105904807) (lf 105015105904807)) (node (lf 102762974726248130400632852) (lf 6567806592340562624548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303956283625)) (node (node (lf 10403094675) (lf 9150296712871999160344) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008922871206674490) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 8707908142365311565886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358969569)) (node (node (lf 253977) (lf 9150485864056349065240) (lf 253977) (lf 253977)) (node (lf 96114251527134608588390430) (lf 950356289404665892) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16443613413) (lf 3473729)) (node (node (lf 101716705222823) (lf 86869740617758) (lf 101716705222823) (lf 101716705222823)) (node (lf 42336231399437) (lf 828740400519954444) (lf 42336231399437) (lf 42336231399437)) (lf 110621361574202983892762670) (lf 3473785))) (node (node (node (lf 756688309476966532) (lf 112163272884288) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189365801) (lf 1144037459110920236) (lf 26941189365801) (lf 26941189365801)) (node (lf 2023641) (lf 8781713118765142343716) (lf 2023641) (lf 2023641)) (lf 17114816747)) (node (node (lf 14295441557) (lf 900803493190008856) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023607) (lf 954876376337989696) (lf 66524816023607) (lf 66524816023607)) (lf 778271) (lf 3277077)) (node (node (lf 1400995) (lf 9371900836136794882072) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 1062965522348212272) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3490125)) (node (node (lf 90068884532267570048622626) (lf 783718697226567720) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100949364644900102929465358) (lf 855777391849848844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8657936489) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 107212584730648) (lf 90119) (lf 90119)) (node (lf 1053937981793255562) (lf 918826688060948520) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092566125297862) (lf 855780690384781324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577380159482921549872)) (node (node (lf 1138699) (lf 123151745286179) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 8264961095818015064110) (lf 4362477615) (lf 4362477615)) (node (lf 1630359) (lf 8707664934791293583398) (lf 1630359) (lf 1630359)) (lf 14020102025499227553884)) (node (node (lf 3691192343) (lf 1116976278525018136) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 1008922871206674496) (lf 66524816023577) (lf 66524816023577)) (lf 1843297) (lf 3473695)) (node (node (lf 10773348921001831055364) (lf 9372062965723380514840) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 1062924286097981448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8121032777) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 107212987383838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 1008898681950699560) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436448841) (lf 6493992582353198022670) (lf 5436448841) (lf 5436448841)) (lf 16712114405)) (node (node (lf 5301985295) (lf 1117002671837872200) (lf 5301985295) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 1008906378532044854) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711885013) (lf 9445588743135569625130) (lf 16711885013) (lf 16711885013)) (lf 140204578889919)) (node (node (lf 84628054252196339615170568) (lf 7379517368183718068248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576115755) (lf 9150593979034708475980) (lf 34638576115755) (lf 34638576115755)) (lf 1892581) (lf 3260715)) (node (node (lf 127005875314855) (lf 954849988058644510) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 6789167505832317108232) (lf 13893181639) (lf 13893181639)) (lf 7315742763) (lf 3375457))) (node (node (node (lf 1105927) (lf 95668450738220) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 927837185984806956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 8707628896098669903892) (lf 1728595) (lf 1728595)) (lf 70926621122665)) (node (node (lf 401423) (lf 123158389555296) (lf 401423) (lf 401423)) (node (lf 2007189) (lf 9371954895824997842998) (lf 2007189) (lf 2007189)) (node (lf 1827037) (lf 8781695110963702595632) (lf 1827037) (lf 1827037)) (lf 70927023611969)) (node (node (lf 10671579275) (lf 1143997876692008984) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 950352988990685192) (lf 69823350956063) (lf 69823350956063)) (lf 7047258181) (lf 3211577)) (node (node (lf 57728185999399) (lf 86865714036766) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 8707718961494147710984) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307833233612) (lf 3441009))) (node (node (node (lf 2751668233) (lf 13086752826) (lf 2751668233) (lf 2751668233)) (node (lf 105015105872015) (lf 112155286831148) (lf 105015105872015) (lf 105015105872015)) (node (lf 9002984002601856041108) (lf 6567833613938326896676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445854497302812360920)) (node (node (lf 1243006692703223812) (lf 756688304577249304) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015642742935) (lf 927851479636181056) (lf 105015642742935) (lf 105015642742935)) (lf 8389369941) (lf 3187075)) (node (node (lf 6510092319) (lf 9150503878454858579992) (lf 6510092319) (lf 6510092319)) (node (lf 105015575691422) (lf 950360687853895722) (lf 105015575691422) (lf 105015575691422)) (lf 1892455) (lf 3293509)) (node (node (lf 128104984289445) (lf 900806795214782494) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827885064449117683724) (lf 792723697592205324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140203773255855) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841536568459288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 92367298592808) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1071953475719790604) (lf 1712209) (lf 1712209)) (lf 7852679219)) (node (node (lf 5033517067) (lf 136347495432227) (lf 5033517067) (lf 5033517067)) (node (lf 4362477613) (lf 927837185984954414) (lf 4362477613) (lf 4362477613)) (node (lf 6510288981) (lf 6789194546121779052586) (lf 6510288981) (lf 6510288981)) (lf 70927023726655)) (node (node (lf 10671562903) (lf 783709901938868248) (lf 10671562903) (lf 10671562903)) (node (lf 11511308765289750265880) (lf 1117015860944044096) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 9445746397716005191888) (lf 3227941)) (node (node (lf 1368103) (lf 7379454321087469649950) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7674485120582419595272) (lf 112713432342661) (lf 112713432342661)) (lf 108807751456828358694338600) (lf 3424597))) (node (node (node (lf 1409392645) (lf 900827138461597726) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349391) (lf 7527172394363048755240) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223433) (lf 7010555459613533536270) (lf 6510223433) (lf 6510223433)) (lf 2023543)) (node (node (lf 96217938911367) (lf 112163273277516) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 927841584031465526) (lf 12282388627) (lf 12282388627)) (node (lf 15101272217) (lf 8707664940288851722288) (lf 15101272217) (lf 15101272217)) (lf 9445881518900173848766)) (node (node (lf 972878684850667668) (lf 8264961083723387158552) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11585104751532957909034) (lf 1144026463994871884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1925351) (lf 3457325)) (node (node (lf 8486322024707362447522) (lf 6715398556030482104350) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 7674638242969750470664) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 3490145))) (node (node (node (lf 79187223900077411688054791) (lf 112163272884268) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 131403519221931) (lf 95665833492524) (lf 131403519221931) (lf 131403519221931)) (node (lf 1990867) (lf 8707718968091217477652) (lf 1990867) (lf 1990867)) (lf 113643749955258445950943320)) (node (node (lf 401421) (lf 711652307900809240) (lf 401421) (lf 401421)) (node (lf 31339772796967) (lf 116553870213178) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 9445795912016963928112) (lf 1810587) (lf 1810587)) (lf 8658067553)) (node (node (lf 4228112399) (lf 954846689523925016) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 936823495659749384) (lf 34638576082975) (lf 34638576082975)) (lf 7852564549) (lf 3522875)) (node (node (lf 57727649128485) (lf 1144001175226892318) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 8707800026287440527368) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3178869))) (node (node (node (lf 92919001325703) (lf 123158389325882) (lf 92919001325703) (lf 92919001325703)) (node (lf 7010555477762724118670) (lf 136347495432236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 680007) (lf 8560081973902582349860) (lf 680007) (lf 680007)) (lf 9445854497302006923448)) (node (node (lf 10268876947) (lf 8264898033328603856920) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 109959484866624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843421) (lf 3350935)) (node (node (lf 794689) (lf 8265069170114444247064) (lf 794689) (lf 794689)) (node (lf 35738356228145) (lf 1044951123436044330) (lf 35738356228145) (lf 35738356228145)) (lf 7986798631) (lf 3424585)) (node (node (lf 6789194545579406164104) (lf 9371864810638310735902) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707854109071898132676) (lf 882795691481792524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144045712696787118) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 7822239234749645635624) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465229) (lf 855785088431357964) (lf 5436465229) (lf 5436465229)) (lf 68727329415253)) (node (node (lf 13624500363) (lf 8322023459) (lf 13624500363) (lf 13624500363)) (node (lf 401449) (lf 95665833639982) (lf 401449) (lf 401449)) (node (lf 6510288969) (lf 9445525692740786323498) (lf 6510288969) (lf 6510288969)) (lf 115457138711701987074490430)) (node (node (lf 12282159251) (lf 7600842268271616311320) (lf 12282159251) (lf 12282159251)) (node (lf 101717107875993) (lf 1144050653250650176) (lf 101717107875993) (lf 101717107875993)) (lf 1153045214564909264) (lf 3162407)) (node (node (lf 88858040197222780681601030) (lf 756691607138664478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 6125057697579801018376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835670185) (lf 3424599))) (node (node (node (lf 4630683653) (lf 1008895937332641822) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 9150539916047970631720) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858317001) (lf 8781442890692871716878) (lf 114912858317001) (lf 114912858317001)) (lf 17114800375)) (node (node (lf 927828394254614662) (lf 113262784905294) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466517) (lf 100063880151094) (lf 1466517) (lf 1466517)) (node (lf 761931) (lf 9445561724836340236336) (lf 761931) (lf 761931)) (lf 8658083965)) (node (node (lf 1269787) (lf 83567179153432) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1008922873085821012) (lf 35738356244535) (lf 35738356244535)) (lf 1990891) (lf 3457327)) (node (node (lf 1384489) (lf 819741997492781086) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 9002803816279254106120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040943787) (lf 3228003))) (node (node (node (lf 13355786375) (lf 107214061174830) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 918834384642424876) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327135043605) (lf 6789149506826970382372) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072)) (node (node (lf 3422724115) (lf 7600770210677578252312) (lf 3422724115) (lf 3422724115)) (node (lf 65425170178103) (lf 139646432968762) (lf 65425170178103) (lf 65425170178103)) (node (lf 2056395) (lf 9445777902016500924472) (lf 2056395) (lf 2056395)) (lf 8658034753)) (node (node (lf 999903581552459918) (lf 1143997876692058136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672799) (lf 950356287928270862) (lf 69823216672799) (lf 69823216672799)) (lf 16443580645) (lf 3375425)) (node (node (lf 57727649128457) (lf 954849988058808350) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 9003056017858387312648) (lf 13893197963) (lf 13893197963)) (lf 8523735087) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 109962102112320) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959783715618958) (lf 1008922871206674476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777875) (lf 8560118002699601379364) (lf 1777875) (lf 1777875)) (lf 8389615675)) (node (node (lf 14295441557) (lf 819738698689380376) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 1117004865827602496) (lf 1515577) (lf 1515577)) (lf 794719) (lf 3522833)) (node (node (lf 417827) (lf 8265096191712208519192) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1153037514493132842) (lf 565315) (lf 565315)) (lf 15638257831) (lf 3391821)) (node (node (lf 8560118009301034107016) (lf 1008893186271871006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 792726996127137804) (lf 1695823) (lf 1695823)) (lf 7449976881) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 89620801224734) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 900812289283194920) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223439) (lf 1153029265336860684) (lf 6510223439) (lf 6510223439)) (lf 13724918087124272316500)) (node (node (lf 1171471) (lf 139648916504640) (lf 1171471) (lf 1171471)) (node (lf 11879694504) (lf 1008901982364893230) (lf 11879694504) (lf 11879694504)) (node (lf 5973286937) (lf 8707691958588081111082) (lf 5973286937) (lf 5973286937)) (lf 141304358985919)) (node (node (lf 1253401) (lf 783709906368053272) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 8265096218100487585864) (lf 16711622825) (lf 16711622825)) (lf 876647) (lf 3326247)) (node (node (lf 88859811120685952352403462) (lf 86865713922078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 6494001586253917896712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117020816129196200) (lf 3391835))) (node (node (node (lf 13221568645) (lf 89620801880094) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585063) (lf 819750793317302316) (lf 61027123585063) (lf 61027123585063)) (node (lf 1008921229322191048) (lf 9003056021156922195982) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783927)) (node (node (lf 122893) (lf 1117009268907638868) (lf 122893) (lf 122893)) (node (lf 2007225) (lf 8265069186607118663734) (lf 2007225) (lf 2007225)) (node (lf 1007691) (lf 8560172052492199690288) (lf 1007691) (lf 1007691)) (lf 70927023808609)) (node (node (lf 1302683) (lf 954846689523875864) (lf 1302683) (lf 1302683)) (node (lf 35738356211759) (lf 9372063005305799114848) (lf 35738356211759) (lf 35738356211759)) (lf 1597603) (lf 3227955)) (node (node (lf 57727112241189) (lf 7822239229252087496734) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 7674674271766769500168) (lf 128107668906181) (lf 128107668906181)) (lf 8389501005) (lf 3285391))) (node (node (node (lf 11208417415) (lf 900827140072210486) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 1144014369366392876) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 6789167521225479897124) (lf 134704470204565) (lf 134704470204565)) (lf 136905641238713)) (node (node (lf 7748434236364146507923) (lf 711652312329994264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1117015860944044090) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 9445795919713545322558) (lf 6510321749) (lf 6510321749)) (lf 17249059064)) (node (node (lf 4362330137) (lf 900803496679899160) (lf 4362330137) (lf 4362330137)) (node (lf 105015642808479) (lf 950352991003951142) (lf 105015642808479) (lf 105015642808479)) (lf 15906676933) (lf 3522881)) (node (node (lf 97318121824393) (lf 1144001175226941470) (lf 97318121824393) (lf 97318121824393)) (node (lf 59929625468997) (lf 738671705165299724) (lf 59929625468997) (lf 59929625468997)) (lf 140203773485263) (lf 3506553))) (node (node (node (lf 900803497552822404) (lf 113260637044800) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622125) (lf 136347764326444) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777815) (lf 6494019617145101828134) (lf 1777815) (lf 1777815)) (lf 139654823035114)) (node (node (lf 1220741) (lf 918817891967926296) (lf 1220741) (lf 1220741)) (node (lf 31339772715033) (lf 1008919572671742016) (lf 31339772715033) (lf 31339772715033)) (lf 1843423) (lf 3490073)) (node (node (lf 1466531) (lf 9150593950447406153752) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 639585914816921608) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3539277)) (node (node (lf 90068884478223274941366282) (lf 819747494782402600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 1062942977795899404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7315726417) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p20450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169c0458d1303fd16be1598bbf1a760a722bcc661003606dc0218b9b178a08e45e6854906e21c3c3e986f5056607cc0bf85af17522e14018808b0af2172a330c01b00862e6c5e28239056607cc0bf8d47179e16bc5d4861184262e122d7c5b11a210dc60218b9b02e234b40c34239836e0acc5df817f03c22e8416a874502fe08e46a98043173605c40cc81970ada012c5e88b8f04b62e14109821f175227945e7423982fe010c5cd81711aa21c2c3f187170e4206640cb851f0ada001c02581ff17a22e3c5d4824f1a05006e5e2837105662efc0218b9b03762e840e88bcd0aee006c0bf8b4d16a208e45e78d4d0aaa167425882b90cd6198417185c90b960ee42d784f507e1006e0bf861105ca006c0d943719a6e2f141598bbf06e20adc67388e69aa71c5c3f1870b1aa3010c5cd817105720adc5e98b930aa200d40c34d4f80b606d26a6c5551a9315dc0f0859a8473010c5cd854d05662efc0bf8171036e06ec5d08577046a2e3c6a38d491752169c046823903fe1c943e9870f1a9734b40c44d498492080c00c81b09a8f010c5cd821f170934de15982b7025519260bf82e10aee078412881ae8c3b192430e42378b5208da683c6430dbd1b9e68381fe8a372f445c7823b8b5208ec04681fe846b094c2bb81e10dcd060e0218b9b02e2060a0c2c04b046a05c428d819b0a32147c0c28d371a45146e0b887170e321f8c3f2870b0e46061428d8d22830734bc0c14d458d9e2552691c08d046a07fa11bc2370ada348a6a1c6fd0f7e1c426a0c4eb08c934fe25885970cd934f60b881bb047e066269dc043173609241258ba1178a06ec3e74d398a3e067a69bc54f0e15081e3d287668113021c045808917522e3c2d8824d040d34d62d6870a9a6705c40c441dd83ba06ca698c7250fa61c3c0c44d278e4a1f4c3878184846305fc2978537036a006e00d82b0845f05fc114822f0043006401081b50a620ac2117c22902fe08c40da801b00b60ac45c78537045e349a118c2290a5e15ec1058bd104622ea2697c043173634b60188b849a57010c5cd8d2984322e12693c20b175134965df865f0b3519c603081b2873f01041cf46698cd211f43384d2382ea1c5c390819b1a43001c0ff4d1f82ba0c2a68ecbd104da2e3a68dc5a917a1346629b85ea8dcb1b940074d1782e60b3c15447d184521f3c0258bc50fa2066a68ac173045206640cd82db00962f141308b8e8fa315b41318bd08f9f08a40b982d50332065c2b6804b17a209945c7473b8fc61cea3ddc6a506d119862bb81b30b36017c03086610cb2122a021cb850086033c5d7476380ba122a37cc06109151bbe35285ea8dd71efc3e846e780b606c22d6c7e30e2d15e61ec809c8a8f1bac38d44058a4a1bbc3dd43c986fa0174202857907590a9e2d381fc83cf16b42d784dc83b3047417940478e321f94391404385862e4c15d8bbf02f2079c0ec8d091792345c0238bc504a2010c0c68011036206b42bb82cb05c22f345dd854701ae0b145e984570c96183c3e782aa808f079c68b8d190dcd010e1618b930ac62f4c0f381d91a12156c1e4804305762efc5e6864b0a86149c68a8ba91a2e2f2401b837702f206bc0d8804700b62e3c04682a70ec62f141708bbb01ae183c007861f0df21b92153c2cb05862e4c2b18bd303ce0764684855b0792010c15d8bbf179a192c2a18d170dce2f1417082a69a2b07640bc8d149a2f07640bc81751a2d34660ec81790ec6345e5d48d15849234441018529002606323b1c3270ec534461248204854f2eec30782a70f9f187c39d86f98fc61f3a373c2bb177e1b9c16687628dcf0b0c0f381d91a122f2416282bb056a2e4c5e98457006e2eec06b82a70e761b9c37c8d1083cf079c1628bd2854f035c1534d05811608042d185a70b922f3a3a2c233175208a411f823d1a09159639d87e30e89010e229845717920dec02185650739344e114829c83cf079c5d04d1199ce03a20f3c1e70ec70ad45dd454f8fc61c821c4c5b10b91079e0b982c317260aec5df80d70c1e0b3c155873b0dce1d8c3e781e71a122f241bb854f006e115c30f83890c86192c1d7859f1799079e15d8bbf059e05cc30782c31726035c155873b0dce1d140db81e7179a192c673830e9a1f1c643f2873c9a1b1294685c4f308c934260bc80430aca0632683c08b170916ee2a680350311025e2dd8097041134165c78bd11a07024c2f84701970a03045c745cd89d6128c28845cb8b9614a42e640bd8fee1c0205dc0bb003202f2472c30505fa0c1c4724b9d86020c244924a75941a162c53a49e5812616c4105498f8fb21f6c3ad45a18b42263c2c489e48ee31f2c3b8422b97422ebc1158ba88b6b234c2c388dc8b43162c2c389948b3f1684293859e88bf07140dc8b9c877f04fc0a943b9877e0ee424543cd828e009a1e4c3cd08f60f221cfc37b08be15841cf45b38b6a16cc26e4d01896604c267fc1410286009a67ec4b3026533ee3d48cf98fd61e3267bc147013133d63f587a88f130f5c20646a78a06122c35384dc8de31bc43c4440b874e102a679c4ff087a13b428745f18b6e082a2f7c5f10a5e17ba09ac31b096a04ca095c13508fe04aa678c095041133be2ab859899db1284181865299d733ac0b7816313e933ae4ed8165161d33a609f815499cf2e4c0918bbe8bef2f445e785f7175d) (ReplayFast.packedGroup 6 0x8a40b882db05521d043df871d0e4e021c5c7825b17a216a42b68020810f02340258d390401011e0018bbb00362f4c30780431736002c5e2822902e20934124824f171e2e845e882db009615b41548d0f033d006e0218b9b010e006c2a1854d179e0e24043801b00162f140018bbb00862e6c5d48327008e2e3c1298ba1013a0b6c39287d3011502760058bc500062eec19380431736021c11481710c2207f2045c51d02e2022a023c00b178a000c5dd8ba9064e011c5e880431736021c00d8549179a15345e7822902e2027c04682790402353439287230cbe19743e987e5177e2f5438d87530d1e0272023c087003614640058bc50452000c5dd8043173605c4127825504b62ea45d08b8f064e0b6c025808d033e011c10040878b46147c0438bd101822f3c0c2c55d0b91021e0018bbb00162f140448ba105b6147c29185a30452010c5cd81710b522ea40be824d1a5e2e3c025819f0e321f943748209010e003c06b82c71725022612482551a362ea200dc00b178a08a40018bbb00862e6c0b8801b030a0b6c1668ba1177e092412a825317522f445c783270ad202345e682010cbe1c946a687d3179e1c3c10a8088830b159c0058bc50452000c5dd8043173605c40c28bd1049e095412d8ba917422e3c193856b009602345e682010aae1c943e9871b032e06dc0dd8d24830b14840058bc50452000c5dd8043173605c42b68ba10492094c5d48b8f064e023410087250fa6022e39f82a88037022c5e780c100362f42060c00b178a08a40018bbb00862e6c0b8824f04aa096c5d48ba1171e030416d804b0e4a151c0cf401b81162f3c0058bc50452000c5dd80431736006c3f2870d0e4603045d4824917420afc5df8b85043e010c5cd81bb030503060b88327042a0a9a04ec00b178a08a40018bbb059a34ec1b98ba9064e0d6a00dc08b179e006c2fa8bd480371c640058bc500862e6c00d8bcd0aae197415f8bbf047235245d0401b8e32022c5e7801b00162f1411480031776010c5cd81711a7607445d48327042a349c153408f82e2061a045c55d1a5e002c5e2822900062eec0218b9b02e217242d88ba9064e2e141098d311a0900860cf80070401002e0218b9b00162ea430880208017002c0218b9b049609745d781b9174100860058043173605c401087d30e4a0dc45d781b9174209a4133851a8113010c5cd817101150086010870f0111022e16085bb172502260218b9b02e2352a010c00b00862e6c2a88bd300422ebc0e5801a8043002c0218b9b04a22e840dd801b857e2efa005c043173605c40058ba104a209741348267175e2ea45e88b8f041a08ec39287d30e1e060a005c01b00162ea40218b9b030606143858b8f0fc609b411b8bd08037002c5d480430c222e6a005c0031776010c5cd824b04c62ebc5e8856d1a2a1c5c3f1870b1a52060a001c043173605c41598bbf00362ebc0e5800b01121c2c3f1871700062e84010808b178a023c5d482610fa22e3a047c08b178a00840018ba10016022438587e305662efc0218b9b00362ebc0e58237030a3472045c0210452000c5d0800b01121c2c3f187210e2e0acc5df80431736006c5d781cb02e20b543e78199032e2ea428f8d2080430acc5df80431736006c5d781cb000607bc0058579045627f2001c00b01121c2c3f1872100362ebc159817f00862e6c0b88b5100062f14170822f011608c4010808f04162e3c5d4808d047607fc5e885a70af62f3c0da81af00c207dc2f6855508120f4c2e3408b80062f1400580890e161f8c3908043173605c412e826904ce146c5d440038016022438587e30e420acc0218b9b00362ebc0bf817100060b2c1178b8501822e3c047826b04be2f445d485a9011607fa047c05b013a07dc0d6400b803634ac5d740038006002c5d4825f171e2e1400d80c1175d002e001822900362ebc0218b9b041a022438587e30e42002c135870080172ebc0218b9b041a05c4005400380362ebc0218b9b02e215e45d4820d045a022438587e30e42000c005cbd10b521b9a001c5f705662efc0218b9b00362ebc0e58579175208b41b7820d01121c343f28747061a190c38987a50ece1c2c3f187510e4205fc0b88b4f169a2d2c5a885cf0af60c2c5e7854d0c02169c1538603179a07fc194832b0006002c047808d171e016c04e80b505c60b940a6835d0d1a18c42f586910a521fe42cc87eb075e0ee43cf8bc9098a0f7c1c3430b8af6006c5d78579175208b41598bbf06de010c5cd820d0396022438687e50e8e0c2c38587e30ea216ac2d745f780362ebc2bc8ba9045a0acc5df836f00862e6c10681cb01121c343f2874706161c2c3f187510e4205c404381ff0b4616a45e8857b0b5f17ac346815d06b915e600d8baf0e02006c0bf809313ca17c42fb423985aa15b469e409d8aee353a044c2b3177e010c5cd801b175e072c0c1401b856e010c5cd8b8502e22e4c00d8bcf043e16ec38587e30e2e1c842d7401b8036010c5cd8b85006208e40bf80890af22ea46a885cb04261c3c1ec87d30dea02722bcc24b0b6208121b8c2591a360dc2010c17f00410dc60218b9b02e208a412b81ff011a2e3a11cc01b05662efc0218b9b037607445d086491799006e5e2801b047206dc3308579179e2f340218b9b0a920dc438587e30e421c5c5c285af80862e6c0b885af1752)) (q (ReplayFast.packedGroup 6 0x23ec18482a100ce0a5c11880830b3e2ec2118c4a109de13fc25582310fb21f6c3e387370a22299c207860d0b7e29c2118c6570ece29c202ec4ad09de13fc47d81fd109a1e541508067052e17dc36e815d0a22267c1188a650106180c2c58b4905fe2ec452a865902360efc245805d080215d41d6423189de13fc2888a7114e61cdc3a1843b14ce172c2df8cb519960bfc2f78a5506be08c22fbc8fb03fa019c25684ff0bee143c5dc8cb707860bfc3c6866e8f2b13bc47d815d0efa267a3c9c0e102951e3e09f811b06be056e282815a8f1b18e452a47878a0a33a2232c4a709e6112c0818464824f049c070878189ea052a232c62908c91df615e876f827e052a0abc50502ad1d9e30c8a6b08961d4a3afc5030ebd09761b1825c8ebf046c1b18ce88e831d04342475389e6185408184648ea329b40b588fa8e9712240974747825e04ac24480630cda160c1db47458aae1c0a39bc4ff0e6d1d0e27f85cf0baa29a41d3843b080e132c28847418cee2982338c6710edd1cfe3f8873d8f621df239cc6610fe1082e10587768e6f13b421e85108e43126436587208e4f0c0431986528e4b0bb434247238c621ad433a84fb0892124c30c864f0faa1f5c3fb87eb0fea1e343f4869108b21a042ea83810b7a16fc5348a6707a613b421c83ee8e43171c342471d8fae193a2bfc3130afd1c6e4c78374818303041ba47178fb61dba387c6550faa1c263fb84fb0fea1a4a380c67909f60d3431a86928dff0c043198654801b14141b1800c8def18443b5440b8a0a102a37ac3d307e5102e059840a88b7112422d46ed89fe144a374c7c30c151b9e1d083b48d1f18343ec86718fb61f1a332c6370cd5003e00787a50dd919863d887928cbf13fc25785128cb71d8437b45f783fa020c2fb8bb88c93017405c46118fee1e02301c1fd01062eb42fbc06700d623f2236c46d08d60b7a160c44b0581008622580208beb1f2c3e445eb88fe122433545e18ec21ce22e6c7cb0e6d0276189809c8b8f194c176c2ed0fd116be11687588b47161c1da459d87a613721dcc44b09e6040c1dc42ed8fd61f5a175c2eb09120bb21acc3590c9d15fe07b81130af312a409745698892186422e44c7895e0c36089831306b50c2e20180ba84bb133c263825c83fb280c0fe830c85cb33fc0a5426999f21f5a0feca0305ca09a4505850503fa046c09f8155066a0d8c50884fb061628343188a030d82280433c86930fea1fdc3ab835f13fa12bc143837505ee0d6a045c6310115159e2258d0c8aaf1fac3a545478cea08ea2a1c7f70e85148e2f0851a8a3f093c3ea451d8fee1e5423a451b8c7618f42a044618896342a1dcc4a908c90dbe3b0875e83fb280c18683b913fe0c2c5068a0305fa18cc2828269141613bc0b488e3095e043c6748511066a283c14c8a0106ea1d643ad87eb0fb61fa43ec836f04ca194c274849d03f90dbe1858a0d0c2a18641b744098ffa0f7e3e5878687730c2c50686d714050e2624e85870ca903ce31c8113026a061c24583c301e60e1e02b808086170c2c4c5816314050c2e501830b05c90dce24b842f0a150dc62bb859c86df2824042c44b01090d76054802686170c2c25a810f06b703d4097422f89fe12b4117435988e20ed2195c44b1a810ca63b08708861b058c4c5430b94060c84172c16911c5030606087f485c719f433d854085c3112c2788464859b112c23242c1871a1182156c5550b910aa62df868a854f112c23042798f621eba042c0f708c9020e0418011010909b62aa859c84d717842f2854084d305bc50142658cee1a1212fc4b5025d097608d8154830f12d40c3424f8fee1fd2124c4fb0c6a0d0c349423b89f618d41ab8692846f18d41a1808a81db03cc07680268463046c674422f89de144a116c7eb0fd108ae3c6820b8fd61db2100c7db0f1d07f6502843d140d022e27d86750d76022c34981dd8fd21fac3fc419f821e04ba0c4ccf50fd1061e089812e83071ebc3d887de81831fdc3ab409d822618fc177408b8d76022633a8684810f13fc2e640478c6e18a4253866a8087051c0aa402189e20e34231401b8afe15f4245400d8c7e1aaa002c17b0afe19c2001c043173600145d78d290005002e3d886fe800700340028baf00162f1411480031776010c5cd801b177e0b340e5836f03061c2c38687e30fca1d443a38d1f06b1006e00680031776010c5cd8171057e2f4c2a8860f057a2e4c01a80d703120ab439d870a801b002c5e2800317760c9c5d4800d04be00143808bae801b002c5e2800317760c9c5d48005175e08a40218b9b02e22e8416d81b9001a2e3c1328bd10ada066438b87e30e162e140218b9b037208640c1400d800a2ebc0218b9b174206e40018bbb00162f1416d822902e2012c0cb87170fc61c2c6958182800b002c5e2822900062eec0218b9b02e2006c5e985510c1e00341938ba9049a09241278b8f17422f4402582db0ada067c38b87190fc61f94385873d0556001406b8187172606ec15e8bbe801b000c5dd801b17a6183c0218b9b0aa2002c5e2822902e22d345a88047175200845d0817b04aa094c0448bd1171e023410087250fa61c3c39f87b705520ab416582cd000a00345df81890a4a08542b38569179e07745e68d4d00c2017c32d8665091500860238ba900062eec00d8bd30c1e010c5cd800b178a) (ReplayFast.packedGroup 6 0x1d0c532842f14d6137c247805d14e21b3c1b987ab0f3e283c53785870c321b2c3f1865701c2018c17b812a941f29b453584df0e86299453886cf06e61eac38b87a919f210bc247838b0706299c507899f0f3613d43b74a0f82ca29b21c5c05d08b61164070861506420e2a505c3ff018a182a3dec6350f7928162ca85408fc71c5c3cf87e2864712d4191813093ff043c1df48fb891204ca3fac10f02651e0e07a87828e8729b4535848f086a137c3fa8a6f0daa13dc3d48a710c321d0a3faca6d086a017425984df091e29c436784f70f521eb411685f50f3627fc53385bf0fea23ec34549ff80ba212c42684f50f0601dc4fec07105c923ee02e8615064227f23fac5830b2e183414b81fc8fbb093c30886750baa1a4423883fe8f3703d402e4783864204aa3b6c3810c2a0a9a242c48508191d9e1b181548ea701fc154c03b0295017650288fb00ba125424f8a6b05522992157c1030295017647d816b14da13bc02e8a6b0896128c37686b30552299403482af14de1b7c2c387530ece1f743b883b707021c8e0818462855f01743cd42a991f605ac53684ef09461bb4359844b14e2180c53384e908ca29bc36f87530ece1f5c11681030551017647d816b14da29c427382af14ca01742568a6f0d9218642c3872313fe29ca02ec8fb02d629b427786ed0d660abc5328a71141623ec0b58a6d09de1bb4359851114e2139c0ae899f027e017436e831f14e619d43b686150e861e0c3fc87f514d210e453383830b7e1164501c7390d011fd61d085d507fe1a5404f833502ad1db653888fb02d629b427786ed0dba29cc33a86b30a2201a4273844902ba267c09f87f514d210e45338383141e1db43fc83b70b0619b4244862f1405283e67c879308b51fd647d8069074217545068a550c72046c33681550b060cd41da87f50d29283627d81070c6a1bcc3ff8690855f23ec0b58a6d09de29c425586ed0d660abc505ca6f0dbe18644ffc7670e861f5a3b3c8fb02ba267c09f8a710ece1d440aa836314a91d0e11689fe855f23ec0b58a6d0c06299c27784ab0a2210ec53483d10dda1acc53885bf09ce05744cf805d0b2e1b7453986750e860abc50586810c2a0c7c3364a0b8fce1fbc30885f507fa031c30442af891218bc1df8691013e0abc3fe4a05881e10d42198a6d140a2992504c3f908121a42503c0b1077d0aa625280210552299a502c4ef09561442501c155066a1a4a500c09f02360efa4ffc4e70e8127f6334866d0c6e1b824f2c63f06c61aba4c7c05100fd1fde36486750c621fda4c5c3df0e0d238e2eb86948fef175434847f5849e1daa3f5c35f03b11f4625f869088eb11d43b883b488bf128c22f42af87be0ff2115c22b08b1045e08b82ae87ab0f541f8476788fe046c3b387d08fd30e841fd47e5807e0e623f1c6190fb7161c1ac455d8aba19b23ecc4f505c91f4e3bd87908fa31d4452a47cf87fe102434a47cb8f321ffa378c6f10f991f2627782e48b470e842d147c1822a009a3dfc6310f7b19d434947b98b7e1822157c2af01bd1ede2b0839a8f6b09a422c47b187a6101a3d7c4ef0a211e9608185ec8d97137c365861909ee33ec22e479b88ca29aa2f6c13f09e6052a2d9c5b30bd9003e007879a8f4719e434941d983420bca0d2c1a503b11d863b0864e8f43161c1db476188e20ec23a3c3d107f11c8625f868686ab175c1aa86968b770684175450f807600fc231450b80ae122a22fc4eb0a1d03ce18d80f2871712d43a342ab89c61c820b9c1731a4507fe1828b9c8387070c22f417182e216ea0cbc173032d05de0bb82aa833705cc0cd419982e606620bac17503fd0dde1bb838a87f713e41fd445d8892117222cc44908b113de27b850a8d2713ec349415189fa054234ac4fb0d291a4627d86908d3313ec34c43ff89f20ffa1fcc4f907f10ff627c83fc8e671d84399474f8ec21d3a3ccc7b10f311bce3d886f2809f1ec402747738f621dca37dc7e50df51c363f2870c8ef71f2c3bd472f8f961cba3b4c7db0ed11e7e3ed87d88f2b1fac3ca47778fd61dda396c7eb0e591e5e3fb87968e931fdc3a447358fee1cd23aac7550f811e763aa87bc8dfb1efc37e45258fc61492372c7e30dc914963da85248f371ee429244c58f4213123ccc7a309891e5e3ce84c48f2b1e7c26244758f3211d23b4c79708e91bce3cd8474874b1da41d2404f8de6013a3c6c56b033b05cc0ce437389ee0dca160c4a509e20b023c4c13f021e055234bc4fb0d2d1d463198cec8087141402141878636061a1dfc505077d1cde28087888be305f42f8439786f60e5a1cec37b0739184e22786128d6305f467840df88a2037a0c6c179031906ce0bd81b2836b05ec0da420382fa080a28ac4ff0a29144627f85108a1f13fc28741b182f606c20d7c17b035d06b60bd81ac88d3112c23444638896118a233c44b08cd0e661bd839887370dec1cd451789fe145a1d6c37d075908160be8204841305f410444078a02101a206c50108191abe28186b08d53140c35446ad8a061ab2158c17f056104d6089813482b314140ac41538a0a054a0aac50502a91aae28186aa8cb3140c357460389561cda11ac17b0469025e0be80968aeb12ac679405d8ea215d4537805d0d9229c22fbc4ef0a2713fc25585128aeb0174359822e846313fc256851280bb017453781fd0b12))) (q (q (ReplayFast.packedGroup 6 0x58c46f4d3188f61442166c4a302060b32697c11b06be1e1a696c163119934ae147837488b7139422d4d298a6a05ec0be853b0bd209c24e2c337067a2712685c16302de236a64cc381054d2e6e2748b9a8fbb1adc3ee44078942101a0d5c17b03550e961a18c9886ab18d41aa437986f20e92457c6c1115d1efe26f8d0a865f19d419743d787ae1efa5cec4a117390f5627a83d48ecf046c3b34d0589463412457c679067a1a4a42ac5d506ba1a52349c6310d25171e2fa860c811318c42e380888e470dec2798722909f213c42a85c3115d349629c852b0b923492693ca710fe1213e2df85c1109d349627a8ba29a4703d40c341d789e6075a153c4a309d60a9a690c37b1a3f128c27587229a3b18646724d1b86f6075a33fc67f09b9344e248849d117d280e30c8a0297470dec1bf83f4839b161c33841c983ca06320e1c81b0b0e20320dec1c9037a070c62c81cd17450f2e1bd837d09660f2a67ecbc919f9343e31f8d1283af12a40eb41bd83922ec463781bd190515062a08d0f0d9e1b6c44e4d15896a11341be86391a27044c2454d1182360bca687c541111a1b444634d0d8daa1b24463467188361b9c338860c9a17123c27b4a0389ce280c22e47b9885a1ee2682c4eb08c50cbe35d8248865b0cbc261832c940b1644502468b852633ca341c68309721a2a679c5c10c11058658889dd02c22552540c05500f91b1e0be82090a72009a2adca7b0d8e2a020f4c55b03d200f40c641e383c633ca681c57b036506ae29981ab004d33ee02a805104e533de4eb838313a131d663a89de99eb0d4c5524cf38aee33c602a81b299db2c44674c16513b9339e2bd81ae80b7016c0d64ccb814a2a3a65bc03b0101012e69a804a936f0d1c1a1833d136d32661ab834d138d31d61a58ad684831b6c36286d11681012e02582410ada066a62ec4b50cdd30561d0841907f52fe631886bd0d211efe0558cf68ab31ad43df43c18782156401f839c84d312441344497892e106427b40dd81ba02440134be9892e138c27b499f8cf2267a5f1c49d0b0e29b25cfc5950cd92e663078d16972f00fc2ac83c10735075e07b8462839307240e781c503ae2e5a0e4c1c903a606fc5cf41c983922e6253ac1fd0b1229d2452c8c30b0e22925eac035007200c45f14097812e16dc35884dc97a716dc10241c9839231525e8cbd117a608541098c1497a731d410b8be897a3326462e821f17f12f3e27584a30dd91e8e31887a2979b138427b46ad836a18f42bd86ae86bb12fc1fc4101977e17b43c3813f02ae040408c835c8043129401043cd977e05640ab81190799146e28d86588a471aac29186ac96931a0404d8b48979311fc24383ca978b086c6304bbf828a04540aa4bbb8ca60bb43454ba987a20ff25d0c4d70d591f0608c87c0973b124c24e895a8e9f1d3c32a447589f20e8423a4b9b8cee16fc343498b93160542134c4e5070609a23ccc7990fe12e4e1a481f9194d2e3e2e28686970b139422e47098e1213da22dc38308b529ce39c808894e309e427b4405880a1c5228fc7510a3e1c02537c07b062e044c67e47098e121e9a535c6190ca529a6009807e94cf175c34b498b93160ffa532c37f09b9298622c838107e115ce2b982e293fb12240ad499f86a2238a426c2e30d51062e0c58044880f0c242c48656826f165c337405d880e04dc359805d072312bc3a1413780ba04dc07b83909097051c05581528fa7175433a824f0fba1a5404f833502b10e464cf8137080e0174425884d09d612bc23182cd0ac20e441cd850f13fa04aa1c8c4eb095e0b3423183910fa529561d6848a933f2134425805d080e04dc27584af059a118c1ca87d3895e1f2e3e481110f370afc097413780ba101c25781370e8713bc376413780ba04dc4cf84070e8313bc382c13f0a8f03d40a541378f3604da1c5c7e70d0104de09b8a7084d311643e983ea826f29ac09b8a6709ca112402e8407095e13bc26387050a222954134849109262994537843b0dba29a453983d10f9509a602e8407095e13bc288840f098e2954272874114d210ec53283830e8611c41c58a6f0c32161c22c82690c9d0e2e20386dd14e6151c3fc87fb19f21c5c1c5474187a213f4272844900ba101c263870514aa1f2c53986dd14de18643a08a610fce1f7e33b87968f9713f433a87cb0a8d1d0e203805d098e295408484fd09ca11243a18a6f0c3218cc28e87e70e8104de3cd813714d51d0e203805d030e1b7452a874314e51d3e37987de8e8704242a386350ed21fea382c13914c104de53884e7080e017425784ed0a2210e4534860314ca1244207814b098e04dc26c813f14aa29844cf81090cee0d2c05281510e061c1467c822d0e2e1a1c3a185bd07020fd2217c74f0fe5101e02e842f1096213420384a901ee13cc5a5831d025601d41724b4f863a04aa203c05d085e12a407b84f3080e2d3c095812f0a1e2d460888080969f10bc02e8b4d895203dc4fec4f3057e0b32203c42f00ba12a407b84f308c60e44425884d13fa10bc02e84f3095203dc425884d025a044417243a7874e101a5a5c06f022204b25a4c4bf07d129b63cf87170ec10c8e0378111064528461e88796941f11f4244812c8fc715841ce455f873a157c1f940a9815202bc013474388b20e2c30c8a6e86b301ac2c683588d9718dc354442f94da) (ReplayFast.packedGroup 6 0x35ec34142e589ea03d418e812b01f201bc17249598c3216622afc55f07e103e603a80f90255220e30c82648fab353c340c63f06c235f21f2c3e51b121a022b4c4e70ad10e361c681d68f6b19841e78a608e9f12742c383a108921d3a3d8c71b08d51e5e27382648de316242c38a2e8ca313b421c8d310f6113f621c851087270e4c15344538c161bc41ff43b1884610cc4ac433b852233ca195c4e90d0e12fc1f242dd8bea1fba14bc587093a1e7c1d88471071103262128378809b0cec064804d095e03dc1ec81d709de1444195856107363522026c04d02c60cec0648acf027213f458582970b7e2ba424e84c7156203d44418885095e13bc288840f05ba289418e8b4b025601d43e4429789de2b3c585867709d212bc288840f07b2357469c8a2515fa16fc2c4829707a2172c1508b7b0f2e1832213c5870c661a3a1abc35719e9013602680c90676341c1c843db87060f6a026c0c90676139424984af09de14442078163084e013430c8ab708a62bbc1c18587163e0172229cd5d145635c416e404d884e058c064833b0722139422484af09de144420784ff07b2013417b80f5025e04ac6a88487022219442df837908a60c043da84411592287c43b88790cee0e2c03a8681079e33fc3f384dd0d3a35b23dac4ef09ca11246ae8d39143a362c5114651956e0de4180865115dd114e2728449154a2aac1c58d3907a22aba1bcc4e507063652026c42702c6032419d84e50926112425784ef0a22103c02687b50b7e0de42df849308a62a944e282dd1aba2872026c33b084e058c08f8ab715aa1ed41a5813915de0134328cd5d14550de633b838b06f20f443198aaf08762aaa213c0c9098e0cea064c16301910f6e24984e508b10b7e18282fd14310b7631982970b120c04347404d821218cc272849309fa1c9c18087d50fae02f42a18cf902a20b7c16e80a5009903265688b110676109c3288ab301922c1c30c849307b61f5c3938d5d144d032656884b31a7a18540eb838100ba0d2c33b81390212026c2e28d771ac61f9c05e80c902a1194619d8651084f2c44274833b07b22bac2138d4b1b2d35b605e810902720d2c3ef8151079e35b26cbcb07070618646cac5870ec312743b046ff8b121bfa6c9c63317752e3e6c288ae969313a45c7433b96920cea6b8c5c300b91dc61b7877e8ec311643c88cf90ee21f5c3b04b4982c62d2264cc58908d52d2664c815d12aa017421684e902ba2d243e2868b0b9e35c46c6877b0fde35dc49b4d71879e0f444a6843b074d32660ae89551292161c02e85bf085a0a4c5a487c50c192d263bb809b0b8a2d246b883e70c2a32644a74ba9979e253a3b6c4a30655195e216828b17510ec63cf87170cae1db41d84d918c7e0d843574d8f8b0e18326c6c42d0136170c1f44d8b87a20e2a6c4c3810c2a0a9a4e2cacf138a2b226c3c6df179d194e33a867715ad166631982fd0ca515ee2aa85988677361c0ae8941067625444828981027219dc6ba8d7712361f9c3f9874906de0cc4151857b125e0bf4695457b86c234ac17b83050af60baa6c3c15d120a05744a08951130622bc3fc822d1aee26026c2c8011b070dbc6954d7789d235da6c0c2890522292a509c289052a284a230c10308c135fe30c868488c318ac2304d7d8dc61aaa6bac67709d235d22bdc1a111dd0cee4a8833b12810eae0da83ab0af610326b2c5330a7a19046ab467f8a7a14e41bf867e99df14ac29985988a6b14b429a817b02f216640f843db89fa04e433b83da963f0a4c6b244c58ed213123dbc5c30c1906be1e1859e835b06b40d7805f00350fae251832b0f6e34121cdc3bd0a1e0e6a104c5b104110f9e1f384b707d507de5ca8b1e83df07dc0f7857719dd35ee2e387ee8ad3124c2b44913922634e448b4d79814a0fea29bc5290a6e18b25cac123024a2e526b1c4e907d61cfc3404b858c7e19621c5c6770fbe0e2a23cc47909b92c7e626812117851f7e27e87de8df7124c24e8b1e870b16c410243799ac6194a026c449170a116428e80d7070a01342b880e70df60de21d4c3a90b0135d66bb81f91ae90d461a887089aef19dc5c741178282045a6bac42f066535ce1a987a29ae318645a44d6f8b8a026c1f44d6d813e1032328c4b306190f6e1168cf909d2124c30c84590ca20f6c3404b49845a1ddc27485c516912aa630a83b8939f07e419949c58c321ed21a0c34106762aa24dbc9b7138a273a6b5c3750b5e1a0a5d4c5d917521bc43044d69885a17645d486f10f712ea62ec8ba88d1f1a3c32a4d67852a0a440fe4d65885a026c2e183eb0c1a1f3639e87cc9ac70bb43404d6182fa1f226afc15d13a1357607a8d408f2f1e5c3e14d5b93ba05744aa4d59929a05744ea4d5786fa11342454d558b86182212ac25504a21aba6a9c477090604b206fc10d01bd354623b8483025d1d2e23e874a835706ac0d94d4f899a136c0a54d4d82fe05ec17849c5867627126a5c0f503ae13cc2548d3d0ac20e6c2878d49857e04aa501c14102fe0ac429e8cfe8ca311242728794845708ac1d8446b8ca211ac32b47b589ca124c2c383830f6a195a3efc1390fbd20962498a0283b30d8431f8113062e0762056c0ad0e6d208e4118825004d351e41f8841004d350603d8b4e9a7b03dc2304d3b81ea0c740974d39895610ec2884d378c2a0b3627782cc9a6b)) (q (ReplayFast.packedGroup 6 0xc5c193821f042a2fdc04b85f3181d0c9e05f8c0c862f16c403583670d4a09cc0d982978a4e14ba035c06b0426053c603406b829e3242015c5370309005627789fd01ea00ac00a807701f200f42cf8c2717b6052c6198a75043e084c61a85b11855005601580f51a9e131c0358b570f5e0e442578503002a34ec13b85e50bce1a8411f848a84ef12bc1c887af0a0609dc351848b07760e1a13bc6af04ee15f4678401580d603d46a78015184a27f408781450a5614f41bd862d186230e422b883502c622120a2c391052e08cc3528144805703d4095802b057e30e2015c11f0f5e27f407a8b8b02560c7418b85cb186a3094015854b184a2f6c1598c2d0576039c61386fd043e1c446994317984a00ac21e859f056630cc61682bf0576039c61c8c270dfa15140e98711011d005607a84af07221c8c00a86a5028a0c5c5a6812a862f13bc04284af01ea143c3e5401589de021431284af0e46118407a80150a1e0a5c3cd4015895e283c09686af052e00541354297822208cc6b0817b04dd08fe1dd8057075908ce08887c8828b05ec0be827281932e2c0658bda80d7131c0648b57095e13bc0358c290a8e136c0a4829680d713bc2a38391019230bc28384af09de01ac61b823f14de136c0a086af0c760ac461682db150a058c4d7406b985e2f6c5ab869d0a8e050c0a485f118560a5c6148233028a30b415a806b184d0a5e28186ad169606b20a2c32704660b6c54140c981920efc1b340c98226043c1b3406b8426010e5258043148a23d2021c043149a367c424805c808713bc0218a3f095e1bb402e82fd0d6614442078a4f019205143018a4914860a5c14c875b14820cdc1ba404389de0d6c301804314860c5c03581fc86b7348c52680c9149d010e2578511081e348c52686030872290c523849d0b0e0e841da876b049e293c6918a4d0fee2944021805d02c6266218bc113095e0c5c1ad456587421074052898a899f12d431b810f0a0a1b7432f84c9099a133c24586cb0792054a187c30f0aca1c7a3a3c5d5084619d43dc87c308e31844127874708e21a42099c6c30c6204ca27ec4ed09f91c3e2c3870e94cb08b4280418983122f32471c677139d192633a88e284bb003426d876681bb12bc06e8a6e808712bc08d84ff0c7e0d8c3b3825d14de010c26a851109161004324406180c206c206ec0dd02a90a5614a837493fb1b741c847af895e1eba394c10f0cb303d412fc32104bd00de01b87a689d727f435743eb89d6143c1f544e18c4e1554334441388262f3427087a68b4f01541e1859f010632dc12f811303c5153e31b865880bf362458986b71621001600281b300be122a025c04b011d03a61f180e882e308540b84173842a1534699870b0a9e169c0b9471f8c1e05da0cdc549011d05d60dd808e800f1c7c394819b000e05d251cc6bb10a91c1638288f102d228a2382c705147205bc5144995849e18442ea8037029e1a5a382c4ef0e0a26540b18a2882a333e40a8478f81661e3a2cec0ed029515860978b5102550e6e1dc81d70ac203dc27984a902560e6c04340e981d216741bb4a3d82d234b2073c0d701cd265e68588d102ca25420c1c183144e1b5c51c49918baa00da0c1c6d50305193e4cb85bf1321060e3678a3c826712642c383730306193a06ec133025e014401d80dc94ab024c10141518f26116a084c13902120d2c0a84085895202123e8c505027e2992335c59f14ea0a8465c40378c22093c3e84033896a19aa017cbd5005e2f7c01b8bee805f00bc0198c42838b31a463b81c518ad28c609f81569423006c52a45b9813628c2102c5b90409138627c84e11421299e1a28a668fa30ffc1fe84710fa129be0878158948b05a402e484982c605a44cc88f50f12131c1b44847895a1b7437641a580aa077c0d841459482124c30c84e70d92058c4cc8849108e09943f387f10fda093c330879f115e15a464c859914a203840fe8a3f0c7e1d9c1b18317034a05140a3812b00ea009a064c6c900ba29142748a6f1492186406487d7045a09945204a6f948a15fc51f8aa900ba0bf42df86c914820cdc14c8d6a81931b2430c84930b32032464c8a3f148629bc0fe4d9f895a1b743a14d9d8d9e2a5a6a6c1130c720c6c6a64d9b8baa2b5a4dbc4e30d9e14021a0c341136d36663688b9a8df7126437d445b8922116a079c4b501e5282e2118a0a8fa71adc3e94359893a0d62536c49d14d9121624286588d3311c434c4d97878200fc1ce85610cd9365636d8b0a90ab19d434346978d2e11c442a4d8b8d9e2c526c4c6c30d9e2c625a1c6cf0d862d0a59dc4e309be2cea253c48305e10b8625382e09afb173c1d347a187061e82532c44d14c932661828c988ecb0c1c491459d8dfa1d92227c451089e0ac2280c6770b821a1a231c5010b390e561ca84628f6f0a4c3db4d558526355208bc0f1022d1f6e03487da9ae31704149860c886f179c1d3c3d3086e0e9a6b1c1f9048d09561b0825505e503e618e80f891f711f447d4d49821a03bc0964d3d8c2a1662698c02d0a9a023a67ac2fd060e24ba5bdc71b07111c3e318870e9563096c6c84341868e0d02535c2570d5d29860268af8945f0e8420883b2944b17642294a238af61554297c52f0b9116c62d886b087ab0f540134a1f8a7617223efc7df079e0fca50ec49314d5286630c80c8938b) (q (ReplayFast.packedGroup 6 0x18643cb822d0fae16642358abd062228cc2c682b116390b6e190896b02be27bc277877c856312ac36f8742826f12c431c8319026d0a7e3b384db13c909de36b804c84e7026c2e283e684e30e8420e83fe84bf176c3e7423387a235ba01bc0370f7d07ae35f8499083207ac60a861107be1e9c3fe84f709721a4a0f5c4990c6212fc25b870883b70efc282801f0046359469780b8837b1cfc34341b3974212120d7c62905c106ae31b8d3e831b10743f44131896a0c84098417f85620b220bcc4f3055d05ce1c880050dbd05c6258866e81bb043c06e414182fe05ec175410d86ca02cc35784d709b61034243815a8117139c30c808a81df0434077825e825302a41308bbe80971b546c540458222281a002c9fd000a011401a84af035603d425782a101f22d2c0b1883b107a1f2201ac035008a001425781ab02c6131c13d83910d6605c409489ed1a96012c30c89e8825303d413d83910d661ebc2578439054203e40038b4b00c60504094883f10821f22094c49d0b0e04a43e4883102e6207a094c129106605ce2e08670828320bc41687c8809727244de89e1066e0bf42c387b0806b0f6401a8b4d073500d60c687af02f210ec1c886b30a0e01341ec8045000a103c25784ef13fa131c07a8141035605cc17e81af036e34ec00381df03ca0c74244829d0b9616fc2f38c791916313466a8cd90a9200d4025814b1876136c53541af854200120c6c7af02f210ec1c886b30a0e013400284af031a06ae087802f1a760a7a0c6c9e713e6161c1c184e5163e26aa0bcc00507b21ebc0b88440815b139424980ac82e726fc4dd89c30c320de2056c5bf0c322eea022c04501ea131c00289fd00ba0a8418e8d5d000e077c0a080ad02fe14b429d88771132216c2e485870b82334c66a82cf191902b600283910542001c03184af1a76043424380f5169603e46ae829d005e0174022827b0d6627f43d7850702e611042f380ad004e20ac026887c82e70e4435984ef0f5e10e43e48d1b113a21e44408d130b820732022c4c709de00141c884af13fa1ebc4488895008a0b941504045912205c455a8ad3162a1acc57b84e91a96110458480450892276c02e829d054235dc2f38d3b0fce121c6b641719aba0a820a0c59f03d607b4095412f89d212441c184590f2208043bd87ed065504b60538a24808b140c09f8789021e054c05586a30162355c2ce4005800a0a64022412982c6208206bcd67008b0a4c02e402f86ca1e22002c00513fa00bc022807b00ea01bc0db84ef023e131c07a831d029614d426c8a030f9214ac29e853906f633bc31685c905920fd40ed884f190a33346258cc5195e32d406b864b059e0c3a022c07b00ea01bc257872301ee1f2418e8534805f001c0024015981a032c5d9400781ea2d3a002c4af09de1ebc00380f5025a0444087814b0286001421c8014800b001c25780f5025a043c277814b028604443d785030a0e047c4fe83910d66131c6a48a0f1aa604ac15982bb057e0ee4002843b002b02dc0748014800b172c2cf802f008a0e5c2938005037a04a4382402f8b3e1b1c1cc802f025e16840a08705037a06ac0d6414f82c620f2094c129009a058c510414589d235ba097cc4918de33146498cad02e2350c07341298b42193c66240e9818602fc5c040978a06343a035c13f105620a467f40078f5e04bc070800700ee05cc30185cb0289001e09780e109de052c09f84d5072227f42578503000e005407485a1029e04a4040856100521a8c15d8c6b012e01ac3354129800e00541c8812f01c213bc0a5813f13fa03a42d0814f0d6612bc283850f007e05e40c68129017e301a0bcc04d017e058c6048b0907062bb2094c391007e12bc277812f01c2052c09f89fd01d2001c00a84d91a9e1ebc21c83f5052e1a8c01e801109aa140c11f848b02260c5a074c007002a1ebc4fe81af075900a6088850a800f04bc07084ef029604fc0a184d50f5e27f41c881af0d6612bc28385030d1a014404880b501020fdc2018439080208a4014850f007e00f407486a304c2099c245812902f206cc6058cb31906331c64981bb0ada16a410985dd0eaa001a0d9c5a1031a013438281bf03a232020c6c6f10e0a162c58d417998de31a462a85a1038e1c140a0c04d0de103a60708d4f1b22050408f86af0c7a18ec3a581b3056209c415f85b102f22f9c6398c7118de31b4633854508ae03a20bcc1791816332465f8cad198a115c2a880e981ae03a20bcca7502f2087c6608ccd190a115c0df85b882f330446048c0717ea300c22b82db037e285a097c7af13fa06bc27780f5189204bc0b98077007a29d4620814b17c2084c10f8c450b62312a0b9c05109de020421d814b0123024409f80b6825f0e444fe84ef098e00541dd87af035e03d4624814b17c204bc04b8145188231142e58213087a29d20a2c4ef01ea052c1c889fd09de005426383bb01ea1ebc0a1813f028204bc04b814502f201c41de8603005e0e1c193884f19fe05ec05f8bf702e62fd20bcc59f075a168453a806b029e31aa0a2c3670d4a09cc67d81aa812f050c26d84d501ea131c2778503012e080c35882770a720512097c0f5095e05e415d818d025e14ac11943bb81ea004403b803d0b3e353c0a5813f062e0eb605f8c0a862f168453a8317070f02fc5f3435b842e316a18bc4d50a06) (ReplayFast.packedGroup 6 0x5e035800509de0094011801f002e15e43e88d21065202e41b2878708fe1d0c3598169103a206c40988050532070c30c82fd066e1ec2194c3bf146211fc34f8742802f001400b801f00fe009467785470a7a008c29580b71a4218b4194815f107a210441a80690b0e18645eb43298a7a14ac3168cef103a206c4018813014a070c30c8c3e864b0cf404541db821e076a184c16d10350ac60b6881c80fb0ce44e7406b804a225419483c7004a22542a3806b111a108403e88a10a8a0f143d3824f0f460cd43c4407d80d622342a283c70046007c087802f08dd01ae0128895056200d4158806b108a202c0338025112a0c2400f801700fa0f1c299852b0ebe166c192858917810f1e012882b02ba202c0b2888d078e0ac21e5c4a50e450f161bd87bf03ae2212194c6c9113901ae01285470562140c19483c7101622541bd801706fa007c44e86770d9213bc69088850796160c2c3887909560f1421e887d0b7e01ac221c79310490f2e44a889d0d923484442861909ce19dc25084230d0a0f2c3f887ed09561dcc3cf87db10f10f2e25083710c5e18cc6ab815d10ba046c41543c7806a22521b8c685045a1c72194c025111a0ac42a3837b0652176442b8371112a343444684230f7e1e9c05e854503b200bc42e882b014a0422194c8951a1a22342a3842306f60df419488850f7e1e9c3d587ad0c221c5c2fa84b910f21634405807b09660f2c1e385830886181427a85bd174516360b5888c865322341bd83288563151c2118025112a0dec45086790d7a17545fc87ff04f20ac444687bf06e10ac62a38025112a228435e85d50cf22fe43fd87170ffa0f7c2fa84b9056221e225cc423093a161c1d084b886e32214194c1d70a8901ae0ae806a804b00941b883290a8b05ac40543298652009444644138a8a31ac630820f17d90dc619480250a8e22741b88d2510f90dc644685390a7a14fc299852b0a820dec0eb8885091e112433b841302721ca44154329804a151c2c6859d113a13fc68a885d014a042438383df0e0604e433b832910fa0f4420b84e906e10ca633b84ff1a2a2174052810909da108c194884711411636012858d0b3b152c415458d804a057440543298652200438383df0baa0d4c34c83fe804b16340b180248b1b05bc0b48729102e152e2568505089a13bc09f87430dba19fa14ac2f9052900960b7883902d2200c0128017003e008c27f8d1510460cdc2a58835003e008c00b80251a8e139c41184ff0a8e0dec29c844d0a6613bc00288430bd20dac33f85d5046e336c22b814918a115f619e85688af3046c011801f1a5e11be05c83be86e313e43ca846f1af10c6618c83708ad319e42ea86948ab735dc6c187f28a8f151c45c858d0ab6367c45a455b8a8e22e42c6857d0ab62044440837b060e15a4419886b116e1d7c43086331a3e15e22a3c547116d153e31c854e8ad3156c408815f1101151e2c6857d0ab6204444085691162167c3f387ed049e1e7c197859d10c222d431c84ad0a8d167e2b488b109ce220451c858d09de16f42df8ba3115515a61bd8d1f0b19151e2a385688b1b156c408858d110116761838631143915f62ad8811110215f42c6c16d116515f6440857d0d8a22e22bec8811b3e22d436688b68ad3057c419455b9102156c0b188328ab715a42ad88b3095e13fc0878d570afa218431c81da8afb15a42ad88b3095e043c27f82cb0e5235922bcc8b10ae7287430c87d7045a1e5a2b4c55b000a22ca2adc16f1101095631484a904a9153e27f84ad1aad152e1bd81d68a8f141408d8d568a8b151410c821319211516603820d17f914de14e81a1054114d65f58bfb042a3062297cb050bb22a62285c1e7055912fe3648a188973282c37340418082052a1fdc3a107060f4451786f707f512de07e8578890b027c1df4037883e175401b446b85f60bf4483446782d2241a230c5d50dd10d761d0841b0baa0d745fc443b837632ca201c403148a2422201c05d080605bc53d425581fa119a0d2c63f04aa06920d7c0fd035d100e0b9805d02c6100c4d5441d8c521db2201c1690e5224221fbc24f0c221754211869684b7096c14e43bb882a16fc33a8a390baa11c43f343ad8f322e6a056c3ad015a00141dd805d09de05cc69c872907ee10060b189ac87ef0b6c14c816313561d1c4d243bb80ba180c0b981630e52268a1d6c0ad02e601741d6872901590eb60b189a0815b02b452288fc815b2914056439b85fa0e1e24986191b2502b630188ff00ba0b6c27785131a72240414c89090e8e242c36e89071a5a1d7c47b82fd0c6602b43d2890286f3096c12c8a3086e3046c31c87ea86571be4508422b89220e0c20883a104550c9e1268a54862f291448241cf9912073c640430f8c6e153c2b986aa85b70c3c16d8d9f062d06b62818ce7035a134c3654317862e0172020c04107310b6e35982db045e0c3a16dc2db00b90c5e36886db14f50c3e02e86d700ba1b4453f42e189de145216dc55b0da61aec53e41858b5606120f0c1e106e1072601e81c881ef2cbc36680f7164a058c4f782e102de0b6c59542e182c627bc09f896b02da2cac277879301ee2c9430c86cd0ad208043f6879715b503de32180f71b0e2caa07bc16313de05b44b584a901ee2d340cf42db895e03d40cf82db02de2caa16dcb2f15b60bdc16d8b2d0926))))) (q (q (q (ReplayFast.packedGroup 6 0x1540ef802d03a22dbc2bb82350782078c0d8809916d60694128802716d2056c177803b05722d645ba8457007215540f085cb07860fc201ccb6b16a6134422584c916e20fd41f18ad9164a0d4c4f4402d801200045af81df00aa05ec26a84d1089a114401182c70076009c0168235013100b65ba82f7090211dc5b7866d0c961c12011c4d50992052a004cb63019e2d4a000c44b005a2d4c0dd800100461c2c2d6873b0e2600fc5b580390e221bf4375820700122dd415c8b65058e2d6409180e680130cd40c782f7168a111c240848300922d6415b82f116ca0b3c38f860f1732036400480db033a065c2b68571045203442b78b7308aa1bcc3a683330cee18743dd8b7681a30ddc1ee83e10c42187c33b86450c9a1312024c12308ae03aa01fcb53007e0004225804901962d1c1e083bd0fca2dbc1ce83ed0a4e14a45b885fd16ee17cc3008b7316c60964377403f807e03360658b4680932d4c0dd8b6d019a00fc02440cd96da2d4c38a879d09a2112c26480cd16de15ac06883af0abe0e62068c58f0bfe17e43258b7116e606145ba40cd88960f04024c0cd168d008e011844b005900062258001005b154c2a685510a922dac5b88b7516de172c156802b07da2dcc32e8b6d0bf62dda000c0010e321c34011c17500622d4a000cb6905aa06ec22580230e761c2c000878d033a2dbc28c8175007200b45b583c1168d00060dd844b000201240ba819b168e154c5b783c116d5008e5b4823916e60b540dd84d509a613442648177033208a411e8b5500460c2c5a980d116d905de5b482d509020bdc241818f05e606ec290821d16ca05dc68b8009032e0ce41a784d5090605544dc421d89020bdc241818f05e6113a10dc47708f1083e10d8219043a083c631421b84362fc41068bfe8437084410d8be481ef03dc57d437f95ea058c4f540f781ee2cb21bec61907b50dee1c18c1c82a305443fc4271884a09c20eac28b03a908ce274823284571394115435789460faa19dc6c514cd0ab62d582ac85030a1c140805c85db12743ed427189261e820eac0a71ad1073e368833a839710b46aa41c5885a1eda0e0c0a70cad06fe226867e83730d1c1ab41578d22102413840af89e20e52049c0af012607140e081c718dd02be05781cf0396074464140af98ae31540ea8c58812706e40df843a802705f45df80130d8e080c00f80af0799008e28284dd09060552009c17d0026008c04983cc828f2954101814702ad05fe32e817e84fb1b246674233882e08ca0d9c3f3088a0e3c1fa416d93ba053e4eb861913b5043636883450c9102e62f3810c806b0d942f380b30366043434d84ea802f005c4338163029e00d400b880702da21bc1be813f09de1f443398867060e02e43b388731a422164366886d0c66139c0f5c6190e4a287205cc37d027e005c0b6886f09de1134282867e806b0df40b6814f002e21bc01a8533029e190c0878505095e355c29e8641027e043c011801f02aa054c1af80b883af1e143fd835c82db005c433816d002e0df4433827d029e12642a3837b021e04fc0eb8789077e21b419a809f09be0bb4434849703d61eac43a879f0ece21cc4ac885885db0df4259814f0c8615e4176427d829e005c36c8866829f09f40a7837d802e209a13ec16306f9053e13e801710de152c0a7437d802e219a0b6c16d100d0d462ea87dd0f861a2a184c5d50c6a1a4213ec01702de219a0a7c01710e101ae31884990cf21afc1a84025832209f463f4017804a01ac00b830902c605a40a78839102e15e425982ec829f009400b84ef0a261b7c00b84ef0a261acc301806b02d2053c0b18005100620744078d210af213a42df881307362012184c16f00d50bb6011801f0a0a043c3c483bf05da35920e1c1c311050bb61b280b883b7139c24986770d9a18641b841c385da287204bc4b3012d053e012806b029e230c2a3801706120f2c45f84b311860dfc29c853d089a14fc1be85330a56150420f87bf0f4e1ea4127822d0afa232c0b3883d027e043c3c488c90d4e366427a88ac829f009403581c3103600140ed814e85631b142be41c382d201aa00bc017004a01ac2a385390a7a14fc299852b0dc6070c2a082b11186229c59d88c9083e2fa43d4822d0a02214a158c53d0a7e14ac00b85390a66009403586e3038615043168cef056222944638d1d11790ac629e853f0a56005c29c8533004a01ac37181c30a8218b4677837b075a22a4460858719c2339422b8c5301ea0ac21d6c547004a01ac00b86e30386107c37d853d0a7e14ac29c85330a82138c27b87a9045a0994280861910a1070e01285470a7214f429f85330a5615040e188c3114e232420f8be90cee138c3d4822d1b321a1c45685bd09e22e8a0e1c4f3075a14f429f852b0a7214cc2a0802519de151c68d8817101a070c20c8ce31a4a10fa1d6c53d0a7e14ac29c85330a820094677837b060e13cc0818469075a0afc66b43ad82da2292194c67709f20f441d6401789fe11342778017065204fc33f41db895e076a194c01700d600942a38329114e232c41e83a108361b142be85d50ffa0f7c05283fe8653005c03585470dae0ca44178843115e17543fd87fd0e2e0f7c2fa84b88653058c035401780d6009400b88a70dae001440688a70942348445488a302be18643cb882f0fda1d7c3cf859910bd) (ReplayFast.packedGroup 6 0x87c632421798fa085c5f9417d84c6178c1f440998bce005c0be809887df25441818ab2846f18dc11b4019803229a202bc0570819081631b820487d70fac5a18b3f0d6e2cf21f5c6bd0daa1b245a043e58b221654187825900c9012e02583e5161e1b4459e43e58dae0f921e6c3cd161d098e13186d10db62312131c8890d9e2262102c2050d510266131809887d3177c2a0404b8db6012a1f2c6c9162102de3e083be80b302dc02c8762834f19f4171851b034e068c1b343e386c22e121f0c47b08fa1604426405980b202da1eecab31526064451343db95ea2c1c1c18aea83c319e40f043cd82d225fa1e5ca9302d2246a053c0a70146332a053c9d5014e26ca1e3c169078d0f264a5804d12a5068656f81a115390f1e46a88d90706234a1e2c16911a90f060ae894a877713a442a43ad86a60d1c56a42a7875a0a9a1dacd05075b0fb4043439d99ee274a1cdc98d060226e21ccca6d0fd90e564a7861912a50e4e5678ad30c322b520c6c09f03190e3e2e085c312d10e1e39c837c86ef17042e18af883bf252c0ef894c86bf1714611435d8bae1754547435b9b362b320f0c41b03af127c31a81d683bf10540ef41d78baa0e840f040c58b0e1274219863102ae075c1d082d50e2e03141da435585ba1a1a1a2c5bf129506f608d83630c7e06f219fc63305fa195219dc5d30ba21492199c337067e2a2a195c38316510c8e30c8238810b13c4042431b924e0e0c494430b868a0cf44d842d58b0e0b5217cc2fd0ec90a1624986190509036e18280da85eb106c6c7423985fa1c6c2cc41bd847206f2096c4230b0e04b2177c6190b0e10cc3b0838107de16f44e242ed8c660bf40e1428985120cec1a280c085ab175430587c30c22093c1ae41c389ce070a165c4e905a900e631380388483139c165405f8482017a057c4a9015d0ba621982ec83871b340e142e789ce0e1a16ac6bb07750b2e3668882825305f409442c1810a0afc25b402180420b1c160425586ca02620d7c62b072503f61e880fc8133026429141a183f229e20a0c1a103e503f620887e881f70c8431480fc815f03ec057413186c236440a080a081fb17ac07e401b8572006a07ec62901fa095419081af02622e5c33442b38c720c54336429f95c62a840fc8a7c83cf079c2e4419d892210441fd401b80360bc2030c4230baa0fdc0ce401b8916006c0304295866e0a52142ca7308b909ae12881f284c31fbc397822484bf027c121423d850e0a3c526423985660bd20dec63f06c63442085c36502162efc00b81bc82170d9405c80b309120562050c5e7002e09aa032c2e30d95013e0858193014201941d1804e846f12c433340b1909602c4013423583961f346c642298c121f0c3e28611045a1c841fe421d8866075c38b84a100d2168a096c3a1025900361b1811b0c7e140c21e8767053e056426a84db07920034286848a842307744cf417b8cee05ea0abc5d502ad04b6145812c841f29943fc420d8a0210bc47140338c2a00ca103c6c306a907c63678d9483d72bcc0b4896302de2c8c3a0816313d10796119873f169106660cc88e883c70b9c174832a83c3282425e8a0c83bf175433a84e90b7e0f4423887750fce0f920e8c53b0a5a17220e4c2171785039e0738c9f0a6a084c63c41bd81520f320ddc1bb0379071e212838307cd05de1078176812b080c52a809502a505de0bb81c7043e0d6a0e3cbe7042a2fda0decc6b1976085464841bb837631ec1068ca4837708445e241718c6e05c20d8c4390a2902ae0558736834b14c468c419d8f8618220cdc4351a4d0666475838311d9065e053825e8313144428a84ad0dbd05ee47185c10e921f9c34440cd885a16fc0664177841e31c464a8213181905d627386750d760c1c31881ea81e7265c079816b02b705744ec40f382d2265a075c0eb01e6318410b8bec81e7087c10a8bfc81d7306c63d82131949008e011846b14b9039e29a8217043e317a06ecca11946191c64e40db850a0dd206cc0d911ce239447840d981b228541818a2881b30bec4728a1a81af035c36b86c9152d035e54a86d11545034636d8d9c819b130426181bd07d1024e3678092813319ec33e826b0a35024e2148189173501564e9832913a900a625a80290c6e1b7405688470a2e0ebc26684ed0d52179c220402980521ca420040299a4600a4394805502c6266a02ac615080618a40b189a709ce08da01fc4390de900a601f81fd00520b2c17c800501ae0a84394832106820dac658402982c600fc6b381fd096a01540898d4d0c720c6c2a7866d0542024c04c84ed063618e427f84b5030e04d4301851103d232dc2d3802916c22de40dd8b5c81330a846b3840309fe172c4d185bf085a330c5be80f281270d7c06e4055896a266c08780ad14a60ebc2678a5f015a100c16d858b0866012452b84ed0a2210e452c87d308c101262df8d7b1b3100fe07a872902c60c8c410881f01f21f2201dc26114a900e618f8b9e805b0ef43f24023860e11ac47b400983e2024c0fe400196a600040678b6280032d4c066800116b60b0c5ac800916ce00045ad803d03ca112c2408477039207a4684856316de2dac5ba866d08ae192c51b81c716be3544540400980020aec5ad400180022d9c15e802280032d4c066800900022d7c0bd82f709aa134c268844d0896114424084830992)) (q (ReplayFast.packedGroup 6 0x13bc27f805d05260e9414e8257077e120c24483c70686092c12b81c90187032c0618bdc823b004c1b58105023a277c08286df026a05744ab411d80260dac36f836d020a04740f3415791a225244a6818b014a11cc0ab418b926e234409c818a83cf04d46ad805d0b82017431c84ad074a0944150803909de13fc0a58429056e129c0f3411d89de0624009836b0dbe0414359811c83c72e0c05f8b8c831723444a4894d0baa159208ec639026a12b42328d5b00ba1354207833509fe170421485cb07da180c21c81e305260e940c580610542047457e82f10b060f7a0c5c439002e01740a48293074a0184150887f03161f22009c2b30f0e122424183f30a1a13bc08284ff0dbe017409f814b01fe0b0c163801301ce142c336441982960b0c07341b9837231d455c43ad875a2c621e3c50b0aba079a159c6df08ca041421289df15ae1acc1e386df04f62ae41a5841884f72c6458684e715ae13bc0c4840f095a09ec02e85c105661402212c6df08ca1b7c1e381050d660bbc20ccbbd0196305a177c4ef0312103c256827b03720bbc02e83ad0b82139c42a82b38fde17d4306858305660ae429b82ea87bf17042738d7105bb0b7442a43ad875a2772177c9d706a62b3a0dcc1b905dd0f1e08283a500b90ed649b835311a10e961498343975a032c602433f89f21d3a18dc5bb056a0502173c2e713710be64a5802112910a9e2e583b5058e0a9a177c3a51371075e5528ac903ae2b3213bc4e705dd01262c384250091041613b8105056305a4133c1730dbe1acc14c8267027e1d9c15880ad120e23e447b8023085d0ac635986df04ce04fc3b3829902e613bc2e082b105f219dc18d860304360abc1d88443173a24b44ad82fd084d0c6e33b813f0ece13bc35987a5067e139c249861904821fc43f686610f3e11642cc89290636079469c892a867f24b40f582fd066e156a17cc13f0ece1acc49182f905ce05e449f42b18b8204fc36f8767053205cc27786b31032250c49883370562259c301821b055e25c41d8897909ce14043f785f50c12176448e810b05b303fc0a542b18cee13a404d81e5019a25c46ba80351239099e0b984ef1a5a170420c8677042a058c13388d50c0616d446984331ae21f1411683f10d0634dc46c42678cee0a6421681e50092235c69c85b4844f040c1da819883eb0af415b85ba8333040c16682bf03ed041613b86b30dba0664256860309fa0d0c0b4813f09de0624207878308ca12b427f8299021a242c4a3897d12c225d42e0844909ce12441d084f90a021f9c3f787f30bea0dbc3048d710bb2160c2c5892111e634bc18f8935066e34ac0cb81050906122428e866d00720b6416982b903ce321c6688251195d065e09f81530f0e099c12b81f4821b13ec33a83c7067a04340568903120212441d084490baa0ac40cb87fb0ffa089c1ef863507fe0cfc3b4410d867a19d414c85c100c225b427385010fce093c0868249122e34bc49543c78cea23e449f893d04e7170413943438f0605a41a183558532106419e8a3d02c6170403088d68597139c280427389ce0d541fb41998dba09dc3598198800710cc0348003053a2eba0ccc46509de1e0c0c4840f02d20e3c2328783078e16fc27781991216251c4be809b0cee36640f287f112ea1cf469c81c712c1066614c85bf0f061194277867507760b2c3f387f10fde093c39e872f0bea0434124860d044e06644898d2f125634e449341998b06162c0cc422791ee34bc47a4199875e16fc04d8273038e089c0cc892d1232060418f8140878f25ac47f893b03d619d42e084e70d0e1f9c127899f049224546978928871f103c21d8a3d02c623841c783bb1a721fc41e3873d04e510ee0b188d4885f0cdc3198b7a88532f0c0658c18884305a41a1c16311c1086e1e9843909fa19440c4869d04350306197834305f603021fcc5d5132a1f0c67943f78baa108c34543bb8b7e0eea1c7c8d70596235213bc2770f0605ca1c4c42313210cfe082848484ef05a413b86b3130a1b74168c98909de06244a28d35067e1fe43bb840f05a225a419e84ef05321194201897b071e026c03081c712e634e44af433f8e02267c4998d2f123d0b462568d350cf20cf427d860309fa257c4b982990baa0fdc2b483a10eae1fe43fd87fd032e0dd42ab83df123e0fe469784c1097a24cc198863505a21da4232849112f509de19f84030c861b7c3598169038b0a44283896904ee25141c7842d01361d7c49982fd0c660cdc69587590eb61d7439687770f3e17d411283e7071207140fc838112be160c48f8bc906ca1e1a13bc96904ee237a20dc33d171d0cfe19f81030bda0fea19fc4031a0e1acc1fd8603173a1d7c0b4894512be24cc2c382fd067e0cdc6c187e08833058c467437d95e20df410087ed0ca60fc220bca6113b9105656781eb15fa10466bb873f0465102602683c0870f251c4b0890b12fa0e1c6bb42af89de0aba192c1eb064a24ea0a8c94512be25ec4b48151115d05d60ba833d011605a446c4175919e05d44e5440189d207aa1fec1f904850f261e488d0839307245c1437189ce0dc2178c2f1056a07ca0e4c1c9174d0fee0b48d3487e713bc3c3847f0a210fc62738d7e842f255c0ae89de842b05a40b188dc81132ba45788aed15de139c30c84930111084e10b8215042630821f4ccab1802) (ReplayFast.packedGroup 6 0x34e4359846502d20432028c68d003f1b7c359816905a100760b4893280330d1c1854011827e004400f8752802304fc3a980190022007402880b681b3093c3de4087877a021a064c0a713a5031e341858708660e62061c2c5037502ee3fe85f507ed02a656b8acb06b611c456640a793a2276c25f89d6805719dc22484e707e200ac2de87df0fcd00ae33b844909ce18641f8838b0f6a1fc200ac5870565004e00981050d6600ac00a80a70dba1e9417b80c30ebe01741bb85cb09de02ec05481f701fe017409a809b053a21ec08540bb92a624dc4aa894b129e0a9c04d84e9089234e40668329129902a602e83770b96062a053c10500ba004c17b8015018604fc01584ef0d6613fc1bb85cb0dbe06fc232803f03ee04d407f80f105860adc150829d0632029c0598a3102a609441258119024a2e941eb8bd1004e0b3c42d40a780ba0ddc2e58135053a0a8417b81f7058613bc0c48441014e165c135403f92ae255402c8d390175005601585cb020a01741bb801305ee1acc283803f0dba00141e481f7026a0a8414e801501a6094c1b081f480c3105c58a403f805613bc00981050d66062436f840f00c234e43c184650b9601741bb80a9042e356c2e5805d06ee0bdc05d81f7026a0b0c150829d0282160c1ef803e817725244a5894f01360eec39f81c6815306e41b581e280c3103c2e5805d06ee0bdc22080a900c2017409a82a1053a0bdc0fb80bb03c607d40dc40a98b9601741bb812b11f604d41508d3f0b2e0e7c67e403f82ba275a015c02b0dba004c08286b3007d01864ab895511a2253414983f8807f12b427e8603007e0174232878300b20a4c0308d2f053a04842f781251769018602e84650f0601640308b1915aa2bbc58181e1156d018602e829308ca1e0c02c813f09de062420784ad05ee13fc32985c1014e0cd41b4806115e22ae45828069093e0bfc3388a2d0b06065c2418489078e19b416381f680c3170414981d700c22bf455784e7041e1c02053c13f00ba005c25684ef05ee13fc3c38a31090612241e381f7026a02a414e8379113e21fc2ea81e680b3255c4aa8937129a253c33c8272807f1e0c02e84ad09fa180c053803f0f0601741498059066a07bc2e0821700c2356205dc36d05ee07dc09a82c30496096406482170baa356202cc05d05261e0c2778189081e0bdc02c83ad017603a410b83511ab102ee23282ef04f500fe4ab83b5007d029e0dc803f00b30a4c0f785c102ba277c03089d4807f255c49b867902ad00ae00982f709fe1b7c06c875f0c7e00ac22584a3035e0abc16684fd09b6050c312813100b20a74063402b82e6180c36f80d90ebe041402e801305ee1acc0a481ef007e0a5c2bd802b014e0a741b080ba814f0a4c05340bb85420c6c14e40a782ba04940a78bb6807f041402e86df01b21d7c0f785c1002613bc0c68361007e02ec0538125172107be0ae89dc831b0bdc02e81f7056e0bac29b813481b305cc082805d031a180c00982f70d6607fc06c821b04a6096c04382cd1a3e0d9c2078615058a0e040f7825103e6160c11382b392aa25246b88be30f8d086e0828013031a05cc30184ef0d6604fc3d2821b173a0a9c1818ab715562abc2e082930b0e01a433842a7973a25544a48937072a24944a786770b0e18cc1b8425b82e6017412982a704b60c0c00a85c1156d096e4aa8937124a23442e0834b03c5094e0b9805d0292089e181815d137105264aa82930b8205220c6c10500ba0a4c3018aed0866004c35981730dbe2c5456989530b8219dc24f8003002a10e45848b0102ba112427384f90742276c343875f0fce1fb43f78ab50e9218442fa81070d161da42ec82d705a62a54198836509820634518421391be01344b441e7824a2f620ccc987070e25aa0c5c125170d047649b87011249030e25787f4802b0a9c0cc4013802a1e94082805d0026001408e8955002a1d7c55b81070dba2c54319813f09de2c2c0c585cb06ee030a0c5c6b30c06086c577833f16050476082805d0b82005409f84ef023a172c0614129819a0ca2061c14b026a0af416180c3064e039a08ec10500261b7400a805d027e13bc301821b002e04fc0a582bd01fe062c06182a1053a094c094811c81a705744ed401580261b743598105000a034c6ad82bd057e1db402e82930b82052400a86030b96079c09a401580ba170415f801503cf0a8418881e6802b01741498015052e15ec0ae89db13a205b42c38cc88293141c4a983c9072a180c34189490fde10cc2c385c681a700146ad80050316030c193829d0542017427785c101a6084c2e58419029207da109c18b0186094c193805d09de180c113811d1a9e2ac40f3c15d13b60b9c4eb411d82920b0c20c8a2303e5034e02e85c10316030c12d82930a0e254c49b83c90cee180c3288949129a0bd421487c5054e08b41f8894e815303fc07880a90539033e2e0806080270474277877d0025032610983e8818f031c07480c8818f034c06380cf16fd074e57b840913a504d6149801482430d74297411d80261b7c331810500ba13bc09a8783062a0c7c15d82bd023a06e40a581210b620a842094121978e33746278c7b0242074c47341e3978e032c60d4135862a0daa08ec5c11ab5004e0828013023a04d436f41c9868a2552061c0c303c5062e1a180cf01a62e0a09ac4ad027e))) (q (q (ReplayFast.packedGroup 6 0x235c21c83d308be09dc46c4055803e0a6400285750846014c0b188e105aa2372029c16311a500f600480050e8604fc01e847f02aa0efc00f829900522ee40658c12808b25844af895d0116256a01cc1a707c1007e00f89870d9a262200fc6c10d762612004c4ed000a08c400f800902d207bc36480d2803f13b4002823102d2002400f8069003207bc24f805d052617040ae89db039a275200fc0050aea357a004c03900d2007c002874308fe04fc0aa833502a6027c25684a3091a0b8421c840f02d215d4004800d06ca035c14580450d922c0456983a10bb20ffc3c585e11ac60172022cb1516062c2c55b85870892041c31984748013002436486b7162d00e600f80050e8612b40b4857515da1b24577401f800a1d0c23f813f02aa054c01e8169003e0086034805d00520a4c5dc400980122c6200fc0050e8611fc09f8153013e12b425182e1087205a42ba8aed15ce2ba400f8af1001a2aac56483030c6615cc577401f87121f0c57783f700b900662768005036100560028bce80271ad4142400992aa2c54581821d15dd001600a801f001213bc00986b30a0e006436e800512aa0f24404894b027e004469c894d03aa2444154810a803300843d784af002a0024277801309fe00e40298019061a06e41b580f50cb20c8402e85cb091203a41bb8c7b0296306c0758143017e08641018c3d049a32ea00cc441027e01140df801880a7004c004801500421ebc01c807b00ee13bc69c83c30e52005c03883af098e03d41b581b9018501462ac87bd156900fe5858aef1606067457c403982e6008600a801f001213bc00986b31296255c36f84ad12aa0eec3f887ef0e7a17d401081df09d2143c00a801f0012252c27780130d6601746c680510395008600a801f0012072427786b3007e017200ac3d9003e0024359805d00721b74002895300a6128c1668d1f00420be427e861507020ec400a40538012017400f8039000a1b74029814d0d66052201cc053029a002402e801f0dbe12b423284fd002e015426380f5012206e41b5803880ab1acc02c4053803e00240098055000a03d40b9841d00a5015601e88d080a7002402e801f00261acc36f84ad09fa01540298729007901564aa872913b9014669c83cf0b9e01fc4c78056803f0144009801f0206347c0438356803f057400f800900aa1b7432986b300a201741bb80730d0e047c030801280e7139c200406180ba0ddc27787e70fe21fbc39e85f5052606242078cf300c2014c4e98d3901360e741f3406189de0624207824f0ca6004469c80a9024234bc0308233160a1c04557406195f61c0455640558d6600240288013003e1b7c0ae805d023e13bc02a89d7082a34e4008405586ee13bc22484e700c2274c4e380c9013634e4066805480c3139c224811f09de1d7c0088d3900c22bdc5698b01013604a2030c6190d061fc43f6873d0f3e1d445568233155d0146009811f007a007c00486b300ba014436e84ad08ca13f40ae805393be275c4ea85c109ce0b741fb405182ba002402e8013023e00f400f86b313b6170402882cd1a3e008430a8381018e2742028c9db094220ac414816d13ae1a0c27387f10fda1dcc330879f08b20ba43a88407070227444dc898d087a045c039807907a900b608f81d2803f014400f80090dba2c6457c84ef00261acc232805d0b962c2c1bb809b09ca014c58181891a7200b41bd8aee80a70f442ea8234803f0024028811f09de004c3598507162a1b7c03084a10ebe004455b8d39060618cc581805d15f210b444c837705261a3c0e08589152e007c51540518026047c01e800903dd00f62778603002100761098984801305a400e8009000a1b741338d34803f01e4085401d802613bc004800500220ebc05686030f4a34e436e82b10ebe001436e86b3003a05a44c2897b12e624cc4b484e507a20bf46c687711a55007600f83370039007e0b48944803327fc3c48441003202cc6a683688033043c220876f109603b2004c0130dbe00643d78729098e03d4004865906820dac00b8053003e11041d7807b00ee0f0c061401f8dbe00643948009002e131c1b5834101ea024401c4019803e006400986b3084213bc00883af0c0634e40568169128e25ac2088974803f1b7c00c801f0e52058c4fd402984ae0a7200cc68d00a202dc00c8009802613bc25786df1a720c341b5834109fa196407a80ef0642172c243848900a6052c26c814301d200f4014829d016a10341d581a502fe002201ec0eb0d8e01d4150803c81d30b14074403d8102359c01e8c071976087c63540e983d219b200cc05101ea01443d78013003211041e1807100ee01ec1d780170d1a1b7c05b818706820dac061c4af0cb20c842e580ad054212246b080c30cd9006602880f5016e1a34028809100320db400b80398dbe061c30184af09de004c14e865908ca0c8424480531b2e03a426c814307ea080c14b81b501e215843e48039143d03c601e8075082609b400440e989de052a048c6030dbe12bc27780130cb2131c232832109120dac6cb86df0cb2014c07a8017029613640a1809107ea082407482a103a20b92074c0171a5209d413782e51a0502de028868d0e521b7a028c1690d1a014400f86df095a13bc3598465016e13f41aa40b7895a0e3c288405180a213bc009801109561444207868d0dbe) (ReplayFast.packedGroup 6 0x3d424c861902ca271c4dc801d0cee18cc6a0839b0555007e0048499002a00b418684b302ca00762718017003a274200bc9c71aee099400f89d2801300540168009021e1e1c1df802f0ebe0cd404f8017005200140118aa715ba0a3c2498322805313cc16040238046001454d8ac1117622f413f81f905fa010469581eb0eae1cd4029819105ca28d2011c677000a124c30c84e71afe1fb43f9879f06de16644328a8710c60a3c69581f905be01041728aba802f00145688005152607e409f80f5050201040144009802a00b400b80050012058c4e689b503f209fc41b883901ea01041bf804d04820154011404d800a273419c883710721fcc1b780db05ca264a004c00513b22a4c5688139069e19dc47180090e922acc3f3857f07e22c1a00bc005005a005400b8163139a20dc41c80f50056270417e83370c6634ac0e1875913e208b427983b9058235dc15f811113d604ac172838d015e0202015c0f50fa9005e07a8005111222344ec804d15ea005c559802b160e015625483b9071a02bc15f82e50ac100ae319800515a22234444857306020b945134017800a013457a84f5002d008e0b189f0802f00140268af515a219dc01080f50d0218fc089831306c2076404e82f309a6289c15c81a907722c1c24984e7005635fc20787f10fda1dcc3cf835915d6025c21b823f1a01005600a816f0045005601e813f004600b400280170ebe00544a08a8b154e128413f8333047218640bc8adc802b00143af8cf5027e05e433b8015067209fc1ba87570eb21d24116807d0976140200ac00515360054543405395360a1c19c83fc802f008c0028017009705a44a04017807a0d9401180050ebe33d409f8035002e05a440a892f020218cc0e18976804f0b64013404989c626dc20f8d268047008c0228023093200b400c404582d624da011c00515a200b4079813f0ebe2acc1f786330ae6008a020c5c51aee026c130403d800a03ca016c005009500a63c08af4804705e458340218c2a18641dc8b06803f1854042816c80130d2c09c80a30012238a00ec7f1086229c200cc4e3033626da009c123193d003e1a788e2801b07e454340098e8a0422002c00900ba13bc0028391001a003c4238466801f100c1c88643179e0072004c0190026007c2e284ef000a0e44006809b179e0b842fb86ed108e103c246800916122bb4447889315a6254c0e38069070609a414987790efe186c30b87170402196c39983b70766116c06a82250b0a0e8c07280e3011a07ec0074009800a13bc00688470bee2f3c009801f0b8a141c00480a70d920132004c00509de1bb423f80090b960efc3c38029052609f2009c01f0b8a00242e584ef000a0e4400688470026085427786ed08fe0a3c1df878700521b4466740138d9a004a00fc4ef000a0e440068009179e17dc423801f06ee25545858aef162a026c03481c7041609c200fc4ef001a211c0028391003e05a44c2401f800a00241c8800d07f613bc42385f7072200440b480590389007651e82db04ba008c0b4890311f2005447b40198012001400c839102c60f0200cc00509de1bb423f800d108e17dc1c88009179e07ac00c801d15ca252c02e8acb13a62bdc034825d00221e1c1b280950c322ab4546830303f22e9c15f8baa803b13bc376848d08fe211c1c88bcf03d60f1412e8787066a05a44b388ff12521864366828f0471006657c816912d100563198572801b0014117800c8027026c1af400d800a0e440028bcf003200240068af7161200142fb8aed0706254c03484ef02ba276c09f8011008200545e5400d8032001400685f712922ea4004894b097e2552006c01300320032009c005179e006400f80050bee004c58c837d1619004e00284ef0dda11fc2fb801902ba004c4eb8ae900221e1c01083be802700142fb8019003e0024272801d15de02240918012803b017404d801c803f0024002850701ee2b2c01686790e8604fc23f84a302aa07ac19a87a30ff208b41f88af8803b01a41c18b890fca307a00cc01902d2250c4c3800912ce007c4c28907051e171404d8d770fce1fbc127872f065e089449881f9042a34bc48e401982d213bc0048005003e2f3c28980190332262200cc00509de1bb423f8bcf0a26058c00f800900320c940ba8787066a022c0228299009224fa00cc4ef000a2f3c289801f0012141c00e813f02a1002600284ed0cbe002200acb170d6e2c52006c6c90d7a2c62004c4ed000a08c4004800d002a00f44688019129a00142ba89490742254c2c3843312aa1b240968911126e017405282931ae2114c3e185cf017a0f8c0848924807b00540028575001200344a4895305c21d0c09f843908fe05544a68365122204b43648954802b0034004895312ae1af400285751292255433a80c500322532006c4ed000a08c4004803d001a08540028575001200f4006801900a60ec42c38d3502c6003402c88cf00aa005446c405584821fbc2fa8d711199003602c80050aea0b843a1813f001a103c21c847f091a128c0aa83bf00aa0cd41b2809f00ad016636b86d11309015e14c8057125625c44b9832312d9015e14c8057130a25e448e84e70bb208a42e0890680af161c096890f123e2464486863303b501564af895d124e24e4176895a807b0a6400480050aea007c01e805500a6058c27688dd11be)) (q (ReplayFast.packedGroup 6 0xca000c0010ebe00f2000c00500222544000800502b50006002801115a200040028011144e25445888ab3003e119402e8b070b820a3427382a1002a12c40058a9307ba0d240fc80170a021acc0d680131909005e3f387ef0e6a1cbc12180bf0449002e0028465160e1254273805d111a222431b80b915fe002c35982550b26189c11b400b80ce04fc33b82ff020e001434384110fe22bd40058126802b0a84513805d051a2c442e0895115d601b42c5808317662ec414b826c80270e140124011803e11940b5894f091e24dc02e89551a8a0062007c01900b9000e09c800e800300f43af801100061acc0038005161e2c44444888d15660c7c31b8047160e139c00086690cde185431186270026276416d8ad102720d2c00a80a102f62a4a00ac0390d95004e0028011000e2c3c18f80030d66000433482c5058e0b6c444831f0cd2189c446825515262b440fc8951162200c42e08bd3030a004c6234001802200140038b0f00061acc31b888d111216442ca830f05c6019400082db055a0d9c1f280990142188c30982b502ed00060028011000e2c3c00186b30b2a2224446859100ca0b8c2cb831f008e2c44281825515a22a4c09f82db055a2f4c2e081f9000200541ed83971951004600880030d9e2b52008c003000a004436781608023000c6a280030022001401582c7058a189c3118615027e0b6c359831f008e18dc0f882630d9e227412a80d103f201343378171006211fc5e9817d030a0efc3c080e7002e0102026c89d0a06160c2c88597140a0b8c0328aef0bbe16dc58180010456005457c404186ee2e52018c25500ca081414b829d02ed00ae09f82db0d660c7c0238503000a19a433281ab03e2098c2c8859508ee1b3c44e8aef04aa0b8c03280d117a60ab40fc801515f20e5c1bb83831951005627a84630b65004600a80038056001c0028b0f16222544559846515a22c1c24a84e700221854311862704ca1f9c3f887ef0cc21cbc22e845901ca038c018800301e500c63a4873500ba0014443888b036e2a4c1a481f911c60cb409e82a50b820a0c1118553011e1c2c372819306760912001c637000a223444483650142095435780030cba0b8c0d183a88023001407980051622001c5878465160e139c02e8ad10a021fbc39787f10cc21f9c3a485c10c6e0c7c69f8aeb12a21254443888b036e000c5498349050607e4106832d044a088c09e813b0546060401882c901c2117430d808f0e16013c3724003800a2bac02e89510172111457f82930822000c57a84f5002100ae022802b02d62552015c05d00560022017c49b003100ae232816b129e006e2478018800f140c0028643000e00ac020802f05b6013402980550c7e0c4c08980430806284c0fe8a63060a0ce41ba8759045a090453b844b0952006c1dc405580a601343218007005e0b6c020802b000a0b7c021840314b6284c0fe83330c660dd40c88a6303861d5c3ad8a770a861e7c1dc846d1a79014e0268643000e00bc020805302c6008c1b1878880a70c74002840314b603d431982fd14c6070c0b18a77004612a40cf404d8c86001c0178041000a0134482815f0ebe008a026c02f000a010467a8643000e24142018a5b0c66298c0e1815f14ee1e94011402b8c86001c026802b08050136321800700820d940028789062d01060b7802f8c86001c02e402b8012001400a801f005e138c24c8041009a267402982650fda1e7c2cc802b1335014e30a86190772269a026c009003e059c0174041801228f400f402f82c6008e00289a8803f002402e401585b600260038009000a2cf40b78b14800f00540b78009002a00bc1478023000a23144638a9f01ea2b8419c81f902c627dc087813f13fe02543af8029013e2b1417e800706ea1d5c39a87490c22090c1968191054628ec06f82e501f235040588b29164203f459a4007800a2cdc5628a9f15c207e407a88c7118a1acc00f831d01f235040038c8f164207b406e87e305ca0cac64d402f805e05bc00a402f801200540118005005e00fe0b189f6805b0d8c08d81bd02b2063c12f4023802a05bc0048015000a05a44c04015802a04fc0048ad51136225c0028b11005a008c4aa80f5021e27fc3c4802f0ebe00a404f8335152e2adc5858281007e1e0457c403f83f210ac04d87bf0f4e1ea43d987350e921cb432d8243048e0cb4110822501aa06440ca82a50a9a16942028d30806b1b8c0204023801200140b58b10802f018c04f8781007d0056004800519d9002600b8035005e008c004823d0da205bc07a813f000a00543c08b2680830a7464b403580460024002816f0799008e004801715a604fc01180f5005e2a540fc8281006a010402640358012005c011802f152a0a045698789066a03d409f8005161e142401a804d8f022bda00fc01f030500d60fc85c50136089439587310e921cf447184c10289008e0048005161e05ac4a9401d845a26da00bc009000a33aa00ac00515be010420881a1006a2cca004c017002a0024016816f021e00bc09f80f5005200745488acf03f20a04020878103d5007e02d829b0049007607a813f003a1fc424c84e304f210d427b401d8c32138c13286830b8a1e045654017802e05bc004401780120054016801f01ea1264271802302ca005c4dc89d7003a1fb41dc8d410f3e1854393898c8047) (q (ReplayFast.packedGroup 6 0x2ca2004c007000a000c588840300022d0419e805f0cf226040048ac505f636141244009800e0014001800100be2c442018981168200140af89f7001234bc54f40098522001419e85d7133e07e43fe815f0b9a27dc5008246800f00040028003000e002402f8b1314fa0a440058b3f02c627e43c4810f00520cd459c8619092608e45638b1314fa0a4402f89ff0f1234bc01d829f0069002e002872902c627e2004c001000a000c003898302d22c4a003c003001a001c00280010dc2017c005800902c60014568400d8006001c00280010dc2017c0058009001a058c0028b0f00ba00846b985c103ba1a0a006c003000e001400086e100be002c004800d02c60172006c00b0642000c003800500021b8402f800906a6047c07a800d0522348c3c1874b06d6006c62e81ed19790036005800500021b8407d800300be348c0064009800a2764007833d004600244fa808b083627c417e857f1381002607d89f109ce14043f3824f1a460022007c0051399002e003803c80131c044e04007800e043c00180050d6e1ca44ff878900520cd4007800b1a5e02cc004800d166229dc14880ce8017000c0038729021e00a43c48335001e27fc01d813f0015003e0028ad115ba022c56f400b8d6e000c002800f1b0200d40d0808b0025002627386b70cea001400587f9045a0022005c6b70e022b0c3fb8abe801314046bf8a78800f0014001800700962b42003c0050002017c001800b000e00140048d2f062e0014148801112fe0304561401199ea106a004c05d161e00243c78aff01761fda004c951094219d40068ab307de040c1a6851f0e1e18542b38aea800f002c002800100be04fc001800f1b02001c0028905008629e431883070511001e09f800f02f2170419e8005000e00241ba83070799003e002817915260844007400b88ca0014000805f0006001c0058d2f02d200360078ab30fce0d3406c400b80060014000805f08ca001c370800b06d2051c0088d81067a0304653800d14b5004602e8a9317262aca005c003000a000402f8465000e046c3c383bf066a027c005899f0bae1fe43fe822d0b9a003c6c0824703f22912007c05d05962c1a005c0050795001e002890512ee25442e084e710aa1f9c127832f133e24bc697891a8007001c001816f19d1001e0008003000e05bc58c40078006001c0b78ad4800f0014000805f0006001c087872913fe00a404f800f016605bc005400f82de2c2c54b8b15086a137c03540078006001a005cb0b006e2c0a003c16b02de2552001c0070006002c2718d23061a15fc259800f02de2b4c1c981331591003e186848d0d7205bc007400b801605bc022400b82de1ae4002805d136e1f9c12780f3133e34bc0b58910800f000c00080050dc205bc36784e300ba2b5c4db85c10fe21fbc13c85f506e62bc40038b170c72119418a84b1026e2c343378a2d091e160c14680930092181c57d8d7d1609001e3678006800705bc001400789320062001c0010006001c002805f15ae19d400584e3154a01742e088550fce093c11d89c680171ca402240078006000400286e100be002c1b581b9000e01742718011136e170419087e70fe2337c12782790b9613842e487010ad20dcc2d58aaf074e2aaa005c0050002017c001872900ba002c008c9b70fce093c017811c801700bc4ab40038016000c00a400b8006000400283eb037201740038051003a1fe2003c16513bd000e0018001000a0fac271805d15ae2b4c3298aa50b8218d424c88550fce1fc412782790612081c348837309ee2b3454485cf1592103c2054003800200141f5800700ba000c4928ab9136e1e243f38335049e0142001c05d000626dc3f387ed049e1e7c3808b17001628b2001c00309c626dc1b987e7049e1c044ab8d5d15e1002e24c86fe800f0174000800507d600ba001c01d0f510006000800300220014003800b13021ca401f40118002000c0088005002e058c4e640178022001c001800500161ca44a0401394ee07e454d4011800e000c00080110026005c00dc1630da2119400288db004627c44c984b5061a139c4e085010b5e0a5200bc6d10c6e058c18f8465000a20e446d8023106e27c425a8d5d0b82139c4f1850108661fbc2fa8d710b0619b430a812f05ca27aa009c011023e00f2008c677000e000c000800500161194394890512ee170427386d10d0e1f9c3f987350e920dbc009891b0ebe0044497829511dd004e3688005120a0a4440a8817027e0ce40fc8375005a0cb449782cf0486091404f85cf0bb20efc4b7848702320454055840d0996009a008c007063e0014232800b00061ca44bb84e700021b4433b89050b821a1c3f785f5102a04fc31b850301720d944b7842303ca073c4b285cf09ea1abc3c3810b09a6135c23f83c70365002e0b48000801319dc00287570eb21d2411686870976139c4718a9a800f000c0038005001229e2001c16f00030004001811300ba19640044003802200040038005002e2c3c588888915662764190863701ea119402e8ad1160e19dc09c834b0892139c00587e7017a1d24084800306622a4c15180130cb20b2424386230c4e02846b680a515fd005e0088ce9003e0044367846500ba05944e3801b13ad002e33b85c10016140200ac165138d004e25a82c301d204aa008c0010e52007a005c6890d66) (ReplayFast.packedGroup 2 0x14001800715c20014001800700022d0433c805f16220cf4201800900162b14124880106de34ac0b182fd13ee1ca459e400b800a000c0038b110012044c18980f50806000402f88c7118a2d0432c8029061a04ac59e8b370966018c457841b16421fec1828717147609c407c806f0fb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20450 : (runProg 6 (evenMask 217) (s20450,get4 s20450 0) p20450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h78 h90 h94 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1068,(R (R Z5316 u86 86) u93 93),Z1068,Z1068⟩,⟨Z2029,(R Z6968 u70 70),Z2029,Z2029⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z190 u72 72),(R Z4564 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1204 8),(R (R Z5508 u86 86) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u107 Z2233 107),Z7502,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3179⟩,⟨⟨(R u78 Z503 78),(R Z4959 u86 86),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1422,(R Z5771 u96 96),Z1422,Z1422⟩,(R u109 (R u107 Z2419 107) 109),Z3460⟩,⟨⟨Z883,(R Z5049 u126 126),Z883,Z883⟩,⟨Z1731,(R Z6719 u70 70),Z1731,Z1731⟩,Z2626,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4196 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1116 u30 30),(R Z5374 u96 96),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u8 Z2058 8),(R Z7031 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u8 Z306 8),(R Z4588 u96 96),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R (R (R (R Z1253 u72 72) u86 86) u96 96) u120 120),Z5580,(R (R (R (R Z1253 u72 72) u86 86) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u86 86) u96 96) u120 120)⟩,⟨(R u43 Z2252 43),Z7595,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3242⟩,⟨⟨(R u16 Z576 16),Z4978,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1455 90),(R Z5809 u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2496 49),Z3517⟩,⟨⟨Z967,(R Z5213 u86 86),Z967,Z967⟩,⟨(R u43 Z1789 43),Z6800,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2680 u120 120),Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4248 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z5420 u86 86) u93 93),Z1167,Z1167⟩,⟨(R (R Z2098 u72 72) u120 120),Z7190,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,Z3047⟩,⟨⟨(R u8 Z356 8),(R Z4688 u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1349 90),Z5693,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2310 45),Z7669,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3271⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5007 u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1578,(R Z5868 u126 126),Z1578,Z1578⟩,(R u113 Z2521 113),Z3559⟩,⟨⟨Z994,Z5253,Z994,Z994⟩,⟨Z1879,Z6843,Z1879,Z1879⟩,(R u56 Z2749 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,(R (R (R Z5454 u86 86) u93 93) u96 96),Z1188,Z1188⟩,⟨Z2202,Z7415,Z2202,Z2202⟩,Z3095⟩,⟨⟨Z459,Z4936,Z459,Z459⟩,⟨Z1397,(R (R Z5745 u93 93) u126 126),Z1397,Z1397⟩,⟨(R u45 Z2331 45),Z7826,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨⟨(R u16 Z784 16),Z5028,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1616,Z6354,Z1616,Z1616⟩,(R u113 Z2556 113),Z3620⟩,⟨⟨Z1022,Z5277,Z1022,Z1022⟩,⟨Z1961,(R Z6905 u70 70),Z1961,Z1961⟩,Z2828,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4082 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5321 u86 86),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2044,(R Z6975 u70 70),Z2044,Z2044⟩,(R u56 Z2864 56)⟩,⟨⟨(R u1 Z195 1),(R Z4570 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1210 56),(R (R Z5532 u93 93) u96 96),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u107 Z2240 107),Z7526,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u43 Z531 43),(R (R Z4964 u86 86) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1433,(R Z5776 u96 96),Z1433,Z1433⟩,(R u16 Z2455 16),Z3467⟩,⟨⟨(R Z908 u26 26),(R Z5056 u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1755,(R Z6730 u70 70),Z1755,Z1755⟩,(R u56 Z2646 56),Z3686⟩⟩,⟨⟨⟨Z35,(R Z4214 u96 96),Z35,Z35⟩,⟨Z1148,(R Z5379 u96 96),Z1148,Z1148⟩,⟨(R u56 Z2063 56),Z7083,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u90 Z2988 90)⟩,⟨⟨Z340,(R Z4616 u126 126),Z340,Z340⟩,⟨(R Z1276 u26 26),(R Z5662 u93 93),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2272 107),Z7614,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3258⟩,⟨⟨Z599,Z4994,Z599,Z599⟩,⟨Z1480,(R Z5830 u126 126),Z1480,Z1480⟩,(R u113 Z2507 113),Z3525⟩,⟨⟨Z980,(R Z5217 u86 86),Z980,Z980⟩,⟨(R u107 Z1818 107),Z6812,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2694 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4316 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,(R Z5425 u86 86),Z1175,Z1175⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7233,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3065⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4724 u126 126),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1357 90),(R (R Z5708 u93 93) u96 96),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2314 109),Z7680,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z5012 u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1583,Z5982,Z1583,Z1583⟩,(R u49 Z2526 49),Z3589⟩,⟨⟨Z999,(R Z5260 u93 93),Z999,Z999⟩,⟨Z1886,Z6863,Z1886,Z1886⟩,(R (R (R Z2782 u86 86) u120 120) u126 126),Z3829⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4520 u93 93),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1192,(R (R Z5466 u86 86) u96 96),Z1192,Z1192⟩,⟨Z2206,Z7424,Z2206,Z2206⟩,Z3100⟩,⟨⟨(R Z483 u26 26),Z4943,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1404,(R Z5755 u96 96),Z1404,Z1404⟩,(R u45 Z2337 45),Z3319⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5034 u126 126),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R (R Z1620 u93 93) u96 96),Z6418,(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,(R u49 Z2576 49),Z3644⟩,⟨⟨Z1031,Z5286,Z1031,Z1031⟩,⟨Z1967,(R Z6935 u70 70),Z1967,Z1967⟩,(R Z2834 u120 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R Z5326 u86 86),Z1099,Z1099⟩,⟨Z2050,(R Z6980 u70 70),Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z231 65),(R Z4578 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u56 Z1216 56),(R Z5545 u96 96),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2244 43),Z7570,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3232⟩,⟨⟨(R u107 Z547 107),(R Z4969 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1441 90),(R (R Z5781 u96 96) u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R Z2483 u80 80),Z3493⟩,⟨⟨Z941,Z5200,Z941,Z941⟩,⟨Z1772,Z6744,Z1772,Z1772⟩,Z2663,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4226,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1152,Z5391,Z1152,Z1152⟩,⟨(R u8 Z2067 8),Z7111,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u43 Z3005 43)⟩,⟨⟨Z344,Z4652,Z344,Z344⟩,⟨(R Z1306 u93 93),(R Z5666 u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2276 107),Z7644,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3263⟩,⟨⟨Z615,Z4999,Z615,Z615⟩,⟨(R Z1489 u30 30),Z5838,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2512 113),Z3533⟩,⟨⟨Z985,(R Z5224 u93 93),Z985,Z985⟩,⟨Z1858,Z6824,Z1858,Z1858⟩,(R u113 Z2714 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4348 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1179,(R Z5430 u86 86),Z1179,Z1179⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7269,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3074⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4927 u96 96),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1363,(R (R Z5712 u93 93) u96 96),Z1363,Z1363⟩,⟨(R u109 Z2322 109),Z7708,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u56 Z3279 56)⟩,⟨⟨Z750,(R Z5016 u96 96),Z750,Z750⟩,⟨Z1587,Z6008,Z1587,Z1587⟩,(R u49 Z2531 49),Z3606⟩,⟨⟨Z1004,(R Z5268 u96 96),Z1004,Z1004⟩,⟨(R u45 Z1892 45),Z6871,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2791 56),Z3847⟩⟩,⟨⟨⟨Z176,(R Z4544 u93 93),Z176,Z176⟩,⟨Z1196,(R (R (R Z5471 u86 86) u96 96) u126 126),Z1196,Z1196⟩,⟨(R u43 Z2222 43),Z7430,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3104⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4949,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1410,(R Z5760 u96 96),Z1410,Z1410⟩,(R u109 Z2360 109),Z3337⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5039,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1631 16),Z6434,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u49 Z2591 49),Z3656⟩,⟨⟨Z1037,Z5298,Z1037,Z1037⟩,⟨(R Z1991 u70 70),(R Z6942 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R Z2838 u120 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z5358,Z1107,Z1107⟩,⟨Z2054,(R Z6997 u70 70),Z2054,Z2054⟩,Z2958⟩,⟨⟨(R Z244 u70 70),(R (R Z4582 u96 96) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5550 u96 96),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u43 Z2248 43),Z7584,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3237⟩,⟨⟨(R u107 Z556 107),Z4973,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1448,(R (R Z5788 u96 96) u126 126),Z1448,Z1448⟩,(R u49 Z2490 49),Z3500⟩,⟨⟨Z958,(R Z5208 u86 86),Z958,Z958⟩,⟨Z1779,Z6781,Z1779,Z1779⟩,(R Z2675 u120 120),Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1162,Z5409,Z1162,Z1162⟩,⟨Z2077,Z7116,Z2077,Z2077⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z349 u72 72),Z4672,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5671 u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u45 Z2300 45),Z7662,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3267⟩,⟨⟨(R u45 Z634 45),(R Z5003 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1574,Z5856,Z1574,Z1574⟩,(R u113 Z2516 113),Z3543⟩,⟨⟨Z990,(R Z5248 u96 96),Z990,Z990⟩,⟨Z1866,Z6828,Z1866,Z1866⟩,(R u113 Z2725 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4472 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1183,(R Z5447 u86 86),Z1183,Z1183⟩,⟨Z2176,Z7406,Z2176,Z2176⟩,Z3083⟩,⟨⟨(R u1 Z420 1),Z4931,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,(R Z5726 u93 93),Z1369,Z1369⟩,⟨(R u109 Z2326 109),Z7763,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3283⟩,⟨⟨(R Z775 u80 80),Z5022,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1593,Z6182,Z1593,Z1593⟩,(R u113 Z2551 113),Z3615⟩,⟨⟨Z1016,(R Z5272 u96 96),Z1016,Z1016⟩,⟨Z1943,Z6878,Z1943,Z1943⟩,(R u56 Z2797 56),Z3860⟩⟩,⟨⟨⟨Z183,(R Z4556 u96 96),Z183,Z183⟩,⟨Z1200,(R Z5500 u86 86),Z1200,Z1200⟩,⟨(R u107 Z2227 107),Z7449,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u90 Z499 90),(R (R Z4955 u86 86) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1418,(R (R Z5766 u96 96) u126 126),Z1418,Z1418⟩,(R u45 (R u43 Z2393 43) 45),Z3412⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5044,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6454,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2613 113),Z3674⟩,⟨⟨Z1044,Z5306,Z1044,Z1044⟩,⟨Z2017,(R Z6960 u70 70),Z2017,Z2017⟩,(R u56 Z2846 56),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4056,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1089 u86 86) u93 93),(R (R Z5317 u86 86) u96 96),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z2032,(R Z6971 u70 70),Z2032,Z2032⟩,(R u56 Z2855 56)⟩,⟨⟨(R Z192 u72 72),(R Z4566 u96 96),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u56 Z1205 56),(R Z5521 u93 93),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u107 Z2234 107),Z7507,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4960 u86 86),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1423,(R (R Z5772 u96 96) u126 126),Z1423,Z1423⟩,(R u109 (R u107 Z2420 107) 109),Z3462⟩,⟨⟨(R Z904 u26 26),Z5050,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1742,(R Z6721 u70 70),Z1742,Z1742⟩,Z2628,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1117 u30 30),(R Z5375 u96 96),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z7033 u70 70),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u8 Z308 8),Z4600,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1254,(R Z5584 u126 126),Z1254,Z1254⟩,⟨(R u107 Z2269 107),Z7596,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3244⟩,⟨⟨(R u16 Z577 16),(R Z4991 u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1459,Z5823,Z1459,Z1459⟩,(R u49 Z2500 49),Z3519⟩,⟨⟨Z969,(R Z5214 u86 86),Z969,Z969⟩,⟨(R u43 Z1793 43),Z6801,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2681,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1169,(R Z5422 u86 86),Z1169,Z1169⟩,⟨(R (R Z2099 u72 72) u120 120),Z7195,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,Z3052⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4700,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z5699,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u45 Z2311 45),Z7674,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5009 u93 93),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1579,(R Z5872 u126 126),Z1579,Z1579⟩,Z2522,Z3572⟩,⟨⟨Z995,(R Z5256 u126 126),Z995,Z995⟩,⟨Z1882,Z6844,Z1882,Z1882⟩,(R u56 Z2750 56),Z3826⟩⟩,⟨⟨⟨Z141,Z4494,Z141,Z141⟩,⟨Z1189,(R (R Z5459 u86 86) u93 93),Z1189,Z1189⟩,⟨Z2203,Z7419,Z2203,Z2203⟩,Z3096⟩,⟨⟨Z463,(R Z4937 u86 86),Z463,Z463⟩,⟨Z1400,(R Z5746 u93 93),Z1400,Z1400⟩,⟨(R u45 Z2332 45),Z7836,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5030,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1617,Z6402,Z1617,Z1617⟩,(R u113 Z2557 113),Z3632⟩,⟨⟨Z1025,Z5280,Z1025,Z1025⟩,⟨Z1962,(R Z6910 u70 70),Z1962,Z1962⟩,Z2830,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4084 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1094 u93 93),(R Z5322 u86 86),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2047,(R Z6977 u70 70),Z2047,Z2047⟩,(R u56 Z2865 56)⟩,⟨⟨(R u1 Z200 1),(R Z4571 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5537 u93 93),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u107 Z2241 107),Z7527,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u43 Z532 43),(R Z4965 u86 86),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1434 u26 26),(R (R Z5777 u96 96) u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,Z2456,Z3488⟩,⟨⟨(R u90 Z923 90),(R Z5193 u86 86),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1756,Z6736,Z1756,Z1756⟩,(R u56 Z2647 56),Z3688⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4216 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,(R (R Z5380 u96 96) u126 126),Z1149,Z1149⟩,⟨(R u8 Z2064 8),Z7095,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u90 Z2992 90)⟩,⟨⟨Z341,Z4624,Z341,Z341⟩,⟨(R Z1278 u26 26),(R Z5663 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2273 107),Z7627,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3260⟩,⟨⟨(R Z612 u80 80),Z4995,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1481,Z5831,Z1481,Z1481⟩,(R u113 Z2509 113),Z3527⟩,⟨⟨Z981,(R (R Z5220 u86 86) u126 126),Z981,Z981⟩,⟨(R u107 Z1827 107),Z6816,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2708 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4330 u86 86) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1176,(R Z5426 u86 86),Z1176,Z1176⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7234,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3067⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4728,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1360,(R (R Z5709 u93 93) u96 96),Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z7682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3276⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z5013 u96 96),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1584,Z6005,Z1584,Z1584⟩,(R u49 Z2527 49),Z3591⟩,⟨⟨Z1000,(R Z5262 u93 93),Z1000,Z1000⟩,⟨Z1887,Z6868,Z1887,Z1887⟩,(R (R (R Z2784 u86 86) u120 120) u126 126),Z3830⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4528 u93 93),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1193,(R (R Z5467 u86 86) u96 96),Z1193,Z1193⟩,⟨(R u43 Z2213 43),Z7426,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3101⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4944,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1407,(R Z5756 u96 96),Z1407,Z1407⟩,(R u109 Z2356 109),Z3322⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5035,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R (R Z1621 u93 93) u96 96),Z6422,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,(R u49 Z2579 49),Z3652⟩,⟨⟨Z1033,Z5287,Z1033,Z1033⟩,⟨Z1969,(R Z6936 u70 70),Z1969,Z1969⟩,(R Z2835 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,Z5335,Z1101,Z1101⟩,⟨Z2051,(R Z6981 u70 70),Z2051,Z2051⟩,Z2942⟩,⟨⟨(R u65 Z232 65),(R Z4579 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5546 u96 96),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u43 Z2245 43),Z7573,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3234⟩,⟨⟨(R u107 Z548 107),Z4970,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1442 90),(R Z5782 u96 96),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R Z2484 u80 80),Z3495⟩,⟨⟨Z953,Z5203,Z953,Z953⟩,⟨Z1774,Z6758,Z1774,Z1774⟩,Z2668,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4228,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1159,Z5396,Z1159,Z1159⟩,⟨(R u56 (R u8 Z2068 8) 56),Z7113,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,(R u43 Z3009 43)⟩,⟨⟨Z346,Z4656,Z346,Z346⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5667 u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u107 Z2277 107),Z7647,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3264⟩,⟨⟨(R Z616 u80 80),(R Z5000 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1490 u30 30),Z5844,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2513 113),Z3534⟩,⟨⟨Z986,(R Z5225 u96 96),Z986,Z986⟩,⟨Z1859,Z6825,Z1859,Z1859⟩,(R u113 Z2718 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4360 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,(R (R Z5443 u86 86) u93 93),Z1180,Z1180⟩,⟨Z2155,Z7286,Z2155,Z2155⟩,Z3075⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4928,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1364,(R (R Z5714 u93 93) u96 96),Z1364,Z1364⟩,⟨(R u109 Z2323 109),Z7723,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3280⟩,⟨⟨(R Z772 u80 80),(R Z5018 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1588,(R Z6050 u70 70),Z1588,Z1588⟩,(R u49 Z2532 49),Z3608⟩,⟨⟨Z1005,(R Z5269 u96 96),Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z6872,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2794 56),Z3854⟩⟩,⟨⟨⟨Z177,(R (R Z4548 u93 93) u126 126),Z177,Z177⟩,⟨Z1197,(R (R Z5472 u86 86) u96 96),Z1197,Z1197⟩,⟨(R u43 Z2224 43),Z7432,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105⟩,⟨⟨(R u78 Z496 78),Z4951,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1411,(R Z5762 u96 96),Z1411,Z1411⟩,(R u109 (R u78 Z2362 78) 109),Z3347⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5040 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1632,Z6438,Z1632,Z1632⟩,(R u113 Z2602 113),Z3658⟩,⟨⟨Z1039,(R Z5301 u126 126),Z1039,Z1039⟩,⟨(R Z1993 u70 70),(R Z6943 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u56 Z2841 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5360,Z1108,Z1108⟩,⟨(R u56 Z2055 56),(R Z7012 u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2963⟩,⟨⟨(R u8 Z263 8),(R (R Z4583 u96 96) u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u96 96),Z5572,(R (R (R Z1248 u72 72) u86 86) u96 96),(R (R (R Z1248 u72 72) u86 86) u96 96)⟩,⟨(R u43 Z2249 43),Z7590,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3238⟩,⟨⟨(R u107 Z557 107),Z4974,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1449,Z5793,Z1449,Z1449⟩,(R u49 Z2491 49),Z3501⟩,⟨⟨Z959,(R Z5210 u86 86),Z959,Z959⟩,⟨Z1780,Z6787,Z1780,Z1780⟩,(R Z2676 u120 120),Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4242,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R Z5410 u126 126),Z1164,Z1164⟩,⟨Z2080,Z7133,Z2080,Z2080⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z350 u72 72),Z4674,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z5682,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u45 Z2301 45),Z7663,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3268⟩,⟨⟨(R u45 Z637 45),(R Z5004 u93 93),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1575,(R Z5860 u126 126),Z1575,Z1575⟩,(R u113 Z2517 113),Z3553⟩,⟨⟨Z991,Z5249,Z991,Z991⟩,⟨Z1870,Z6833,Z1870,Z1870⟩,(R u113 Z2726 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4474 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,(R Z5449 u86 86),Z1184,Z1184⟩,⟨Z2177,Z7411,Z2177,Z2177⟩,Z3087⟩,⟨⟨(R u1 Z423 1),Z4932,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R Z5731 u93 93),Z1371,Z1371⟩,⟨(R u109 Z2327 109),Z7800,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u56 Z3284 56)⟩,⟨⟨Z776,Z5023,Z776,Z776⟩,⟨Z1594,Z6298,Z1594,Z1594⟩,(R u113 Z2552 113),Z3616⟩,⟨⟨Z1018,(R Z5274 u96 96),Z1018,Z1018⟩,⟨Z1949,(R Z6889 u70 70),Z1949,Z1949⟩,Z2807,Z3861⟩⟩,⟨⟨⟨Z187,(R Z4558 u96 96),Z187,Z187⟩,⟨Z1201,(R (R Z5501 u86 86) u126 126),Z1201,Z1201⟩,⟨(R u107 Z2228 107),Z7464,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z500,(R (R Z4956 u86 86) u96 96),Z500,Z500⟩,⟨Z1419,(R Z5767 u96 96),Z1419,Z1419⟩,(R u45 (R u43 Z2394 43) 45),Z3413⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5045 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6477,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2614 113),Z3675⟩,⟨⟨Z1051,(R Z5312 u126 126),Z1051,Z1051⟩,⟨Z2018,(R Z6961 u70 70),Z2018,Z2018⟩,(R u56 Z2848 56),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4076,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1090 u86 86) u93 93),(R Z5318 u86 86),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z2041,(R Z6972 u70 70),Z2041,Z2041⟩,(R u56 Z2861 56)⟩,⟨⟨(R Z193 u72 72),(R Z4568 u96 96),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1206,(R Z5522 u96 96),Z1206,Z1206⟩,⟨(R u107 Z2238 107),Z7508,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3181 u30 30)⟩,⟨⟨Z512,(R Z4961 u86 86),Z512,Z512⟩,⟨Z1431,(R Z5773 u96 96),Z1431,Z1431⟩,(R u109 (R u107 Z2421 107) 109),Z3463⟩,⟨⟨(R Z905 u26 26),(R Z5054 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1749,(R Z6725 u70 70),Z1749,Z1749⟩,(R u56 Z2634 56),Z3683⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1119 u30 30),(R Z5376 u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u56 Z2061 56),Z7041,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u8 Z309 8),Z4604,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1267,(R (R Z5653 u93 93) u96 96),Z1267,Z1267⟩,⟨(R u107 Z2270 107),Z7608,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3246⟩,⟨⟨(R u16 Z582 16),(R Z4992 u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1464 u96 96),Z5827,(R Z1464 u96 96),(R Z1464 u96 96)⟩,(R u49 Z2505 49),Z3521⟩,⟨⟨Z970,(R Z5215 u86 86),Z970,Z970⟩,⟨Z1807,Z6802,Z1807,Z1807⟩,(R u49 Z2682 49),Z3756⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4276 u96 96),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1170,(R Z5423 u86 86),Z1170,Z1170⟩,⟨(R (R Z2100 u72 72) u120 120),Z7215,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,Z3056⟩,⟨⟨(R u8 Z359 8),(R Z4702 u126 126),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5700 u126 126),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u45 Z2312 45),Z7678,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u109 Z657 109),(R (R Z5010 u93 93) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1581,Z5903,Z1581,Z1581⟩,(R u49 Z2524 49),Z3581⟩,⟨⟨Z996,Z5257,Z996,Z996⟩,⟨Z1884,Z6857,Z1884,Z1884⟩,Z2754,Z3827⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4496,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1190,(R (R Z5464 u86 86) u96 96),Z1190,Z1190⟩,⟨Z2204,Z7420,Z2204,Z2204⟩,Z3098⟩,⟨⟨Z474,Z4940,Z474,Z474⟩,⟨Z1401,(R Z5753 u96 96),Z1401,Z1401⟩,⟨(R u45 Z2334 45),Z7848,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5031,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1618,Z6406,Z1618,Z1618⟩,(R u113 Z2558 113),Z3637⟩,⟨⟨Z1027,Z5282,Z1027,Z1027⟩,⟨Z1964,(R Z6933 u70 70),Z1964,Z1964⟩,Z2831,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1096,(R Z5324 u86 86),Z1096,Z1096⟩,⟨Z2048,(R Z6978 u70 70),Z2048,Z2048⟩,(R u56 Z2866 56)⟩,⟨⟨(R u1 Z206 1),(R Z4572 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1214 56),(R Z5543 u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2242,Z7557,Z2242,Z2242⟩,Z3211⟩,⟨⟨(R u107 Z542 107),Z4967,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1435 u26 26),(R Z5778 u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,Z2478,Z3489⟩,⟨⟨(R Z932 u86 86),(R Z5198 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1768,Z6738,Z1768,Z1768⟩,Z2648,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4218,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1150,(R Z5381 u96 96),Z1150,Z1150⟩,⟨(R u56 (R u8 Z2065 8) 56),Z7107,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,(R Z2993 u126 126)⟩,⟨⟨Z342,Z4640,Z342,Z342⟩,⟨(R Z1279 u26 26),(R Z5664 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2274 107),Z7638,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3261⟩,⟨⟨(R Z613 u80 80),Z4996,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1487 u30 30),Z5836,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2510 113),Z3528⟩,⟨⟨Z983,(R Z5221 u86 86),Z983,Z983⟩,⟨Z1833,Z6819,Z1833,Z1833⟩,(R u113 Z2712 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4332 u86 86) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1177,(R Z5428 u86 86),Z1177,Z1177⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7253,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3068⟩,⟨⟨(R u8 Z366 8),(R Z4922 u86 86),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1361,(R (R Z5710 u93 93) u96 96),Z1361,Z1361⟩,⟨(R u109 Z2316 109),Z7683,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3277⟩,⟨⟨Z724,(R Z5014 u96 96),Z724,Z724⟩,⟨Z1585,Z6006,Z1585,Z1585⟩,(R u49 Z2529 49),Z3595⟩,⟨⟨Z1001,(R Z5263 u93 93),Z1001,Z1001⟩,⟨Z1889,Z6869,Z1889,Z1889⟩,(R (R (R Z2786 u86 86) u120 120) u126 126),Z3831⟩⟩,⟨⟨⟨Z161,(R Z4532 u93 93),Z161,Z161⟩,⟨Z1194,(R (R Z5468 u86 86) u96 96),Z1194,Z1194⟩,⟨(R u43 Z2214 43),Z7427,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3102⟩,⟨⟨(R u78 Z486 78),Z4946,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1408,(R Z5758 u96 96),Z1408,Z1408⟩,(R u109 Z2357 109),Z3325⟩,⟨⟨(R u16 Z796 16),Z5036,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1622 u93 93) u96 96),Z6426,(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,(R u49 Z2588 49),Z3653⟩,⟨⟨Z1034,(R Z5290 u126 126),Z1034,Z1034⟩,⟨Z1981,(R Z6938 u70 70),Z1981,Z1981⟩,(R Z2836 u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z5353 u96 96),Z1102,Z1102⟩,⟨(R u56 Z2052 56),(R Z6988 u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2946⟩,⟨⟨(R u65 Z237 65),(R Z4580 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u56 Z1219 56),(R Z5548 u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2246 43),Z7574,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3235⟩,⟨⟨(R u107 Z551 107),Z4971,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1443 90),(R (R Z5786 u96 96) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R Z2485 u80 80),Z3496⟩,⟨⟨Z954,Z5205,Z954,Z954⟩,⟨Z1775,Z6760,Z1775,Z1775⟩,Z2669,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4232,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5403,Z1160,Z1160⟩,⟨(R u56 (R u8 Z2069 8) 56),Z7114,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z347 u72 72),Z4664,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5669 u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2278 107),Z7648,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3265⟩,⟨⟨(R Z617 u80 80),Z5001,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1572,(R Z5845 u126 126),Z1572,Z1572⟩,(R u113 Z2514 113),Z3536⟩,⟨⟨Z988,Z5230,Z988,Z988⟩,⟨Z1862,Z6826,Z1862,Z1862⟩,(R u113 Z2719 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4364 u86 86) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R (R Z5444 u86 86) u96 96),Z1181,Z1181⟩,⟨Z2169,Z7399,Z2169,Z2169⟩,Z3077⟩,⟨⟨(R u8 Z376 8),Z4929,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1365,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1365,Z1365⟩,⟨(R u109 Z2324 109),Z7759,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u56 Z3281 56)⟩,⟨⟨(R Z773 u80 80),(R (R Z5019 u96 96) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1590,Z6118,Z1590,Z1590⟩,(R u113 Z2549 113),Z3613⟩,⟨⟨Z1007,(R Z5270 u96 96),Z1007,Z1007⟩,⟨(R u109 Z1925 109),Z6873,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2795 56),Z3858⟩⟩,⟨⟨⟨Z181,(R Z4552 u93 93),Z181,Z181⟩,⟨Z1198,(R Z5478 u86 86),Z1198,Z1198⟩,⟨(R u43 Z2225 43),Z7440,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4952 u86 86),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1412,(R Z5763 u96 96),Z1412,Z1412⟩,(R u109 (R u78 Z2364 78) 109),Z3375⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5041,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1647 u30 30),Z6442,(R Z1647 u30 30),(R Z1647 u30 30)⟩,(R u113 Z2604 113),Z3671⟩,⟨⟨Z1040,Z5304,Z1040,Z1040⟩,⟨(R Z1994 u70 70),(R Z6947 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u56 Z2842 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R (R Z5363 u93 93) u96 96),Z1111,Z1111⟩,⟨(R u8 Z2056 8),(R Z7018 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2968 u26 26)⟩,⟨⟨(R Z272 u14 14),(R (R Z4584 u96 96) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R (R (R Z1251 u72 72) u86 86) u96 96) u120 120),Z5578,(R (R (R (R Z1251 u72 72) u86 86) u96 96) u120 120),(R (R (R (R Z1251 u72 72) u86 86) u96 96) u120 120)⟩,⟨(R u43 Z2250 43),Z7592,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3239⟩,⟨⟨(R u107 Z558 107),Z4976,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1453 90),Z5795,(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u49 Z2492 49),Z3503⟩,⟨⟨Z960,(R (R Z5211 u86 86) u93 93),Z960,Z960⟩,⟨Z1781,Z6788,Z1781,Z1781⟩,(R Z2677 u120 120),Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4244,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R Z5415 u126 126),Z1165,Z1165⟩,⟨Z2086,Z7148,Z2086,Z2086⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z351 u72 72),Z4676,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5686,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u45 Z2306 45),Z7666,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u45 Z638 45),(R Z5005 u93 93),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1576,(R Z5866 u126 126),Z1576,Z1576⟩,(R u113 Z2518 113),Z3555⟩,⟨⟨Z992,Z5250,Z992,Z992⟩,⟨Z1876,Z6840,Z1876,Z1876⟩,Z2734,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4476 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1185,(R Z5451 u86 86),Z1185,Z1185⟩,⟨Z2178,Z7412,Z2178,Z2178⟩,Z3089⟩,⟨⟨(R u65 Z437 65),Z4934,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,(R Z5738 u93 93),Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z7808,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3296⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5026,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1597,Z6302,Z1597,Z1597⟩,(R u113 Z2553 113),Z3617⟩,⟨⟨Z1020,(R (R Z5275 u96 96) u126 126),Z1020,Z1020⟩,⟨Z1950,(R Z6891 u70 70),Z1950,Z1950⟩,Z2813,Z3862⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4560 u96 96),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1202,(R Z5502 u86 86),Z1202,Z1202⟩,⟨(R u107 Z2229 107),Z7483,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u90 Z501 90),(R Z4957 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1420,(R Z5768 u96 96),Z1420,Z1420⟩,(R u45 (R u43 Z2395 43) 45),Z3417⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5046,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6478,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2616 113),Z3677⟩,⟨⟨Z1064,(R Z5313 u86 86),Z1064,Z1064⟩,⟨Z2020,(R Z6963 u70 70),Z2020,Z2020⟩,(R u56 Z2851 56),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4080 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1091 u86 86),(R Z5319 u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2043,(R Z6974 u70 70),Z2043,Z2043⟩,(R u56 Z2862 56)⟩,⟨⟨Z194,(R Z4569 u96 96),Z194,Z194⟩,⟨(R u8 Z1209 8),Z5527,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2239 107),Z7518,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3182 u30 30)⟩,⟨⟨(R u43 Z522 43),(R Z4963 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1432,(R Z5774 u96 96),Z1432,Z1432⟩,Z2435,Z3464⟩,⟨⟨(R Z907 u26 26),Z5055,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1754,(R Z6727 u70 70),Z1754,Z1754⟩,(R u56 Z2645 56),Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4212 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1121 u30 30),(R Z5377 u96 96),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u8 Z2062 8),Z7070,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u8 Z310 8),Z4612,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1275 u26 26),(R Z5658 u93 93),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2271 107),Z7611,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3250⟩,⟨⟨Z589,Z4993,Z589,Z589⟩,⟨Z1477,Z5829,Z1477,Z1477⟩,(R u113 Z2506 113),Z3522⟩,⟨⟨Z971,(R Z5216 u86 86),Z971,Z971⟩,⟨(R u107 Z1815 107),Z6808,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2688 49),Z3758⟩⟩,⟨⟨⟨Z88,(R Z4314 u86 86),Z88,Z88⟩,⟨Z1172,(R Z5424 u86 86),Z1172,Z1172⟩,⟨Z2102,Z7223,Z2102,Z2102⟩,Z3063⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4704 u126 126),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5701,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u109 Z2313 109),Z7679,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3274⟩,⟨⟨(R u109 Z659 109),(R Z5011 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,Z5978,Z1582,Z1582⟩,(R u49 Z2525 49),Z3582⟩,⟨⟨Z998,(R (R Z5258 u93 93) u96 96),Z998,Z998⟩,⟨Z1885,Z6859,Z1885,Z1885⟩,(R (R Z2781 u120 120) u126 126),Z3828⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4516 u93 93) u96 96),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1191,(R (R Z5465 u86 86) u96 96),Z1191,Z1191⟩,⟨Z2205,Z7423,Z2205,Z2205⟩,Z3099⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4942 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1403,(R Z5754 u96 96),Z1403,Z1403⟩,(R u45 Z2335 45),Z3318⟩,⟨⟨(R u16 Z787 16),Z5033,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1619 u93 93) u96 96),Z6410,(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,Z2575,Z3639⟩,⟨⟨Z1028,(R Z5283 u126 126),Z1028,Z1028⟩,⟨Z1966,(R Z6934 u70 70),Z1966,Z1966⟩,Z2833,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R (R Z5325 u86 86) u126 126),Z1098,Z1098⟩,⟨Z2049,(R Z6979 u70 70),Z2049,Z2049⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z213 1),(R Z4577 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1215 8),(R Z5544 u96 96),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2243 43),Z7568,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3220⟩,⟨⟨(R u107 Z545 107),(R Z4968 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1437 u26 26),(R Z5780 u96 96),(R Z1437 u26 26),(R Z1437 u26 26)⟩,Z2482,Z3491⟩,⟨⟨Z936,Z5199,Z936,Z936⟩,⟨Z1770,Z6742,Z1770,Z1770⟩,Z2652,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4220,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1151,Z5382,Z1151,Z1151⟩,⟨(R u56 Z2066 56),Z7110,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2999⟩,⟨⟨Z343,(R Z4644 u126 126),Z343,Z343⟩,⟨(R u90 Z1283 90),(R Z5665 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2275 107),Z7639,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3262⟩,⟨⟨(R Z614 u80 80),Z4997,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1488 u30 30),(R Z5837 u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2511 113),Z3531⟩,⟨⟨Z984,Z5223,Z984,Z984⟩,⟨Z1837,Z6823,Z1837,Z1837⟩,(R u113 Z2713 113),Z3762⟩⟩,⟨⟨⟨Z113,(R Z4340 u86 86),Z113,Z113⟩,⟨Z1178,(R (R Z5429 u86 86) u126 126),Z1178,Z1178⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7268,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3073⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4926 u93 93),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1362,(R (R Z5711 u93 93) u96 96),Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z7684,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u16 Z732 16),(R Z5015 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,Z6007,Z1586,Z1586⟩,(R u49 Z2530 49),Z3596⟩,⟨⟨Z1002,(R Z5267 u93 93),Z1002,Z1002⟩,⟨Z1890,Z6870,Z1890,Z1890⟩,Z2787,Z3842⟩⟩,⟨⟨⟨Z175,(R Z4536 u93 93),Z175,Z175⟩,⟨Z1195,(R (R Z5470 u86 86) u96 96),Z1195,Z1195⟩,⟨(R u43 Z2216 43),Z7429,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3103⟩,⟨⟨(R u90 Z488 90),Z4947,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1409,(R (R Z5759 u96 96) u126 126),Z1409,Z1409⟩,(R u109 (R u78 Z2359 78) 109),Z3328⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5037,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1630,Z6430,Z1630,Z1630⟩,(R u49 Z2590 49),Z3654⟩,⟨⟨Z1036,Z5291,Z1036,Z1036⟩,⟨Z1990,(R Z6939 u70 70),Z1990,Z1990⟩,(R Z2837 u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5357,Z1105,Z1105⟩,⟨(R u8 Z2053 8),(R Z6993 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2952⟩,⟨⟨(R u65 Z239 65),(R (R Z4581 u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z5549 u96 96) u126 126),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u43 Z2247 43),Z7577,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3236⟩,⟨⟨(R u107 Z554 107),Z4972,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1447,(R Z5787 u96 96),Z1447,Z1447⟩,(R Z2486 u80 80),Z3498⟩,⟨⟨Z957,(R Z5206 u126 126),Z957,Z957⟩,⟨Z1778,Z6779,Z1778,Z1778⟩,Z2674,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4234,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,Z5405,Z1161,Z1161⟩,⟨Z2076,Z7115,Z2076,Z2076⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z348 u72 72),(R Z4668 u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z5670 u96 96) u126 126),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u45 Z2299 45),Z7651,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u56 Z3266 56)⟩,⟨⟨Z618,(R (R Z5002 u93 93) u96 96),Z618,Z618⟩,⟨Z1573,(R Z5855 u126 126),Z1573,Z1573⟩,(R u113 Z2515 113),Z3540⟩,⟨⟨Z989,(R Z5247 u93 93),Z989,Z989⟩,⟨Z1863,Z6827,Z1863,Z1863⟩,(R u113 Z2720 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4384 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,(R Z5446 u86 86),Z1182,Z1182⟩,⟨Z2175,Z7401,Z2175,Z2175⟩,Z3078⟩,⟨⟨(R u1 Z414 1),Z4930,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1367,(R (R Z5716 u93 93) u96 96),Z1367,Z1367⟩,⟨(R u109 Z2325 109),Z7762,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u56 Z3282 56)⟩,⟨⟨(R Z774 u80 80),(R Z5020 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1591,Z6122,Z1591,Z1591⟩,(R u113 Z2550 113),Z3614⟩,⟨⟨Z1008,(R Z5271 u96 96),Z1008,Z1008⟩,⟨(R u109 Z1931 109),Z6876,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2796 56),Z3859⟩⟩,⟨⟨⟨Z182,(R Z4554 u96 96),Z182,Z182⟩,⟨Z1199,(R Z5494 u86 86),Z1199,Z1199⟩,⟨(R u107 Z2226 107),Z7448,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 Z498 78),(R Z4954 u86 86),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,(R Z5765 u96 96),Z1413,Z1413⟩,(R u45 (R u43 Z2383 43) 45),Z3399⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5042,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6446,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2605 113),Z3672⟩,⟨⟨Z1041,(R Z5305 u126 126),Z1041,Z1041⟩,⟨Z1996,(R Z6959 u70 70),Z1996,Z1996⟩,(R u56 Z2844 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4194 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z5373 u96 96),Z1114,Z1114⟩,⟨(R u56 Z2057 56),(R Z7021 u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R Z2970 u26 26)⟩,⟨⟨Z300,(R Z4586 u96 96),Z300,Z300⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R Z5579 u126 126),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u43 Z2251 43),Z7593,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3241⟩,⟨⟨Z565,(R Z4977 u126 126),Z565,Z565⟩,⟨(R u90 Z1454 90),Z5802,(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u49 Z2495 49),Z3506⟩,⟨⟨Z962,(R (R Z5212 u86 86) u96 96),Z962,Z962⟩,⟨Z1782,Z6794,Z1782,Z1782⟩,(R Z2679 u120 120),Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4246 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1166,(R Z5419 u86 86),Z1166,Z1166⟩,⟨(R Z2096 u120 120),Z7165,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4684,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5688,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u45 Z2309 45),Z7668,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3270⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5006 u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1577,Z5867,Z1577,Z1577⟩,(R u113 Z2520 113),Z3557⟩,⟨⟨Z993,Z5252,Z993,Z993⟩,⟨Z1877,Z6842,Z1877,Z1877⟩,(R u56 Z2748 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4480,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R Z5453 u86 86),Z1186,Z1186⟩,⟨Z2201,Z7413,Z2201,Z2201⟩,Z3093⟩,⟨⟨Z455,(R Z4935 u126 126),Z455,Z455⟩,⟨Z1385,(R Z5744 u93 93),Z1385,Z1385⟩,⟨(R u45 Z2330 45),Z7814,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨(R u16 Z783 16),(R Z5027 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1615,Z6350,Z1615,Z1615⟩,(R u113 Z2554 113),Z3619⟩,⟨⟨Z1021,(R Z5276 u96 96),Z1021,Z1021⟩,⟨Z1960,(R Z6902 u70 70),Z1960,Z1960⟩,Z2827,Z3863⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4562 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1203,(R (R Z5506 u86 86) u126 126),Z1203,Z1203⟩,⟨(R u107 Z2230 107),Z7489,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4958 u86 86),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1421,(R Z5769 u96 96),Z1421,Z1421⟩,(R u109 (R u107 Z2409 107) 109),Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5048,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6713 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2617 113),Z3679⟩,⟨⟨Z1065,(R Z5315 u86 86),Z1065,Z1065⟩,⟨Z2021,(R Z6967 u70 70),Z2021,Z2021⟩,(R u56 Z2852 56),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20450 ok20450)
