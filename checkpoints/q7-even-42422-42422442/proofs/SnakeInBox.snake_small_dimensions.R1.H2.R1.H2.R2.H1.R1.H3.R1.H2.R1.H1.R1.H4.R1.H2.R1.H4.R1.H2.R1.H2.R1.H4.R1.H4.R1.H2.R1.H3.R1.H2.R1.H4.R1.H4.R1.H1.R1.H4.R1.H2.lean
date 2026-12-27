import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s29364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 1351813) (lf 9372080975723843518480) (lf 1351813) (lf 1351813)) (node (lf 57729796874309) (lf 122608701145156) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 90163980402724) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819161231) (lf 9371846796239801221150) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 116011630624816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648378493627318350) (lf 882806686598266936) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 14026940559) (lf 878301994438541356) (lf 14026940559) (lf 14026940559)) (node (lf 4362543159) (lf 7379562422871689527354) (lf 4362543159) (lf 4362543159)) (node (lf 1728711) (lf 7674611221371986198536) (lf 1728711) (lf 1728711)) (lf 8523849851)) (node (node (lf 7969822190145161560200) (lf 954875284275494988) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 9298167932724164952142) (lf 12819325087) (lf 12819325087)) (node (lf 1810645) (lf 828743699323617300) (lf 1810645) (lf 1810645)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 7527109335172172431384) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 1004410480049553444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 8707908128071660404772) (lf 7047274569) (lf 7047274569))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 7084387488397454164012) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085573321) (lf 1062972119954849848) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040960209) (lf 1062963868517138492) (lf 16040960209) (lf 16040960209))) (node (node (lf 46730922074117) (lf 1008913530458210348) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638710399003) (lf 9298113878533520130106) (lf 34638710399003) (lf 34638710399003)) (node (lf 794713) (lf 7674728314962298044424) (lf 794713) (lf 794713)) (lf 8389566525)) (node (node (lf 1319067) (lf 1144037463741677664) (lf 1319067) (lf 1319067)) (node (lf 4362575929) (lf 116007604027400) (lf 4362575929) (lf 4362575929)) (node (lf 123709622460577) (lf 828755800662409258) (lf 123709622460577) (lf 123709622460577)) (lf 3326229))) (node (node (node (lf 1351813) (lf 3539285) (lf 1351813) (lf 1351813)) (node (lf 10994520700901422022666) (lf 9298077831044803428376) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344827939109294114947140) (lf 1071979318001647654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 936842186350526506) (lf 16846266603) (lf 16846266603))) (node (node (lf 43431850270731) (lf 954852740864573456) (lf 43431850270731) (lf 43431850270731)) (node (lf 12013838485) (lf 9298077842039919706156) (lf 12013838485) (lf 12013838485)) (node (lf 679955) (lf 1044957721847988286) (lf 679955) (lf 679955)) (lf 9224480056519836713138)) (node (node (lf 1745045) (lf 1008913531397734458) (lf 1745045) (lf 1745045)) (node (lf 68723570860077) (lf 8265069192104676802624) (lf 68723570860077) (lf 68723570860077)) (node (lf 680011) (lf 765690006005432334) (lf 680011) (lf 680011)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843072142) (lf 9297933711458680799248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 122605076348942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1062947379332612146) (lf 1876163) (lf 1876163)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 6863008537417445982238) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 1062965521945559082) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 855785088431358000) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671480967) (lf 1144003925751349272) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930791) (lf 7379562420672666271798) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 87970057420808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986798647)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 9371900862525073948744) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 747678905225494548) (lf 2056395) (lf 2056395)) (lf 1024065)) (node (node (lf 123708011454617) (lf 9298023783451228373008) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172895966150788) (lf 1004417076045676564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 936856485370658884) (lf 7047258181) (lf 7047258181)) (lf 3309873)))) (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 56628540137479) (lf 7527046284777389129752) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729796874249) (lf 130856850292846) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1062939679261065252) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490069641) (lf 3277173) (lf 13490069641) (lf 13490069641)) (node (lf 104465014505614) (lf 9298086841542593069086) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750412365) (lf 127557509644336) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 7674728341350577111096) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 864785690951942188) (lf 14026940553) (lf 14026940553)) (node (lf 12953526455) (lf 8265006138411358617658) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 801715504489578504) (lf 2023647) (lf 2023647)) (lf 16980599027)) (node (node (lf 3959644179) (lf 1144026466477916236) (lf 3959644179) (lf 3959644179)) (node (lf 17114325175) (lf 9371954912317672259668) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1062930883168141332) (lf 1826911) (lf 1826911)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 9371783742546483036184) (lf 12416508041) (lf 12416508041)) (node (lf 8560262142083443769480) (lf 1062972118612672548) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908967) (lf 91263492030502) (lf 1908967) (lf 1908967))) (node (node (lf 1187979) (lf 3539327) (lf 1187979) (lf 1187979)) (node (lf 11289920813158002606098) (lf 9371783753541599313964) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14027448465) (lf 116012436029500) (lf 14027448465) (lf 14027448465)) (node (lf 130857723298000) (lf 1099005860212703292) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1243039678253408260) (lf 878307492667850806) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 67624059232299) (lf 7527172407557188288576) (lf 67624059232299) (lf 67624059232299)) (node (lf 729113) (lf 9002947931467330224136) (lf 729113) (lf 729113)) (lf 139105067245805)) (node (node (lf 1810581) (lf 8264825971336519286800) (lf 1810581) (lf 1810581)) (node (lf 106115691389089) (lf 950373879711924232) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714698912) (lf 1098971778305130538) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473689))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 8265096191712208519192) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285601153092) (lf 950360687853895722) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943819) (lf 828755793951522858) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593097067841052682) (lf 1134996725959720976) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443187365) (lf 9371873825534146887724) (lf 16443187365) (lf 16443187365)) (node (lf 1728659) (lf 1099000917779185732) (lf 1728659) (lf 1728659)) (lf 139104664576213)) (node (node (lf 3691241495) (lf 1144021520219095098) (lf 3691241495) (lf 3691241495)) (node (lf 1423205656265465914) (lf 9298113881832055013440) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827037) (lf 882783596854083598) (lf 1827037) (lf 1827037)) (lf 1148555360443678942)) (node (node (lf 12953329823) (lf 8264961079325340647440) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 1004410478573158414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 936849888300892216) (lf 1892547) (lf 1892547)) (lf 3211559))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 13745036271623) (lf 13745036271623)) (node (lf 59927477723173) (lf 9371765731446508404766) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028197556239) (lf 1098994318964588586) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484325) (lf 107756703416368) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600770206283894702214) (lf 819741998096760862) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407757334) (lf 9298023804341949300790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778329) (lf 1062937482117349384) (lf 778329) (lf 778329)) (lf 16577781943)) (node (node (lf 10330573011789929414664) (lf 1144021520621748288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11732696719620923932702) (lf 7822347340931912024140) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 6510321749) (lf 6789167512429386874900) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 352291) (lf 9371846788543219826704) (lf 352291) (lf 352291)) (node (lf 6912794631) (lf 122606553661476) (lf 6912794631) (lf 6912794631)) (node (lf 7315693605) (lf 1062977066146562152) (lf 7315693605) (lf 7315693605)) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 9297933715856727310360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 1004396186398179364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 882795691481989156) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3408249) (lf 2885804043) (lf 2885804043)) (node (lf 130854635749518) (lf 9298167906335885885470) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750412305) (lf 134154579509296) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958119) (lf 1062953972912341052) (lf 1958119) (lf 1958119))) (node (node (lf 3422724115) (lf 918841537910636588) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 9298059835337991585850) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 855758700152324104) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 1269899) (lf 1135020368882270286) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 1004380791356112904) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 90170691387428) (lf 778271) (lf 778271)) (lf 3440913))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 15637880997) (lf 7822284261949826400280) (lf 15637880997) (lf 15637880997)) (node (lf 7181295691) (lf 116009617195046) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 936839987327369254) (lf 15638241481) (lf 15638241481))) (node (node (lf 1417361) (lf 878296495001272336) (lf 1417361) (lf 1417361)) (node (lf 12550824083) (lf 7822284272944942678060) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 129749620514876) (lf 123709085556881) (lf 123709085556881)) (node (lf 1990771) (lf 8781713133058793504830) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 1135014320695902262) (lf 14295408787) (lf 14295408787)) (node (lf 138001528610987) (lf 9298059838636526469184) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 828750301896310798) (lf 15101272265) (lf 15101272265)) (lf 139105000128732)) (node (node (lf 10551960982613777399830) (lf 6862900443329807499280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953567392) (lf 1062965519663857672) (lf 12953567392) (lf 12953567392)) (node (lf 942181) (lf 104464342564912) (lf 942181) (lf 942181)) (lf 3408159))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 9371954879332323426328) (lf 15771984011) (lf 15771984011)) (node (lf 15906480331) (lf 950363986388828202) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 936842186350624810) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 878296495538143256) (lf 9731956871) (lf 9731956871)) (node (lf 134152768077988) (lf 9298167914032467279916) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762974726248130400632900) (lf 1099008066416705644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549861)) (node (node (lf 10268893319) (lf 900827140743299136) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 9372081002112122585152) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 1071934784022216718) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 8264979093723850162192) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 122606285127700) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 104464342564924) (lf 1925283) (lf 1925283)) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906218149) (lf 7379562407478526738462) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465358) (lf 101160640249904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 130849266171952) (lf 16980484269) (lf 16980484269))) (node (node (lf 44533509398543) (lf 900809546275553310) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015642841255) (lf 9298077847537477845046) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 738665109706276872) (lf 581655) (lf 581655)) (lf 974953)) (node (node (lf 10330573028832560971784) (lf 954873085252239432) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117051) (lf 8265096220299510841420) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389369941) (lf 8707628896098669903892) (lf 8389369941) (lf 8389369941)) (lf 3260675)) (node (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 14161281072) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 765702099828031524) (lf 15906709733) (lf 15906709733)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 9297978751853001097240) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 1004403882979688484) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1071946878650122276) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 167129056116752) (lf 7822239236948668891180) (lf 167129056116752) (lf 167129056116752)) (node (lf 53331750363153) (lf 1071979318806954034) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 1062957271447273532) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013756563) (lf 954870334929666092) (lf 12013756563) (lf 12013756563)) (node (lf 12953526425) (lf 9371864826031473524794) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 1062924286098374664) (lf 5973385289) (lf 5973385289)) (lf 9372081034555501134010)) (node (node (lf 12550660251) (lf 1135023667417153620) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 950352988990685192) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 91270203015206) (lf 1826975) (lf 1826975)) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 127555698213028) (lf 7822320290746845429784) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772278987) (lf 122606687060006) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 8707718977986822127654) (lf 7315742763) (lf 7315742763))) (node (node (lf 1679533) (lf 900827137522073616) (lf 1679533) (lf 1679533)) (node (lf 8929061901273685835922) (lf 7822320301741961707564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027399313) (lf 130856849883196) (lf 14027399313) (lf 14027399313)) (lf 16846332147)) (node (node (lf 10268876933) (lf 900822190994817082) (lf 10268876933) (lf 10268876933)) (node (lf 1126002723126591642) (lf 8265060184905422045248) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778333) (lf 1062937482520002574) (lf 778333) (lf 778333)) (lf 2089087)) (node (node (lf 105014166282383) (lf 9371657637358869921808) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 122606285078542) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 129753110380592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350187) (lf 7822194193255813709854) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832738501) (lf 950373881993625642) (lf 14832738501) (lf 14832738501)) (node (lf 13429788191944845590604) (lf 1098971775351881770) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892722831) (lf 927848735823216664) (lf 13892722831) (lf 13892722831)) (node (lf 134152767963284) (lf 7600896327959819272246) (lf 134152767963284) (lf 134152767963284)) (node (lf 134704738771141) (lf 666607514862911496) (lf 134704738771141) (lf 134704738771141)) (lf 2023543)) (node (node (lf 10671546503) (lf 927848738507571264) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956087) (lf 8265069196502723313736) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 936836693356052500) (lf 1826971) (lf 1826971)) (lf 1040481)) (node (node (lf 12953329809) (lf 7527136352371890192400) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167502018) (lf 122605479002132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 129753110380604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309867))) (node (node (node (lf 9740205143287027277828) (lf 3342701) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040419495) (lf 8265006123018195828766) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 14160461872) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 1062977062656868400) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076626847213796245654) (lf 9298113876334496874550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 7674593206973476683784) (lf 1827033) (lf 1827033)) (lf 7852597305)) (node (node (lf 7969714099905612644488) (lf 1135017070347386952) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114341567) (lf 9371954907919625748556) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 1044916484390125588) (lf 16980386013) (lf 16980386013)) (lf 3326211)) (node (node (lf 10773348923200854310916) (lf 9298113855443775946768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 14161281084) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 7674611236765148987428) (lf 16443613413) (lf 16443613413)) (lf 3227961))))) (node (node (node (node (node (lf 90117) (lf 3211583) (lf 90117) (lf 90117)) (node (lf 1876133) (lf 7084261376612771282968) (lf 1876133) (lf 1876133)) (node (lf 44535120437257) (lf 122609506451536) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 855774093315014692) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3342703) (lf 13490004103) (lf 13490004103)) (node (lf 16040583335) (lf 7822338308443889827870) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092016033906830) (lf 122608700391472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740300103758) (lf 936849882932019256) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 88520417992841) (lf 878304193461829676) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825655833) (lf 7527136375461634375738) (lf 3825655833) (lf 3825655833)) (node (lf 2023635) (lf 74770817613832) (lf 2023635) (lf 2023635)) (lf 8389615675)) (node (node (lf 1269787) (lf 1008918479804039244) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 9371954909019137376334) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 7674674278363839266836) (lf 16980353229) (lf 16980353229)) (lf 3227913))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 7822257240352062128152) (lf 12416508069) (lf 12416508069)) (node (lf 7969930299079227113608) (lf 1004417077119418404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258185) (lf 8781713118765142343716) (lf 7047258185) (lf 7047258185))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 7822257251347178405932) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448521) (lf 122608297689148) (lf 14027448521) (lf 14027448521)) (node (lf 16040927441) (lf 1071971067906097212) (lf 16040927441) (lf 16040927441))) (node (node (lf 1243006692703223812) (lf 1144008874291871788) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67624193466427) (lf 9298167921729048674362) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510288921) (lf 8560226073697495678984) (lf 6510288921) (lf 6510288921)) (lf 8389500989)) (node (node (lf 1269909) (lf 1144052854756982908) (lf 1269909) (lf 1269909)) (node (lf 4362575921) (lf 122604673794056) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764496) (lf 93469226270762) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375385))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (node (lf 10994736881380184383522) (lf 9371864807339775852568) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249052440094493458500) (lf 116009885630506) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 1044928579018031146) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 954870333050617872) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443138213) (lf 9371864818334892130348) (lf 16443138213) (lf 16443138213)) (node (lf 1745107) (lf 1062972120357503038) (lf 1745107) (lf 1745107)) (lf 2007157)) (node (node (lf 1237015) (lf 1135009371618508858) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 9298086860234290741312) (lf 68723839311917) (lf 68723839311917)) (node (lf 679963) (lf 828740400520232974) (lf 679963) (lf 679963)) (lf 140204578889919)) (node (node (lf 8191210140077751713934) (lf 9371720687753653223440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042086981) (lf 1004403881503293454) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 101165807665208) (lf 1876131) (lf 1876131)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350181) (lf 7084369466302363254814) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523139655) (lf 1062972119015325738) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726093) (lf 1062950674377408560) (lf 15906726093) (lf 15906726093))) (node (node (lf 113810124955783) (lf 1144021517937393688) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638307680295) (lf 7527136373262611120182) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 87970057519112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783987)) (node (node (lf 13745439023113) (lf 1135012670153392192) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672799) (lf 9298167929425630068808) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 747678906030800916) (lf 1663131) (lf 1663131)) (lf 8389402689)) (node (node (lf 8265006124671624741008) (lf 9371810759746200797200) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 1044957719029415956) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1062957274937262148) (lf 7047258149) (lf 7047258149)) (lf 3326257)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 1324087979878400006) (lf 7600833261072361553944) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99135754527527676485877828) (lf 134155385176180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 1098968476816900132) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490135177) (lf 3309941) (lf 13490135177) (lf 13490135177)) (node (lf 130854635782310) (lf 9371873817837565493278) (lf 130854635782310) (lf 130854635782310)) (node (lf 44535523155985) (lf 129756532932656) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958123) (lf 9002947957855609290808) (lf 1958123) (lf 1958123))) (node (node (lf 14027071633) (lf 878307491996762156) (lf 14027071633) (lf 14027071633)) (node (lf 1515703) (lf 9298023806540972556346) (lf 1515703) (lf 1515703)) (node (lf 1826967) (lf 7674647250169005228040) (lf 1826967) (lf 1826967)) (lf 16980599019)) (node (node (lf 3959644171) (lf 1144026468625399884) (lf 3959644171) (lf 3959644171)) (node (lf 140200551833759) (lf 9372081013107238862932) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 9002947938064399990804) (lf 794719) (lf 794719)) (lf 3162383))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 7379562404179991855128) (lf 15637880999) (lf 15637880999)) (node (lf 8560262142083443753096) (lf 1071979317867429924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 828753594928267302) (lf 15638257865) (lf 15638257865))) (node (node (lf 1417355) (lf 734170311808974864) (lf 1417355) (lf 1417355)) (node (lf 11289920815357025861650) (lf 7379562415175108132908) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 122609505796156) (lf 123709085556937) (lf 123709085556937)) (node (lf 15973843152) (lf 1071986461069115452) (lf 15973843152) (lf 15973843152))) (node (node (lf 10268876947) (lf 927848737836482614) (lf 10268876947) (lf 10268876947)) (node (lf 34638576115755) (lf 7600959383852160712768) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 8781713103371979554824) (lf 15101272277) (lf 15101272277)) (lf 139104664527069)) (node (node (lf 120957017735316) (lf 9297843639466133225488) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115624272032) (lf 936823495659749384) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976446263456) (lf 97867272699952) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 9298113859841822457880) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802504260) (lf 1004403883382341674) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943787) (lf 8707691958588081111082) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593097067841052678) (lf 1135014318145765392) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16443187349) (lf 8265096202707324796972) (lf 16443187349) (lf 16443187349)) (node (lf 1744981) (lf 1062977070374420584) (lf 1744981) (lf 1744981)) (lf 16980549875)) (node (node (lf 3691175943) (lf 900825483422728227) (lf 3691175943) (lf 3691175943)) (node (lf 1423205656064114732) (lf 9371900858127027437632) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1810643) (lf 936826793187835918) (lf 1810643) (lf 1810643)) (lf 1148555360443547838)) (node (node (lf 15100813471) (lf 9297978747454954586128) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115943859833552900) (lf 1004417075643023374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1044936279357980728) (lf 1892515) (lf 1892515)) (lf 3227943))) (node (node (node (lf 40133315338247) (lf 3309929) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234469) (lf 7084387480700872769566) (lf 11611234469) (lf 11611234469)) (node (lf 61028197523471) (lf 1099000916034355242) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676941) (lf 114354578489392) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 878304192522305566) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 9371810780636921724982) (lf 105015777091763) (lf 105015777091763)) (node (lf 729111) (lf 1098966279136378888) (lf 729111) (lf 729111)) (lf 1144050111280365750)) (node (node (lf 10330573028832560988180) (lf 918844288233209928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691405495) (lf 8265069198701746569292) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 765693304540315668) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 417827) (lf 8265060158517142978576) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 122606687879206) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 1099005863165591656) (lf 7852564549) (lf 7852564549)) (lf 3277107)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 1499303) (lf 9371720692151699734552) (lf 1499303) (lf 1499303)) (node (lf 114912455614601) (lf 116009482977316) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 936838887815741476) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885902347) (lf 3424633) (lf 2885902347) (lf 2885902347)) (node (lf 35737416605713) (lf 9371954882630858309662) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 134155384815664) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 1071961172301299772) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 927836092177694764) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 9371846811632964010042) (lf 1581241) (lf 1581241)) (node (lf 9076798002143725928598) (lf 882780298319200264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 1532059) (lf 1144027565989544014) (lf 1532059) (lf 1532059)) (node (lf 35738356260921) (lf 1004384089891045384) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843423) (lf 936838893184614436) (lf 1843423) (lf 1843423)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 8265006119719660945432) (lf 15637717129) (lf 15637717129)) (node (lf 5302214667) (lf 122606686961702) (lf 5302214667) (lf 5302214667)) (node (lf 1908937) (lf 1044926379994873894) (lf 1908937) (lf 1908937))) (node (node (lf 1679505) (lf 878304191582781456) (lf 1679505) (lf 1679505)) (node (lf 16308986035) (lf 8265006130714777223212) (lf 16308986035) (lf 16308986035)) (node (lf 14027432081) (lf 129756532932668) (lf 14027432081) (lf 14027432081)) (lf 7852679219)) (node (node (lf 10268876933) (lf 1144021519950659638) (lf 10268876933) (lf 10268876933)) (node (lf 138001260109995) (lf 9371846814931498893376) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 87970460172302) (lf 15101272217) (lf 15101272217)) (lf 139105000063196)) (node (node (lf 10551960982613777399822) (lf 7084261372214724771856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624272032) (lf 1062972116733624328) (lf 106115624272032) (lf 106115624272032)) (node (lf 876647) (lf 107762877497392) (lf 876647) (lf 876647)) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 8633913990596238000266) (lf 9372080980121890029592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432133) (lf 1004407181917274154) (lf 14027432133) (lf 14027432133)) (node (lf 1941613) (lf 1044928579018129450) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 878304192119652376) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152768077972) (lf 9371954890327439704108) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762089264516544363790356) (lf 639585917903945736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549845)) (node (node (lf 12282175639) (lf 918839888039215168) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 7822338331533634011208) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827027) (lf 765699907515662356) (lf 1827027) (lf 1827027)) (lf 1040509)) (node (node (lf 10805780625) (lf 9297996761853464100880) (lf 10805780625) (lf 10805780625)) (node (lf 117111478853765) (lf 950352989795991572) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 107762877497404) (lf 1990851) (lf 1990851)) (lf 3162411))) (node (node (node (lf 9740205138888510980100) (lf 3244397) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129753983303844) (lf 7527136360068471586846) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644900102929432590) (lf 116010825220144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 134148203708464) (lf 15906480301) (lf 15906480301))) (node (node (lf 44533509398537) (lf 900827138461597726) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642841239) (lf 9371864823832450269238) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 7674584199774221926408) (lf 974871) (lf 974871)) (lf 974905)) (node (node (lf 88520954912905) (lf 1008916278633300040) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575607) (lf 9298113888429124780108) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 801722100888240148) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 1466531) (lf 9298086833846011674640) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 14966587440) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 6789167521225479897124) (lf 16443580645) (lf 16443580645)) (lf 3506487)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 9371765728147973521432) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 116009483075620) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1098968476816998436) (lf 16040911015) (lf 16040911015))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 167130062790672) (lf 8264961094718503436332) (lf 167130062790672) (lf 167130062790672)) (node (lf 114912858317001) (lf 122607895019576) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 1071964470836232252) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 1008900880973791267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 8265069188806141919290) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 1071931485487333384) (lf 729173) (lf 729173)) (lf 2072701)) (node (node (lf 12550627475) (lf 1144030864524427348) (lf 12550627475) (lf 12550627475)) (node (lf 4362592313) (lf 1004396184519131144) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 1062940782262845478) (lf 1843297) (lf 1843297)) (lf 3227925))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 127554490237064) (lf 9298059816646293913624) (lf 127554490237064) (lf 127554490237064)) (node (lf 13893197963) (lf 1004410480183771174) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 828755793683021866) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648376964) (lf 918841536031588368) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12416606373) (lf 8265042159511796252716) (lf 12416606373) (lf 12416606373)) (node (lf 15101206673) (lf 134154579509308) (lf 15101206673) (lf 15101206673)) (lf 16443662515)) (node (node (lf 14295441557) (lf 900827140340645946) (lf 14295441557) (lf 14295441557)) (node (lf 9224227823600260169882) (lf 9298077853035035983936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761939) (lf 1098966279539032078) (lf 761939) (lf 761939)) (lf 8523833455)) (node (node (lf 8191075032088930599054) (lf 7084324422609508073488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 1004392886386851854) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 130852622024752) (lf 1892581) (lf 1892581)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 8264916051025648255006) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906480325) (lf 1004417077522071594) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 8707718980185845383210) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671480971) (lf 954870333587488792) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 666607515668217864) (lf 134705007206597) (lf 134705007206597)) (lf 1040503)) (node (node (lf 12282224791) (lf 954868685058244672) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 9298086864632337252424) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 1062937482922655764) (lf 1728715) (lf 1728715)) (lf 1040449)) (node (node (lf 15100813457) (lf 7600923328666862616592) (lf 15100813457) (lf 15100813457)) (node (lf 7822338331541218279556) (lf 116008409333780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 130852622024764) (lf 1876069) (lf 1876069)) (lf 3178801))) (node (node (node (lf 9731907719) (lf 3162479) (lf 9731907719) (lf 9731907719)) (node (lf 12819193999) (lf 9298023791147809767454) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 6375833648) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 1099008059235991600) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1225023082331250696) (lf 1135014319085289502) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 9076653869361651826838) (lf 9298167919530025418806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 8707610875103090622472) (lf 1777863) (lf 1777863)) (lf 860217)) (node (node (lf 7969822190145161576596) (lf 1144024267454660680) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200686117023) (lf 9372081008709192351820) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 1062930883168043028) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 1315106069256880132) (lf 9371900831738748370960) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259987013) (lf 14966587452) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8560054952304818077732) (lf 15906676933) (lf 15906676933)) (lf 3178813))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 9297870665461944008728) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 129756533358700) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 936838887815643172) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (node (lf 16040386703) (lf 9298077834343338311710) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 114354779979824) (lf 1712209) (lf 1712209)) (node (lf 1648386740300070990) (lf 1062950674377441336) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 114909770817679) (lf 864785690750451747) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362543129) (lf 7600923351756606799930) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 936823494652854280) (lf 1728663) (lf 1728663)) (lf 8523833403)) (node (node (lf 2080595979) (lf 1135019267223158860) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866527) (lf 9372081009808703979598) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810637) (lf 882786895388966932) (lf 1810637) (lf 1810637)) (lf 3260681))) (node (node (node (lf 1335435) (lf 3539273) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 8264979098121896673304) (lf 11208532105) (lf 11208532105)) (node (lf 8560226109437932765320) (lf 1044957720103157796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353597059760200) (lf 9003074047650059616292) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 8264979109117012951084) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858284177) (lf 116011630624828) (lf 114912858284177) (lf 114912858284177)) (node (lf 15906709713) (lf 1062977062656868412) (lf 15906709713) (lf 15906709713))) (node (node (lf 10182981044251920580612) (lf 1144021519279570988) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064487979) (lf 9371954898024021098554) (lf 33539064487979) (lf 33539064487979)) (node (lf 729161) (lf 8707800026287440527368) (lf 729161) (lf 729161)) (lf 8389369917)) (node (node (lf 1319061) (lf 1144052856904466556) (lf 1319061) (lf 1319061)) (node (lf 4362543153) (lf 1004407179635572744) (lf 4362543153) (lf 4362543153)) (node (lf 8302034753247350751392) (lf 882798996190953514) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 9298086838244058185752) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249124497688531386436) (lf 122606955397162) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 1062942977795948586) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 1008895936393117712) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443138197) (lf 8265069181109560524844) (lf 16443138197) (lf 16443138197)) (node (lf 1728707) (lf 1071979319612260414) (lf 1728707) (lf 1728707)) (lf 8389566549)) (node (node (lf 2080579607) (lf 1135014320964337722) (lf 2080579607) (lf 2080579607)) (node (lf 1423172670715281452) (lf 9371873836529263165504) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 614427) (lf 78069352497166) (lf 614427) (lf 614427)) (lf 140204578824383)) (node (node (lf 10805829785) (lf 6863008529720864587792) (lf 10805829785) (lf 10805829785)) (node (lf 46734412128261) (lf 116008006680590) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 855785095008075832) (lf 1925351) (lf 1925351)) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 7600878300367170224158) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523139599) (lf 1071972721200316458) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726061) (lf 1071957873766367280) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892706439) (lf 774708756708950046) (lf 13892706439) (lf 13892706439)) (node (lf 65425170161703) (lf 7600923349557583544374) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 882793497022201864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975)) (node (node (lf 31337759285257) (lf 1135014321366990912) (lf 31337759285257) (lf 31337759285257)) (node (lf 11732417495893935570974) (lf 9371954905720602493000) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056347) (lf 765693303735009300) (lf 2056347) (lf 2056347)) (lf 794689)) (node (node (lf 303139) (lf 8265042144118633463824) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 1062972117538930708) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 1044949473497514064) (lf 7852630117) (lf 7852630117)) (lf 3162419)))) (node (node (node (node (lf 155659) (lf 3506497) (lf 155659) (lf 155659)) (node (lf 1324114369164140578) (lf 7822194189957278826520) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 99135164195684672269221896) (lf 1004393987374891044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 828752495416639524) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130853293572238) (lf 9298113863140357341214) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412361) (lf 129757338239024) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 882809985133166652) (lf 17114718439) (lf 17114718439))) (node (node (lf 936836693155233928) (lf 900814494413422636) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416639129) (lf 9371810782835944980538) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 828737102253850632) (lf 2023623) (lf 2023623)) (lf 16980598971)) (node (node (lf 1302683) (lf 954876383787122766) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 9372081019704308629600) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 765702107344224292) (lf 778319) (lf 778319)) (lf 3293455))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 15637733513) (lf 7527136356769936703512) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 950352991003951142) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 855775192826740774) (lf 15638241481) (lf 15638241481))) (node (node (lf 1679499) (lf 878285499884830736) (lf 1679499) (lf 1679499)) (node (lf 12550856883) (lf 7527136367765052981292) (lf 12550856883) (lf 12550856883)) (node (lf 14027432137) (lf 127557509644348) (lf 14027432137) (lf 14027432137)) (node (lf 15973810384) (lf 1099008059235991612) (lf 15973810384) (lf 15973810384))) (node (node (lf 10268876947) (lf 1008913531129298998) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276715) (lf 7822320312737077985344) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 765699907113009166) (lf 14564368585) (lf 14564368585)) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 9371630615761105649680) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 1004417075240370184) (lf 12953567416) (lf 12953567416)) (node (lf 843877) (lf 101165807632432) (lf 843877) (lf 843877)) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 9371900836136794882072) (lf 12550758539) (lf 12550758539)) (node (lf 14027432139) (lf 116009885728810) (lf 14027432139) (lf 14027432139)) (node (lf 16846250155) (lf 855777391849996330) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 1144003925214478352) (lf 9731956875) (lf 9731956875)) (node (lf 16443023509) (lf 9298113870836938735660) (lf 16443023509) (lf 16443023509)) (node (lf 64327672045589) (lf 1071984269629177960) (lf 64327672045589) (lf 64327672045589)) (lf 16443662549)) (node (node (lf 10268893331) (lf 900825489529700416) (lf 10268893331) (lf 10268893331)) (node (lf 1423205656265465900) (lf 9298167925027583557696) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1810635) (lf 1044913185855340558) (lf 1810635) (lf 1810635)) (lf 1148555359906676926)) (node (node (lf 123705863954585) (lf 9371765723749927010320) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 1044957718626762766) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1062950677867495480) (lf 1990891) (lf 1990891)) (lf 3260711))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 13745036271621) (lf 13745036271621)) (node (lf 130303739125925) (lf 9297996769550045495326) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 116010422517808) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 127550328635440) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854089) (lf 864780749256523806) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957927) (lf 9298059833138968330294) (lf 101717107957927) (lf 101717107957927)) (node (lf 680007) (lf 6272631650169745866760) (lf 680007) (lf 680007)) (lf 7986913385)) (node (node (lf 84628054252196339615170568) (lf 927851485340483656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575611) (lf 9298086866831360507980) (lf 12953575611) (lf 12953575611)) (node (lf 8389402717) (lf 7231889370199221420052) (lf 8389402717) (lf 8389402717)) (lf 3219847)) (node (node (lf 1351843) (lf 9298077826646756917264) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 116009886548010) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1099008062188847212) (lf 7852564517) (lf 7852564517)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 1368199) (lf 6863008534118911098904) (lf 1368199) (lf 1368199)) (node (lf 119311039013061) (lf 122606552743972) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1044925280483246116) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 1369129474381414416) (lf 9372080983420424912926) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388905489) (lf 116010422599730) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089199) (lf 936856480001851452) (lf 2089199) (lf 2089199))) (node (node (lf 12013707411) (lf 927848737165393964) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 7822338323837052616762) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 936823494652952584) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 10671579283) (lf 1144027568137027662) (lf 10671579283) (lf 10671579283)) (node (lf 35738356260913) (lf 1004392885984198664) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 1062939682751217700) (lf 1827023) (lf 1827023)) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 15637880969) (lf 9298023787849274884120) (lf 15637880969) (lf 15637880969)) (node (lf 13893214411) (lf 1004403883113906214) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1062940778772791334) (lf 1925227) (lf 1925227))) (node (node (lf 1417349) (lf 864780748316999696) (lf 1417349) (lf 1417349)) (node (lf 16308920467) (lf 9298023798844391161900) (lf 16308920467) (lf 16308920467)) (node (lf 15101206729) (lf 129749620613180) (lf 15101206729) (lf 15101206729)) (lf 111830139851395719213236274)) (node (node (lf 1253525) (lf 864793393975787578) (lf 1253525) (lf 1253525)) (node (lf 1126004372998078618) (lf 7600977398250670227520) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 882793497424855054) (lf 14564270233) (lf 14564270233)) (lf 1139548161054703836)) (node (node (lf 10551960982613777367054) (lf 7822131135164449013776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953518240) (lf 1071979315988381704) (lf 12953518240) (lf 12953518240)) (node (lf 942183) (lf 114359947362352) (lf 942183) (lf 942183)) (lf 3473695))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 7084324430306089467934) (lf 1417261) (lf 1417261)) (node (lf 14832771277) (lf 950367284923760682) (lf 14832771277) (lf 14832771277)) (node (lf 68726792478797) (lf 1062942977796046890) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671497359) (lf 878307490654584856) (lf 10671497359) (lf 10671497359)) (node (lf 1098979476094877844) (lf 9372080991117006307372) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 102762974726248130400632852) (lf 7674485120582419595272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861)) (node (node (lf 10671546515) (lf 918841539252813888) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 9298077857433082495048) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 87970862727188) (lf 1827019) (lf 1827019)) (lf 8523849825)) (node (node (lf 12953329817) (lf 9371783738148436525072) (lf 12953329817) (lf 12953329817)) (node (lf 125908377247941) (lf 1004396185324437524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 114359947362364) (lf 1990819) (lf 1990819)) (lf 3195179))) (node (node (node (lf 9740205143286557491204) (lf 3260781) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819194023) (lf 7600923336363444011038) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967755) (lf 122607894986800) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 1062953972912341040) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250851336) (lf 918841536971112478) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802505322675) (lf 9298086854736732602422) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 8707601867903835865096) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 958569)) (node (node (lf 101715631349897) (lf 1008916280780783688) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200686117047) (lf 9371900864724097204300) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 828743699055116308) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 1315075282931302404) (lf 9371873810140984098832) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8486430125394151096454) (lf 122607493185586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 765702100633337892) (lf 15638241477) (lf 15638241477)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 7084387477402337886232) (lf 12282290311) (lf 12282290311)) (node (lf 119311039013001) (lf 122606552842276) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 8707718976887310499876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 1369129474381414416) (lf 9297978762848117375020) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085573325) (lf 1004407182856798264) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 1098986069003108412) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 34638710399027) (lf 9298086856935755857978) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 7674701293364533772296) (lf 5973385241) (lf 5973385241)) (lf 8389615677)) (node (node (lf 12550627467) (lf 1135030262339436640) (lf 12550627467) (lf 12550627467)) (node (lf 4362592305) (lf 116007603929096) (lf 4362592305) (lf 4362592305)) (node (lf 6510321745) (lf 93469226172458) (lf 6510321745) (lf 6510321745)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 127555698213000) (lf 9371846792941266337816) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634004080183119200394) (lf 1004417077253636134) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 93462515286058) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 927831143100301328) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 9298059827641410191404) (lf 12416606357) (lf 12416606357)) (node (lf 8265082710607389065360) (lf 134155384815676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16846348531)) (node (node (lf 1220741) (lf 927848738104918074) (lf 1220741) (lf 1220741)) (node (lf 35738222026797) (lf 9371864829330008408128) (lf 35738222026797) (lf 35738222026797)) (node (lf 761931) (lf 738668408241160206) (lf 761931) (lf 761931)) (lf 8523735103)) (node (node (lf 8191210140627843104918) (lf 7822194185559232315408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 950352989393338382) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 134151156957232) (lf 1925349) (lf 1925349)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 9297933719155262193694) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906611405) (lf 1044951123436044330) (lf 15906611405) (lf 15906611405)) (node (lf 13429720636300764741676) (lf 97860561813552) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113810124955787) (lf 1008913529116033048) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930803) (lf 9297996782744185028662) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 7674512142180183867400) (lf 134704470204565) (lf 134704470204565)) (lf 974903)) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 34638576148511) (lf 9371873840927309676616) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 738671706776043540) (lf 2056403) (lf 2056403)) (lf 8523620417)) (node (node (lf 15101075617) (lf 7822284257551779889168) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 122605479100436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 134151156957244) (lf 7315726437) (lf 7315726437)) (lf 3211569))) (node (node (node (lf 110510650499207) (lf 3211631) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583339) (lf 9371810767442782191646) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 14965768240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 1062947375842558002) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731956873) (lf 1144021518340046878) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 9371954895824997842998) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 765686706665242632) (lf 2023641) (lf 2023641)) (lf 13872483031964266987576)) (node (node (lf 7969822186296669536392) (lf 1144024269602144328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325111) (lf 9298113889528636407886) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1071938082557001748) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 9298167898639304491024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 104464342736958) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 8707628904894762926116) (lf 15906676901) (lf 15906676901)) (lf 3195197))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 7084324427007554584600) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 129757338665068) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1044925280483147812) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 3424627) (lf 10268778629) (lf 10268778629)) (node (lf 16040583311) (lf 9371864810638310735902) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 122609505796144) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 1071957873766400056) (lf 17114718443) (lf 17114718443))) (node (node (lf 10805715081) (lf 864785697394393132) (lf 10805715081) (lf 10805715081)) (node (lf 1405158271937331224) (lf 7822284280641524072506) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827015) (lf 1062924286098276360) (lf 1827015) (lf 1827015)) (lf 17114833147)) (node (node (lf 3959676955) (lf 1135019269370642508) (lf 3959676955) (lf 3959676955)) (node (lf 12819292319) (lf 9298167936022699835476) (lf 12819292319) (lf 12819292319)) (node (lf 2072797) (lf 936830091722719252) (lf 2072797) (lf 2072797)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3375437) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 9297996766251510611992) (lf 15637733541) (lf 15637733541)) (node (lf 8560262138234951729288) (lf 1062965521542905892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 765703200144965670) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 9297996777246626889772) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101206735) (lf 122608700391484) (lf 15101206735) (lf 15101206735)) (node (lf 15973843176) (lf 1071984262045827132) (lf 15973843176) (lf 15973843176))) (node (node (lf 1243039678052057092) (lf 864791194952532022) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 33539064422427) (lf 9372080998813587701818) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973286937) (lf 8781587002582412951560) (lf 5973286937) (lf 5973286937)) (lf 68727329366077)) (node (node (lf 1810593) (lf 7084234350616960499728) (lf 1810593) (lf 1810593)) (node (lf 11806208975238779568176) (lf 936823494854443016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714764448) (lf 1062942981286101034) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 9371873814539030609944) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124504285802504266) (lf 950357389318963242) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 801734196187250730) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593089371192508422) (lf 1008913528579162128) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416491669) (lf 9298086849239174463532) (lf 12416491669) (lf 12416491669)) (node (lf 1990867) (lf 1062972120760156228) (lf 1990867) (lf 1990867)) (lf 13724936101522781798484)) (node (node (lf 3691192343) (lf 1144016570873266234) (lf 3691192343) (lf 3691192343)) (node (lf 11658900736126696767532) (lf 8265096213702441074752) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 104576584825608356753915930) (lf 828740400788733966) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310388927)) (node (node (lf 10805829777) (lf 7379517363785671557136) (lf 10805829777) (lf 10805829777)) (node (lf 97926681079912863791333380) (lf 122605076447246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 882806692772347960) (lf 1990887) (lf 1990887)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 9297978755151535980574) (lf 59927477755949) (lf 59927477755949)) (node (lf 61028331806735) (lf 1071979318270083114) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 104457765879856) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892837519) (lf 878296495940796446) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407855638) (lf 8265006136212335362102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729171) (lf 936836692550746120) (lf 729171) (lf 729171)) (lf 17114783927)) (node (node (lf 10330428896601853558792) (lf 1144019869408149568) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11732696719620923932726) (lf 9372081006510169096264) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 9224371956932425629850) (lf 6567806583544469602324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371)) (node (node (lf 319523) (lf 9298059812248247402512) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 116009483894820) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 1098992669026058320) (lf 7315693637) (lf 7315693637)) (lf 3195187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 8264916047727113371672) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99135754527527676485877768) (lf 950352990869733412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 855774093315112996) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 130854635782286) (lf 9371900839435329765406) (lf 130854635782286) (lf 130854635782286)) (node (lf 44535523123217) (lf 130856849883184) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 936853181466918972) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 900827139401121836) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 7527172404258653405242) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 7674674271766769500168) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 1269907) (lf 1008919579315667022) (lf 1269907) (lf 1269907)) (node (lf 9371810785588751548574) (lf 14965956656) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1040479) (lf 90170691289124) (lf 1040479) (lf 1040479)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 7600923333064909127704) (lf 12416491657) (lf 12416491657)) (node (lf 5302231115) (lf 1004396186532397094) (lf 5302231115) (lf 5302231115)) (node (lf 1908965) (lf 882796790993616934) (lf 1908965) (lf 1908965))) (node (node (lf 1187973) (lf 774708755769425936) (lf 1187973) (lf 1187973)) (node (lf 12282388627) (lf 7600923344060025405484) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 127558314950716) (lf 15101206733) (lf 15101206733)) (node (lf 15839592656) (lf 1099009158747635772) (lf 15839592656) (lf 15839592656))) (node (node (lf 1220755) (lf 1135007172595253302) (lf 1220755) (lf 1220755)) (node (lf 105015911211163) (lf 8265042170506912530496) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 87970460073998) (lf 14564368537) (lf 14564368537)) (lf 139105000128748)) (node (node (lf 10551960965571011592206) (lf 6715326490739862650896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624272032) (lf 1044957718224109576) (lf 106115624272032) (lf 106115624272032)) (node (lf 876645) (lf 10737909808) (lf 876645) (lf 876645)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3440987) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 9298167903037351002136) (lf 15772115115) (lf 15772115115)) (node (lf 13758980293) (lf 122606955495466) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 882798990016872490) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 1144021517400522768) (lf 87420906365063) (lf 87420906365063)) (node (lf 101167016476820) (lf 9371900847131911159852) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327135043605) (lf 1099005867393450088) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 10671562903) (lf 900825483422752832) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1062927584633257998) (lf 2056413) (lf 2056413)) (lf 1148553160883421374)) (node (node (lf 123705863954577) (lf 7084387473004291375120) (lf 123705863954577) (lf 123705863954577)) (node (lf 125907840344261) (lf 1071979316391034894) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1098979474886524984) (lf 1925315) (lf 1925315)) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218155) (lf 9371783745845017919518) (lf 15906218155) (lf 15906218155)) (node (lf 100948774286038799349235726) (lf 122607492284464) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484301) (lf 129749620326448) (lf 16980484301) (lf 16980484301))) (node (node (lf 44531361898505) (lf 878307491057238046) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505339063) (lf 9371846809433940754486) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 738665108900970504) (lf 974919) (lf 974919)) (lf 7986913337)) (node (node (lf 10330573028832560988168) (lf 927851487487967304) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405471) (lf 9371873843126332932172) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 7674611227969055965204) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 1368227) (lf 9371864802941729341456) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 122606956314666) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 747687702123823140) (lf 6778560549) (lf 6778560549)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 1892519) (lf 8264961083723387158552) (lf 1892519) (lf 1892519)) (node (lf 128107132035269) (lf 1004400584444756004) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1062939679261163556) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171595) (lf 3506553) (lf 1171595) (lf 1171595)) (node (lf 167130062790700) (lf 7084369473998944649260) (lf 167130062790700) (lf 167130062790700)) (node (lf 53331750395921) (lf 1004410480989077554) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958095) (lf 1044942872669356092) (lf 1958095) (lf 1958095))) (node (node (lf 12013723795) (lf 954857689941966892) (lf 12013723795) (lf 12013723795)) (node (lf 1515673) (lf 9298077849736501100602) (lf 1515673) (lf 1515673)) (node (lf 6510288981) (lf 1044909887320457224) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 10671579275) (lf 1008922877850550356) (lf 10671579275) (lf 10671579275)) (node (lf 4362592317) (lf 1004393985495842824) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 91270202916902) (lf 2089183) (lf 2089183)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 9371810764144247308312) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772262603) (lf 116009617293350) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1098969576328626214) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679493) (lf 878307490117713936) (lf 1679493) (lf 1679493)) (node (lf 133603213598867) (lf 9371810775139363586092) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 129757338239036) (lf 123709085524113) (lf 123709085524113)) (lf 16577896691)) (node (node (lf 14295441557) (lf 878307492936286266) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998013082) (lf 7822338327135587500096) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008925627771322520) (lf 936836692953399310) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 139104597410012)) (node (node (lf 86441664369572064459407374) (lf 8264852992934283558928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 1099000913752653832) (lf 565315) (lf 565315)) (node (lf 942187) (lf 127554087092272) (lf 942187) (lf 942187)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 7527046288075924013086) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513101) (lf 1004410480452206634) (lf 15906513101) (lf 15906513101)) (node (lf 68726792233005) (lf 1071950177185005610) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 918841536568459288) (lf 113810124972175) (lf 113810124972175)) (node (lf 134152365310100) (lf 7084387493895012302902) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974708232082422267924) (lf 6272559592575707807752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1135041812513980628)) (node (node (lf 12282159251) (lf 927847087293972544) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 9371864833728054919240) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 87970862825492) (lf 2056415) (lf 2056415)) (lf 8523849793)) (node (node (lf 15100813465) (lf 7379562399781945344016) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311429) (lf 116008409235476) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 127554087092284) (lf 1597603) (lf 1597603)) (lf 3244331))) (node (node (node (lf 9740205143287027277830) (lf 3309933) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11476983951) (lf 7822284265248361283614) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 5570527280) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298226494919463764140) (lf 1062963868517138480) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023082331250702) (lf 927848736225869854) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 9076653869361651925142) (lf 9371873831031705026614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 747672308961034248) (lf 1777875) (lf 1777875)) (lf 958521)) (node (node (lf 6789122479188201341064) (lf 1135017068199903304) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575583) (lf 9298167931624653324364) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 81367887380500) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 1315106069726666786) (lf 8265096187314162008080) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1646665) (lf 122607895838776) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7010528450110397169700) (lf 15638241445) (lf 15638241445)) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 7379535382582227583000) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035209) (lf 1004407181514620964) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 8707800041680603316260) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 9371765739143089799212) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 1004417078461595704) (lf 14027448525) (lf 14027448525)) (node (lf 16040960233) (lf 1044949469739221052) (lf 16040960233) (lf 16040960233))) (node (node (lf 46730922074131) (lf 1008900880973979692) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638710399019) (lf 9371873833230728282170) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 8707718961494147710984) (lf 6510288969) (lf 6510288969)) (lf 8389566573)) (node (node (lf 10805797013) (lf 1135030264486920288) (lf 10805797013) (lf 10805797013)) (node (lf 35738222010417) (lf 122604673695752) (lf 35738222010417) (lf 35738222010417)) (node (lf 12986944728738600517712) (lf 801734202898137130) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293461))) (node (node (node (lf 1220741) (lf 3473749) (lf 1220741) (lf 1220741)) (node (lf 127555698196616) (lf 7822338305145354944536) (lf 127555698196616) (lf 127555698196616)) (node (lf 1679437) (lf 1044957720237375526) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 855777391849898026) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 927848735286345744) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443187379) (lf 9371846803936382615596) (lf 16443187379) (lf 16443187379)) (node (lf 696403) (lf 1004410481794383934) (lf 696403) (lf 696403)) (lf 16846315699)) (node (node (lf 14295408773) (lf 1008908582051905594) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311931) (lf 7822347334334842257472) (lf 68723839311931) (lf 68723839311931)) (node (lf 761883) (lf 747675607495917582) (lf 761883) (lf 761883)) (lf 69826975227967)) (node (node (lf 8191210140627843104910) (lf 8264916043329066860560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 1004396184921784334) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 97867272781874) (lf 1990885) (lf 1990885)) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 9371720695450234617886) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 1044957720505810986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944442740780) (lf 101159096746032) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 13892706443) (lf 1135014318682636312) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 9371783759039157452854) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 765699906710355976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800631)) (node (node (lf 6715326495144419672198) (lf 1008911880586788928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 9298113886230101524552) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 6272640663966070390804) (lf 1728667) (lf 1728667)) (lf 1024097)) (node (node (lf 123705863905425) (lf 8265006115321614434320) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670170696942895236) (lf 1004410478975811604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1062953976402378814) (lf 7852597349) (lf 7852597349)) (lf 3244337))) (node (node (node (lf 10268778631) (lf 3244399) (lf 10268778631) (lf 10268778631)) (node (lf 16040419471) (lf 9298059819944828796958) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 122608297689136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740300103782) (lf 855785088431390776) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10805715087) (lf 819749701120606252) (lf 10805715087) (lf 10805715087)) (node (lf 35737953558553) (lf 9372080996614564446262) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 765686707470549000) (lf 1777815) (lf 1777815)) (lf 2056315)) (node (node (lf 7969822190145161576584) (lf 954875282128011340) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551866551) (lf 9371900865823608832078) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980353237) (lf 801722101559345172) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 1417381) (lf 9371954874934276915216) (lf 1417381) (lf 1417381)) (node (lf 57729259986953) (lf 122608298491966) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 828752495148138532) (lf 16443547845) (lf 16443547845)) (lf 3244349))))))
set_option maxRecDepth 524288 in
private def p29364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1138d2304461bec687419d833a066c01540078ee60aec67c87730462348c30482dd1a0207a4685876f0faa1db43e4820d1dfa0b8c66a8d1d000e18ec1438d26800f342c67c82dd1a0207a43b982311a4618243b787d50eda1f2410682e31a3a3bf466a820f009221f43e987690fb60d240038d05050e349c14c868101d611841a580e88edf33e43b982311a46182416e8d01000e1dbc0f48243048216dc004800d041e3c34155477385ba33e468081e9000e343c5d487731a160b7c10687c90eda1f543f38d15064a0a9c2db82428ee7343c68287eb17520b7467c8d01000e34541618d290ee6349431c87271e221da43fd834c8ee708f434f8d271a0a0b746878f09000e340467c8ba90c761dcc788c1e90f8e1f4c107800904893c261d28d04975333e43068d270b660b7468081e9000e2ea412182451e3602447888d1c9753343c7848cf905ba34040f487d50eda1f2410580091752342c16186f71a513c2616e8d0f0b6633e43068d2705c2347468081e9000e3c243b487d3048a02447884f099a1e33e416f8d0b1a2a0b0c69487fb1e310d2678483491e793c66682839f000e3ce2784cf090fa61da43fd8d051a1e0d246858d15073e0b0c0038f3a9e133c2404782dd19f234040f480070482091478d85b30c76347477e8f159a4e3c461438cd49e130d2468580071a0a1f1c3b487fb05760b0c6878d15073e3cea1a4c08f05ba34040f4800706921f243b687d504821dbe1928d148693023c5d482dd19f234040f480071a0a083477e82db05be0b8c66a8d0f1a3a036c1438d270c7609143e987d50fae1da43b6876f0fb621f43f482970cfe0e4439c838f06360d225d4c2dd19f234040f480070b6616d430482451a461f543eb82310eda1dbc68787c90fd20b7c784820a900718ec69347e58e4e34923b3c767001d0b7668282dd1a1e1f943f5c39f1a291f963f28d1d1ea2079c3f28d1d05ba343c0038d0504f63354793876a8ee71da43b947e58fca1da43e382dd1a1e3d4c67c822704f21ab23f2c0071a0a1dce3ed82968ee3066c19a42a783ce0b7c153476b9ea6014468e8f11041d0b763b5864b05b91dae11882dd0c8a1aa216ec2dd03fe0c6c0f6809b04a50d963b5800e85bb3cf416e8348869706e46734349844633e40f382c9058e34a466e86b302220aaa16ec22319f208c469186090fce1db43e480be81871c9c1a540bf83ce083410782e300a2347413d8cd4800f34147a182551a0a07b45d48d1504b2099c6808d2501361914129831b07c2348400383b7069234a416682c9058633746878d0b073e07ac0888f1519f209d413b8d1d19aa0b7415287e50fce1fac3b4876d0ee61f6c401877105360d9405f80c3001d3c560f582df054a1f9c3b687c91ea6083468e8f118c1a09f4693434984aa345468282671a4a0964680864503da026c129831b17520f8469080070692343c111823105760b1c67c84251a1633740f38f151e310d2604d864503da094c18d83490ed21f1c3f28f451a160cb468e8f531e2233e27a9c1e705c20834105860d00a2349c13f8cd49e23089c7884f4583d61acc7a982a6869334141cf809b0c8a07b4129831b0ff61c841a4400780020014003803719ba0b3416082c71a52342c68786b305561f9c3b687c90df2348c1138cf905be082a1f0c0410772116c1f0867702821b4c7a24f5385ba0b7c68e8f5184ea33e27a7cf2505353d3626584cf1a423d2e1dc8f4988b60f827a3c3b70bd6133c1e54f4587720f8433b8f170afe14b42714f198d66044478c82aa9e8717f469282671a293d0644d87e49e7f0e5418f83449e7b0aec68547ad82de1df63be87ac91171b1c093877711151cbe397854f0e6d3cee68a8d291e731c841a64f3780c6144a79ac3b907c13cce1418d1c9e63196c14b887110f322743ee477b8ef621e2797c89b0f8d3cb63b787ca90cb16e43bd88649e571904794c6430acd3c9e14b8f258f8e226c3ed4f2382ba0bea790c3a3052d3c7e1d282969e3b22743ea4f1b863e345278cc7e50ed21e5c0934f178772011c30183dc9e2b132c2678d211e270ee4023860307bd3c4637c8d228f3f079c10647778eee1e7a787c89b0fa53c363e48f0b913a1f9a784c00b05513c1e2968f058b02138a40ac88d10293c0e4398f01911a1efa77fc64f014e094a2d2c5750a56169277ec1e900a2083a77dc78f1df3228c3d74ef789ea1ecc44a88449deb0134304820e9de7029c2b34ef18d7617cc36b4eef8d1e1762776c5930b421d242b0847a9047221441144b78b2614c425b85a4819f033c775c18d03753b362ca8ecc9dd3320c64085129dcf144c2b386bd0bb21c443754ee586723b8e38b87150bb110ae0cb802a884b10ac27d84249dc30ee426e85ff07c13b7e32486470acd3b7629a817c9db7063c0c8802a9db3215c76bc89f10753b5621784429da710ec24147438b2e144c3a1856682770c5c09d817c9da31c34767c249066d3b361f584809d971c4c3a64ec98b2612ac2bb85a29d8f1c3439a4ec5886a117a761c16f114f1ebc45187a283031edc42e88a682ef060427f81768ceb18e432d46678cce19d42ec4ec1833206f275fc08b084d3aee1ab8eba8a730c5c0be44e9897e13a429c84d49d7b06340de4ebb829206c275cc56b092e110a75bc099013a159a75ac1e9063e090a759c1e503f1) (ReplayFast.packedGroup 6 0x3e145564f638b2e3eca407c3eb1ec51e5640787948f23059c7b58790905f228c41741718eb6270a0b3c17109d6059a0e6c5790b2607347cd4fb78b2e3eda43ec4c310f93ee63ad8ad29f6f1a543a64fb58ace1cb47b9866f08793ece3ac8ab69f6319bc7624faf8b061cca766c4a31d993eb636685d89f571b9c7c5c5971f153ea62a7855106693e9e25f86c509a9138e36984e29f4b03440864fa38b263e6a7d0c5931f013e7e2cb87070dce0dd43a54f0789863c1a7cec03b01751fb645187ec9f3714cc2d34f158b023c5234cc6991f293d962c381931eca0b2c0d54f9983263e327cbc3e51087228c42184f49f2b1b8c37285d89f270a7c1734f0589863c127c8c593096a14c42d14f8f826a3e362c381aa906b221441a4f8b8e0e1d2a7c4c06f02dd1fee36987fa9f0f0c540bb4f858d260fac21a847a9f070c541da4f81897616a27b7c37b0b321c4c7b7874a9d8316641c28ec09eff131c2b34f7d9d6e00aa7bdc4a909013de62bb84af0b453dde27881689eeb0f046f04f738cc21c2c396436f8b320dba7b8c51f0932167a7b7c5090a220dbe1b78ec09033130c40c47b9901e1ee23f8c8950fe13db642c8f6b912a1e9a7b4c5871ec93d9e2bc8f658e1a1cc27b1c69308f53d862cb837b037a15943a54d27828e0d747b047af9a4e1eba7b0c5230b16061c7a981b09ebf1c4438785d89ebb165c38983850ea13d6e261857d09c53d6626184e29b8b37141cf8db09e9b056c7a644df8986137a7abc5870e593d560ed85a69ea7229c0b54f51828a3c427a6c1c71d793d262cb838d0d2a1d3a7a2c7071e8715e43984f3d8b0e1cca79dc2ad06693ce6343868d0bb1349e4518854819f0564067485d8a3a12fc693480d90ba2032450c8a311413cce3868f1b8b0619bc3994f19826a06aa78ac13703551dae12785d882670dfc3b5412b826604ac0154f098b263c22788c59106a6061c0d84f098af6169a776c4111dc320ec75ac89f103d20f644a883c9a4f13540b58d259076227c3d24d1d9076227c3d84d0590ba1eda680c5790b4d16962c985a499f3148c2cf41f9807207e266ac52d0b02138243ec57d079a13823e9c3050a5205ba3e3c0730edb1f1c44d877e8ed71c4c1a5c6e70e9502fe0038cf31a0a1db419380bf1a3a341468a83950ed60d2a3d5c85d0f551f2e1ce82968f7f16b42d7867e8ed702fc68e80531a160c7468a45b78f961cf4446887f0cfd02fe0038cf303ca02fc67c827505060a046828d011a4e335412b88890fae22343df8326817f345405f8d01000e33cc12e80bf10fa340205fc0531a16001c679827d1a0a349c30680bf0f8e226c3dd876d064d014e0038cf303ca014c6878d25064e1eec44d87c70fa633e42db8d1d1d6a340413d876b19a93ad62db8d1d0fa633e4692887d864e1eec44d800719e621f43ea8f14975300fc01547d38b6e347469283270f76226c3e9800719e6079413a828305022ea46804d259a0a001c679876d84c634522dbc0531a1e34141cc876d000e33cc0f981e50b6e34046918d250bd2099414b87e503ed348e322809b04de094a2dbc0531a1e34141cc800719e6095c2db832690f31f7414b47e590f21ef23b6c0531a1e001c6798d0506361db468e83991a2a098c691420d85c21834106476d8636001c6798d0503ca0cb46808257064e1eec44d87d30fca001c6798d051a02095c19387bb11360794141876d19f134a605285669a470d2c1934bab8c821dca43ec63b10f92ea66938cd5111318ec4444327800e33cc0f283268fab01440f287d5041e16b42d981f70fde22223eac1e50f8e1f2444d889d0f761f540fb85af11110c9e0fb82bd03ea17a469483271a492e9e27d84fd1dd92006440880091130244122487d8c1a3c4240cc57509c508360f2820c9007161c39847fb8afe1cc23f7cf0f0f751fae42988188fcf3cbc3dd47e59006090a3b9c45108ba159a3b4c3ed085118f62278566899b0fbc0154329876e133c1e440539a0a014c1948d0500a6001c67982751a3a3454131863c869302441a443299a0234540038cf304ae0ca43dd889b0fa613340488cd5050a0a046938d1d0d8f18ec75a463d86520e542dbc7bd10f20a5a266c00719e6098c0f28245069218ec18f8f331a4d014e682805311361eec68a8329800e33cc13182bd057e34a2193c5f9000e33cc0168039006a348466e83b909ba3d2215ec1e50bda07da029ccf91a0a0bf414f81f3000e33cc0f287c70fa60af415f8cdd1a2a34a401a826303ea1efc44688730ed21dcc680876d06520c7c19387e50e42001c67981e5006a07d43e08881111217b45d58ba70fce09142d985b70c7a083410786c700a61b7426682e70a8e1fbc44f884c8fcf001c67985ed03ca002410785b50c121b1c69184cf0be234840218f4c8fcb001c67985ed1a0a098c69287270ce91dce0038cf303ca341468a8263006a07d43df888d10e617b43f3864b0c8a1f943b947e79a2a001c67981e51a0a098c01a81f50f7e22343ff88730bda026c129826f1a4a1c9c3b9827d1a3a0e541a647739a4a349c3b7c6370cb51da60038cf303ca34141318cdd006a07d43df888d0ffe33e418d876d0ed234023b6c7d30f8e090c12085b30012083a3b4c31b065a34741ca834486971efc44687ff06890d260f28257048107f60f285e303f90b760228ee0800f)) (q (ReplayFast.packedGroup 6 0x76c5598a070a5202fc1b286ed113a226c42c8821112a05042c08f5909ca14b41df8aab0df6104244ec1071a1d1bb605f8a0703b62acc3768165112a050437b8d8a8ddb0d9405f8a07038e29540a2859103b62acc294814111361bb444ac6d31fe91bb642c88211b0616042658f591d16139427e852d077e2aac44a84ef0dda102a1b2ca07038e29540a281db156614a417e84c102de0d940b544c1940e3dac42c889a86cb02fc08e836515560bf42c084cb140e071c52a81450b22076c559852906162a5c36e889b10aa216426088530dfa1b0c7ac84e509fa0efc44a489b9f6e15b42b58759156a2ab47f68ab6912b215442c88210982102c1f287590ebe2abc55b8ab50d261dde3838748898300bc07583ff108613046428127053a1ddc3f0436583b62acc296836488db10bc236436589c63fd205fca07038e29540a2859103b62acc29480eb156202fc25f856900ce167c42a885710b23b5c7b58365112a3f1c26a816b077e00cc36286ef0606210c54b83e3009e0ff40398aab0f02109421187bd0ffa13f427f81f5069a384c6c382c1044e0be244ac067156215a425f8a070a52059444a86c309a20efc44d8aab07fa210c3af86dd156a3fe454b489b8c66109244ac11d15623a2c2678e8905b202cc4434365940e14a40ed8ab3156215a42cf88591ed6215477c84bf017e071c52a81450b220bf40b5830b152e1b74421804f030a0f943af8aaf0eb22ad455b83458e0e3f2a0c2ca07005e05140758909120a0d9403981850f021e1c0d887fd0fc20d741a282951cd5224e02283dc911b17d41ec48878406080479a40bf820e02fa1b2c02f023e01cc1b28780910b15d42d3488380ba144a440c157005520ee2c6883a90f718fc77743e184e20f82438c2591e7d203e251880e90db16547bd48638b163dc20fcc5ef03f11dbe2c98f54855317743b7413b8a5e04ea0d9c5910365082e0f3820a83d707ac15442ab83d60aaa152c1eb0549083e0f3820e848b07a4122424183d20902121c1e90485091e0f48246878f0edc1e343c9876e0f221e5c3b70795135e25f84d683ef07940fb446f8b1a11ba26ac4bf09a9134625f84d0836f16440db41af8b2206ba0dac59103691d062c7874088e71634239446d8b1a11b2238c58d08e107ee0f281fa83eb07940fa479b911a1e6a3c1c88d0f051fe644687f8909b22744264365913a0d92409c89d10251ff644e87fc8f3322743cc47bd913a1ef2430c89d10e120b6442882c8f2722143c946b5912a1ad23bcc8950ef1214e44a8892908f227c4234829913e20a2424c8a31091201e403888290a3201c436481b900e206a3c6c8530f191e1e4298786900b2204402479d91021e722dcc89b0b711d9e44d8766909f226c43d478b91361e2a35ac8870d6916e643085b8909b218c2dc454790a2151a425c84f0a8d21264258546908f21342a344f5908e13d2422c84909e91de642284f4801f1de4007421183ce0842805c149036316440d84fb78a46167e2c5859e9e8f06340e2814f03793aee2c88eba9dd71c1c7db4cd589863352680c5971a013b4e01b8f46911307a444440cf8b32033a765c5991dd5342e2cb8eca99e7165476943d987720f621efc3b907bd1b0626386c08237132408d45a98b2616a22d3c5930b4d168e2c985a289cb130c27244e18986138221ec3bd08790f6e1dc83da87bb0ee41ee447d8b2a11f22d5c5930b550fd61dd83f484a707c4129447f8b2a11fa23dc59508f512062ca84808907165424147518b2e1d423a4c5970e911d362cb874c800f001c679405380a6342a15cc1f3057107062cc81c09d7b166475e41bb8b3206ea0dec599037906fe2cc81be8e97165c3a5474f8b2e1d3a691c1f11a453bfe0f88efe9d9314c476450098b2610d434b847a9f0315ec2c981db1f0140160e5900502dd070e2cc81c2a00f165c34a83890e9d40160a28a549f63061c1a78fdc9f0b165c7c24f6d81662ab267cc145028e29547a68a96907706bc2a2846e894b0fac25284288f4f051c269c5230b1605bc7b68cf882cf15a425f85230b16059c3d287a7113e225441d885909a633e41df83c1090a12345568fb1155d400e39b8fd89ff3241c4858759156e165c38386e71ff13d362cb838b1e993d8e5598f631fe940060a382e89fff12246e44ffd8d9e1b2479c434b8e0e0d2a7b1cf631f66241c48587070b0e3fee39b8ff30e653d8e7b18fb3120e242c3838ff98e921c1c2c387370e623fde3658f389feb1d7c55a41318b0206ac09f81311fdd138e2c084c30282138a7f9c6611f291cde33486d10e6d3fc67c6812f027a3fbe054802a9fdb1c1c78d4feb8eaa2ada7f4c4cf19213de62c98f789fcf0f9476a840d1d6b3ad44144fe59dc2102a7f1cab51fc31d7c5594fdf8aee127422f4fdd8b2205140d84fdb9ed605ba7ecc70b0e1217627ebc5511fab159439a4821912a2082406c6691fa91ede3db880d074d073e2bc81ce9fab19842ec4fd38af23e427dcc7651f713f463838fcf871a3eda7e6c5931a011fa644687e8839f164c0e78f809f97165c34987490a1a03647bd4fc98ca61cca1a5c59907160d2a7e3c4bf09a53f163378aac9f8710bc2234fc1905e1e3a7dfc3e5155d3ef60f682d08eeb003c42987749f371c347cd4fbb828a05aa7cdc3831f6d04ce2cb81329f0b12142488497155e) (ReplayFast.packedGroup 6 0x379c6ac48a3914613526f3c821081d217e208840f099e3dda374c5310b4d001e374800710be2ac46f38fbf15653ad67ed8d589bcf217c55884c30dd2161c7fa8aab017e26ec483890b0b36078c2cc818d1bce218c2b58759155a2adc3378f229bcf02fc2cd81e3031a281c7fa8aab0a4e26ec0378007090a3ad242fca071fea2aac29380bf137601bc003848510be2acc25784a703962ab45578a5507820f940628145081a20846ac485f940e3fd45558527017e26ec0378007090a166c2b4859f03c6216442f818d1bcd1ba655a8a071fea2aac29380bf137601bc00384850dd22ac42c0875f1566168425381cb155e29541f280c5028a35644108f6b081a05a41df811d09c11ba62b886c51fc2281c7fa8aab0a4e001c24280bf137612bc25381cb155a2abc52a83c107ca03140a284d1107a356210dc21b0dd218727fac007096a3fd42c38ab3140e148c24284ad155a15ac2cf88571052128c557842f088e194c3998ff98e0e3eca7facab5000e12d47f04feb807a02327f2c067084d3efe2d084e29ef7015c0464f75828a20ee062883a9ee31c4c3a54f6d8e961d241a78679036a11c4690c8350f692a867ec8566855f115c05d4007800e0abc44a8f6d1fa602fc550857915562ac455683c1140e02fc4dd806f0e6e0f646f28d209edb001c15788951d7315e47e9866f1e361cdc2b0845f00860f7a550c579112a3f4c55589bb092a123c5568aaf0cde10d422f804307be2a5e2ff872e8d133adc05d44f589ea208c20743f988721a2423d42af956a001c05f89bb140e15ec2948f6d155601bc1fc8aad092a15cc2d1852b15621b141e082af09a21bec420877d20090fe650380bf13763db4555806f000e15ec29481cb14aa05142c88ab50ea6168c55b84fb0a563ae455884bf0ae21b147b88a9702662a840c381af0f621ecc3da8ed71ed61e4c268816f0de61de41fc80f49ee314a40a285910dba014c3d1884320123efa75cc0bd1d713db60038f558af63e4279fc19903853ae60628aaf086a1a7423f42af88223b84268415782ae0aba6acc7b3106620ea003c0bf1376281c5598d59155601bc24c8eb9155a3cfc6f280069e7f02fc4dd856b10c621647b5882110ae3b5c24c8a0700de148c1e08411081a134427886f902dd3ae655980bf1ab22aac7f1858703c606342cc8907121619bc75c8ab109861d6455b8f238e0e159c39684370d9e3ff4777cf950e913ae605f89bb0932281c037818d0a4615a44318eb590b2217c6f3cf6b0f2a379a6f2c03b0176006c0464d5995663794556856b140e148c05f89bb092e167c42f879510b23dac42b88290c66078c0c68d59084a019c6f3c053152e379c05e80f49bcf056c0e1838b1f6537963198fe30cde1aba6f0c0bf13763e147d944799dbe11e421e4d59955a15ac05f89bb077e010c75c8ed5017610b4557809719bb0fac23e48819fb23c6a193c49915563e147f54053828e0c0c0b740079562014c003832702821f0466e879d022200d409344a587ca11ba05fcf81017d05760ae8880817f02fc2428ab301662ab4249848915562abc0448633094a109429680431e6a17ec3574cf99e6a17ec2ff87348edf0f047e38441030b20b441f40bf830a12ec05f46ed8ade0f047f28fc686cb050436b414388163ad422040d78af61dba05fc185017e281c55986ed10aa20bc1b2814309e2051c0a28a9714aa1d6455b838b0dce07040de80bd01ae15945578d590ea10d965038ab30a46061437688591ed60d940b58303152e3fe47f14365940e2acc1b28cf91f65364e0aa802a86cb04745038ab3030a1bb442a8ef9017e0d9454b8d9314aa3d347d94d93940e02fc55981850dda215477c811d06ca2a5c185890712163f8c7c68183036202bc3ac834f1db62adc373889a86cb1d7c1b28f8d1569356633c84728b4b050c0a28ecb14a90d960c18193031a2a8452a835d0361061605f81850b4a2ac46c98d5906ca15e42bb8ab5155a1b146f382dd1bc20f0455586238a6216aa1b2c0bf0b5206160c280bf1ab20d94311418586ca2ac45038185017e241c485811d02ca339c03d808501120c0c54b8edb1bca13fc054802b055f0abc08d4de58b0213847ac80b31b9317fc1ee43659566281c2918d93030a15a42cf88571dae0d926c9c4cb030a02fc503816519ce02140448aab0166364a6dac43508f5364e55683db1ee9061605f81851b1715ec2d44185817e2acc0c28d591b16188e0a08ab0830b061405f80eb1b92339c11a822f011237946c98db51556188c01a829d9d661f9414e44c1885e11ba0c2c0bf0982061455881411ab13a2e2a2846e898302fc08e84c114aa3f8c0c68f8c8983281c0b1811d030a2ac40338ab3017e16047448aa1098215ac7b64e89832606aa260ca070a46167c42a8ef9017e061c0d780bd0219061655980bf030a29540c684c11b1715a450385231b92167c42c8f6b02d6051c1858a96898304747c68ff4830b2acc2b484cb097e281c291858b017e05146e4859f0982215442c816b1df20c2c54b86dd0ef202cc057804f155a06141e083f707b637826c1c15502353496770840c9a1f1104329872e990b1c1c3a649098a62168a482c5f507b9228e6928168913f084c148489d84260bea44dc2191e4522562ba852b0b451bb67db856b09662ab205fc10b017d0d9637b84d4817f))) (q (q (ReplayFast.packedGroup 6 0x13a60a28f531fb901160228f3489af01bc26943fb897e13a426b888f02da1e8c3be884311320fea447c3fd080e210c44786fc9fc701bc7f14a498a3614a452444d58ade135230ac6150c26144a81dc829088d40e62b78447030a1352034c5f300d140de3378671017540d60a3816a9f8f0f047e350338db61b7457e503187823eca817c4a70b5140b625785a89feb3c743ee4cd587d6128c21443d383263fd209fc3d3027e3352815c6d10e5d40a633789baa04f1a4c6da50258e8219e435347af8f5e4062807c5830cde117a7fec36b02413f96009808c8edf14643b74bab814200aa034c5f10e5d003e4328069001d013e00381dd009d2b4e2538abb8d2e1ab2291c54d0b45013e003804f0a4626fe184901c8a4707242918a991756283c4df8a5b15362b4c0a286df06c60c0c7fb8aa51ec61ecc7b587f100a60ba4033806f040e0c4c55d863304792eae5d5875914252eae5d58759159d2eae5d58fe51fee403c2b4858720323ff42428f1b0cde1584397845f0d860efc26888391df21d6454f858b1551403e42a8ef906260eb41a78fdd030e1d645544fe58eb23f927fbc70d1ed20db47fb4ffda032125c3ac8ac29fef064c19a82bf20352eae3ac8baa95971a5c24f847e958b343c55ccff70e912a661bc89bd86260eb248fcffd0b0e1c1c39985f90b2e064c1b88d0b066e3e2c31f81f10a063e5448dc3bd0acd181e303891a8f57180436b404f809e1eac48dcad1112f1d4c56947ab809e181e3af875915a910ce189823c809f001c02786e7000e0dd4187c6950e9d048618783ac809f013c507875f1421013e0e4804f14b61d7c52e404f8a4616440a2804f02422b2c4df8ad115362aec25f857106061b7403786c502de1e8c3d287ab10863b5c44b84d107f70fec37e4121809e05142198acd137a2ae454c856d024110ce0a281d90ad2403c3af8abd153a048624c806f0606134a027c1450b22165c29183f7204a246c48f8acb15a22a6c25f857106061b74362885d0242047c8108aa5030e1c0c2c587b10f663b5c42388531ed61de4268842d0dfa05bc027880f0bc2181c5628625086621440075025a04a1d7c56650258b2e076480790210ebe2a9c54e858b1df2215480c849709222b045638435101d408e1a783aca0430dc480fc6951a1540761b983aca0370db41d650198ad2167a80bc69308f54056349874ea02718442f985d8a0233d7c3a4500f8ebe2702806c2130471402610182388c63064c3868f3a8c5718ac31885d8a00b085411b4ffd8e0e200a7fcc63f0bb13fd6389833489e7031427984709fe7061c0d74fe58392297a7eac0c5035d3f262c285669ec7061c8024bab83b2270a506c4370b0a117c0d08baa8a473d8c506852315953d8e28e8517141d26fe0ec89be9e13206c3e249bd83b226f2003cf63000e14cc784800703ae3d8a7abc7490e9619e41a78f5708e5065e0cb80dd03753f1606284a49f6b13440c2844a9f6715bc76a818509a13e1642488269eaf20dc3dc81b28ddf1bbc0d74f239df206ca775c5ff07b13b1631984b50851378638987509a4b0fac23d4d0f8cd23fca673c42f10912ade27e851102f12ace02183da956303140d94aaf87ca11b2556c1c31557036c070802a94ab3f547c64a079db606aa41dc3e5107526ee24f8ec49217180c79a4907892e167a442c0c501e9207e1678ef105b11cd641a885a8e5b135476b88570b3d1bbe278846e8b4b3f24223458b86ba061c80544f38a8a06ba193c52b1109059e02d8238817f1c343994007800e02fc4dd8a07064e161c80481671fa62aac2d385a900de14ac24284af094e2ac45568aaf0ade0f041f2842f1a4a1034361881f1052343a0b3c3272012161c05f89bb140e241c4858ab302ce162c27e852d155612642d281830aca063452a8759156e1d242798ffd0ad63f1439645a5956602fc4dd81670b1614b45558499140e01bc27e84f9064e001c483890b1f66130c2c387070e923ff43498f571f6a1a8400d8013011a339a2c5c16709c60c9a0b3cab31562059c29b8de10ad2281c19390090b3e215c76b858b0306063452a875909e62ada2c5c16709f213dc2b480bf064e40242c380071fea13547e386c3077e1cd47fc8f2282cf15a405f89bb140e0c9c80481670306063452a8759156e13cc24c8f85155513ce0a2859f10aa3be4775834f0361059e05f89bb02ce12646f08aaa82cf3fd42b484bf140e0c9c80480070b3e215442b88591dae3dac26a8fc70d860efc7c6813d02ce2aac2c584f30dde05aa0b3c0bf1376281c2b483272012167c42c88571dae13547b588210b0e01bc0b386f910bd162e05f8a070b160c9c8048587000e18cc39a80bb012e1694421816907c63f9239ac66f095a117c2b08734a01314a45034eed878215bc7768fc6a00b0d847ee4ff5864e001c08e8f8c9e47161c7c6803f0d112ad602183dc864f2ad47918485000e0c9c6c58ab2864f02fc19389ba9e47001c5038f230a2a14742918ab1110a2aca791cab5000e3c8c55885810ebe2acc29585a69fc7051406281691fc33dac6ac4fdb81c63b2a7bbc09701753c8e55a8f770ae2001c3628f2315563f8c2bd85a91a4b12bc2538aad155e0f041f28d2509a13c8e0038f229f7f14440de4cdd894633727bbc007017e26ec503806f15563c8e7f08623896a188a6f3c3e5018a) (ReplayFast.packedGroup 6 0x165c2338469190e0c741b0835d018a2fcc08589cc863b2e3c63e834f04aa165c2cc831d14d20d44859431d86460c7419086370b1216641af873f0cfa23a42dc865d0cb615cc39386b510952b662f481f70f8a1dec3e187870b2e166456c873d14dd2b662cb8bf316362b6406289c506c6275256cc5950b2e2c7c1b18ad8963718dc2f485950b2603ac083810b173e321c018804b00e6119c32e8493163509060b981ff04aa31f41398c45063e2f943dd8f2f1e1e1b1c6478243048216cc0048091041e2f041428c3297cb079428385090a1613e40fc81f5057a3ba401a8c9308b60b745ec4bb397662f946688cc709ba424a606c87118712e56028820e82e707fc5ca8173181a30ac34f8272981b304412a863b182e0e4460e8273182a308460f8c0d1776024460c909a981b0e4431d85950b32025c1408c0d0c1a309407580e900923c9c1074c25a1360a540049098984319e42ca8599069e1b1c147828b1e1e025c03087db01d203ac14a4c17982e19e42ca8599051e0a2c04b8061216a03a260bcc110b2e166460a8c25183a308418d8325071e0bc460b4c25981a183460a82550b2e166460e8c2106360e8c1c782db1e4e1e7a610cc110c7609541218f0f0fb63c8460e4c1981e21a9461148718c1a083a3fec107047d05ce0ff8c25172a304412a90af183a30540b98be918320ea460f87cb10e21ff43ee4c198df630620b9c1ff185205cc0ff85930b3202c418b81e317d105ce05a80b1015602e460a8c1d18320e7c61285950b26166411c823f042a03a45dd8be903c605cc04582d9097a17e461183dd01e242e461050bb812e03a285cc40113ad42be3298272a01b0c2c806489d861622725cac1ff04aa09bc60e8c29182a2e5485750b780a23cc6304820e972b2e54606827904ea30ac39e8c1e972b2e545dd90b9185609f460f8395216e16b42d987231e6142e630690b6972b026c2ca859904f609fc60f8c2b072a183414b87df1e5a083c024804d01d203f45ca50b780a2083c79787db1e4142d607f8be8a15f07fc60a826f1852307404d82550a12165c2858599049242bc85a8c2b04fa09e460f8c0d072a29f418982fb18320b8453450b58b2e166460e82550c6e42d46068275183e0e54859c9bd14f942c6302867ea15f30546148c1d013616542cb90af163e42cc6158637216a303413b8bbb018a119c5f490b113a942d62ca8599216942ce2ca8597163e305413e827f04f2307c5dd8395018a2c345f489d50626041c11b50af985230742ca85090b2e142c8598c2b04fa09fc13c8c1f177630341ae839500a2082c79787db052a03145a290af15ed42ce04d85950b3218dc8598c0d216b183433f887f109e3cb43ed820f0532012402880eb01d22eea859c5950b2e09d413b8213183e2eec1ae8af717d2031423389cd2163042c61150af86120bea856c2c905f1406628b9018a1571894854c8510fa1429e02b80e8a14b15642a481aaa137426c14a50a380623aca850cf030cb9427e78b83dd007a08fa84ec4191e2d426e7fa8244a1333c94107509787ca123423750958d1e0fc423d457d8afa10d424f866b07aa117a550c5831541424e20d85f5007a0f7a848c1d70c45221624588849f6b14647da508f807a17d420d83dca08b04dc2704a978bf62a5a721c493208937ee6fd8e531c2a095c7364dfb9c8609641318dfa9c87381c12e8e42822b0b6408a82b8a11b1c1c79e4e039c7e380c12e8e669c3b42348478e1d04ce383a847c26304ca3a42846ce031cea09a4733472d8a2e1cb23d7c5170f5d422e24e85a2a11307847e65087810e421603f802a8c27184c375508388e2420629e859ea0ff1d343a786e51ebd33563198cd4a0fb07bc0f6823aa0f71a4c25486aca0f30d3c33c8d0aa0cf127c833503ba076215a2a0c7b5106a1ecc2c880c507ca1de42a0846ea0e7047483946678cce1cca83bc633085141d610b861ca0e71a543a7874d09fa1b942a784e11eb217fc7af443b887600aa43ec52d10f905ae0a38f6b0fe205ac173811d053e046a838c643087941be08d802aa0db00fc02184e0a0d71a4414641319db604c2215c155038206fc0ac842aa0d33e543a740cd819a03440154085810a01ec01550678d2610d4356847b0c5218bc28690108d331d2c34c874ca0cb126426b506389461a4c35650618c4a21443e2504587820f942b49044a0bf18cc356505d8ac2117a82dc199037d41662f18eb30fce083a593c089164d3fbe0578fee9e1302d40154d839e120f1a0cac1951b0505560aa8ebca0af06340d5505583b20ec2829c62500e621ae3c3886aa0a32e243a98b86a09f10bc238504d8ce21cca762c5311d89364e0ac8d92896315dc2584a398a36149451c4f61a096169c27e84ff1ec1412e2a8854f06f63efc1bd874aa09300ec7bd4f978b1a3e5a823c6950d4d411676a8fb31056102e41086f5081540b62bb902c89eb16341f284f4896312c42d450438a5201bc02950418a52019c029503f80ce108a682c18f087a159a3f9cd050fe53ed62b783c11f69402e0768d3a9ea705247a9900a9fc70f947f1503d84a609fc3888750964f18cc25c842494931b7436d8afe913322645938759164522663a9875f1649223e12b826504c6395212fc25d04be39ba1ffc52114910fee25f83fb1072210476b88430efa22440b683ff0df9)) (q (ReplayFast.packedGroup 6 0x9125c7c9690eb22582110c5c9044200aa5b5c05b00ae0a3258dca77078229c256cc9b906a62752532c0c517710d262cb8599069229940b98093812629f2532c3490b2e16645318aeb14c30d8456b48e9857a165c2c98b510eb22d32425c2bb06691fbe31b865c8fd315642ab8f3a8fab152427c82c105863d6239fc7e7064101160228c7d072631d2363c21704710d262cc834908d30d6c1ac835514c10d262cb859906922b7c1a98a688693165c2cc835106ae29ba105c20b18fd0c8e1d083a318e90b862c98599026a078a16ecbfb07462fca122cc9b074a31f20b9c36306be29aa061c04d10e1024e1ae8b0c80c30b843cf402d81220912002c1ff02e6030c002802d04aa00c40fa87bb1e5e3c3c3de87dd01260182162c04d04210af62cb85930eb60a563b287611719082e1d18ca281270a64076809304fe09ec65c8cc5072a0a5a049cf21178d018603381e504aa09cc04980610416090634f823a8417165c2cc8cb918820134105820f05b616cc121831b063e0c8c66240618b2a1664120809700c203a4075828505020a5465c8395198909062cb8599048232e45e780ed06920a5418d8325063e0e4464c8cc505e20e3a120c6a1053203b40798bca8127313c633869f18be3bd46178283050a314c5df839501da0a52016c005018605cc0ff802d04e609540498c6719722ed412a8095179e1f5462085970b3208b466685e303ee1eec3de8f0f0fba0d2418d8325063e326466282f1064502562ca85990129024e2ca85990d3e024c62f8baf048202545e642418d3e32bc3ea8c3f0506090466087db063e3c3c1a440938bc607dc3dd87bd1e1e1f740498b9b17460af45c887d506922e5c18f828317490af614b8395050e2e92049c5950b321a840498095812e0252049c5e303ee1ef43ee82970bc607dc3de87dd0125090614286a1052e024e14c80eb05b900b61378005018605cc12a82bd0f7a1f7412a82c504aa0a5c016839104aa165c2cc824901260af41cf87bb0fd21cfc797827b071e09f45e782db0481024e65c827d194500b61c885930b320e54022809317450016061817304aa16542cc8469000a026c01682c5052e1b1c074827b00ae2e941ca8ba28d8f05cc061846904aa0014137802d058a0a5c1c885930b32092436388e90fde0e54022809381262fea3f7c2970722212c3f748e987222e8c1ca884b873e1fa23f7cc3904ea328a363c6c70fce0af23f4c5970b26166439f8275071e30d45f5830d03c51cfe2c9859917fe2e940498c9c8d8f19e42cb8599040e18343cf829105b60c8e1c78391052d0af60f281f903ea07dc15e80350bc617a419142dd85ba19f65e380f119550b761c885930b320e7c16e80f11772024c5e142dd8b2616646018c9f012705d40f14045872a0e6464d402d84aa026c23482c5006207d43dd8f2f0b2a166414b829901da0e8c5e380e904ee0124606400582e6030c23481ff04aa09cc00287bb0f863cbc787884f0fd600b402280930b2a166416e829901d603b40798bcb012e03a4024806110e230f2305c63b04890b762c482c581d60a62049c0670a0e13e421186a5084d011612a8045007217bc3298469058a0fdc3638092858b095416283c704aa0b142ca8593053203ac2c482dd091e12643398b6a8b1316542c9845709790b762ca859905b90b162ca85930b3210fc14c80eb097a0b1416ecc5b175a18ec44482451796023c85342c58b2a164c24b848b092a2d6204ac0fd214d024e02283f707920f1c25f856f058a18ec4448243048a025404985890a0e13e416e848509bb18cc21042dd888e209c41788490e0a1a0c33f860b08dd0b166278b9b18be0a5c1cf82351895011616e863b18ad00b6002804308b617ec7a583dd07ee00b43638044800b07d400281f6808b17ec021845b07ba011431d8f4b0f761f04787879d048a000c162814109b900b61fb86c7008a18ec018802d0fde07d2022cc5f0cfa0112363c5e30c0a41840fb402d87ee00c40fa87c10f861f143ce878710a200b42f186b58c0a1892016c02d18be19f620b8c5b0b6303cc14c402d87ee132c122802d001201cc079814117c6105c5f042dd98ae329c44482450d8e2f240048cbf10e20a0461d42c58086116c7a583dd099600b4022cb9b0836317a016c245001a049a002c5ed0bc617bc2d885af0bb600b40018005006200d402282450fae1fa416e8ca717be33241628c97064a0aaa16ec45b07ba137416e8ccf211e2eda26ecb9308362f8a234c1e504aa1f7c3ed8f011e1e07e40fa81f7000600c401a85db0b5e178c2f685e9064609bc122804598ae2f54635845b09ba0112191cbb31995030e061817303fe095463f832304e631145f287bb1e5e3c3c2348c8f05060a1c61987d5178111a631d8889048a2f04004828110e230ca191c0c318fe05cc12a826f191a17a40fb87bb1e5e09ec13a827d178230cc647832180a221c2061c5590aae0d3c76780c2863b0c4c11c424180a2082a061c24102e6095463e826f191a17a40fb87bb0f823cbc400831d18660c841708c7506460b8c63782bf0186324a191c5970b320d7c1ae8351062629f2190c79f041618340288c8f04fe2f0218ec25504de32342f481f70f761f143bd81e50b2a165c2cc827904ee323c5e0821315b20c741908a8b06be2992190c5950b2e0d841ae8af6863b) (ReplayFast.packedGroup 6 0x12de2bd84b68b1314ac2c442a783ae0a9a619c533211130be0e88f60819f071c0674c2b8e1a1fea21dc48108fe0fcc21d4c29831a07140d54c258dca1b8c7af8f390e9911e62b380a3814611e225bc1db096d308e16c82cf0d761b5a37ec6dd06061bf260fc4970896216c80c4c1d8772160460cc14109c130563af876512c90e566e28393072a36b2608c1d907692f662c08bd8981b0ee41de8fde98170ae41694c098a5615d426f4c078e32159a52ac58702821b4c52a4c038aca1cca600c6330d4d2fee2598bde97ef0c4c1da432f865e159a5fac4951f692fce29a83b9077618cc75f4bb58dce2ed2532c587077a13145324beb8e1a159a558c36115612f8e24f8bdf87720ef48074bd98a5e41125e8c7070b2e0ef42628587031a159a5e7c56b091210bc81d901890b720b442d4bc38eca1d644b44bc18ce21cba5ddc1870f5d2ee62c084e0976b054c28947af8f5e06c25cbc58714cb1c340c98566912f0db41d847e992aa0f044ae47d58cf2187c35345898aea138217bc3831ee10b8630886470bb10a9e2bd8fa2808b0bdc04a83b5008a0bdc04a81d5076901160028589008a155c02787fb05c20a9a2c4c2f7012a055c2a4855387c20eb22a4c5490aa6313c1318c108aa709645e7454998fa305412e8c4487c30db469142f786260252170c5970b261d7c44b42a78b2e164c56a875915a1082e691828e82ff004400d80ba82af082c0ab826304d232320abcc1504ce30a204ac157012905ae02185fb1e95055e0028045000e055c0bf8c7d182a09741348c4502d632320bfc005008a001c0ab817f183a09641338c1102d630a20bfc005008a001c0ab826304ae082c627816b9a460df43f4409582d60014022800702ae0d2417b82e102fe022c04a85950b2602b425e82a707c21d644ef8b3906471254597417f8a1613e45da817e85c3164c2cc8b96812b0014022800702ae0d241708553065a0bdc15881f302d615642c9850b0b32152427c8095046e0854191802b007e05f40f181aa812b07cc0ab8005008a001c2ca85930b3200ec04a87d5005625644b088ef116e299424880c503c630645e08bbb0116162444747d582ae001402280070b2616645dc4553800a0114003815706920bdc17082b3056207cc0b585590aae164c2cc8bc3066e154c04d824f0faa00ec0158bb980fe2e5e0f182bc8fab08fc11b8617042a176401585f3007e0b621a4c5970b320e3c1a48bc285ef011405782f705c207cc15880a9064600aa2a9c5970b3225a4477836312510bde0b5815700f64012170c16b02ae00140228007059e154c17b8275046e0b8408382bc85c3055c0028045000e0b8415e416b82ae00140228007057a0c5c17e8157000a011400385930b32078c0d280af021602cc0548323054e0f843ea8b97177205aa5e1cc1f1946098c63f4b978b2a164c5728ae709122b8a3eac5950b26166453a8a79091229ca1f0c5950b2e164c5a78b4509122cf20b5c0450ab2164c28586df06c61d644af8a33005614a40b58c030f662ecc58442a797c6308a0abc0450ab2141c2cb85930a1616640f68201054e055c18b82bb058e088c11781e3023603fc054806517a1055e1008203000a011400383e102ae154c16187d5172e31f4627825b196e3d2c6158c24972f2e5c6228c6b17aa099c6318f4b185e315a5cbc25904c22f646498c8d1e9630bc64146a98d221a2c2ec4157854e0f8410080050ab2165c2cc809b17d61aa41c78bc302ae2f7a354cbeb000a0a9c1f0809b04a6192c69185930a16166427c86a903c605f41128b968d5303fc0858291044e1aa25f5c2a707c208040f68c03008a165c2c9809b17862f465c7802a9787164c285859909f22ee40f1807f02f92ee608380ff1819154e2ab85590672001402280070a12165c285859905ee2f0c17c838e87c30694153c203000a0114003855317e62fec12c826717de301c3228d2307c20c6c5e88bf7214a0b041668bf505ee302c13a827d04f61acc5f58c0917720a9c786832097a33004022854909f20b1c1648bd109c2302c617c4cf18490bde2ac8557066a0bda5e1c005008a001c2ac85570b2e166419c82f704260e3a17bc5090a160bdc1a48c7f1786328a615cbdd197a133c6534c258b2e164c610cb4b0eb22d1a60ccc2318b609746554bff93aa0d744e64be9961a1d645844245825e00aa022c04504892efe141823c973f07cc0f88338857b2fcc5fd826317d1011618b83910b2616645df80450ab2155c283854909f202cc05480af05ba0694083810b01fe300c60682bd0e621fec15f86d11e6a0ce421181f1005630645cf8bff190e0e8c6554b9f973e0e8c5d14c198a0e142428584f91dd20e8c6534c1783ce3bd25ffc40317fd3036283850b042a0192601c5590a160ac408d4bff8b2a164c4b7896b091225d25f2c7e703f52f8e6438263195501161c885990b2e01141228be186160e3a5efc1f104a6173c0154bcf84ae30725dfc1e305b9082e65b8c7d04ca3072022c391008a2efc1054bcd84561aa25e1c26704b22f0a5dfc30b069101160228bbe97972e940fd4bc98eca2c925e1ccc31a46314a5dfcca318fe0e7c64e42438c76090a5dbc6b305552ed6170817c9767061c7ee4baf8a4a390a5d6c7990f012e963c387c2972f02541484b91934a1d644cf43238b2e164c5c742458646)))) (q (q (q (ReplayFast.packedGroup 6 0x10fc79d911b03b21c1c2c3876522260d1439990c52243194c5e7511b887e3cec0e9876503b21d6451b808915d605144b38bc30b0e2d2c39b911b0ac21c347ec8b0d030e0d743d78485091242545a2511b8eb207643b28b4b0b0e1cdc4b38bc310061ccc36586530cc2176407f8bcf168a21ec436c3f110d902260ec8089200e446a88fd11b223b1d9455cc7070b0e3c6c399895512a62ae288dc7590eca02cc59e408983b2401c3ac87650ebe2d4421f80891e771b4c0a08f3b0e5d02263af87590eca2d442b585211696022459984930782167c42b88291dae43ac361872f0ca6111288cc6270849022621f830b0111445e249848916622d0c7e58561101d3df628281511ef906060c081b6a22b17ec79a51138e0e25744ad8ffaa223064c5cf510f8062288e2f481fa83ef17a40fb4a1786020c1450b4a21900e1f420cdca23144104b6096819a86af05241ab81b4a21b1ef40fd4a6986b629a2885c4b30d5544261a9835b16253e862bc8fa087270e4c1cc8dae998702bc6615107872a374252ac0b302821b4c79d8a54a20b036434b886ca2070f94243840ca2030e0c68550ff8bf617e426f508983fe09241394ec38a1a13f43199088992f051476181ae811302243198c97164d43f602b802aa18305140a48a18991f2c448608b168337066c64750fb88a62aca87cc0c515e93bee77d81b2988316046204ab1830e2ac287bc0bd036543d62bd8e88a1e73adc21e50638782418c5574d39818a34e2878cba70d26129c2a6854f08f614343a44aaf890e2aba643c571190d43be2808566a1db0c142744f238bb2198c21b824f0ca12026791880894c312e4357436386c62982831d06321cd43ae1e090e6a1d310bc86650e78a3615bc26850e58e0e3fea871d09b1f2943866658566a1bf09ac78650dd84aa1a221bfc6e706fe37820a9c153062205f286dc15301160c4476e50d98da21b2c2ec50d7894e225286ac69708fd332e3898ccb066e434e327843ca1a3122c76a50cf9dc6159a866c48b08dd3f1624a842f1f89432e2818748a03f0e0c80f48198a562062266c3bb0999226e2538ac888930c2c44d4185830a1122864c3bf0b113726295906d1b91431e31486a6a18b1c1c4ab89591ff5430e38388b5116e3fea7d8cef91f6143061e08b20a00f1b9c8034efb9df603da5d3c693094e40bc5d385a289db164427650bf8dce1d22276c42f018a122c65f81af09da42f642387b0a17320a41df84409d6b0f9475a50b58d2a0a32859c42f00f13fee2c38ffa9573343c55c4c9f8426327a611c2d90bf2308a857c2150475429606882151a460a327fdcffb18cd2ae638385870e6e2ae4401509b8daa3c1284cc7750f9d422e383904ca11302242145063906a20fa236c42f105e2124276846ca0c34184584835b164941861a98361169d411630d823c980f174c2e783bd180d40f61898ff0882f106420b8c96a01f1a843a44a238782288a806ca9707b13fc60ee83b4822b04541684fdf8be208fa7e3c5bd0b7e1c6279dc58109ca3c1c79d8ab49f4f16ec3754e7b9d5a39ec1318e249b9314ac40c8dc90b11333e0d18566889719141294445888a14f4225437186e2333c2d34905882e2412643c51b1f4d086627f84fd05f2321c10c4fbb8d721c621f7c3ef0106109a5ffc0c508dd27165ff836106c627127c3cf871b993eae2de85cd0dad3e1e6ad816519d13dc60a28fd485e70bd41798512998f16041648cc69ec31b9c3a74f4b89f2159a79dc5f90bf61392512c34114493c861f784289e2b0dc482a4f0d813602ea77ac581198f3c1c6634ef38bf21b5a767c6931d9d0fce1f984829ddf1c1c3994eed8b02159a774c69701b211fa10cc21900553b46072802a9d9f203c8318561087218b47774bbb86ba2eea0b3c167047d3afe5af806f13f1391633285d882cf059c0464e4383fe40326e2c213170a1a5c1484d218d261c1c7fd87489a0b195c2234cd185fa0eb262dc4a318b505660c68ebd037e025c0ac4ccf89fa3dc2666c1d5026a3e1a040c1350a5e31ac78a80811db5332e2cb87131de60cda664c3031f75331e78b84e4998b07b416741378a5e04da661cedb1fe1330610c823c94d30d5c1a98ade88d311a45348a6e997f10bc06281af1a4211ba65ec353028a2ecc45387d2983315ec2958c1899730e247d54caf8c5218bc7af44e38a56138a653ce0904be3912651c3830e26064c7674c9f861632760ff823699370eec26285129933008c2648d04992f221c11f4c9397b214bc6e48136991f0ac4646c14d0235321e0f981ef05f1320e7348e73099e35da534c35314d131fe21484230bea3cd2635cbd90b0214bc09b85ff20da0f72633c70718c71a543a44c5f831e07cc15c85d31db501e625f856f108d01de03b800100f1316e34b8d2482f30b6416786bb057102060a8808102f1315e18b8176826f04dc7824c53826a0c5c0bd4ba99f1a04bc5d44c458b02064c620c141035518c67cc803f0e1a3b4419b824d01750df61be8630987f15ec29581411eb10e1e0ad83871d7930f62b78fc682b30564089802a94d30d441aa8a689877028481e40a38a9a028a37ec5191dd91bb628c86ec86b314a437e422183de08820b9c35902e51cb62b4872c9873178c0fb425f84ae097a029c52900a530d62bb908a947314a451c480f8b2e203a0fcc1e503f1) (ReplayFast.packedGroup 6 0x15ac20b8581036228045298899092e05140c3859f10aa3be4417858b176606bc3168aff069e02f46e241b18ad614840d889d3144e25144a18497028a167c42a88591df220bc7b58463163a1a4c7678b1100de014c56e86e706ea1d3a231c943128a3f1406284f3162206d433c852d0c660d3c3a786a721fe30920d8c56b030e118c24b859f10aa3be4417858b036218b6217853b818a1bba231c56b1192232c23184930912279c76789f288c7167c42a8ef9200e162c4e5441782d2110c0ea80890eb21d7c2cd84171402294c44c89bf0a75105e2b5843f0ebe148423189d3144e25144a18b21092e167c42a885710b20c4c77c882f1dae20847b58417163a3b3c6478b1109a201bc37a885e882f051421f8fc5018a3dd42798b11036a0f8c33c8633069e1d3c35684fd0dce105c213904115b9118e2b581870c5a118c24b859f10aa3be42c581b1836205148608a450dce0dd480a41b1835e06c405e834f200e2bd4349830f861e1d3428685610905118e0c388c9119626ac4fc89f3028a3b3c4f3849311d2118a316c1870ad610bc244859f10aa3be4417858b08c6031486684f1035d118e80389ca82d3110c0ea80890eb21d7c290859b08c62804529889916f605140c385850c5a216c4c28b85086a127c2be90950de62d9c03781690f6606bc05e90d482d326944d188211ed605bc0b486fb023a103c20883e3077e0fe47d684e4930b05143ac875f0a4203140d787b51df2134c41a88550cf23edc29e9097125f2d9c431c4ad20bd216e24c8b670de7069443e462d830e1d640ea875f14a605140448a01171614ec31687af0d9b0d3c090462d8eb21d7c2488499170a2d9c21a8c5a8a771d643af8b8b030e051457f8a490606162c1ae87b30f5e3dac3f8849900a60ba475f8b6688c7401c231844303aa02243af90c10a7627b458b8a4115e2162c1ae83030dba1ecc7b587f100a60ba4033806f040e216c5aa453b88860754044875f125e14ec57a89f3163a29142c581410f6621f47b5904316b514ee3af80890886075449786cd2182148429d80c50de613f436c862d10c62bb456e85411fe5218e0628863144e2c4403783e51fc2014a431c5210b161504431858b0f661fc47b5885306ba0c0c0298d2705d2019c08e82071eb61b0c189823d0c3e0d62379c75f0112110c0ea90c1125e1b3429d80c50a4218b44c28aed14322b740378187035e325c3798540930b0314316844303aa1d7c2908985144e0c0c588806f1d69261606285210b161ed477c883510aa420c33c901690c718b451d453b8a4216444e989cb0b161b740a08ef90f7221f442a89e70b3e0f9429d88448d9b1b34431492f98fe143481348638a4227cc58e8a450932061c5ad887d15ea0d74181811d1ea51b36248848d13ce18b60a0887c88c7401c23144d38f6a3be441a88552105118e22181d501121d7c860846313da2c5c5788987130a2dcc0c3835d0f5e124424c8b6d1d9e2d52231c75f08860754860808908c6272c497893115ba2be40c384d32032215477c906721f206ba269c49109322bd43668aec88c71d7c22181d52182022426986ff1776143463f862d0dba1d7c290859d08c6218c5224bbb88860754044875f1d86409c316cbbb08c218b483b89d31642031480c902390aa3be41899023036941de18186dd0a42061c2c5835d0f5e1ecc4fc8f6b0fe2150402982e91d7e2d7a761c6ff0dba1d7c290859d08c6409c7618a44a04f1a4c80bc3790e9d3b0e18186dd13e62c7424c858b06ba2d6c3d98f6b0fe2014c1748ebf80ce081c42dc6330865118e2c8849113a627e40c3858b097e1ec43d9877908c6211a269c75f08860754860808918c6143463f84d30c5b289c1ae885a89a7143463f80890ebe18b42698bba98ff10d424f901697772c745dd8b7c91d30d743d744d38606143427e852109a627e459080c5030e325c03388e91d7d134e181850d09fa1b742908591097e15a480c84d310aa019c77c88430b160f9458888e98c6612b4214462d8a1a02243af84850c5a409c431462d890a02243af8491091a23244f388cb0a1a140c27e85850b2e06842b38437089e3e54316842090c7121428684fd13e62c7424c858b16b61ecc7b5805300ce41da42dca271356292c522818709221eba221c0890eb21d943af85210b3606b44f081e316a22c2c2218b3b092e15ac2cf88551df2162c42d44438ebe1d643b28b510886216e8038ae8901f15a480c886309222cc45a186cd886a203a221c1870ebe1d643b28b5112c63054290859102921b742c5835d0f663be409a885508862d24297813710fa426c3668b311e72218c24c853b0a821de45a183e3093e36d2221c591097e1ebc3bc848509220f8c8138b4281131d943af81d9218a02240598b3a811302243af81d3218a07643b28ae90eb22d444b188e9146a305422184c30b02216c0c9871305ee159c37184fd0282426c7ca8f390216190c355485b8ad62c2c2c58ef910aa445c7db444383b202243b2875f218a2ba436e81d321821d645a888e90a4216445a484bf2236064c38982f709fa140c28684430a9a447c5a184892032215442183e5166212e4761444383b22d242b5843f0ace10b4083810b015e31fc59884930782406442d8442a23f12a480b511b9616061c1ae91170f5d444e21b8f94a18b43140ec911ea18b)) (q (ReplayFast.packedGroup 6 0x4dc7ec8b4b212a307c10ec3c109462cca0d7c5210ad6167c42b88290b0e1ccc39886530d8611141df8bd916961cb47da811d21b62cca0a9c3d50eca04843ac8b0d030e02244f181ad0b36078c0998521092203142318b3d1e361c2c05680b9034a094c10e858b035e06cc57584f1069e054c42a882f08e619e4109828a82a712443ac876520322d2c5ec83cd077e054c599421d9df2082c42a83e520322ccc43e8b4a82a70f9424887590eca14842cf90190a7a2d2c84b852f10662084206806702a5082e3da8ef9106a2154840846e82df165484a8442824304cc7fb83d50266161c0448759082e048446788cd13ea165410e81d507aa02243ac8121135a105c4fa89d5119a233c09985870a4227bc2b5816f0ac2082c24290952005082e2cf88551df2162c2698bb282df02243ac812107aa27bc2b581d5135a105c4fa88cd119e04cc2c385210e661cc4334866102de121424989e90d9621ec2ec86270d5905be0a289d5030e167c42a8ef90d2e2ecc0d7834f017a082a090c417026607541ea85870eb20484514894712922c7c2ca816f043b19bc78d8435093e26ec2ae85650a5905be3ac8b1f0a422c642b584970b3e21647b5816f0ac208744df8ade843b014c0378c5b162505be2908b19092e15ac2cf88591ed6215c41488551df22c7c2c387330ca6111c2a2842d07d602f466e86cd1626410c56f4121882e04cc0ea83d50b0e1d64290818708da15742ab85610aca1c2c090866f0e5e1b0c05b80ad01720694129853f028a0874242859d0932117c1df8a9708ca134441c88411df21df40d78fdd01de0d3c668816e88cb2f7c2329095154225ec43e899a8a7f19bc52388e311c2127c4dd852da12a2a5c550421d8cde1cbc38485650ac2155c2ae81870a5a02f45658993132a14fc2c58fdd15ee0d3c0ae83ad05120bb410e906e8a7f3be442a90190cde2dfc4c989950d9e2a8435490c68a5b051433781af0f6a3be43c9885501ea40640378465093e135e34b86aa88cb2d7443e8b7e824314fc23685610a5a02f40908a4711c6238434b848307e23f6433480690d4d04860c3814508ca162c7ee834f0afa15ac0908af719ba0eb457782fd09ad15f60908af28a5b061c29083eb148615ac2cf88551df2162c29681b287d714840a283eb035d11b678d846d0a7f121424b849916de2d5c3198aba88db161c39986610ce2061c29f80bd08da162c2be86cd148e1a5c1b98595051e3bfc1298483032243ba366c6cd1fb915f650d8fdd069e26f229fc18708da162c0d781b3028a14b61a78121143511b678d84658a420fae77c88550b3e40642b583ea882f04cc0ea83d50b0e02243ac85210b22105c4ea89ad030e051429686ff0ac211b44f7866f0e5e1b0c0d2853f090a1674246845f13d20efc43e89fb097e134441c8ef9109211940d7453f828a27540c386d313f61ebc1a78121138911b637f8145030e233446785910ad610bc244859f10aa215c77c846d00f2162c0d78fdd0cf227ec4e680bd069e0a4410f8fd90cd21b3c397452d830e3c6c4f7856b0912167c42a8ef90b163f74269c6cd1399105e09981d507aa161c3ac8521092203142968a29028a15f420b866f09a606bc29f85450b3e215441784f3212e19e4589862d895a1aaa20bc521028a03142488417163115f62488f1b0e662c64329856b085e40ec2cf452d818a04cc0ea83d50eb2061c2be852d0cde1cbc36186ef09a61b340d944d38cde124429084d30c5a19e486346ef830e03143ac86ef0b1606bc0a28a1a8ddf12443ac85210f661ed477c84d310a620d442a86790b3e14f435586a7212e12b430f8aef06b228f2316c4910f6a3be4269883510aa19e42cf853d212e19bc35586a7095a01a44be897b1fb114b6290818708c60314248852c8afb14840c38463018a124478d852d948605140d78ef910aa40641f5cf3b16e90f5609985970e0e0f540c98a65173e3fea1eac1330e0e1d9454c83d5126a24dc7fd43d595320fac1ea81330eca148455c856b092e167c42a8ef90b16319c2c386e71252249c6908ae487d72a64099876507d614b2238c7490e9619e41a784d3036614fc2a2859f0e6a11c2296c937126a43921f5c3d50a42061c1f58463892215ac2cf88551df220bc31643eba23a04ca1eaca99026602243b290c282d315ac483413381121d643b2875f0a4205a40998a0116a2075452983d5170a0fac5bd856b092e167c42c8f6b08c6019c0378b67094618cc66a84250d5e14b488a8313008e08fa1f5c5950ebe1d643b28b51134a268c0c98585086a127c84a83eb16ce126403784631ed6216480c8b8b098615f4867446380a63ff457f43eb893e10d484a859507d60fe4221866b079e26ea221c5d91dc63dfa1eac1450ebe1d643b28b510a42124406283d516f6105e2b590230b3d0f5624881450ebe1d6429089850a7e167c42a8ef9105e13cc41d8679125d04ce0b4902102650dd629f859e83630b9c3f981b4826705a409980890eca1d7c290859b035a27840f18c1515d205241ba8b3b0ad6125c2cf885503622d0c349910086eb1c4c2cb81930b0a0dd45a1843521de31fa1bac58502662ba40a489630e26165c0c98491018a06c442a880f0b3e2d2429e84c317b23db42b383d5222506c60628ef9105e06d483c84f282d302243ac875f0a42166c22181d502d2) (ReplayFast.packedGroup 6 0x1d9c2dc881b048e07ac0a582090dc20fa476983290656149403584950c42103c40e87ed0dee0ba241dc83b15e6369c12c8dd895e7099c12d8da29313354c77a8da906fa242c6d2483b9b3a36e4318c2611b5d0df6267803711150bfe79d8f4513de1d845bd858705fe2a1c7e982a716ae290c03781450c621f4c58c87a3130a3da477c882f10762dbc25385a309f62dbc2fc876116f60bfc543898b13121b2c43d837d18bd202e2c380be8c630bfc543876116f61d9465e8b7900de3f4c5ab42ff85fe072c79d42ff9e8a06343b08b7b05fe2c641c0863085ff0e1c5798f2914863d144f7818d0ec22dec2948305131626241a88f8d023a00fc09782ff15563dac765880b1b2602ac561833d05260e9a7a2c7651f022de2794cf291e771d945bc4f298ec207345bd4c5f96de2bcc24080bd06ad1bce0eb8c5e894314c425085231a4901b641887b10de5003e036800e9da300ec0464ea99d522322761c06f091e03d23dbc35306021edc2c54ebf86f20eca75cc097206d3ad62c3908a80fb01f47f7421d8b0e1b4c0a084e5043a3cea754c839105e2aba0efc1df18bd3a2e29286c520613786043817c9b8b161c0c98f29130927de38387fa8c93161c38381c713ee1cca21ec649087934a627f838a920f17844834d2183321c4c1c283369a0b07147654d019b3a36bc12e8d8e817f19c405f450f871a039c3a885610aca120c28781c299f3124c80c43ab82a23f6a1b5c36b0755337677f86451a52094a19dc1f303e20cea62bc13518ad300e074828c976b15cc6824ac58b2e2ed2476c18d11de23b476d4413a1e6159a04fc09f031a03a21facc6b07b50176209805d07e927ee0f781f1051927760378cbc93370e746e8425f9336223c12f8e3c9337380470b825b1be9142e285899a936b1bec37b8ea8908b19a481544f587ca14a427a88450df61df457f47378e0e15e47a287330e6e2b120e3c7070b0e06342cc81cb1a0213dc27e84ff0e9211e476540cf838e033c66148c1918227745fb88c1136927e61bb83b086f70dec0e4818d209606ac0acc13d02b12306460876113f10e2e2bd89fa82b70e2c0ad49fb8396169a0adc15b123527de2cc818d0ee526d64ee81c903ba26d404489f69187161c60148c191821d6c4fd48c1918623048724cd5895e3ae229cc50509ee14e2668c66b0bb10e4e88383950726370a662c2970fbe3cb41904c8f86da094a31cc5f507bd00b631c802c98bf14cc2d540c788ce031a445c6b30222222a62dcc15187b25843b0899e8e7f1cfc0fd43238646277a612cb2f091e2d025ddca910ea62a4a5d2ca510ea6293a1e6c75f07992a8655087590ebe2802550c9ff0ea627f23ecc7d9006a00e46c247d99aba00dc70845ed8bda00d40fd478d80662a8403940c781222224063878d0fb12e7e2f181fa94d30b7c5344b8b8aca070a590c1d91eca304217fc2ff20692c5e3498f9520212bfe2938f8895f315ac24b8fb695ef0dec4de4af5887e132c1e08ab319c904fe0f08fa2810331ac09f808095bf04440914acb87da109a55dc027003202ea00bc025002e02ea55cc5ff15692a865d281f894d33cbc7a082c50b6a07aa0dbc18702920d740db4159834a0562524c5e1182e0f1c40987c8943717bc8864a159b22095c6d149cd870a0664389859721c1272e0cc87131eba09fc19b49c58392063462049bb8c9a094a4d1c599031a14fa4cdc565031e3df20ddc18d1eee06ea4c9c57b0b4506fe0c681be8dbf1b7c17449858b0e02fa4a3c6a90d4d14ee4178ef90a7524be0e58622836b21540da49278af607742d3491b83963af2483c407078d14b629682d28367061c1a981b28e9703943a5480f901e0d841a98b44901f2c141ad8b1e89d713ac3ae8763171513ae5a4875516950dd640787550ec62cca0dac1b5036613ac1ba4137905e3be409b48e99f2a319a470c19318bd11a653484688147158c05148c98a3230f21fdc52707f515062478540826302bc098483b891e20ea451c51d1145147e2438fe68417147c24c80c5041521f67dd871910bf1afc169420b87ca082a42dc4910e5921262c2845309c1203e598875d16cd1fce1c18de08f57085c11e474b886a0fca39ac36d13791cb64178ef9018a1bce0da81b309e23a2a377c145036916562ca8435093e43bc6da4417862e105a30cc6190dd51b3e38385871ff61ccc0128017206d1b362c589288b3b010c67c457d8082437a2abc4fd183a438a29fc4c5123514f614980f68a5b1eac16744f389222caa269cead1cb2096c739447383e63312236c305142911963ce8816882f022c76e43eb886a2b2a1eaccaf0cd61a9a1e6c75914a5037e06f8ed0843b116c39741af8a1a01920a9c81310d104de06284f309e211ca099c43509363492090cc3b05150226099858701121d643b285210b3606b41ea812103c62f0c4b389e3026e1c340c98f1b0e662cf432986690cc215ac24b859f10ae20a42238445085a10bc1df8b4517b205bc10e8b4a826f1d943ac83d5011204844f18967178604cc0a98b45035e2cf424b8136835f161c3378435093e26ec84a8f1b152e3f6209bc7650eb20f540908153168a2c3404489e3178606b42cd81e30266148459e856b0b3e215442b8ef91dae162c57581af0ac204dc62d8b33167a1cbc3618c6b21d62d2a09bc5610ad6259c32987290cd2))) (q (q (ReplayFast.packedGroup 6 0xece1ab860707c640b4561875b0766001a481c0070eb6297a458c6f51f6522be03787a98ade28e22a1cfcd09fe0dde1bb891a87b315043bc85431fa90d5e1ec835712050f667c0860686af181c1ab88b1000e243c7c88761157a0f642d1853312260c142d490f10f5223fc0e58a5c87b3181c1ab88b1000e243c7c890f10f5212ec48183d90b421d8455e88af12260c1447f8af287b3181c257890f1f223e8c4898607064e2434458800706ae0f8c3b0830507b1244e458800706ae1d84508490f8af6181a1ecc3d9159a0f0455e490d9162001c1ab87611581240e458800706ae1d844e048ff818a123c1f281451fc22bfa472c531124d0f666e38eeb07b217d418f48b18c0e077454e48af854e181a324c607112a013c2d443579536181c7c0860706ae0e2c27b864886af0d5c3038579174e244c48a90e486af0d5c3038fd3121e2434872435786ae22bc06288e486af0d5c457c8b1115e43921abccb90a4a239424783e50c0e0a9c38383570f6a20d47e2846f0a8a3d5c27e86d91ef215040a28a0886af0d5c47f48e783de07b411c485b8a663de2012c01f004a03a44fd46078c0e240c0ea8a9c8b07160c81441b5818a082c42d81b4876707241d946079246239c30343b386ee0eca3b5c76b051d248e473892307222a7410e804e875f0dcc1d748e795361d944734a9f9e0607e254ec3e30769102e2058832920f00cc4834a9b9532001a48ec6870ca1239e48e88e715a1296e010802902be326a507c13508e5247648e83e30ec2001c0ea8ebe923b401c3af8a0f15362a7452d830312392a7634a838d1e921d3428887610aca06f40e48006923b407c5528a0f1536248448e83e3030e0d743b08529000e0de475f804f20e613a251cc3c10a3d24960a38afe9203188c7c88575009d23fe48088ff21c9245e2518d24837706340dd803f035520260ee8006874f20241d3491195921d4c5634823830e325a3d4c761158d13d6257889487c70c2c1f144118eb610421f1c911054e0f8a208c76115a90f8e48882fd07c615ec18980070ec21d6c54e8a1115aa1b740a385291f023e445d389c1157a2b1c0378aff0b1a0f9424784f50f5212fc4118acd081a0efc60c43e392220bf4189800707c6138c7e9875b14722a7c5098acf157e051c7c089c319aa2bfc0378ac30f4a1ea41e084951dae208c87386f508210f8e488857907c63e2c38384fd0e9a168c35087329223244448b49239f72001a48bc917154e2b4248bc925122e248a492c76312470c4c00349198b1a123c03784f49207001c3b08903122f1d9456848d18ad6167a1f1c3e311a22446189800712073ee43b288e79242247487248d187c60c4c18b88d1000e1d6c27189031fa2239647288e721c9240e52f8acf1fa62afc50981cf138601bc26581cb19aa0bfc6f28af491a30f8c18583170626001c2bc81ad0eb623444928923176e0e3a468c3130e0e0e0c3fd88d11232245c87248d18e0e0c5c003880312061b0c4684903835a15e45f790e491a323444818f511fa63c6c3d8890f12223b5c8754bef803e07bc01281f10d2a2e9c7c08c02976f1c347b38fd3108a3ccc39982c90d9619842ec82170c523e046f2823a87c70c5c1f14af3871629721f1c3e3154f0c4c3b0800687c70bf4508852915e60ea400387650eb62b4456a901f07120e345538a9d14ba052436e8f11197a1ecc0338f6b07c62b3444a84bb096a2eda1f1cf110f663dac2c884bf0ef20f8c7c08ec5176f270457f8abc95e70c4c00387650eb62b4456a8623203e0e3455e8aa714ba32f40378f8113810b567dd87190d7e0b52482c453120928562fa8ab4936b059401780749313182431290a91df918f6021863d0d111f5e0f4809100961d9a359c8111e821aca318c7d704b618c2485c609080e179c8558c16865300dc194481d822229a23ebcd9d04ce368a160ced3006e133c16047a188320fd4046479b87ee114c55a46b382222eda310c00b024516e602183dd1e0e3cd2232c8690f7a2e7a1f4c1411de90cae6f484071bc50c7e18f8dcf0df637aa18fc6f70dea372a0a5c5cd0ced023e047814b1a02096450a42c188ca04a2104c3f70119052e0478d9d1b1a098c6d1408f84aa20ec02085fd01760644047814b1b4a310479a414b811e095441d80410bfa02ec6d1819104120b347c681ab029619da104c08f1b52095402080bb012e34b46ce8191107617f455d80170412367c1608d531f1a3bd42678677118218fc0768cdf044a0a32104cda90bd62fb45f7809d032217f412a8041053e0c7c33b85c50c823b942b385810352354c4c482d3099e082218fc1911f1a0b1c37b8da0811f023c16682c7063e09646de86f71b590c7e6e186f71bb9023e12a80410176064441d85fd1f1a19dc04781ab029716047d5408f907609542fe8041017606447c686770c7e190431a85cd1dea242c0478db304b2374a047c1911f1a025c047802302960c7c12c8d571a6636fc15d8dc31bba133c46080ed19c608cc4da431f9a5e35546dd8dbd1b5600dc26782bb1b5e36b419587d7048e0c6c19e831f06820ae46d8837316910cae796879b064204a46cb8165044a33820a5c191053e052c6aa8dbd0bd60df426783391b5e0b4c104c34306820c4c583414b811e09646ab8ddd0d6617ac1db81e9006e0444267812711821e5c3d08f0f1e82) (ReplayFast.packedGroup 6 0x211e0db880983aa3e0a3f4c0c51a75181e1ae90071259172654c81b68b3f3ad42c38019098a165c7f687070d110e1e0db8a99070d150e3af88fa870f0e1c0db88fd207a14d63ac88f889cf23f43a988fa891b2e443a98606874f1d644d24387836e0d460e489f88697394472082631bf1077e6178543180d06de0db876506a2077c0db838709ba23741a583b909721d6c4d086e71e9a23e465e8067187a10943bb85870e0e1a7c399434b836e077c26e83fb03be0e1c26e8351074e0d2c61e43a7836e237446383050052009c01088f903c603a4062830b1a610e1e1a881df036e13141dd853521222b141fd435183be06dc014838717e6137449688dd142e0d4446384b907720eec3b0899f0eb626845e888f918ce32f427e903e86a30d443b0899f0eb626845e88eb511f224840c380c5067a0a4c1d343fb8eb626821c3c765036d082e0628efa83bf06dc0148019004e077c2468f8104160e1c1fd8eb501750e1e15387e90a620c143b0801900420a9c04683b91196266427388ff11f6072c8168ce50782261a105c57b0b260c6c262820b07f640b40d08c068417082c1538808841700a41c383050b3e121c105459f917623fc47a420b8b3e0f94105875b11f90e1e2bd802903960e1c1c585a909fe121476580bd07ca211c237842f0b91211e18288331ed61d6c4678925126520263ad88e28fd31d8446f46cd8ce2013a324c75b0ec226922e4c75b1315167e3ad88ce891b077c2468f81117112360ef81b700521d6c3b0897d12f20fec0e38eb512d623cc027848b06a6061c06282931df5077e0db81df0eca1d6c61e8bd11341077e01481b70b1a174c2eb85c90b821d943ad8c3d12ea23e44d0852507ca061c65c8c67125a13f436c81491d761ecc3bc84bf132e1b4c32441b780520ee40db88b70b3e23540ef89610a422c9c246895083bf12ec0ef459f836e22dc014859f1f0225822cfc3b9164e2544294848d891a02cc4aa856b0fa623bc3ac859f12d2215477c90070d991f4e60a8bd117851ba62c482cd181114c62958c1c836f0c6c0148019098a00840db8b8f0b2613742bd89510a4a123c37488ef11da14c40e58c07017219c47e689550e5e14ac361895d0fd23eca374c48f081a0a9c46a45318af6164c0758019098a009c01088ed180e0fec05d44dd87720eec26e41b7836e1ba44b044dd8a6212d426e46e980520a9c2bd88d51f22254424786e912aa40b40e5840d11dd1ba6014857b1f22254424783e5054e235410588ef0adb0e2c27e8f488417061c0a28cbe836f00a42b68bf312a21d7c4b2870707ca12442cb83bd098a161c5e8856711de060c062820b1eae06dc37389288adb15b41dc83bb11aa1ba4033806f12a218cc21384fd18ce30522b6c56d0ad625947f689548dd3235401484911f6e21647b58053200e24a2273c8df00de25e2036c56b085e12442c68187018a01b423184e7108d1a1621781870b1a236c45688e300f21ec455844ed828a13b2268c71f09a11a0e0148027004203ac24880c5036a022407490191a6e12b44b8453f89122342184c5930af6064c29f4029805225641848765131d0c26014895906121d6c4ca43098af6164c18488d9005225643b0899114ca2f447c08f91127a23dc45f89dd12dd0fee2578bde875f064c1c743098d0600a43b28958805300a418489910d0a263c1bbc59314c90c261d7802903ba15ec1b887d280530ddc4c8875f0ea6263c4ca8029185e23da014c37713220ee460c898d0d8a174c2bd81dd061224ac0a485910dba00a415c82a711b21ba4181896f07f60474189852c86ef0ddc54c899486ef0c24495893d06be1a144c78c3311b214a41818019004e077449384ff06ee23dc0c384e9023a3e347d087a5a06e230a342ca990d090c26184898f10121e944c8480986120ebe3af898e86130c241d747d38ea626521d7c1dd075d1e967cf86858eb22652341c2a7131d16ce34185b30d090a5614a8b510ebe2d3a324c57f1ee6137c1dc85d88c0f1d7c4d044cd8cda3912208c5790b450f8e2ef840706510f4627f892687671adc7d386d686d7079c306886486af15042c541e1885210941e884cc82e3159c2268688829f053c682413f86120daa027c3e30c0e244c303813f009e0d5c7e98abe827f013c1ab86070822001c0b8813f157d05c61ab8411000e013c3038753157a04fe48081e10c45013e1ab86070766243409f816102e2104448890d7009d05c609f890d07660d5c30386490eb62b2486b8acf039605c452f806f028a32f43e98aa90f4a3ccc7b48ed705fe1b0c87546498c0e2024486413f921a0ecc1ab8607121e15e409f8a1312061d6c324413f86ae181c299813f0b46001c3ad889a921f0d5c3038411121e0784003490f86ae284c3a98a10921b181c1d983570af616a444d860707c6244a481c607094e282a1d9c3570c0e0f8c15389030766244c50949038c0e15ec242848f02e216a21d9c60707c60ecc0b8890f06ae181c208875b1f42270a0b8c3570c0e07740ed8171000d0ece1ab8607081a0ecc0e581dd120510360378525028a379c37d88fe876701bc1f28525121a20cc410840d122a181c193835707c60ecc1e08913159d2456303832714b20f048168a56921b0f941ab860707c6243452f89138eb6243e7f88006921b181c2bd85a709fe3b2c05e846f085e)) (q (ReplayFast.packedGroup 6 0x7ac1898c490b62303c0b28b990feb08cc45f41eb97a6311c088831318920e444698c2d05be0c1c3fa87f71e5e3d043cc81eb15be16d4000821091a70c4c62485b1181e089c45f48cf89860df462a80b9110d22ee0ff804e91671be462e48ad8e4e0df22d8c8ad116631242d888d3177a00d445d8c5d119e1eec79790b7045230b2469c035117631742d888b3189203f45f68175119e1f14428803b10ca3dec0f783f7185a23462f186090c49231e7698495065122ee2d888b3046a31222d8cc43173200c44638255119e1ef43ee88bb0b62316245dcb9911a622ec62e86a31732234c45d88d118b9234e5cc8031119e1f0c3c388b9177a235462e86a31732234c63248d58062233c3e1878711722ef43e288510f763cbc2f186b518ca0a1460b8c2c91a3234463248d38062233c3de87dd0f763cbc463825501861f2c616828118a1234601888cf0f763cbc4598c49018608ac61648cf918e09540fa48cb8c22232a45dc4c31175173e20385ce918f310c6268263009d22ce6268c4304c622cc3de87dd118d232e26384c50be23fe2463cc43189a0e7c14b48bf8df6317245dc3f7080e102462a90fb18b122e602580ed00e522de2f98364916722cc26185ef0bd231540b58c60916707ec01a88ad97a6226e0d28bec90cb00ec26284c9012e43f242ccbd702ca2e72423c4f71e95202e306832114421a023e9c2ff16791dbe2618eec852b0a543b787590fa51fa653e875314f51f4e3a98b4c8e8f14343a3847a8f4b153423d476f8eb60a5236fc75b16c11a763b08b668d0b1d6c17f468396721d7c59d4649806207d2198c1f9070e3a62197c331065d181e36290ea8bd7101c1e445d7870a272a2e7c0331491172601a8a1a874f00e41d3437d8bd60df21bbc52706ed1706388891c836b123c0da45998746266a016c25b005915d618a8a0e875707141d543298bd60ca22a3c579205d028e2ad80a2814f029c8694543981a00a229fcbe3005114862a68cca8a1f14a487644e98ad6307a273c56f0edd137603d8fa488e315e482644638aea37221b1c35b06c50fee0a08cc6874f17bc6c181f8870f17a4759436f8b32159c28281bc861f17a4851430994f61b1453b41df9d8214447ae41b78d3a143a09fc38d0d3a039c187406d83fe207a014c30906de01b481e802908e204fc1c3899e827f11c43af83a6805301b40ef846301123114231806d06de0fec1b785d30b821b5c0ef8463011206b40148027004203a409f87e9036d04fe0ef8809004206b401380e906de118c044852100da00a41dc813f09d214fc42c8f6b09ba232c4cc88df1262031466484cf1a6913763af8463a07a01b41b7899f0ea640844d043fb8ebe1d6478a89a486ef123c7f1430986de01b41bb83fb12ca25842a3830887f70ddc1b78c3d06de01b418487130c910dde60a836f80da0dbc405804e86df0ddc1b7806d07f6095400c80271e6602ea1fdcb2108c625821b7c06d0e1a0c241b7876507f50dbe1b7806c86ef0ddc036437189fa1dda1b7c59714c901b60ef806d00520dc449b84dd12821d844a28fd31f020dba26ec06d06e21d9449b437180da0dc44a08759153225221b8cf8109ba077c036802906df0a9c49d88b3091e103446941df80da0dbc273894106e215ec4d181df126e172438385428b9301b41b781df126e1d6c4a441df86e201b4273836f1282072c2bd818d0b3213140ef436f89ce0dc42cc836f14ca267c2e481c90ea63dbc4d045c986de139c1b8859914ca30f21b7c3711a520dba2abc589059630222a3c7130b910dbe1b8836f070a246a1b7c3710332151c2ab81cb06de25942e4c75312d1155e1b881990a8e19222a1c7611289139e27383708a6b1b740a3884289c3137c16684e089d31d7c4c344e78fa61d6403684e715ee2522273c7590ebe166481084e886e30dc447c806d11d6150c47c853511fa247c3b288ee86e301b4475859306e2299447d437186e21d8447743718b2601b4475857b03ba29941b884e68a8f164c1de84c50af22faa2a0c579017d14c612a8f0c89d329944d244718e26165c1de84c503263f22231ca650b2e2f0a1c3c753134106de3af88ca80db06dc81e846300da267c381884711ba0e1c0c381ad036e00a42c687531342181c7ee87b908e2260c217857309da151c46381d906f22ff2238c1b70636173c0138021017202cc12980e90d2a0de41474463870e06dc03688470052172423188dd11c60774298902d1f021c1434288d688c717241c381b7030e14a42318f8103ba00640138ff107620bf41a784e9023a1e947c64463870e051429481b700da06b418d80290b9e009c01089a10e0a1b6c1b08f630f621ecc3dc87f111521d0433c847101d2231c231854104a625d43388c0088e3061c2c680b303b2260c217807914aa265a231c28d051e081c1b9892d06061b7a036c847070e06dc0148521011211c43ac806d009e118c54c88e288c706dc18d85cf004e00a403682530c622a640db81ad0052009c010846313162fec33780e91a72233a231c18708c614fc46788551f624152036c587209a02e475a80b10dfe0ec44c588cf069e01b2238c865070e02242908847035a00a42e785d70ebe1d6446f8931134a0d74181858b1a4e3be408e88550a7e261c2c280b30356232c2b280c50d0612442ab847090cb1d7c3ac90071349) (ReplayFast.packedGroup 6 0x14862b185208877223c21d45eb8bc217aa482c27b187507f601881fc8d831c54360455580862412051c55501451a3634686870d2600a42ec41bb839206ea2adc3f715e914862ad85208a6b14a429a47178e2e37124b7c4871d1525ae3b089aa8d533b8c3548f229017119c4054969906a25124b2c6e318c525761c686988bcb364c2f24945885e251246dc6790d55212e1c6869501aa1d3a19dc33b109618bc46d49599f2a403a4aac3bb077a246a4a8c0290952223a3b5c8d50ed5251624384a491cf239c46a8283201113ae2758944929320bc87445e583320e0419d85e489d71d5c2758b86928b13ac5c4447d88fa00a24a0c673009d24f601480cc92771a5c24e49378b1a339a102c3a51cfd04e609c8205059d200625384d68ddb1bb43ab875d16ed1bb65bc876316f5130604b828c893b12746da442b87ca121c41784c083830f9424386ec836f04e44004155871a06dc0aa8029085506de1c681b701ce14440e049339aae374c2678ddc926337544988ce30806374a498cdd31aae0ca46ee480390061d22496c54d0ca11d3e3a7874d0a222e2a495c10b084509ce22684550acd065e0cb8dc284bf09cc12f4197874a36ba071c19701c600aa2a0c541009d24a63b08b7c81f301bc24780f8924f1d845254791891e2cfa07ac79101e92496610875b12262e22412c75b14991eb63d68824924710e432849218ca63f0a48fc4a91dd11e4e3da879301e9229e45380528e4f15842b1833486af052436e83568b07127c2c18a97117d18e674282651c19117e357863908bd1a663938698923b198c668491b890600a2489c9150eba244a48ac7591695212e11e884b0475244e3b28b4a86f71d7c3b28b4883a30dec5ba81d10eb22dc21bdc37b1506246c490437b923e2cdc4c0897f06f523962bd81cb0b5107464728a8303a22dcc48a8b37185e244a48ac1d11239239648a88e51f022302472c1d116e623945b490f112271d4c5ba48e592262cdc20688e516a51036247840c83a307445418913166e07744928a3f03a22a0c4898b37120623047e98b530af240bc2d48b69090a10320e8c92316ea07443ad8b3683a307444fc4925839a30cc541891b166d248e0e38a831226248654c8b36923f1d6c5ba891b15061d945b881c7123b1d845b9491b92261d945b84913922624561538a3e9227244c80f875b16e9244e1828145162a1d847a88b730f663dac3ad8b750e0e1d945b88fd316a6318c57f84fd01ae2302488c0a7065d243e78b84e0921b0774816486d8d1e21b247ac4eb168d23ce12b8e5886970d2c47a825d11e523d647a8e1292070c4c6084901809a182482948fd9a06097467e4105820a1ab247dc4fb09fa187247cc70d067122ce1de88b291ef08c41da45af91aa0a2a2d6c5ad0b5e1a0247ac34b04b23812479ce5104ae39aa477c8ed11de09741318d9c91df363c12c8d8c91db36446d182571b5d223e1dd83bd08f600a212fc04f04be223c476825904ce37f2476ce0904c237c2447c25f111e09a4653477185621dc2475c09b11c7348c4dd873291c308bc1da48df8136094a46ec57f0bb1236e31485d88337066c50f48d98bde1cfa46bc8d71c1a392412b8e5e91af235c71d82631be5235e12e82591bfd1b2635586110d5d15fe2bf87090d921cc2459c3bb116600a246ac69700521aa2469c58d2165233e3148fd8917f158484a8fd8916712a423e442b955610aa31cc0430c71139e21784e69137092402748938e46377a34dc69b0dca1fca1b8c3711f9921d63918fb490e70b3c0bc81ab003a238240ec0dd19e5200e2b0874509051b0615986c0830311ec23e8679017a06043a043198632421c0bb4801862e37823fcd0d91fb2200a3fbcc09112620623b6c0710eda030a016c25b01da00b47fa82988feb376438f8ddc8f3f07bc0f8828a8e4f1c3c3888f3920d1137e87f86a70bea17cc26f465f84e6097c02745e587022ab2028c051213116c638f865a898b07c426384c50c8a17f42ec43478496013a183c7e717290b6e26384c5202507ae306879e8247157486540079136313462185b1181e157c2ae84c317a6048c003839f06860cfc62482bb05920ce4634872718c209c40b58aa3099e3152003c12303d62f4c6268c430b62303c2af855d098607fc0038267068231840b58c5505b60aec164833918d2133c58342db989a048c0f585b1181e07fc003834117a6157c2ae850509ee31241838c5d04662e640be81650fee0b6c50e43078df6312216dc339058631a2091c1eb189a310c2d88c0f0246318413382db18920e7c0ff800685b72f4c0918c611886313413385b1181e0aec62382c918d2013c2d888cf181d048e5e985b1181e130c0b58c5502460aec1648c4706fa31a2091c5b1181e31243fa8bd30b62303c16d82c3188e044462484c302d6315401b8b9902ca048c3cb86fb103a31741138c2c85b731346218c49073e130c0b58c5503d62f4c28284f718d2234c2678a31060e05f20f5cbd30b62303c2ae84c30a0a152c27b8391062631240f582c318d222fc46982db18aa133c183817d0e62292a183c5b11166303a16dc5b1181e0b0c6348c4d1886131c26184c9110e05ac21f8c6104ce179432f887310ea1fe4400834706360ae416d830691a7312463485b1181e05945cc88b3846622ca45fcc690fef1c8462641eb97a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cb442788710f7e182a172c7bd074a21e2000c65f018202d412a86370bd209dc13d82e5077e0da4306830f070e0004508887085cb17a417243699c5e33dc20c83f51ef50b96172860d061e07e41c38e8d00021f2c7928870861f18dc3dd87c50f7a213c3bd87dd14150b9671785b11c59030606086aa853b17240f2c0b9009d030614e843f08a60b947008e6f1ce239a42f480c11cda101c4d140c185ca0a74738843f1c0239bc31b830f06d235142f4803101821cfc71440c185ca283c14e844d08aa0b9421f8e011cde39c431b830f06d20ff46a284531cd20edc30b843f1c0239bc7388637061e095463c8c7d0cbe026c05b899b04ea387439e80c1074e07921fec3bb12350e9e2de85f304a639cc685871f140107960f889fb0ace085476d40c1809600c40f28c7918fa026c6d781a5142e35dc4dd83331cba044488787bb109e1d9c06085b286d339bc31b865f04ee16dc714430f8bd2428418742e5853a114c21f8369074e013c17285c907fa3854708886b1a790ff613289c11d4a21ac74c43a788a610fc12a87a31d4e386474d8407074d0da614e8453087e1fbc02785c905ca0da470b8e111a7a18dc2f380ed07fa37bc30680c30f921f447978861100e1f6c32c867f0eae0a6a1fece1708a638442f3844d087e02cc30b8e170c6e306c02781570cbe026c0f882751c3a1cf41ce829b0fb61f7442788610b661964230871f0052386c2f989fb0d32285c1d889e286d3013c229803104ca270474c85ef06d20f1e39f8e3486d3114c02782651d3217bc076804f0062197c13a8e1d073a27e2172c04f0b92121432f82e51c2e0d9e13b86370b6e37ba172c04f0b92197c0188265196a32c474c85ef04ee38d40618a130f92204c1e383fd080a030c3e68805017a013c04d827b0b6e387431a84310cf60e7412984a5063620cc1b4836702920b943bc47ef81720a723d1c2550cbe1e8c70b8e110c6e179c32e886f0ef63cbc3f180c3132e37bc13b8d3c8f47095432f803106621eec3e287bd1e5e1dec3ee80c3132e1e8c3f78a2184ee38d23f7c5e90fdd119623286b487bb0fdc1ee486b880e21aa14ec29d0d4d23661fb8403142a3a623f2c0f301da352a14ec29d0d55172675582651c310a7614e85550cbe1f9446c8e011cd239c45108d4506421f245078f0d007e17246bb4a2191b239bc7388637009e197c2dbc60d04f6030c2db8e1c943711844cc4a17834e06842b349fb83e23b8c4dd48d98aaa27ec50b8d4f1d56385c74c803111b1285e02782651c3234f431b860d018603b43e88f2f100e1f6c33f875b053527ee32f809b02023c34008803f1426118431989fa9427013c32f8a131d56030c3e888070b6609ec39e8e1c9427099470c8637133127ee25e80e9013e15ec0e581aa8fcb01342aa82550fca3804738803106621eec79788708fcb095450989fb142e354470c899700621f941984a1781861f2479787bd0fb60c3c4cb8d3c94273aac70b80c300621f9c19849fb84aa27ec7088e190bce18dc30680c314231f243e88f2f10c2201c3ed8a0b8cb619fc3ab829693f7095432f803106621eec3de8f2f0fba030c3e5827b1d2526ae4d58dee8f07059456f439b9fb23cf214ec29d1bde155470880331c02197c13b822b1a7a383402580ed074a1e0c14d429d853a013c4d5804f0aaa197c317822b04ee27044fd8e6f1ce2397c13a8e1d075a1cf41cd8a0b141f042c6d74a0b83e22aec4cd869916a2195c3e949fb8062013c07682651d0a3a641d285ef13f30a6c3ef8f0103f5270e6c481a51bb127066a282651a9d26ae71482651c691e8e6a48d511a9e17bc3f745b183f21f943e5438b9cde39c473986370b610a7612a865f053a38a46f78e35061e1ef43ee89970f9634fc13d8e2c853b18bc319862904aa155432f81f1045621a44fd829d04ea092c10989f903f21ef43ee8a0900961f143bd87c30f0e1eec42785ef00620e2c14c80711cbe27040b289c287170eb40768c7b18ee397c7378e711cce36bc31b865b0e7a0e6c38d85b31356118406281d70b420e2c3d14a099a8e3c7c6a249fb9c0238447068d3d01da00cc4cb804b0f071f7c3c1807102ca35740d28d9093f3042c4e0cd33138236ba14ec0311d323a047348d490bd20e9414e49cb9cbe05946d789c3834a35da4e0c1f913631ef43ee8996853b03b414e49ab897a0a5462d8b1690d309dc32f486790ce21a47978813041e00041e349a58c0223524d1c90702a7054c35a499f8ff6221a46ec5fd03da237433b48d18bc61824468886710d23cbc3de820f0c17000475940038c16000c759486b8066178445c886b0d69266e2c3898511d526660618a210d01265e07682988bf717ec55a460f85763b9202ac60f00aa083a4cacb39168e0f04597474f871a1a543a7499184aa02ea401c6931005263e2bc8eee848b02bc12247a3940626cc5318a750f4629c24c6ca87151e0f04540498b94fe0f04546435586aa26c24c3c987167a0d4c58c498786b60d845814719830e42f2326c64d0e31260e58d8a728c6318c46ec41678076059a3d1d04307ca14d43d1414b8b7e052a4c0cb6307ca2e024bfc1ff047525f616188f8817f02fc02749798ec22a424bac63b009a11b6306820f144219fa205d06308162aba180c30108d916be10b85ae92e317bc0fd496992d21ed2340c60d0d01) (ReplayFast.packedGroup 6 0x17dc11982310b46172477184f708f20b9617282db074a0e1a252c2951f0215f21c3c9e30ea62782183c4a519c5059e000816706260c1a198c09b20aa02c464743078002059c32f827d07590b6e3f28d1501e2334a15ac3871a65092619381f7834a118a0b3c695096215ec7c882a71f02164c32f809b0c96059c15a8ab905b61abc253843d04f208ec01d8f7b1bca0954165827d04921f647dd8307142e166414b87df1e023cb40fb8def1a7a42dc70a4307983632b461b8bc50662182418342db8af6164c32581f10d4618bc16d88951b161b5c0d086b90ace1a5c05342b58962059c2bd8f91054e3e042c9865f01360ad435784a7087a09e411d803b1ef602346f2801d04aa174c02c8c3f06162acc35881f70f7a1f7433a8567142e06340c986c08ceb095433a82d7034a3b2c84486c1871e166414b41f783f207dc74c46b19c2a1bd470d467586661afc15c45d3995a1bd465d42b58af6026c32581f10c221a8c11a862f0456362c2d181a509f613f427f85c90bb21b0416b82b504fe094c0328f088b93174c46a41678af63e441538f810b92059c11f45c98d4622546c581a5103d12c634a8294893f0b14736449d8592397a162c6fb1cbd079e0ae82f8815b1bb43aa40018d560b1424f802900021a9c2fb80ad1cde39c431b81ed0c52089c4408e290c1a089c71482331a0608c472f843f0bee114c73485e703ce1bdc73942c5893a000435580ad1cde0b1425a81dd1e2e0ed473482c70b9235da162c001015a39c435586a7058a12721e5c2c31cb90b167378637046218cc11982271822340c7148a1b0979079e01983b703ce0b0c72e82df058a1f24409884d07961ac426586d6893b1a9c35580ad1cde39c431b8001096212bc24f80290bee39c40f686290466089c4408d031c520a54026849c8963000405684b08b93179c01b82c9057639cc2e48e5c89631aac25884b51f021a9c7378233044e340c7388e290c1a013478b8e690bce010486f8e3d12ea083c3e488610ea619d412a84c089631a9c2fb8e6f03da18a4258908d073614365e189a10eb62582258c2331a06089c714804d1ce218dc14a849d8e7211b21fec49d09f630d21abc0e900be3cda187c1db096102b6355830f093e00a400086a70bee12cc25684af0b0a07b4229844d046208cc1138629073614341da80ad0b2e32bc3a48503142d02b61da81c9199a0eb405c80ad0b0a2a8480d83730e3e0a3405e83570fc62bec5488b23149e0c0c29483fd10451f8e04487438eb22a521abc75f0ea629445c18a9316ca2c9457e852906ad1c7e0d281a11376323c13d88470b9a138429682b90992285c5d180ed178d14360f685f70c520e6c14a871f195e1d2485f84fd0a22140c28686e31f2a13843a18fab0326063c0d18c0a8f9b02c402747bf87123d823d1c61d20211dee1ba8b2e8eab2cec59e875516711c7e34c839b05291c6e1fd88868cff38dc71784cf1ac5197628e88ae8cb31d24286827b090508161ce8204861f0c3c35344c1898202ea187c30f04660002187c30f0d4d182e10b8f5e8b6f1bec742430f861e00042fb81ed0462089c35584b912a212a425d8629021604041da81970736254414a8caf0e92144428686e300ca04c436b87f5169a2d245988b43175e2cea187c30f0b6e000202fc05f01d11726267871f111516de02090df07ea0a322d8c6b70e9112960798dd488ab06e40f14431894600a43154405997632942678bda87eb010404b83f487fb0ff40378b670eb22d8a1feca050112293a1fac1ff01750e2e79380c2870f03b4671436b8ec21d944fe432193c21d7c4ef430f8002089c111804121be07fc05d809705530aa437d82e59a1a351c742802d1c910aa67298d171d4a00b46a640c184ca3a92000c0c10002340c15486ab04aa0c3c7378e711c0217a432f84531cd200e4084803b01361a9c11682e506410c3e01d865f1e1a041c6d742a98d5603040008d031cde39c431b8e01061e0aa46a286a70aaa08b473483871c510c3e2f4843f08a6197454f8e68855303040008d0300ae042401d8e6f1ce238042f486370f4239a40fc87c50ef60e2c32d871b00020304681803b0212015c32f87a11cd20edc7008e6f0bd239c431b86a704ee107c2f98e291ef60dac64986b10dad000600086aa853b09ec748400180020a740008455089a030432f82a904aa055c1fa8cf1061e0ff41168e1504521bec70643fd9836026c148832f1376285c6c843f588a6099468c8e99007217bc1878321045a1a9a190c9c10e7e26aa187c65f0136042401d82e584f6015c24f84ad01d23d1c7bd42a983ca000606080011a36172470c86a70aaa3a6c11a81f905ca3a1a000c0c10002042c0848ce28003030432f8001009e3c3401d8cf104ca3462000c0c104aa000470b8cf1061e34f41fa8e150df638341148def064233143e4876110c20aa21fac22d1bde33141d282351c190c3e0008e170c6e095432f82771bde183413d8e0f0e7a1f2c33f88070fc5000612a80c10cbe000418786a6874f05d46ec436999b60694671430f8aaa0da41d3830f1a9e3a641c3c3210fce07e2187c60d0aaa17a418781f9070e1f640d28dd2874f33dc71781f90f7a1f7414b83a5046a38aa1b4c555045a344c0fc87bd0fba1f2c13a8d108003095432f800110d238d413d8e910e7a1f2c3ef87db1e02)) (q (ReplayFast.packedGroup 6 0x1296000800309ca12941f082350759150e1d68c8f0026006c2a183b48c1f09bc00145d3865e0a422e4c09b1f39139627284a5800217c4001862903e20a54000850d0c8a1fe2157c271012e0aba183c10711c1041663e8c790ee5000e0828307094a0a3400184c182021ab2001c105094a0a3400180ff11ed12960008003008209c425286ad08ae1302252c1050002000c18983b504e201040f6862904661a94447824515420a3404b80bb034206943318451123a131c39a887d0ee60da465580f318f909162fe81ed040319843fc4105800607b408280010bfa08044a8828d0e72040407f80fd0b92025c35682310c660e1c3318f17094a065c07580d1026209147d5829b0fbe205449844a5894a38a2100c28d020a000400185fd03da01041388599012e316c05d866308ae0e1c356410580060a342e9806980020a5428686610cde03440f680950402330c03481048b9319842fe81ed020217222e9c00100060a542cc828c8b9311e4356459980823ae223dc47b0e8e0fc480842378b0e1a22066c1090d59000e001828d01fe02c4476804e80d3161c06c80cd00d23262001c003060e08da275cf950f45129671e8e7112ea340a183c379051508de0018001051a0a2c11b84a50cde115c0b386ad046a0c1a252c001000608dc145838d051a025c252823500762dac35680e909460c5c04644a5800212940b3823b0d4a0c1e18b8306870f3e541c3430788aa0c1c6d744a58ce21ddc00b8abb1a1d08de145838d051a025c80f87bf046e08e401d8b6b0c5218cc31786a5206e03a4046888f09d6116c83385d517b21292275c097007640dc84780bb17b2199458b85d5094b1b5c08a400380020a2c25280030ce6115c027905f11da0ea411b803b16d6150a001c28d012e1294275825500060a2c1d48237047200ec5b586330a870754046400387220ed46d78ddb1b3236446d1838b0006338c2f182351bad13ae05d803b09cb0c4c11b44a5851a025c14a80010cde19843388669206e005c55d803b047611e631487f888bf306c63c8257000d10de687877680070a5c3ef87db1e023c3c00140c79ce238f46a280c71cd510d63fe83b4883b38046818e690f1a0b6e73484071cd902e616d80b91a0506be28881ae87eb353c12d8d4087373d3c0614387995e1d2205cc0b91cd50ad615a8dae80b3016444143759e4e42da1b9cb3d0eb22ce21b5c9e30eb2277a1b4cba31742285a016c02d0ef50cc63b2876116c50bee4448d3c85cb0b9474b84091a250b9620084031a2d01a603488ce805b0dd4016875716c9081610283c109d50b1680f89bb0e990a2639e846c81df068476f815e81170e1c02ec7610eb62802016c37516c500060168e6f000201740458e6d0d5e0b940778e290512304453084b3045e3c5c68182b3921639a2144c05d01160b940778e291cde39b42ee86af051238f415984531cd2242c681822f05890ace34b84bd07ee0fd44c48d4485130acc02e40ef844a088c23c408b80ba1a5c01486950d220a2431786a3073639ac0458231046630441d68d0315420a1c05cc0ef1a89022e3518e6b05121a5c01486910c5e0e6c02e868b0d2a197c13e827f06620eb46a28aa1046a03bc681405d8d2e00a434a869105120a54461872f130a161c1cd80690c021abc32f82fb04fa09e413f809b11d608ec12a80b501720174045428983da07c432f402d80020a2401642fb8b0e261432f80b111d50a262c387330e121cbc14482a983da2692144c69700521a442c387330c8e1cbc32f81f121b1022e25e83f70116078c6c88dd711a23662102c77b078223d20e1cd931d9501766c981c2805b000434a802d0002081405c804f137a09f402e83a90c61017601680b9009e0004102890d01662a8417282a90d5e114c4de827d094a113405b83b5034206941da81d5050e09f41b984ad03da1a5c0148691121a161414482fb0406239c02e808d0a6e131c02c8ee685f7161442484e511ce1ae442342a98d4608c411982a907590b9632f82b384fa26f2102c585052a12bc7c08ec9205a3de415386af0d922254472845f086a10dc2b1856109fe13f414a8543017206941b481ed0bee08c411985d9044e0acc102828705c9081619b82fb040a0e1c1b587e9083a1d4c1b18b431d1e123c598441d946e0c0c575436b9d0603cc68642b384fa3bfc159872686d3013c32f827d04fe38741ce838705b60c8611a881e82bf069c0af402d80021a54016416786d60c820afd0f3142d00b601689030002059c01683690d5e40f434b84bd07ea00a44df869106a22a840f680410afa0a24117805d0106022c20e83b5075a3b6c0d3820303fe239c02780bb098e008c04e815f1dce129665b825b189d0a2623c822305120ea415a4479977e0eb21fac28713790da681e86a3046608c460883ad15420aa614382da805b059c14a857b1f0207b400084a500820da423c86af094e00a41fa82a9045e088c14485990b4e13ec27f802d00ca281a2ccc29503962f82154c2951f020a9c2bd8f91094a11e41fa82a90b3208f2154c225055111e614a8f810d4608cc11883f505c90da614a857b1f2212941538f8103da064c23c86af094e00a42cc869106d2080c307436983da08f4141833704063b8a016c11d06d2368c6ec802d1a6516660ff8de488f3064c14a857b1f02164c0f686110d46) (ReplayFast.packedGroup 6 0x25c356903708ae0a5462d80bb0cda1a62066c003042e00b4140828504ee07bc00080cd021a08ac1118105052a316c34c85f90cda013c6fd86f505b9041600181ef000232143348661020904360168003050a0a040668069042e07bc000810d047e17c4352888f0d32080414a410d800607bc00085fd021a0a5462d8698821b00042cc802c819b000c0168281137901a6001802d050a01a411584c080d3000c01680fd01b200a414081ef000201a434c85fd1fbd01a6001802d01fa0334142810d00d208fa086c003005a033413b829503de085c06c8029000220342bf8671009e19bc14082270c66223417d841d07260ada066c28101fe0ec2063c0ab1db60694837409d898e285a042c21f051d00b6042802d0006000410980c7013a316c14a84b10d5a407c3a7810d044a08a401d84571a46033402780bb0046023c0d28178819b19b433280cc821b0a5409185970d5a00b40b38001056a115c0f181a703423cac0568317047d03360f7860b12b102b62fe82710ced02760638003042a021401681ef00020e4404e822504520eb41da828304ea0de41b6895500761ab422b80ad009e152422f81a71db63cac0b88fc70ced02b622b82550cda043420c909e813b031c0018085005a000454c8aa1015a02e422b82b5042617f4111804104e2406c05d86770046027404c85cd0c82069415c83690a5a1dbc5e380ed18f9031e0018217005a07bc00080c7044a08a4334866f0ce203340278197075a14344068fd9098e00ec2e48549046d065e338804f0cd207bc141827512aa152422f8fd9007608da086c1d9052e127a063c003042e021401681ef000219a433080c7019a041628687f8819b1a544aa8436818f19c4337821715760914056c313047d0216016800303de000411680850d3e1a944aa80b902ce10dc1b54085800608b41158227005a00041d6827506f21a9431980b9154219bc33885fb009e0bec1a58085080627a43ac89e4810b0cd4681402d800607bc00088b3010a031c11586ad096612e40668105021617ec08681971a46085480f80ad005a374c098820485bb39cc4798e1a821b021400180c704561ab425c84b3000217ec0858105019a12a445981ef0cd210dc18e8d23014e085c13a876b098e15fc6e982b705ba043218ec003010a031c11586ad021603340cbc04f044623b2086c1ef0b0e2e5c66e82171fb103360428003018e08ac35684b9096608a411180eb0002095413785fb03b20c72063c0850006033400088b3010a031c086823f0d5a12cc25c810b076a03ac2fe909f093e065c14d87db109e0e1c14a86770e7218d42198ddb1a66375c4358ce288673a6c8588e96870f000c0f780010cc210dc10b88dd21b20adc74e8e970df23a02086c0c7010a22cc00181ef0002185c11385f10d4a04346088387083a19143fc8676870f17c4331866f070e0a5220ec04f0a92000422f85f10006185c0f7841d052a19dc7af8643142d107600181ef0402000219accff04ae33c217dce1108f239a215bc995094a0a663ac8b32818f021400180c7019b08b406640c7800219943368671010a22cc00181ef04e208fc1c382950ce6095407583ad076a09d41388435021618cc50a81d905322824063804b1a0507663ef87db1e023c3c0ec81f91d3635244448e4e83b3386417d8df4810b00043508003010a08a408682230c3618fc45986970d2a09e415b81d905290c7614c8d451a06012c20e4307806617aa15bc00303de0004334866f0ce220347ec804f098e15240af408580060a0c1d684b1000609e4000869f11660adc042823e856f0004001861b116618fc19a428f871e0a3a082c00320aa0414608822907520432082c10b17ed000e0018695020908de3378236850f09bc2e442419d3e34542038e94820b0004082824100061a7c138831c820b09040018313075a0a1c1208001000610cc15b8313075a1a8431f847d060e0ed434f8aa111ce0db426385fd0cee06940d0887d0ee619f4082447d8002090400184330bfa0adc18381ed0c7e19bc55d86910ff110ce00080030d3e0c7412042b78002000c34f843304830adc1208001012e03f401d90370529090612080030d2e00a4348847d096112961b983c11226265219ac5fd03da1fe2120c0010482000a15bc295056e000400186a1066a1a4423ec24500010ade00080030d420cd415b8294875f06341d7447984ae393a19ac3bb077a11f215bc0010cd2000c34f869108f207c413e88d50cd207c47ec86710cde08ec2e4807b03e2348c7f78193056e0cd223cc00300021a7c11d8085800219c4027866f010a11e400b4085800219bc338804f08be152434886970cd218fc7ec8587010911e608388ec810b00ec75b868919320212136c5f1070d000e000860f0002000c136809b203e112a136c4790a861ab40848001000611e425285430d5a12cc11e864504da17f433b8d2302160b1c7cc454388f21ab400080030c8a129413685fd0c8e18c433b84ad086608bc2a14631800618c40004647852a000c00084a50c6319bc2be437386e61d6c3e944a588f2000425284570d59139600d8fe4894b129423c823906260a52252c4790d5a0004001823b021208ec33885c888f3000c23c80010cde348c39a829488f3000c00084a50d4a223c32285f104da19dc0f8847886d70dac3ad876513fd))) (q (q (ReplayFast.packedGroup 6 0x39d412c8e5a8e3f099c38f47a19d22393412d8e668f2718742ba478d8c5241123c1c5e1080e2402344d0470529095612a86888ef70954471414b84aa237a027c25502950016002804e86df0dbc027477784aa3dda090c2550241031e063804e82ff09540bf423784aa08da2e4c2550b910b1612a82c48d930954364476b92fe013a09cc139009d1d5e12a88ea88970954225406d80da013a266c4cd009d05c612a81708c7b095431e41bb84aa06ea3aaceb5009d1d3612a89ba802f095400b4747a112013a238c471009d1d0e64f804e8e7b390c027473784aa241239ac2551bc919de12a8efe84e309c4027426b84d6013a137c26f009d02d605a804e8ccb1994027466d84aa19da129c25504a51696336804e8a8710b42b085a489cf1b6c0b1425d8e0a14f2058c3c11ba612140d5811d0162139c02782671b65058e24383c10ade12fc1728ed5104e20ac7cb883d02c6232206bc0d70a86362a013c1d5004d095e003825d04b2095c60d425d98f209746094689807e068c3b986888e3f098471f47198352333a380cea11c26099473546f982ca2f2c03a434d869a37646c882651b5d0f361e68ba48ddb192c2ba424d8e021c1459140198032093206fc01901bd04ee00c813a8da70064833438980320e22063c019018d09b600c826c89d70064275447b803211ea21bc019086d1b3e00c907e8d9300644fd41e78032079a0e1c01903851b0600c895c8677006419d46a980321aa2071c01901c51ac600c88be8d3300643fc468b80322ab233ec0190d31133600c84cc8ceb006440646738032436203ec01900f919c600c8d928ccf0064474465f80321cda067c019019d191e00c894681030064040463980323fba318c0190d9d110e00c844282df00640b7462b8032330a30dc01921c9184e00c8ece8433006410c415980320562307c019195d182e00c8ba882bb00640ae42e180320b820cec019033904c600c81308bf7006431545eb8032343a2f2c0191fb104ae00c812a8bbb00647ca45d980323d7a2cfc01910f5166600c8eda8aeb00642ec402b803200aa2a1c4ff02023b2a060c5431c2a030473645438a86098c1348e788a8738841338e068a7f096467645359c3638941338e0a8a1b32047f48bd68a17289452744a58e264442246c70d222102ae055804e877b03143c98f70877715ec0e590568633328c02740bb8a9e4172014c01903e22eaa013c0191f1e04d42ba8191031e0c6200cc027003200a41de83bb18b61234002911f18fe2aea013c027005100660148019004f129c25240198032143401483450b3d006629f8019004e001448180ba89eb0e8c00044a58d2e223a1e9c38f012636c21c1c38307a50ee622983ee862b05042c0852f17b20c540ea857520da0ee40bd850b188110c60c681c51f1d093612685e4832f0e140cb434d869a098c1348db8869b363c1338d94849718e472f405581b224f2002c3131fe201545e086cb0da60c4c1da88450ce2001427a8587094a07540e4901d11aa1a9c3558613049614dc52d86290699092e46a86710c4e128c21880290e16092c496834c89eb3ad402a44a5834a11ca1ffc4f519a90d367ec866683ff2ecc1b489e480ab0c4c80e903d00aa27144048313153207fc5d284a5075a0d3c1ff87b3069a2eea1ffcf6b0fe2014c0868067040e32721a6cbb30e6a22620ffca990626160c1da405586262a641d6834f076a0724000880907fe09541c88583174a129482884bf177607fc1a687ff1e5a1cd444c858b051e01543d987f1021907fe18983ad069e0ed40e48583094a2e94181814720a240cc00087250e421d4c42e811d0e6a226429a87b303fe150a2c1c089093d15fe0998f7a8a871fc47c982ce8a7b164438c8bb28107020c79045359526162c57e44c18ade228a258c0c50505129657e875315f5127e3af8742836f33e476c90ea827714bc09d81b72109124e75487d503810dfe0f98fbc85a307cc2e181ed0baa1b5c168436f83fe0b5a0efc759146d065e0ef81971a4104861bf812085bb121c1b7410589160b72034c10500d111f601e87a08883110478d410d86060432157c101055d11e62ee86b488d3116c2fd445f9d1221ca220c53f0b0510d624989d688671d645a24181885a0602215c1450f5d10760448a7c8833186c356440b899e36ca1eac2930f6d0e267e7895d0d2a0f52090c38902410f661c68fbf1e91084e0a386dd1231048637382130242227a1d8cb050b162b92120c24116610e1e037851e848327841208a3486df0f0428c83e508150da668e90ea86c71d8454243558856209a18ec42f07ca121c421882708810bee017878285cb14643d442dd818a1cb43c7853c856f20bc5ff42978a4e1eb488142458b1a0912147c59102921b7477b858a85070f94292859102921b741ec8d58848b0f9429a409388d2024a120cb43081a29ea09bc1370e7a1cb210fcc3509f624ea010cee12205004600880211da1004676884e50022007c02b81c2840b061c580417382ca3382049c17301262baa100c9e300d301a44d9417386c605ca0ecca1d06c2280a0cbc27f20b505ce0b98a62821b1b74800410586b60d52066c32b19d1028e0c68713070a077c1b780a3037d01a61b089ce805b33846d984071b6d000e1728240800300b400181ef00020a141408069019a08b411483ad0076) (ReplayFast.packedGroup 6 0x28c00783bb007e072c2bd85a709fe3b2c3bb80e3038e1d6c4f440e3925e087c3b080e303162d52071c75b0af6072c7d1892f043e038c51d81c71479038e10f892f0af6072c81780e30ade169c27f8ecb017a14541dd811d060a15b45b386cd0e5e1b0c26a885d107213c44a440e396b6071c5ae4011839615ec2d384ff043e0eec01f8ecb0eee02f44978fa3002240bc051800f023a05b40dd88c9107220bc4a287610eb6038c5238755148906ee25f87610af6072c7d1902f043e1d6c17f875502b629045b6821315e105b610f80a3001e05b43b089ed0317071c342416d839615ec2d384ff1d9602f41dd902f0146003c08e88c9107220bc4a2816d03131d844f9416d843e072c2bd902f0146003c0e3875b13e9038e037855a814715ec10f800507a206ea007c1890ea60eec08e8189037a321c41c84bf125e087c0078b3d165243c4153815b166a28b41228ae2801f24bc1dd803f061e06240de86c50396003c0518bf50782195c055816d12ce2d1433881c3025e038a0b6c92f043e0eec01f830f031206f426583db039643c415385bb00221c8c68940a3966643c4595400f877604740de8c871dae2244420877d10721fb436285710a3612fc49781cb0af6087c245896f085e3ecc599894f1296253481c83c301460a9c0ad81590caa2c045158ae1069e1c0c18181470dba0b9c1ac893702da0ba415182a10316003a0dec1cb0ea60c9c0c681cb07b22d2a0c4c1cb03120e1c36d81c1061e0eec01f892f031a072c10f8fcd039a151c19384ff0a2a15dc51881d1167e2cb476581bd00de0f9421780bd0eee0d3c23786cd08e220cc41a86ff1042229420787d50e810e1e0e5821f0382071c1938b4a83830c9c5a44189861e24bc10f851b031207041e28b51167643c4153856f07822d0c1c38a34878b072c10f81cd0a8e071c51b8b450cba2cf20e0cb31038e2cca0c4c51b097e0c3c1dd803f023a24bc0e5857b043e07045948b31129e252c2b78fcd0a8e16a427f8b2b090a3b2c21780bd0eee1b342a084710e5e2c0437f86c309aa3ecc81c8839078a0f0c417893721d2413c0c4818b07ce19ec3ba88770cb507060e5857b1f461b6c18783bb007e0474497818d039615ec10f85a70b5240bc27f84851d9606f43bb834f03822cd42dd8b4311921bf436684711072187c37f88a1204907060e5857b0b4e13fc76580970b5212141dd811d043e07044a980e105bd070628d83c111620702187c1cb125e087c4ec89d70a4a0c3c4f081cd0a8e071c19389a713b6278c27388c0861f072c49789d7061e0c9c460430f843e27644b7875313b643c44f1421f843e11fc486830f07fe022a10fc21f205916ee595806f145d16be47e8cee8aff001c257c4af04b2098464544af98f2096c659421f8396087a141c5c70b7616ba10fc21f08fe0a0c25786f3121a1d843a98ec914fa2d1451b840d16650a0e14183ff08fe2e14486875b16850a0e14184af0de6243423f83ff0c9a1d6c2bf464d81d63b241204283850624341ff847f152a1d6c53d428390b60ffc23f840d14a6031424783f701d60a0c50c89bf0eb609022bfcec916cd15de3c88b2c88ff12bc44a902d0aee3e441ff847f0c9a02dc2bf85bd07bd193623f84af112a40b47bc84f707fe164c506857f834a15fc0f985c30bab175436b82d68aff1a54355826d84da1ab2291c065005511fe257902d1ef213dc2c981a103da11fc240c6950d5511fe33587730cfa183c3a286ac8833185c20c445d86661932225c44b04820cf453689d3144e2c742068b1088970d0c1a08b0514d6273c580840d1439110e2218c13184e099c60d44438886098c1348c8a888732cc1328c78879f113c1e7844287fb1b2431e433b89f6264a0b7c4a70d2e05bc0f342a5854a39da16fc13d025e00aa10dc2df0676086c677433b84ca099c67842df9a0e33d41318d18854b09a4702416f82de2b4a10dc2691a0505be34b80d904360a9413b827b014205ba152c4a70de600ec2bf85c882df129c355857b094e07c4322844b0be2064c1fe816f0cda158439387310d760cea10dc6971136129c10d4247825e04f4014421b9a461aaa108c3f10c52086a0f3c48108fe13ec291400d83ce003416682c91aea1bec6bc400d859a079c6bb8cd90c021a7c11882271afa35d46b0804d0c1a0b0c3768d731aca0c9416f863b04221f247858f1d054a003412341e7859a180416486ed0f5e079c22e82cd0c82190c5ed8a171aad11760f3860105921bb422e4611809a1f1c061445d859a096432086430f5e001c50b8d5283cf1804336845d08b6115c16682c905861bb43d780410f5607b43088575098e1adc35c87731d6e1eb4113863303ce1edc6c28d811b0e35fc6b1840300020e9416f903d15c11ede12c8d5f1ace35bc6b68d6905be03cc20180b3138d1ebe5ee825917a91eb60f68041059208f410a85988ddb07b430886450cda1174228809b04a6406c04a86ec8f570b3430081ed19b62e4c12c8cd70592348c322866d08a2117430886ed8326110a308c6290f550c3630886ec855b0ab418682ce88eb2c240448a6a887b11d421e47638ec62d6a3d4c8c113ae0f044ec47a3895241c2370c69f04d90bb617682eb051510d6308861705150c8e191849708690fae06f83ea85d31b8430482e88f43046c015464b8c96094a38fc7a10e3e)) (q (ReplayFast.packedGroup 6 0x9646bd4269842a2dac11e41bf84d239ea0cbcebd037e065c288873684d314d413482651ce5109e01789008847074432b8a4a883b140426387928113074c044440f8cde00320efc1df14650ffe3b28978833313f426f85dc803306641c0877100320cda1f9c09b0cee1d3450b43e987d209941338e1887d33aac1318e2287cf374c6ed8ce31bae36bc4358d3287c307b40f8825e854b1c04152826704c6387a0ebc34103c9037e06f83f300550716321876e811307140eb89b30112277a1ecc34307a30cf41e2c76516450806020877680d301a456c820085e7026c179435f834e3cac3b9815e86a31a643364323966a031453943159652122c5954301834e05c217cc475068229ec0448b4c85eb158484a85d884230bd410883c513c10bd619e834313a62c742488b2285e7089414a42f18bb217042ee874883e707cc2ea42dd86d6125c24a83230eb62d9214cc299165d097619e8343128508de10f8000844b161c4c2877a8423309424c84f2801f003c4f141ff883a2d3a0c2cea50b9e3a620b5ce691a0639b42e78e2882c7020c0a28147135d023e73283a31d0d020e04189a712d6003c4d688ab0c35020e0078a991359009e02b802a801f1ce4013800f06d501fe28c84bf0ae63e5c108883909a1003e013875b001e0a9c4d3400f8e72009c04585790eb6087c7e988b513b2275c36d821d108a23043d4830d0d32003c253816313b5003e013800f1366087c4ec856f097e3f4c4eb88b50e7201f44ed80e3085e0b744e782010e7614f203ec56f0af21ac484a8f430e6610b43618653030a43aa013c739004e40f45504027a07a1d640138351136d009e3ac8845118a161c18686990d22009c33790c6804f1d6401389a9137e27247fb89d106be01f44f8821d118212fc4f5856f085e097203ecff713a221144628587061a1a6410e88c108821a3c4f5800d17ee1cbc39981c90d8615844db891703fd009e39c82a7004e2a82028c07f005500de1db8037060e1f5c4084023871a0a2a005cae9060628d2003c4c3000e221c0f2800b000e130c0b5400b800e011c261888703da132427b857f08a6026c01586330105001e45d800705e2140427b8633084e10840d281090afa023a003c2f10abe157428085030a0a13dc00582c30592008c02884271dba22ec112807d000e0ce42bf8c7318da089c0068859064a0be41808a1c844b008c63c405180a207b4280850309ee08cc11284210d42187426288650519014645d807d0afd008e00582c3004601f40038051095e22ea093c0ab005501460f6886503d209c412c8233044a2f6c6528cad192a2f1461b8037076e04440488051216d008e03e84f70a02108c21381ed117615fc4658237044e0a32005c00b00fa001c64882f31975002e1fb80230a1a2f5c6408329006e204440b8f2f0f3a2f5c09481270016044463682bb18e62164119822519123cc4618402380fa001c01182f31949008e1fb82f517b61014194803710361e2418a802302162fe218ac1ed0986140427b88c1062a108c654886501e22f1218ac07d00820bc41fb88bb0afe1ddc3508bc511720a341128ba085eb01f400382f384b222ea03ec2f103da157c26485010a9613dc2be81ab00fa24aa178c4ad0047140427b84230466108200ac5af04c60052006c3130019005629f8cee801b30442a9800d000a005402782f3008202b41f489910eee18fc4de8bf700460694296828d05e20db415c42f3801a0bca00ac00d002a0bce16c81a5076900562c3800d0e621c247b48005008226441da8023034a0b4c4df82b8801b00142fc800d0e520ed460883ad03aa05fc00b83e10cc20054350869f05ea0bcc27c85070a9201044cf8699084202343c642f5802e131c46a42f3802a00142fc800d0e5230441da801701de1b2c2cf4015801a00146088661002e19cc00683ad000a0ed460880170b0e1ca47f883d1062a437402080150cc2057c0d281d507e2406c2e387fb059e05e417a82f105e618742fd8536862b19842fc85090a0e0c5434c43d18a0614042638675062b18a483a400d8bf2001402783650bf200143368fab062a1604261863f0c82190c32283d105862fdc0ee81a1142e211c19c85971772243c82f909d000200341e6889907b22e6c0b28c4a87b309641928c6e87a3130c0228a1707690f161a089ce878719b42c08f2a8233046415c43bb8e9a159a1c3c5050a021324291435589f613fc032414382861bc4108431d804600544c8430f84c637da186c5c50b9a03d217fc10b1f310ba6053907104bd0b161d0800082c7149c0b1401983e20062157c48f09610a0e2e58282854700cc3c142a18d7e1172122c1f10619035e0ed80d6846f0104157421383e61aec2ba42118b1a0c72077c1a701dd073611b86cc818f02d406341c78d2a0b120e0c47b0d9d06f624583c105ca03b41aa8ed48043008487541bb907e20b41e0856f21a1062e4b486ee82db1a3c10840f58cea179439940e38af6168c27b85a9043e164c386871702bd028e154825e8023028c00783bb023a072c2bd83270b4e16a47d184ff090a3b2c05e80111182038c07a876102d903d6037830501e905b610f8a4b038e2092071c1cb064e004449780a3001e15b436f4011839615ec2d384ff043e0eec01f8ecb0eee028c007892f0022038c0b6876113cd05b610f892f0022) (ReplayFast.packedGroup 6 0x1ae42d84027916e118c36b400980123aac34a84d7004e00040148391002215ec0048eab00ba1cbc4c2873300d21c24748827d014500a6000802709ae00a481e800e8053002434a8eaa804f00040138e6f00123aac26b8cb3196e0a9c2bd80291a9e03b468c8dd90076168402f86a3043e3e4434a8ea501de1cd4046805b00b238d435e83750df60e7430c8e8505de3a4202fc0090d2e3aaa014c02903963762014c02700123aac23b84d7196632dc13f825f012e10f46ec85a1142e0d5c35e82a90d46139a013ce6f00123aac26b8ea101e203cc6a78d191bb2025c00081cb0d2e429a004c8db001222ec004805f1c6a089c75280271a3239bc01480ed1a9e135c100803d087e3a6448385e1080e054a02fc0271a3239bc01480ed1a9e00246ec84d701861f243cc881300be080401e81a5087e3a646c481851da608c47568e8505860bec73e405f9cde009c68c838b004e3464737802901da353c6ec80a10372030c3e48f1d001209ac72a8243063618ec04b81dd09ae32cc65b897513321ce4230838f2176017c03181030b42144c1d282ef1d09040e04b81b900be115418881a503ca3b7425e40a19cde009c68c80c31e5e1f6c3e58e908053009c68c8e6f001219e401486a7044e0e6c71a402980523a141d28e6e8053009c68c80090462088c1518e34804f00241198ea5045e16da004ccb71966135c004802904be025c6ec80a11a320f84013813300ae09ec748810f1c6a183470b81e508fa3a642f781f90f761f14797885100c23a140ba810307ee107c35a8ea4826700ec0d285c903420fcc1808333032a3234853849b020502860878e35001200a470b84d70062030c05087c9007a1ef42794125942e0ccc1f9410f801209dc12f40a18052385c06187e703f900f6229803580861dda014c29b1a3200a420e800905363464014867904be08d470b8ea50bc60f84013803b012e015c26b8cb3196e0e9c7bd83f711a226442cc843f02661614131827b095a429c74c8159032a0ccc31e402980120a6c68c8e8500ae385c26b8cb3196e091c6c4803504be028408781250bda07d40fd8ead0bb617bc74c841b212600f47f584db09b200a40a6861502f606841fe4125801209dc71a8e170f763cbc106829c821f097c70b82471b1200d4004829b1a32015c75084d71d4a178c3028b9f0f821f1416c879d10a218941fb84011d3200f42ff83df1fd600a42658161021e0492123c0090536346402b824704bd07d60fa8e1685370a6c737407181861f3c3c3863b009a01d4038848f13310a6e033800904be0a6c13b823a8537002412f8a211c2e3a8407980310c220fdc2018e990bea010c26483de8013385c6a78e6f04be124468c8031078e3a842338009132e1f7c3ed8f01109e16b485140099cde3a846a780ed013619e46598cb700121414742829b1c6a18444058409080618d47528e9904a6236422c844f0ba50a6e33c8bcc80133a8423380ed0096137c0388e350efe1e1c3c5884f0fc200242d9829b06b609d474843c79a9e39bc2488d1901da385c018804b04be135c1e3816100e21e043de81fd093213ce4b88e98878f353c73784911a3203b470b803104be135c04184f309323a642f785051d0a13e41e3450582ca270a27cce6f1a9e124468c84d704be126474c886b04563a92279ce6f136207f2248ce1711b61244024805b1c6a21c43e487bd09e607e474c855518723a92279c03b04be026c26b82371321124601d825f0136353c73783e10cf200ac353822d046a000471a8e8509220e9466244e79d4a1bd475641fd83fa3a942aa81f91d31077600081dd1bb10e162f9821285473a941518e9908a60e1226fc04d0ed9135e6ec81db0001132644a8000883b08a471a438580ce3a9410386090546305c11e8e990fa23c5c42883f7059218942ef8eac85973e040004221870a141428185d71e7d040e02b81031da1032606481f1044103260648221859a1312064c2210c8a19cc0644255898e095c0f886450ae9088626b866f0e561ca401f82cd0bf2011416586a10d4a088412a8eb70f461c62110c5cb0b8a140c2648257083a026c11042cb88320b2c16686290471135e16684c5019317e4322866d08a203242e383648193069404d82cd0d920322187ce0304b20c3a26aca1711dd02162e586910cce021414644d18b0e1cc436586d10cc2123433988d50c521ab20b9cd5502e636b2262c1a511dd12c60f188ee895f19f42fe85f7208d0fd61fa8d4485e30f84353825f0bee0bc2256c60910ce1892179cddd1bda099c6de42eb838e12bc12f815708860bcc80f844c854300fc4c841c78542121426b81c685430a9425381c78af6087c18e872f0b26097c221809b0a62029c01f82d705b20bac0e382a1142e159c2d3819309fa13fc44e84ac895f097c04d8157088612c42988585095e068c0d2889704c512c601f84af86260b62175c2eb065a12b615c85cd04a511361f9834c8243165c33b856702420462013c03b012e009a21ec44d0879127e24f8bba8933114c021853084e7026c0d08a1704e6434a248c21f1f020c7223fca31167e2cb447f8a7687770d043e6432f926a0d044b142bd9b36099c6cb42638cee0eea065c32f0775032615e871917ce2fc41318bf88013032400480ca88f71e6456f44759762099c5d0446f84ce09846b2445d9ae2)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c10f859116aa0a9c082842f0916413c8748a3b0cf213c4277850f023a009c37f807908c62d7a013c02906a6061c00782a71476143c08e830512ee087c85f874915da04b437282e7099a0a7c353836f0c5e009a012c00f21e206b4012898e801f0014045812b005225ec5898137038615ec153821f147a2d5c0c09109030e1d845b38f81001e138c4228b61061a1a642b781b1033e129c358816d08e22bbc19e83d48363041427686ff08e1060609b81b10385022e01481c70256407c1538a3d0326060401483050ec22d9c3868f43039205bc47c808b057e235a0e4c21f0256407c5ab818103623e044f4802905261d845b3870d0326164c0cf80e3020a0d3c1cb833718f209cc6d741b1825600a45408011039e1a720c0c1810256060c18c8b6683071d840144181805215040e341378052166c0e3412b8eb600a6095800500520a62095c0050052070c4a6875f0c362cc2014c005043e2ca4095819f054e28ac06b8a711f02275c0148b31026e1bfc3868b01030e13b42b784e3165904de00280d714e20a9c515821f165204ac0cf8f8113ae0c544a68145085e03140148b31029e2ccc09b88270af61ccc7a184710ca6111422383bf0ade03242c48b2c829f423438385eb1ed900a6002812b033e035c5388f8113ae031410f8315054e28ac594842f028a25342b987531666053c7b686e30dca060429d8827176a13340144181800a0a9c515821f1652035c538875316660514095819f085e3e044eb80c5062a15cc0a78f6d0dce2b8418186d90a0615ec2c98183030e159c5808521014e0ce41a7829f0361053e002812b033e087c59480d714e20a9c51586ff0e260814276412b800a43c4599812b0ea62cc2095c00521e22ccc1538a2b01ae29c40958b01030e1c147b183610f6200148788b33043e2ca41538a2b01ae29c40a285910af6129c86b85a3165a1b6c27d818100f104ae2bd870d0e66129c26840d781ae004206ec14f075630a406e812a838f1d940e1c005165e070c19841c5867a1d520e1c1c316ca25cc30d41c3800a1d6c5974127816a049a0cfc0051656067c3b08b5a833f00140cf8b59165625b43ad865f16b9067e0028b2b0ec60014595819f12da186a0cfc75d16b9002e002800a832b36f42058d54831339ac68184031cd1046600287130e1a0a5204cc1930231013e02785f907863bca040c005009e0d2415c8195019217e477981890cda18fc00280990aca158c2a882cf04ae0d240f78a17031a02040cf8043015e155c258419f800a095c1a481ef21ba42940154195809e0ae426282d6831317e4779866d0c8207120c2c14b04bd05ee2cc87a082eb00145178ea91461058e05482de81ab03540e140bd9aee320c08883ca80e7097c681804b017a01cc15a81a51aee320c4da849c82c30a9c10f8a4082a7051457f4083800a020c585409d89ea0b147304083800a28d45a68a7b030e10aa03ec27d04bd01a668f87231a2100164de836d207a0012022c50d04ce1012006c25f0886055c2264005800a103c0344005937a01a40228bf70bfa07b400680050b2e115c22886630dc21ab43468745013900165fb81a5034201a4006845708a2116c1d4834f0392075400080450b0a00141e68899093e160c33183410b22061c7ee814510fa2e343d987b90a52211c12686db115213843a08b870cf212fc82f859513021de2022c31302a60014034800d08a2116c12b807d010601141da83ad034a283450b847305aa1d1413641539a4601a2090c121001235ac12d8d768287392412d8e5e824311bc22e406986260ed41d6812100d207241bc858282670bec5d689b482430484099825e8243161c3ab800480d3048409989bf137a0c4c034413383da1cbc2c38103908a1b2c323862901e901a600283b503aa040c33b827d04ea1a9c11980010a1604cc1818041013606840d380691942099c63a41038002142c09983030206098412c8e6282430c4c090413395f60d0456d4121808a097c00283b508860fca081ce3b04ce392a045cf69032625f2041c66f04bd01f622b825e80d307c4065827b070d017681e800f01160174329800f0af63e4415380830022087c878806900fa230428e90070d2a058c081876113da04844f3412d8e1e2592087cef30d721adc631407d8af63e4410f824880d343c402e8653001e15ec7c882a70106004410f88b513b227844ed89b313ae15cc294842f028a048424388c10a5643fc33e834f203e273c5d98c1921721ec202ec0290116003e2bd8f91054e020c008821f00fa1cbc77789850d86003c034875b13d227bc4dc89d517661ec476b805c80fb15ec7c882a70106087c3308669021e003c3ad89e913de233409684a721ae1ac44608f43078201f4339412d80221d6c4dc81450af63e444f48527043e27bc32989f5043a2304090c487085e0f9425f856f0782050a087c01121e2009634a8025086d040e10f800d117a276c3ad89f5086e0622078c63708d903be1f086ab0d4e028e2fd84bc81431b5c1b28bb880a304b4028405f8052000202ed0eb0492230202ccb3513b229cc594840d145900a634a86a70c5e407c35383e1024615ec7c8908d043e183c3a484fd0bba1b8c2d380290fee0164118822700ba0a340d280410eee01b202ec597068e09440908263033e0b4a02cc25f038e0d1a014d08d004e) (ReplayFast.packedGroup 6 0x18e06880630012059c1cf8dcc80c7099c000405580820f842a8855f0ab215942cc806300aa155426e805f21b901560d181910326018c118804107c2166410a80490c9601540b98d971b6635546708dbb10e200cc3e4879915be04a46d582c30329037e7148e7110e21f243cc8adf025239741618c8280ab018c02a8633001d03467c38267022501560c8819300c608c40208c570ab20f842cc82150ac6063c32580df031a15942af855101a21ce40808f870262015426e8291035e0bbc0ae82731fae12ec1e6413180ba437414981d9024e090c10f81b5039104061f080410aa2157c2ac85630aca06340c781930b32064432580df18ae018c11880d10e72099c080823107c201042cc8215031e0644059805506aa0a440d78bb905de05741398fd701ab370c6ab8ce31266059421140d181aa099c08080d10227370c6ab816519c5040611b90dc81ab0fdc0048f8701a2017486e8293038e3fb418940d1842a015426e81af09761d2439983cc80c70644020819304a616f462b855907c2166410a86350ac6063c32580df009206342b2855f0aa2034411e82c705923f5c03180b300aa16e41aa829107de0bbc007873901aa00b4133832b1a5611b467d40d581aa11b468d8e9b080e3a9a06accf71c5e101c7194063847a0b2416382fd01a2094c31a85cd0b8a012432583e100ba437421f810100c6035427e86eb1eb21ce408983131e2605ac1498241064219fc362846d1d5d044e1dc84288203017415a835506260ee40f040d584f61cdc049862d06263742068c30b1981022e3e6808b04f620ea045c1ed015e01540c7810101aa02a43e680d10a220574089811703563ea42a78131011609fc355408b85161a540454131850a09dc3a8808a81a31f3406882771075034605981ed01a204c40578055031e03f405487cd01d6058c0bd81ab0b0e15ec15d8177072620ec191827f1f0e0cc40b9416383da03440b1433184ce376c6cc839b19c50c8e0e58243039e07e40e48657179d000e2128003001d074632b81d086032fc45fc8267180909ce16190ac81ab02a405780d503e207b447787cc84b312e400742218c5215d20b3c1cb068206da02ec05d02cd071609f82211399059e0e2832302cd071602e80010602059c13981c504b109ce0b3830104e6186a12cc25900ba1d944e8430180ba0c020b3c05d02cd0cbe484800e86473e6c180425184a201bc0e7412f9eaa003a042c12f03550016002808480b3001402c4089800a0222190c00508fd077e00281de85bb001416e4319800a0c8a0ffc00503fd0be600282f8862b00144924313800a112a120c00504810c4600283d2861300142194303800a0ec2049c0050125076600281d8860300141b542ef800a0eba176c0050d050b66002837282cf00140b342d7800a261a16ac00508a90ae600289828553001418442a3800a2fa214ec00506f50a6e00287d2853300144074295800a418204ac005012909f6002896284eb00144ab4273800a22d2138c00512bd078e00281e284db0014574426b800a2cd2130c00514e50976002895284b300144e74251800a2762126c005167d091e0028b44848700145174213800a2c12108c00514e908360028ae4840b00145a041fd800a2c1a0fcc005146107d60028b4683e700144ad41ef800a2d0a0f3c005169907760028b4883ab001459d41cf800a28b20e5c005146907260028a32838f001451b41c3800a2b5a0dcc005160506de0028a1c8363001458441ad800a24d20cec00512cd05be0028a7882a3001453b413b800a29aa095c00514f5049e0028a0281cb00141c740d9800a2d3a063c005161902960028b0a80f700145734029900204ec2bd8005094e2b4c34f81e700f605bc0d2812b01b2039405281b9112a43c42d184ff0052049c0638ef105b20ac4176838e827709c4095c0d9094e2b4c2f8821f025619b206cc005094e2b4c34f81e701b201740b784a1001e43c410f86cd082214cc8248201069612543e9875b145a005603785af002a0cd2095c33b07f102962bd80a481e308cc19040a5894e2b4c2d184fb07f21a7c03d85f102de0a2c21a822b044e069416c8213059d01ee2d585a909f61e9202fc45b008f00140958047043e230c14a4047808e116c1f04047825601ec33186870c5a0674023804308a60a9405980051fda087c02f8211031e0faa023c00500f61a1c331812b0aca158c328819d014a18b47f68739043e011c789910b031e06342cc8049042a1d2c09d844b03c600246ed80f11b3104ee0a8813a833b01ec2e685c50b7a1aa203dc12b035a19ac30185ff0bea0f5c0c282eb033a01ec85741ad825615942ee8c62833f001412e832e830723ec3b44137800a0a52095c1370c0607b4095845b08a6087c3578181800a183c31485e5052904de095845b043e097c04d81190e9904ae0958137029f130c0038f12826f116c221412b800a113c22c80950acd041635c885e81170014049838f0e3d01e600286888053170c0f681f2804f00143978eef0d8606dc48a40258d36226c45d84cd04bd003e014800f01ae071a007c025001e23c40c1861b14fd009601481c71f02003c878819f043e022c014805d018a009449c8b0f054e10bc2458a1f0ec205140a78b10804b017401480250ec200a400790f1033e03140d987b5106a1ecc3f887b1030e)) (q (ReplayFast.packedGroup 6 0x1c5460c86d70be61a9c13c823a807f00d4175403d806a097c10f85c8806f00cc0c24035869a02bc059844304be026c1f08095020e06941f981a703b6068407f810b006a18e4158811b0a220894019403584be093c22183e1012a00748578215035e00cc763870d0da21b2c2098245087500ce17b8136805b02cc25c8f17001e12a408480a910760c0401680a700aa025416681a9058e050438c82f30196098c1ca870d0e4207540ee80b103dd00be337805f096602ec7d74009810e0142001c003005e11a4004815d00650026001802f001211a2017c2cb005e00ce02e80b9000200c604b821f005200440bf80e8805f017400186a501a203340078009896a0002001c2cb000600c404a8009005e089c01f803d019a003c01b8033006a15f201bc03f00620254004802f044e00f4066800f00060b2c01a8200806700fc71e83f50122340c02582cb00ba0ad40f4803d00620254004802f044e06940908045007e340c0258e3d007a39a40198031012a00240178227019a39b40398075006e272c08882bb1cb901166818e6900660edc736877f0f021d9c40980bd060d00f601f8d030062000c165805d007a114c24c82b507ea3c5c443871b034a012c1fb84151e0a0b0c089403f80620254004802f044e000c165805d01a200f4229849907ea03b4077400980620b2c02e800907c213dc2a584c3098e31e423a8007029e0a4c068800f060217dc0d2806f0a7207e431480f501420112017c03f107600fc018804100060b2c0d281a7034205c4023802f009a114c38d823c809b39b47148009056604ca017c0090266011c714804d024200bc018800307c2155411885f70286041417080de808f00240998121005e00c400182cb00ba0f8412d80ed1c4e0fd401e82011c9e034421f82310bee050c08282e10582395c26980c305861f2423d8e46807f00c402080030596017404d84990afa10fc2c28101032605c401f85f70c521b2201fc0d102d500c6165805d0012086c12f803104ca03b469e827f06ce0fa2018c2cb0886055c12f803f018235dc023821b1c0200c402e80610f821e7417580711cba2b7c037806a80e3185c02e83850c9e049403840c180ba0694038c277056901ae70080311aee01843e0879d0456002470085e90062092c4e586210df101860048a231c01011e004825f007e09e473880030596126470085e9043600c40668465018100fe00182cb04be126401f800f019a086c714804d00ba002402381a5056a09fc13d8130808f0174007806f1aee3804018825f0012443c3dd87c11e5e1e740948adf190639742f986bb048a030c738403f843638a402680091c0217a401880030596097c24c8e6901360fdc0238991007e35dc0308329079206fc88786f90f761f0c1258f2f1e821e1c15f80751cba047c006831b055616d41074061801238042f480310fd61f0c0fd4047800600d6255800080070b2c02e80b900c2058c0d280090006086c12f80f304fe35dc7008e7104ee00bc2f48e2917ca030a001c2cb00ba01840b181a1034e069401a83f700120f84003809500d604cc09080f3005e38f40018231044e397c0a18e29009a01c408989b51ce20b0c3c08edf1ce6204c2fd88c7020a18f4734400380060b2c02e80b9008e08020b1cce301e636ba035c0350596017405c820104fe068413b8585000e0f84080824f0c66000c0c183ce80c300d41fb82cb00ba02e40048e6b1a2a0a946ea825b034a39446c3827f1d4609dc718804d01861f3c3e8878710a226d423c8e8304623a7a01ac2cb00ba02e4004800f006a096c0308d151ca201ac13f8ea304ee09ec31b8e3105123a3a030c009059600d412d805d017203cc2478ba11746086c0778cff19c609fc68d827704f618dc67b8d110c1a1a0443f8f2d03d601841718d0d1a1208c4092844f000500d602e80b90312017c01a4143801204cc09081650285057625b80008267340c12d8cfe826339c473386370511044e6bb8e5d0266397a080c09b04c60fcc02a40ef8012086c12d857d19fd03563748c090b12032410d40d1852603ac00180d10002344c10f8029096a00440bf800f21760ad466981f706320ae41e080c504990346076829301d6000c11b817f000200a425a82a70022003c12490bb00de09446a483c103f1033616d8d0281171d6c5e440778b4a03ba031c60920b100b6020809b00aa06ac2c2899101d61604443858700c60c6c01681010116378c03b82f3099e033419682bb072605dc06881f8819b040444382d30462033203bcce9110e378c019800902020b24161817701a237346e08adf073e1e740fc81cf0f0a0f0403b408b805a040444382671ba6338c019808b05920b0c0688dc31b7e2b7c0888b270f2e003c53484071b32089c6eb408b84ce040444382f301160aec0bb80d48203356c1338d56819b022c6f18ce91bd2370435983e28117099c6e98dbf126607441be402d910e36cc6d78d551b7200b415d82c91b5622b4179402d9b7233846aa8daf110e05dc0b98dad084606541618dab05f604445938797001e29a401682270579018e02a81ab0082026c2c2899101d61604443857b0b0e15343258c5700c636cc6d78d55011605cc0b38b27067a066a045cdb91b66179c6708231044600b46db84271b2d018e62b888700c608c4593891f001e022c1f382670199) (ReplayFast.packedGroup 6 0x2c4228271061a094c013403380123b3424182dd085a3e142a14027801600b400a816f052a002401180010b0e2114138830d0d320c3c0b680e4802b0024011802d0b0e21140058271061a1a641f8868f0882017406e881d03be094c4c8803b0082039c7668015001d002e004802d043a0c54422858700161d64186869900660c2422082d9004e00242c38845061a1a64067886d03fe034c3154033801200b42c3884500160c3434c85c7043a0c5401982d9175e003c2fd91210c8d00ce004802d0b0e2114005830d0d32171c006c66f001a3eba013c68f0a2e15a402e849702d2215c4148543122e003c01383c10ca613a2016c02300020cf4045402380121b3442285870e661c241f0800d8302191a005c19d0eb209c2004c023026e00241bf805308e5002602581370d2a0024005802d0c8619140e080190d4a0032016c67d025a1a542ba85dd07e2318c40185610502070435284ea801704dc004804b0cfa04b434a807904421c4449184390cb100260238137203e1a540008009001601e424080370e221d2427e8511007e00cc17c8c530c6600b4189403f9176002201bc00b00f2012c09b812d0441002e0048137001a1b843528047026e407c803803f004600043328663006608cc03082f900e61d7c0058fff03dd00360258047026e1a54091901f0046165c000800d008a00dc331803305f201041348599009e0c7a019c3d90001003609b86950d5a115c0564009826e012c33e901f200e04b434a81230046165c08a86d700a6160416781790132045c62080091e56348c2ba86c70d4a1854019852f01fe0b52004c137025a002403c8481001a07943e680a2809704dc80f9007025a008c02581150bf217cc03c404b8bee17f403c4047826e1a54091901f0046165c0c6884b071a3d247e7813f0e9e1e7c37186e50a9e158438880db01c21b040cc804b04c612bc16f8c2305e100fe01181370002011c01f8397071a027201fc00100e200fc023813704e21a544258f491f9e04fc36086e30e22012e0f28076807f012c01f404780e2011c0d8804d026e079c00083410046014405a812d11760454029845f0b02308c036904680a704b40a088b7021e411a028c071008e06c402a804d00f60d740f380010e420d042c587b310a63dac3f880510112017c1ac8053021a187c03382070ed5014603880470362013403d80550b161ec476b805100c2079c00087210682008c07581e3026a22ec0bc814d082e003c63590eb03e90146023807103ce00040eb81b0808f04dc8038071010e00043b08afb07fe052416283970dba162c3d987f105ce0c9414f8137025a267402584f500461a547308dad18e238ec047827b1a86011c02e81e3018a04d409c8b810a5a1b4c03a4047933a04dc03581d31702293c2358529051d008e09b901f0002008c043833d008e014409b8695071a3d247e7813f0f3e1b8c388867d071201da011c08303ce09f4028805d05fa04dc185831704da017c0a3802303ca018424b856b15f2419442b800f105218cc3099047124207ba011c08300a20c2c13e8047004604dc36085bd040618bc0a58185047619ac18e80808107011c000875f03620d041388051026e079434a86c1027e16f42df807680ab0154095404780a2017401181370e72000434a831703c6011c1cb84f507fe36ec6708087067a061c0f288bb00c2363c32487bb109e020c2d940878ec20f12023c137200e0c5c02f808d010e000438e872500a2017417e813706820794030875f04e205bc03d8145030e162c27687b3040a3dac3098046811b014402e8137200e0c5c02f869505fa079c095826d014a4304294858b0f663be47b5885515fe05a4007886300c1021e3af81b08107122c10540758c26324a039c135156e318c2a785651e31017e0e5875f0391014609b9007000201c4039805103ce0eec0d840518f9a01cc09b800100a201c4035875f04da02940f7884b02560be41ae80b300c2122403a805f001101d63af83fb053a0c5c041407380e200043b083d10f9901c680f813680d71a4c83d8fcb09521aac2f882f480c30bb43b2876116ed008e01181370d2a407c07e810909021ab4691822d2169008e17e8137046a08bc114830b062e01840f1901f208e348c34a802280c3018401d8137208e09bc035869516d642d4356808d094642ea035c061026e00044a0806b072e13d41c68db080d7017403382ed00d6125c3af856b03961e9c136406b807604dc138815480c304dc004901f00bf348c47740558ebe05ba028c4a5033e1f32026d007026d012e19e83431645011e57f800e808b17343328646807f079c1a081b0806f17343228646806b1d4c0634033883241aa00cc25f0b9a17442e284cd04be190432185c50b7a09542a484d4801b097c1a3800984be026c1128009007a00d42218095003204d40068193055a00dc0d382eb023200cc31e84fd0a222f640be83b3057e0e0a01bc00d003204d4004803d006a311455b80371f560baa00cc00d07c2097c01a803d007e00640228381032e069c0e24045807a04da00cc18d013602dc00c4009807a00d412f809b07c200ec0068193001200fc00cc6710702006434581590666046a01fc1e306990026006825f01360f84004403d869a097c04d8225012a097c22183f3049e00d401e803f0052087c298815f0086))) (q (q (ReplayFast.packedGroup 6 0x13ec6c582350c5e18a4352822b07c2097c2ba8035025a0074032827b0892000406b805d00361c8c19f80691cea3ac41c58e38803700042bd85a70a2a362c2428327001e035c01f83a300c1002e00c8005001a0004014857b01560ba405a85a7064e362c00782a7004a0b44005862f0c521a942ba825f006a04b400d9005003b1664042802a803713dc15380d70052164c0128013006e08b4078801d05221c6402586bf0431002e11f823900b600da002c0010af6003c1538025000e001400140078032009a002c019000215ec00783271b1612142d38515000a00b401f84f7054e00943908341009a06ac09e80330036025c01b800700160b3401e403f803200040148025007e07540ee81ef0dee40c2016c019000215ec2d384f70052164c01282931b5e0cf41cb83a100a236c46d682c700ae23ba012c02d0001002634a80090dc60152004c0250011018618d831080bf0c6c181405d8636024a02cc31b05ad015e488800880ab1fcc004405386360a62028d0f50011013e80f8008809b064c004404b86360392009c057006e004c0184047930a0022022c04303ca0042020c45300860f7400885ff187d00fe01481ef054e035c0e588ff025500ee2bc80150206008201ac89b001100be3a38008804f00ec01b801b0065002e0028095009d00260048027000215ec017800b0ec2005c016800f00520abc58e4027804e00240058761002e2b72017c00101ae00bc005801714d900be3b08008804f401c00540098016009c000815b027600b40048029025e1034109402783861b7400481470016005c05280350002035c10f8029027606e4109840d004e00bc44a81fc806b04bc000400b800200d400580a50b0e002406b8029001e04ec109840d0059002e00480010af6035c10f80290eb629bc14d8b1f001e002c016c02f005a362a007c00f065d00d63b08034801300240db875b1452005c3b08a26806f03ac104403381d62642018c0eb01d100be25d805c805b076c02e4027878201fa011c56f0379008600a872e802f00143aa4015800a1b32008c3f707b5003e25a800e80130a9c0004005802a00141f087330e5e1c2c3868709030a18040138646800b000404a86610cd219bc0108029002e00c41a8800900220684002870d01c60d7c35286a10a06140483a40058cc219a469180048043008401140278bee0882011cfa1000100860ed80008033087c00040158af20002006c3470031002e0628fc511fe062c41b83990f2a03e2004c01100ba00a410f8623001e362c0048fcd0a5640340138015005a1d6c0058a8f131a0084545400b805a1d6c00a8d8b0012009c10f86231f9a14ac806800f00ba15ec1538029001a008c0058a4c801b0174806800f16fe291c1e0806f197a339458f84e5001a02fa016c0150012087c3118fcd0a56403400780110af60a9c014802d005e00cc13a8845061a1a64314821711f500ce02e840d004607e2017c00f00ba054415c8021042100b600a80091f9a14ac6c58623001e004402e857b054e00a433c86a10e5e230c36181ab023a05d4016815109260842016c06f028a0ddc260824c802b362c00480270c4600441538029043e0052013c98f0d420dc2004c32700110056342805880130024311821f1566003c00882a700520054493802700461d8452040278ec22912011c05d078200862b781bd1b650056007805d039e09040fc82430376181a004c05d0022188c00780090eb60054010802900de008c54582e5151d008e004805d0022188c0078015004200a40378027200e008a013c305001e051c3b08a8913160a5a011c76114cd008610f8362802b002410f802900ba188c0078015081a1d845b640158012087c014805d0022188c007806f15660a9c00a855b078213948538d3500ba03143ad8623001e01bc0148cbd0ec22e1480f8b1c802b00a4494800b8c4610340074009843e00a402e80110c46003c293806f15660a9c02c82410012002c206824c8017188c15380110052087c02c800f1b1612141e08dd30d8a21d2004c00f0422054415c82a90041001e675900b1b79000600480011e661c3400582d90b0e3da42468985032602fc36185f90ca619846158351062a005402e8bf5001e189c04a86610b3a008c251841309ee001c565828704ad008e31383ed2232108401d84f7039900562c380bf130a3da438680c905fe1342006c2a11f31002e0048f9b000300240058631001600241a280230002186c49f87650359000600487070b0e1cc4361908d0ca627dc7f68001067a186c0f681f104e209740f9827509120d2c7da8258801700240168587108a002c138830d0d32003400a83f1220900560048023005a0a8c10e8315001a00bc16c800b04e2033c0b78187052a161c422830d0d320364382820511a61ec4054825321ee0012006c00d005a002c00480230b0e2114138830d0d32171c0a588d5042e0a32006c02d0016005400480230b0e2114138830d0d32171c04b8253001a00242c38845061a1a640bf80e9013e182c21882d505050056004802d0546161c422800b04e20c3434c80d90e0a163c10e8315097e110434783f105b215bc00a816f030e00cc04b8009004600b41518587108a002c138830d043a0c5425f80d90b1e1c1434c868f07e2110416c856f002a05bc0c3803304020024011802d0b0e) (ReplayFast.packedGroup 4 0x6400281a5000215ec00780d700520094005806f0a4e1d84001821104c20b942b981512192147a001c0190ec200042bd800f004a002c03780d70052000c18c826b1d86123c1de83e50f1e151415b40038ec200042bd800f004a002c0378005034a0a9c0148495001a002400380030cae1c847da824d01aa225440c86d50f35002601280010af6003c005806f001a1d8400e802904ea0024803820d114e017a00ec0010ec200a43a98246802701bc009401b80821622009c48f077a0f94009854517fd004e0378833106e3dac3ca8153074a03ea005c005034a00042bd800f054e035c01480250ec2002a006cfc51f822212005c019039e049c12185731f8a20c441490d1077e0f042c481f8800b002c00280b5000215ec0078327008a00042bd80ab1b16003c15380d70052009445d800d0036004c01890af0e86007c31786290d4a15d412f802f025a09ec02e8dd0803700042bd800f054e009415a803700b6012469980011b16374c6cc8d910bde00e439f80631bb61a8c6eb400b8002002c00a83e10075002e00280011b16035c00586a10d461a5445d873d005e01f402e88930035002e00288bb000a02d4000857b0156003c153802500161a9c137801d16d600da00ed07d215e0072005c00b000a003405a80010af602ac2d384ff09fa)) (q (ReplayFast.packedGroup 3 0x42bd800f054e00a4012875b13ba291a003c005034a00042bd800f0012162400182a7004a123c00380c5001600347e2806f106e1ee43ca80f70046292c0fc80150366011a005c019000e000c000857b001e0094005816100260752005c019004a001c06280010af6003c24782a7002a005c02380590e5a1e3c7618a430eb6073a003c019000600042bd800f054e035c003800b04c22a143ad8017150d002e28c8025091e0f041728fb300de1b0c0108a04800f00140d280010af6003c00485890006035c003875b151e005c54640098032010c00883dd0bfe2062003c005034a00042bd800f01ae054400d88948007) (q (ReplayFast.packedGroup 2 0xc0038009000a0844544875b002e2a2a004c019000e000c000802916da09ac00b875b16dd001600380010af6003c00182a7005200940028a4503de01bc3ad8b85197a013a002c0010af6003c0038005034a00242c482a70052005400b8021008e1b0c029800b048609341b48bb2801700540238017000e) (ReplayFast.packedGroup 0 0x80d70052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29364 : (runProg 6 (evenMask 217) (s29364,get4 s29364 0) p29364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  intro h16 h60 h64 h70 h78 h84 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u120 (R u87 (R u84 Z1234 84) 87) 120)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 (R u84 Z923 84) 90),Z4903,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1849,(R Z6268 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z7425 u88 88) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R u87 Z1191 87),Z5284,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,(R Z6466 u88 88),Z2047,Z2047⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7734 u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u70 Z383 70),Z4324,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u60 Z1420 60),Z5708,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2232 107),Z6812,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z617,Z4628,Z617,Z617⟩,⟨(R u87 Z1612 87),Z5845,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7248 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z981 87),Z5004,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1884,Z6324,Z1884,Z1884⟩,⟨(R u60 Z2636 60),Z7479,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1266,Z5454,Z1266,Z1266⟩,⟨Z2080,Z6556,Z2080,Z2080⟩,⟨(R u120 Z2869 120),(R Z7783 u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z474,Z4352,Z474,Z474⟩,⟨Z1469,Z5741,Z1469,Z1469⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6863,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4708,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u64 Z1638 64),(R Z5994 u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2479,(R Z7322 u16 16),Z2479,Z2479⟩,Z3420⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3715,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1063 u23 23),Z5034,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1964,Z6392,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z7572 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z304,Z4026,Z304,Z304⟩,⟨(R u90 Z1341 90),Z5486,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6612,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2942⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4536,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1528,Z5769,Z1528,Z1528⟩,⟨(R u45 Z2306 45),(R Z7098 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3237⟩,⟨⟨Z775,Z4811,Z775,Z775⟩,⟨Z1742,(R Z6124 u88 88),Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z7349 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,Z5247,Z1104,Z1104⟩,⟨Z1996,Z6434,Z1996,Z1996⟩,⟨(R u120 Z2762 120),(R Z7644 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4118,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1365,Z5663,Z1365,Z1365⟩,⟨Z2203,(R (R Z6767 u16 16) u88 88),Z2203,Z2203⟩,(R u43 Z3019 43)⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨Z1588,Z5806,Z1588,Z1588⟩,⟨(R u109 Z2325 109),(R Z7203 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z822,Z4866,Z822,Z822⟩,⟨Z1782,Z6212,Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z7377 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,Z4958,Z956,Z956⟩,⟨Z1856,(R Z6284 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z7430 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5296,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2051,(R Z6474 u88 88),Z2051,Z2051⟩,⟨(R u120 Z2816 120),Z7748,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u70 Z392 70),Z4331,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1440 90),Z5712,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2236 107),(R Z6830 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z637 45),Z4646,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u87 Z1616 87),Z5856,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2382,(R Z7261 u94 94),Z2382,Z2382⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1023 84),Z5011,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1888,Z6336,Z1888,Z1888⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (R Z7503 u88 88) u94 94),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3886,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1278 u26 26),Z5463,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2085 120),(R Z6578 u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7789 u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4476,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1475,Z5753,Z1475,Z1475⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6872,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3189⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4746,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1657,Z6006,Z1657,Z1657⟩,⟨(R Z2485 u128 128),(R Z7330 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3436⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R u87 Z1070 87),Z5042,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1968 u6 6),Z6410,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2719 113),(R Z7588 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z324 u23 23),Z4042,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1348 90),Z5493,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6648,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2978⟩,⟨⟨(R u43 Z531 43),Z4552,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5777,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2313 109),(R Z7138 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z806 78),Z4844,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1755,Z6144,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R Z7356 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩⟩,⟨⟨⟨Z146,Z3794,Z146,Z146⟩,⟨Z1113,Z5257,Z1113,Z1113⟩,⟨Z2012,Z6442,Z2012,Z2012⟩,⟨(R u120 Z2771 120),(R (R Z7653 u88 88) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z348,Z4207,Z348,Z348⟩,⟨Z1385,Z5670,Z1385,Z1385⟩,⟨(R u43 Z2211 43),(R Z6775 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z587 u16 16),Z4588,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1596 u23 23),Z5817,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u45 Z2330 45),Z7217,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4875,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1804 43),(R Z6236 u16 16),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2529 49),(R Z7388 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4964,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1863,Z6300,Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R Z7454 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3859,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5305,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2058,(R Z6486 u88 88),Z2058,Z2058⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7772 u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4340,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1447 84),Z5723,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2240 107),(R Z6848 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4668,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1625,Z5960,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7298 u16 16) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1030 84),Z5015,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1904 45),(R Z6354 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u84 Z2670 84),(R Z7533 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3992,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u90 Z1286 90),Z5467,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2090,(R Z6585 u94 94),Z2090,Z2090⟩,⟨Z2893,Z7812,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z492 78),Z4508,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1507,Z5759,Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R Z7058 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z747 u16 16),Z4773,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),Z6014,(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2492 49),(R (R Z7335 u16 16) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1084 87),Z5050,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u70 Z1979 70),Z6418,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,(R Z7599 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z332 87),Z4064,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5501,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2176,Z6696,Z2176,Z2176⟩,(R u90 Z2990 90)⟩,⟨⟨(R u107 Z547 107),Z4556,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,Z5788,Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R Z7142 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨Z813,Z4854,Z813,Z813⟩,⟨Z1770,(R Z6172 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3811,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u70 Z1140 70),Z5268,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2020,(R Z6453 u88 88),Z2020,Z2020⟩,⟨(R u120 Z2775 120),(R (R Z7657 u88 88) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z363,Z4218,Z363,Z363⟩,⟨Z1397,Z5685,Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R Z6784 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R Z591 u16 16),Z4600,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1602,Z5823,Z1602,Z1602⟩,⟨(R u45 Z2335 45),Z7223,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4884,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z6246 u16 16) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z7411 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z5000,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1876,Z6312,Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z7458 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3864,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),Z5448,(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨Z2067,Z6524,Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R Z7778 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4348,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1456 84),Z5731,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2244 43),(R Z6852 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3153⟩,⟨⟨(R u109 Z660 109),Z4688,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,Z5978,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7311 u16 16) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5023,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1930 109),(R Z6368 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z7542,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4016,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1306,Z5475,Z1306,Z1306⟩,⟨(R u120 Z2094 120),(R Z6592 u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u90 Z499 90),Z4518,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1517 u94 94),Z5763,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2297 45),(R Z7064 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3211⟩,⟨⟨Z758,Z4783,Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6108 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1097,Z5216,Z1097,Z1097⟩,⟨(R u70 Z1987 70),Z6426,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2755 u56 56),(R Z7603 u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u87 Z336 87),Z4096,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5656,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2195,(R Z6752 u88 88),Z2195,Z2195⟩,Z2999⟩,⟨⟨(R u107 Z556 107),Z4564,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1579,Z5797,Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R Z7182 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u78 Z817 78),Z4860,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1778,(R Z6188 u88 88),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3524⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3817,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u87 Z1187 87),Z5272,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R (R Z6458 u88 88) u94 94),Z2038,Z2038⟩,⟨Z2787,(R Z7678 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z378 u16 16),Z4236,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1410,Z5696,Z1410,Z1410⟩,⟨(R u107 Z2227 107),Z6800,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 Z3067 60)⟩,⟨⟨Z613,Z4616,Z613,Z613⟩,⟨(R u87 Z1607 87),Z5831,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2358 109),(R Z7233 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3327⟩,⟨⟨(R Z906 u20 20),Z4892,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1838,(R (R Z6258 u16 16) u94 94),Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z7417,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3608,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u84 Z924 84) 90),Z4927,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1850,(R Z6272 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7426 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3825,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1192 87),Z5286,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,(R Z6468 u88 88),Z2048,Z2048⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7735 u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z384,Z4328,Z384,Z384⟩,⟨(R u60 Z1423 60),Z5709,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2233 107),(R (R Z6820 u88 88) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R u87 Z1613 87),Z5846,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2363 109),Z7251,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z5006,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1885,Z6328,Z1885,Z1885⟩,⟨(R u60 Z2642 60),Z7483,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,Z5458,Z1267,Z1267⟩,⟨(R u120 Z2081 120),(R Z6572 u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2872 120),(R Z7784 u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4366,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1470,Z5745,Z1470,Z1470⟩,⟨(R u43 Z2249 43),Z6869,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4730,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u64 Z1640 64),(R Z5996 u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2482 u128 128),(R (R Z7323 u16 16) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3716,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1064 u23 23),Z5035,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1965 u6 6),(R Z6402 u88 88),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),(R Z7573 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z4028,Z305,Z305⟩,⟨(R u90 Z1342 90),Z5487,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6616,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2946⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨Z1534,Z5772,Z1534,Z1534⟩,⟨(R u45 Z2308 45),(R Z7108 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3250⟩,⟨⟨Z776,Z4812,Z776,Z776⟩,⟨Z1748,Z6132,Z1748,Z1748⟩,⟨(R u113 Z2510 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1106,Z5248,Z1106,Z1106⟩,⟨Z1997,Z6436,Z1997,Z1997⟩,⟨(R u120 Z2763 120),(R Z7648 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z344,Z4120,Z344,Z344⟩,⟨Z1371,Z5664,Z1371,Z1371⟩,⟨Z2204,(R (R Z6770 u16 16) u94 94),Z2204,Z2204⟩,(R u107 Z3037 107)⟩,⟨⟨Z567,Z4582,Z567,Z567⟩,⟨Z1591,Z5809,Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R Z7206 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z828,Z4867,Z828,Z828⟩,⟨Z1784,Z6216,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z7379 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z4959,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1858,(R Z6288 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R Z7432 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3848,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5297,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2053,(R Z6478 u88 88),Z2053,Z2053⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7757,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u70 Z394 70),Z4332,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5715,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2237 107),Z6833,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z638 45),Z4648,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1617,Z5862,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7281,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1024 84),Z5012,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1889,Z6340,Z1889,Z1889⟩,⟨(R u84 Z2664 84),(R Z7522 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3974,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1279 u26 26),Z5464,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,(R Z6580 u94 94),Z2086,Z2086⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7791 u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 Z486 78),Z4488,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1477,Z5754,Z1477,Z1477⟩,⟨(R u107 Z2269 107),Z6878,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3201⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4749,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1672 u88 88) u94 94),Z6007,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R Z2486 u128 128),(R (R Z7332 u16 16) u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1072 87),Z5045,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1969 u6 6),Z6412,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2720 113),Z7593,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u23 23),Z4044,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1349 90),Z5494,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2155,Z6676,Z2155,Z2155⟩,(R u90 Z2979 90)⟩,⟨⟨(R u43 Z532 43),Z4553,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5778,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2314 109),(R Z7139 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z807 78),Z4847,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1756,Z6148,Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z7357 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3501⟩⟩,⟨⟨⟨Z148,Z3799,Z148,Z148⟩,⟨(R u70 Z1127 70),Z5258,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2015,Z6444,Z2015,Z2015⟩,⟨(R u120 Z2772 120),(R (R Z7654 u88 88) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z353,Z4212,Z353,Z353⟩,⟨Z1387,Z5671,Z1387,Z1387⟩,⟨(R u43 Z2214 43),(R Z6777 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z588 u16 16),Z4592,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1599,Z5818,Z1599,Z1599⟩,⟨(R u45 Z2331 45),(R Z7218 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4878,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6240 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z7390 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 (R u84 Z967 84) 87),Z4965,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1870,(R Z6302 u88 88),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z7455 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3860,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1215,Z5306,Z1215,Z1215⟩,⟨Z2060,(R Z6488 u88 88),Z2060,Z2060⟩,⟨(R u120 Z2821 120),(R Z7773 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4342,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5724,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2241 107),(R Z6849 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4670,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1626,Z5964,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),Z5016,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1905 45),(R Z6356 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z7534 u94 94),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4008,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u90 Z1287 90),Z5468,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u120 Z2091 120),(R Z6586 u94 94),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z496 78),Z4512,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1510,Z5760,Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R (R Z7059 u16 16) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z748 u16 16),Z4774,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1676 u88 88) u128 128),Z6016,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2495 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1093,Z5056,Z1093,Z1093⟩,⟨(R u70 Z1982 70),Z6420,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2734,(R Z7600 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z333,Z4080,Z333,Z333⟩,⟨(R (R u90 Z1356 90) u94 94),Z5502,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,(R Z6739 u94 94),Z2177,Z2177⟩,(R u90 Z2991 90)⟩,⟨⟨(R u107 Z548 107),Z4558,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,Z5790,Z1575,Z1575⟩,⟨(R u109 Z2318 109),(R Z7175 u16 16),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u78 Z814 78),Z4857,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1772,Z6182,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3813,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5269,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2021,(R Z6454 u88 88),Z2021,Z2021⟩,⟨(R u120 Z2776 120),(R (R Z7658 u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z372,Z4220,Z372,Z372⟩,⟨Z1398,Z5686,Z1398,Z1398⟩,⟨(R u43 Z2224 43),Z6787,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z602,Z4602,Z602,Z602⟩,⟨(R u87 Z1603 87),Z5826,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2337 45),(R Z7227 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4887,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6248 u16 16) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z7413,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),Z5001,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1879,(R Z6314 u94 94),Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R Z7459 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3866,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),Z5449,(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z2076,(R Z6536 u94 94),Z2076,Z2076⟩,⟨(R u87 Z2831 87),(R Z7779 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z455,Z4349,Z455,Z455⟩,⟨Z1466,Z5733,Z1466,Z1466⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6853 u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3158⟩,⟨⟨(R u109 Z663 109),Z4690,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u64 Z1632 64),Z5980,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2435,(R Z7316 u16 16),Z2435,Z2435⟩,Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3708,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5027,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1931 109),Z6376,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R Z7568 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 Z296 70),Z4020,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u90 Z1335 90),Z5476,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2095 120),(R Z6594 u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u90 Z501 90),Z4520,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1518,Z5766,Z1518,Z1518⟩,⟨(R u45 Z2298 45),(R Z7066 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3213 64)⟩,⟨⟨Z772,Z4803,Z772,Z772⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6112,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,Z5217,Z1099,Z1099⟩,⟨(R u70 Z1988 70),Z6428,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2756 u56 56),Z7608,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u87 Z340 87),Z4100,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1360,Z5658,Z1360,Z1360⟩,⟨Z2198,(R Z6755 u94 94),Z2198,Z2198⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u107 Z557 107),Z4566,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1582,Z5800,Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z7184 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R u78 Z818 78),Z4861,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1779,(R Z6198 u94 94),Z1779,Z1779⟩,⟨Z2522,(R (R Z7367 u16 16) u94 94),Z2522,Z2522⟩,Z3545⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3818,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u87 Z1188 87),Z5275,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(R (R Z6459 u88 88) u94 94),Z2043,Z2043⟩,⟨Z2801,(R Z7683 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4248,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1411,Z5700,Z1411,Z1411⟩,⟨(R u107 Z2228 107),Z6802,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z614,Z4618,Z614,Z614⟩,⟨Z1608,Z5837,Z1608,Z1608⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7234 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3328⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4893,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1840,(R (R Z6260 u16 16) u94 94),Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z7418,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z926 90),Z4935,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1852,(R Z6278 u16 16),Z1852,Z1852⟩,⟨(R u49 Z2576 49),(R Z7428 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3830,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1193 87),Z5290,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R Z6469 u88 88),Z2049,Z2049⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7737 u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z388,Z4329,Z388,Z388⟩,⟨(R u60 Z1432 60),Z5710,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2234 107),(R Z6823 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u45 Z633 45),Z4642,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1614,Z5852,Z1614,Z1614⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7258 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),Z5007,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1886,Z6332,Z1886,Z1886⟩,⟨(R (R Z2651 u20 20) u56 56),Z7484,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1275 u26 26),Z5459,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2082,(R Z6574 u94 94),Z2082,Z2082⟩,⟨(R u120 Z2878 120),(R Z7787 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z483 u26 26),Z4368,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1471,Z5746,Z1471,Z1471⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6870,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4732,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u64 Z1643 64),Z6000,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2483,(R Z7325 u16 16),Z2483,Z2483⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1065 u23 23),Z5040,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1966 u6 6),(R Z6404 u88 88),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),(R Z7574 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,Z4030,Z309,Z309⟩,⟨(R u90 Z1343 90),Z5489,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6620,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u43 Z519 43),Z4548,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5773,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2310 45),(R (R Z7109 u88 88) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3252⟩,⟨⟨(R u78 Z804 78),Z4838,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1749,(R Z6134 u94 94),Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R Z7354 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z1108,Z5251,Z1108,Z1108⟩,⟨Z2000,Z6438,Z2000,Z2000⟩,⟨(R u120 Z2764 120),(R Z7649 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u87 Z345 87),Z4194,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1378,Z5665,Z1378,Z1378⟩,⟨Z2206,(R Z6772 u16 16),Z2206,Z2206⟩,(R u107 Z3042 107)⟩,⟨⟨Z579,Z4584,Z579,Z579⟩,⟨(R Z1593 u23 23),Z5810,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2327 109),(R Z7215 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4871,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),Z6220,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z7383 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z4960,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1859,Z6296,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z7444 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z3854,Z189,Z189⟩,⟨(R (R u87 Z1197 87) u88 88),Z5301,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2054,(R Z6480 u88 88),Z2054,Z2054⟩,⟨(R u120 Z2818 120),(R Z7769 u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z404 u88 88),Z4334,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1442 90),Z5716,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2238 107),(R Z6839 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4652,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1618 87),Z5868,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R u84 Z1025 84),Z5013,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1890,Z6350,Z1890,Z1890⟩,⟨(R u120 Z2666 120),(R Z7531 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3976,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1281 90),Z5465,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2087 120),(R Z6582 u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7792 u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u90 Z488 90),Z4496,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1503,Z5755,Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z7055 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3205 u128 128)⟩,⟨⟨Z724,Z4750,Z724,Z724⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),Z6008,(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2490 49),(R (R Z7333 u16 16) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1082 87),Z5046,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u70 Z1973 70),(R Z6414 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2725 113),(R Z7597 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4046,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1353 90),Z5497,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2174,Z6680,Z2174,Z2174⟩,(R u90 Z2982 90)⟩,⟨⟨(R u107 Z542 107),Z4554,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5781,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2315 109),(R Z7140 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z810,Z4848,Z810,Z810⟩,⟨Z1768,Z6152,Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R Z7358 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3503⟩⟩,⟨⟨⟨Z152,Z3800,Z152,Z152⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨Z2017,(R Z6450 u88 88),Z2017,Z2017⟩,⟨(R u120 Z2773 120),(R (R Z7655 u88 88) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z359,Z4214,Z359,Z359⟩,⟨Z1388,Z5678,Z1388,Z1388⟩,⟨(R u43 Z2216 43),Z6780,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u60 Z3054 60)⟩,⟨⟨Z589,Z4594,Z589,Z589⟩,⟨(R u87 Z1600 87),Z5821,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2332 45),Z7220,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4881,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6242 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z7393 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u84 Z968 84) 87),Z4991,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1874,(R Z6304 u88 88),Z1874,Z1874⟩,⟨(R u113 Z2604 113),(R Z7456 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1222 u20 20) u23 23),Z5312,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2062,(R Z6498 u94 94),Z2062,Z2062⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7776 u94 94),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4344,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1451 90),Z5726,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2242,(R Z6850 u94 94),Z2242,Z2242⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z657 109),Z4672,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1627,Z5972,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1035 84),Z5019,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1918 109),Z6364,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z7535 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4010,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1290 90),Z5471,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u120 Z2092 120),(R Z6587 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2916⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4514,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1515 u94 94),Z5761,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),(R Z7061 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z749 u16 16),Z4778,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z6020,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2496 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z5212,Z1095,Z1095⟩,⟨(R u70 Z1984 70),Z6422,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2742,(R Z7601 u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z334 87),Z4084,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1357 90),Z5508,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2178,Z6742,Z2178,Z2178⟩,(R u90 Z2992 90)⟩,⟨⟨(R u107 Z551 107),Z4560,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,Z5794,Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R (R Z7176 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u78 Z815 78),Z4858,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1774,Z6184,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3814,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1185 87),Z5270,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2025,(R Z6456 u88 88),Z2025,Z2025⟩,⟨Z2778,(R Z7663 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4224,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1399,Z5691,Z1399,Z1399⟩,⟨(R u43 Z2225 43),Z6789,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z608,Z4604,Z608,Z608⟩,⟨Z1605,Z5827,Z1605,Z1605⟩,⟨(R u109 Z2356 109),(R Z7228 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4888,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1833,(R Z6252 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z7414 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z979 87),Z5002,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1881,(R Z6316 u94 94),Z1881,Z1881⟩,⟨Z2626,Z7464,Z2626,Z2626⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3868,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5452,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2077,Z6540,Z2077,Z2077⟩,⟨(R u87 Z2833 87),(R Z7780 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1467,Z5736,Z1467,Z1467⟩,⟨(R u43 Z2246 43),Z6857,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 Z3162 64)⟩,⟨⟨(R u109 Z664 109),Z4702,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u64 Z1634 64),(R Z5982 u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u64 Z2449 64),(R (R Z7320 u16 16) u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5028,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1939,Z6380,Z1939,Z1939⟩,⟨(R u49 Z2700 49),(R (R Z7569 u88 88) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,⟨(R u90 Z1336 90),Z5479,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2097,(R Z6596 u94 94),Z2097,Z2097⟩,(R u113 Z2930 113)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4528,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1521,Z5767,Z1521,Z1521⟩,⟨(R u45 Z2299 45),(R Z7073 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3220 64)⟩,⟨⟨Z773,Z4807,Z773,Z773⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6118,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1100,Z5220,Z1100,Z1100⟩,⟨(R u70 Z1989 70),Z6430,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2757 u56 56),(R (R Z7634 u88 88) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z341,Z4104,Z341,Z341⟩,⟨Z1361,Z5661,Z1361,Z1361⟩,⟨Z2201,Z6758,Z2201,Z2201⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1584,Z5801,Z1584,Z1584⟩,⟨(R u109 Z2323 109),(R Z7193 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u78 Z819 78),Z4862,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1780,(R Z6200 u94 94),Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R (R Z7368 u16 16) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩⟩,⟨⟨⟨Z174,Z3820,Z174,Z174⟩,⟨(R u87 Z1189 87),Z5276,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R (R Z6460 u88 88) u94 94),Z2044,Z2044⟩,⟨Z2804,(R Z7701 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u70 Z380 70),Z4252,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1413,Z5701,Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R Z6806 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u60 Z3076 60)⟩,⟨⟨Z615,Z4620,Z615,Z615⟩,⟨(R u87 Z1609 87),Z5841,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),(R Z7235 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3339⟩,⟨⟨(R Z908 u26 26),Z4896,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1841,(R Z6261 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z7419,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,Z4956,Z936,Z936⟩,⟨Z1853,(R Z6280 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R Z7429 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3837,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1194 87),Z5291,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,(R Z6472 u88 88),Z2050,Z2050⟩,⟨(R u120 Z2815 120),(R Z7738 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u70 Z390 70),Z4330,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5711,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2235 107),(R Z6825 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 Z634 45),Z4644,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1615 87),Z5855,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7259 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),Z5010,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1887,Z6334,Z1887,Z1887⟩,⟨(R u120 Z2660 120),(R Z7492 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u26 26),Z5462,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 Z2083 120),(R Z6576 u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7788 u94 94),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4474,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1474,Z5752,Z1474,Z1474⟩,⟨(R u43 Z2251 43),Z6871,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3176⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4741,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R Z1646 u16 16),Z6005,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2484 u128 128),(R Z7328 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1068 u23 23),Z5041,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1967 u6 6),Z6406,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),(R Z7579 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4032,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1347 90),Z5492,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6640,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u43 Z522 43),Z4550,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1541 u26 26),Z5774,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2312 45),(R Z7128 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3255⟩,⟨⟨(R u78 Z805 78),Z4840,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1754,(R Z6136 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z7355 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1110,Z5256,Z1110,Z1110⟩,⟨Z2006,Z6440,Z2006,Z2006⟩,⟨Z2769,(R (R Z7652 u88 88) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z346 87),Z4196,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨(R u43 Z2210 43),(R Z6773 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z586 u16 16),Z4586,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1594 u23 23),Z5816,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2328 109),Z7216,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4874,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),(R Z6234 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2528 49),(R Z7386 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4961,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1862,Z6298,Z1862,Z1862⟩,⟨(R u49 Z2591 49),(R Z7453 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R (R u87 Z1198 87) u88 88),Z5302,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2056,(R Z6484 u88 88),Z2056,Z2056⟩,⟨(R u120 Z2819 120),(R Z7770 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z406,Z4336,Z406,Z406⟩,⟨(R u84 Z1444 84),Z5717,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2239 107),Z6842,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4656,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1621,(R Z5906 u88 88),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1029 84),Z5014,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u45 Z1892 45),Z6352,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z7532 u94 94),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3990,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u90 Z1283 90),Z5466,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u120 Z2089 120),(R Z6584 u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7794 u94 94),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4506,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1506,Z5756,Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z746 u16 16),Z4772,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6012,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2491 49),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1083 87),Z5049,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u70 Z1976 70),(R Z6416 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),(R Z7598 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,Z4048,Z331,Z331⟩,⟨(R (R u90 Z1354 90) u94 94),Z5498,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2175,Z6684,Z2175,Z2175⟩,Z2989⟩,⟨⟨(R u107 Z545 107),Z4555,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,Z5782,Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z7141 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z812,Z4849,Z812,Z812⟩,⟨Z1769,Z6160,Z1769,Z1769⟩,⟨(R u113 Z2516 113),(R Z7360 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,⟨(R u70 Z1131 70),Z5267,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2018,(R Z6452 u88 88),Z2018,Z2018⟩,⟨(R u120 Z2774 120),(R (R Z7656 u88 88) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z360,Z4216,Z360,Z360⟩,⟨Z1393,Z5679,Z1393,Z1393⟩,⟨(R u43 Z2222 43),(R Z6781 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z590 u16 16),Z4596,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1601,Z5822,Z1601,Z1601⟩,⟨(R u45 Z2334 45),Z7221,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4882,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6244 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R Z7402 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u84 Z969 84) 87),Z4997,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1875,Z6308,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z7457 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3863,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),Z5444,(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨Z2064,Z6508,Z2064,Z2064⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7777 u94 94),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4346,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5730,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2243 43),(R Z6851 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z659 109),Z4676,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u64 Z1629 64),Z5976,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7308 u16 16) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5020,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1924 109),(R Z6366 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z7537 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4012,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1299,Z5472,Z1299,Z1299⟩,⟨Z2093,(R Z6588 u94 94),Z2093,Z2093⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z498 78),Z4516,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1516 u94 94),Z5762,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2294 u124 124),(R Z7062 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z750,Z4779,Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6024,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,Z5214,Z1096,Z1096⟩,⟨(R u70 Z1985 70),Z6424,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2754,(R Z7602 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z335,Z4092,Z335,Z335⟩,⟨(R (R u90 Z1358 90) u94 94),Z5653,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2179,Z6751,Z2179,Z2179⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z554 107),Z4562,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1578,Z5795,Z1578,Z1578⟩,⟨(R u109 Z2320 109),(R (R Z7179 u16 16) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u78 Z816 78),Z4859,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1776,(R Z6186 u88 88),Z1776,Z1776⟩,⟨(R u113 Z2520 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3521⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3816,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 Z1186 87),Z5271,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R (R Z6457 u88 88) u94 94),Z2032,Z2032⟩,⟨Z2785,(R Z7674 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4228,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1409,Z5692,Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R Z6797 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z612,Z4614,Z612,Z612⟩,⟨(R u87 Z1606 87),Z5830,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2357 109),(R (R Z7229 u88 88) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3326⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4889,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1837,(R Z6256 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z7415,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z980 87),Z5003,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1882,Z6320,Z1882,Z1882⟩,⟨Z2628,Z7475,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z3875,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,Z5453,Z1254,Z1254⟩,⟨(R u120 Z2078 120),Z6548,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2867 120),(R Z7782 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z463,Z4351,Z463,Z463⟩,⟨Z1468,Z5737,Z1468,Z1468⟩,⟨(R u43 Z2247 43),Z6859,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u78 Z698 78),Z4704,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1636,(R Z5984 u88 88),Z1636,Z1636⟩,⟨(R Z2457 u16 16),(R Z7321 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3418⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3712,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5030,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1943,Z6384,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z7570 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,Z4024,Z302,Z302⟩,⟨(R u90 Z1337 90),Z5480,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6604,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z503 78),Z4534,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1523,Z5768,Z1523,Z1523⟩,⟨(R u45 Z2301 45),(R Z7086 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3229⟩,⟨⟨Z774,Z4808,Z774,Z774⟩,⟨Z1731,Z6120,Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,Z5221,Z1102,Z1102⟩,⟨Z1990,Z6432,Z1990,Z1990⟩,⟨(R Z2760 u56 56),(R (R Z7643 u88 88) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u87 Z342 87),Z4116,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1362,Z5662,Z1362,Z1362⟩,⟨Z2202,(R Z6766 u16 16),Z2202,Z2202⟩,(R u43 Z3018 43)⟩,⟨⟨Z559,Z4570,Z559,Z559⟩,⟨Z1585,Z5805,Z1585,Z1585⟩,⟨(R u109 Z2324 109),Z7202,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z821,Z4863,Z821,Z821⟩,⟨Z1781,Z6208,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z7373 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3821,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1190 87),Z5283,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R Z6464 u88 88),Z2046,Z2046⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7733 u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u70 Z381 70),Z4322,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1419,Z5707,Z1419,Z1419⟩,⟨(R u107 Z2230 107),(R Z6809 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3105⟩,⟨⟨Z616,Z4626,Z616,Z616⟩,⟨Z1611,Z5842,Z1611,Z1611⟩,⟨(R u109 Z2361 109),(R Z7239 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3351⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4897,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1847,(R Z6264 u16 16),Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z7424 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29364 ok29364)
