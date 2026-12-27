import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s37103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 1071953479075741744) (lf 90117)) (node (lf 10268876937) (lf 6641539514444890226704) (lf 10268876937) (lf 10268876937)) (node (lf 140200551866551) (lf 123156577386536) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 116009483894820) (lf 778271) (lf 778271))) (node (node (lf 40134926016521) (lf 3285391) (lf 11141021734) (lf 40134926016521)) (node (lf 88255274414894044026257412) (lf 9371657641756916432920) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514274869385) (lf 138550948364346) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 1071972723750453328) (lf 7315742795) (lf 7315742795))) (node (node (lf 774698310208405636) (lf 116559171977244) (lf 8781587032269226901566) (lf 774698310208405636)) (node (lf 59926403964941) (lf 9371954879332323426328) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 7600896327959819272246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 137455262646450) (lf 8707800026287440527368) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 7674638256168252850316) (lf 1008906383028650038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987297813) (lf 1144037459110920220) (lf 64324987297813) (lf 64324987297813)) (node (lf 778263) (lf 7600977402648716738632) (lf 778263) (lf 778263)) (node (lf 3178761) (lf 90169483231246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1062963872007028816) (lf 1335443)) (node (lf 837756402512576650) (lf 116557896908816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 581699) (lf 1134999473396121640) (lf 581699) (lf 581699)) (node (lf 876645) (lf 1004399484933111844) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3416479) (lf 97868346441776) (lf 110511187435657)) (node (lf 10847144904496058220550) (lf 98966247473176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 139651667968076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389501029) (lf 6493893499862860808200) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365063) (lf 954849988058832926) (lf 87420906365063) (lf 87420906365063)) (node (lf 792728653582860428) (lf 1008898681950502940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448841) (lf 9298086854736732602422) (lf 5436448841) (lf 5436448841)) (node (lf 8523833451) (lf 765699906978791436) (lf 8523833451) (lf 8523833451))) (node (node (lf 15944596496389) (lf 109962102112320) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819292327) (lf 123155906297886) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 9298167932724164952142) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 129751902421006) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 7674638258362913259556) (lf 11074084997)) (node (lf 88521357582479) (lf 9297996761853464100880) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747289221) (lf 138550008840236) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 14966718512) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 878288798419763216) (lf 1071953475720249392) (lf 10403029131)) (node (lf 57727112224777) (lf 9297969744653746339864) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 8264961099116549947444) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 6567779555349635563528) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44531361898505) (lf 13087719478) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132547092496) (lf 837768490630152220) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912724066449) (lf 8265042167208377647162) (lf 114912724066449) (lf 114912724066449)) (node (lf 1711436586065690716) (lf 8707610877302113878028) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 954846693886673028) (lf 1135017070347386952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 9371765731446508404766) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 950363984107126792) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 97866467393556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 936838889426518052) (lf 10134560903)) (node (lf 123156108132496) (lf 810731499300290584) (lf 123156108132496) (lf 123156108132496)) (node (lf 13893165191) (lf 139650057355316) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1728616) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 900827138058944536) (lf 130855037943876) (lf 42333143965709)) (node (lf 90068884532266470469812234) (lf 918817891968090136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854109071898132620) (lf 8265042163909842763828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 792708308187611144) (lf 7449976913) (lf 7449976913))) (node (node (lf 97317584773263) (lf 16913031292) (lf 97317584773263) (lf 97317584773263)) (node (lf 133602945179827) (lf 138546787123228) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 954873077803057216) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114833121) (lf 936825695286984716) (lf 17114833121) (lf 17114833121))) (node (node (lf 12282159251) (lf 1144037463741677664) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 9371864810638310735902) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 950363984509779982) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 1062939682751217700) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 13154648132) (lf 1106053)) (node (lf 2080612379) (lf 7526983229984559317008) (lf 2080612379) (lf 2080612379)) (node (lf 139650796044470) (lf 7527082322370501181480) (lf 139650796044470) (lf 139650796044470)) (node (lf 1826975) (lf 1310803) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869319544422404) (lf 3457393) (lf 1071947978162110502) (lf 79791760605869319544422404)) (node (lf 99517145063557) (lf 7527028270378879615000) (lf 99517145063557) (lf 99517145063557)) (node (lf 936859236700815496) (lf 13825065024) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181262891) (lf 130856044626030) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828891447050372) (lf 138551552344092) (lf 8707800059272789360708) (lf 918828891447050372)) (node (lf 59926403915789) (lf 819741997224149020) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 900819985864589366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300533) (lf 720654015100207116) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422724115) (lf 102265520652346) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 6862945487022662680606) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038938879508502) (lf 9298086864632337252424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3326217) (lf 93468018163726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3408201) (lf 1071986464424575084) (lf 872488965)) (node (lf 1279072873654468628) (lf 6715425569931664982032) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 9371873823335123632168) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 116009483436068) (lf 876611) (lf 876611))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 11812012080) (lf 7379382255801213173892)) (node (lf 1035920284480454790) (lf 109961363914776) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 139651802185806) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 720657313366704136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955783) (lf 1135014319085289502) (lf 113810124955783) (lf 113810124955783)) (node (lf 1062944631225090188) (lf 12080021532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448785) (lf 9371900852629469298742) (lf 5436448785) (lf 5436448785)) (node (lf 16980599019) (lf 936836692819181580) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801155093) (lf 112163272884288) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405033) (lf 6862999530218191224862) (lf 12282405033) (lf 12282405033)) (node (lf 761883) (lf 9372081013107238862932) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 936826794798612494) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 97867541135396) (lf 13221601413)) (node (lf 8191075032088930599054) (lf 927820693310537744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 9371756731943835041836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 122607358509104) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 89619861864464) (lf 114361155321906) (lf 11476787339)) (node (lf 92919941079177) (lf 7822239225953552613400) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 7527109350565335220276) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 8781388844198808289288) (lf 8523735147) (lf 8523735147))) (node (node (lf 44533509398541) (lf 548928) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318323159184) (lf 918834384642424860) (lf 97318323159184) (lf 97318323159184)) (node (lf 1008921229322190992) (lf 9298077849736501100602) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139105000063196) (lf 7674638245168773726220) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 954862087250813060) (lf 1008918479804039244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957843482) (lf 8264979101420431556638) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728715) (lf 950340894631034892) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 129752305074196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 765703203097755686) (lf 11208351879)) (node (lf 352291) (lf 927825091356753944) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 112162400469046) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 15839518828) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 1135014318682636312) (lf 13959594064) (lf 81000833945388945089052676)) (node (lf 129204227498123) (lf 1134990677303099416) (lf 129204227498123) (lf 129204227498123)) (node (lf 61028331806735) (lf 9298077846437966217268) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449747505) (lf 104462731952136) (lf 7449747505) (lf 7449747505))) (node (node (lf 97316510998665) (lf 98966985769012) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816619585683) (lf 954873077803057180) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726246480931749908) (lf 1008918473160097856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 720657313769357326) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 6715299469142098378768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 9371900839435329765406) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 122606285127700) (lf 6241755165) (lf 6241755165)) (node (lf 3162419) (lf 936839992696242214) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 15973220462) (lf 1597573)) (node (lf 2080595987) (lf 92368640737296) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 7822239234749645635624) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 116012436684880) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370119) (lf 3178869) (lf 114360618450986) (lf 110511187370119)) (node (lf 125905692565637) (lf 94568200896536) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 17046683712) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 6493884492663606050824) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 878300893987373086) (lf 1071971067906293840) (lf 43432789811215)) (node (lf 130304007577771) (lf 954849988058529820) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465229) (lf 1008906378532094006) (lf 5436465229) (lf 5436465229)) (node (lf 13724936101521842143284) (lf 78074720927756) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12013723795) (lf 954870335869190202) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 9371720695450234617886) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 9372081006510169096264) (lf 1826967) (lf 1826967)) (node (lf 3293453) (lf 96766553096206) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 6567788577942053109796) (lf 1409392645)) (node (lf 1302559) (lf 9371756716550672252944) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 950363986120392742) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 7674701315354766327856) (lf 7379454317793767399556)) (node (lf 26940786663461) (lf 123155503644696) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 138553498501216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 10738532360) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927828394321764490) (lf 107213658521640) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288703017) (lf 13422362652) (lf 3288703017) (lf 3288703017)) (node (lf 6510223377) (lf 900822184887844922) (lf 6510223377) (lf 6510223377)) (node (lf 17114816699) (lf 6125057699778824273932) (lf 17114816699) (lf 17114816699))) (node (node (lf 83418980840616371454885892) (lf 116561319460928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1499305) (lf 8264952079822667284510) (lf 1499305) (lf 1499305)) (node (lf 1007691) (lf 130856044576863) (lf 1007691) (lf 1007691)) (node (lf 3440925) (lf 792721505279934484) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 114360215797796) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 7600977371862391160848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 11946156082) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 1144021517400522768) (lf 114361960628286) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 837753097870065688) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 9371783757939645825076) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485263) (lf 91268592222216) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389090457605734408) (lf 13826023502) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 102258876825628) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 8265096210403906191418) (lf 696403) (lf 696403)) (node (lf 14093884496544365527102) (lf 104463000387596) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1677910023) (lf 1008922871206674467) (lf 1677910023) (lf 1677910023)) (node (lf 138001528610995) (lf 918821190502973470) (lf 138001528610995) (lf 138001528610995)) (node (lf 1663131) (lf 1004407179904008204) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 8781587009179482718228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 8707655927592038826022) (lf 7305658333200028598407)) (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 950373883335802942) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098436) (lf 548892) (lf 130857722298476) (lf 81000834017453136398098436)) (node (lf 8633913990596238000266) (lf 8265060162915189489688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 9298113875234985246772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047094321) (lf 129751499767816) (lf 7047094321) (lf 7047094321))) (node (node (lf 114910844559501) (lf 1144013269854871604) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929061901273753084066) (lf 1008918473160097820) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120960574963860) (lf 1008919572671742016) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260675) (lf 10738581518) (lf 3260675) (lf 3260675))) (node (node (lf 1261056275853262868) (lf 9297843639466133225488) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956087) (lf 94569274638376) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980386013) (lf 14161182740) (lf 16980386013) (lf 16980386013)) (node (lf 3309875) (lf 855777398426681386) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1062953976402378814) (lf 1597575)) (node (lf 10671579275) (lf 100065222246416) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 9297996775047603634216) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304993) (lf 130856044986478) (lf 15101304993) (lf 15101304993))) (node (node (lf 110510650499205) (lf 3187075) (lf 11409457194) (lf 110510650499205)) (node (lf 8412526037914533249156) (lf 7527046284777389129752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 113263388508236) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 630578721601978376) (lf 16846250155) (lf 16846250155))) (node (node (lf 81605370651179753903570950) (lf 107212987432990) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390243469) (lf 11274616860) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 9371846809433940754486) (lf 6510223439) (lf 6510223439)) (node (lf 8389615731) (lf 8781289767206029213708) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 1135014320964337722) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437512784544503480342) (lf 10603724830) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973385289) (lf 9298167931624653324364) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 97866064740366) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 8781397866791225835556) (lf 4630683653)) (node (lf 10551960982613777367054) (lf 8264961079325340647440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 109962706092076) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 116009617752102) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 1597475) (lf 936845486496284720) (lf 5033271307)) (node (lf 57727649128487) (lf 810731500105793560) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 819754092523339828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 1071944681372106760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 13087703092) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 15033171996) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 1008908577555349562) (lf 123709085573321) (lf 123709085573321)) (node (lf 2072701) (lf 8707601870102859120652) (lf 2072701) (lf 2072701))) (node (node (lf 117108257235077) (lf 138551552344128) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482905) (lf 7379517371482252951582) (lf 1482905) (lf 1482905)) (node (lf 1827037) (lf 950356287525617672) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 90169885884436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 11006804004) (lf 4764803079)) (node (lf 123705863905425) (lf 9371954874934276915216) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893181639) (lf 112162266251316) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 14161576004) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932939) (lf 13087473688) (lf 12751634494) (lf 42333143932939)) (node (lf 792726454291169416) (lf 8264979098121896673304) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306960629901) (lf 954862082686713908) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877774) (lf 93467615510536) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 114908697059469) (lf 15033172003) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031301390908245950482) (lf 112155286831132) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 9371954898024021098554) (lf 1990867) (lf 1990867)) (node (lf 17114816703) (lf 129751768203276) (lf 17114816703) (lf 17114816703))) (node (node (lf 10671562903) (lf 1144030862041055299) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 1134993975837982750) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 122606285078542) (lf 6510321749) (lf 6510321749)) (node (lf 3162411) (lf 855774099891798052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209159) (lf 3342691) (lf 104464745218086) (lf 40133852209159)) (node (lf 88253503491431971867082756) (lf 7379409281792660979736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754491495030974873608) (lf 112162668904506) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047258185) (lf 1071979319612260414) (lf 7047258185) (lf 7047258185))) (node (node (lf 95117487743109) (lf 13086752796) (lf 882809987549134910) (lf 95117487743109)) (node (lf 26941055131661) (lf 8265096191712208519192) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 9372080995515052818484) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385142991847472) (lf 7674701293364533772296) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114910844690577) (lf 107214598045750) (lf 114910844690577) (lf 114910844690577)) (node (lf 1482805) (lf 1008919572671741980) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 1144030862041055296) (lf 974937) (lf 974937)) (node (lf 3326211) (lf 1062937482520002574) (lf 3326211) (lf 3326211))) (node (node (lf 88520954929289) (lf 900799095143366672) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705567) (lf 11274813480) (lf 69823216705567) (lf 69823216705567)) (node (lf 1135030266232471756) (lf 116008409694228) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3506487) (lf 882802294725836848) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 11946688562) (lf 90119)) (node (lf 10805780617) (lf 6715326490739862650896) (lf 10805780617) (lf 10805780617)) (node (lf 140200551866527) (lf 138549740404776) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843423) (lf 116009618112550) (lf 1843423) (lf 1843423))) (node (node (lf 40134926082057) (lf 3375473) (lf 882796793409601574) (lf 40134926082057)) (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 139650460008506) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 129756532932712) (lf 7315742763) (lf 7315742763))) (node (node (lf 918813498284261508) (lf 116561319460892) (lf 1071961172301643838) (lf 918813498284261508)) (node (lf 26941055082509) (lf 9372080980121890029592) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 8264979114614571089974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329415253) (lf 8781587002582412951560) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7674638256168252850312) (lf 1008913531129298998) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1387137825643986964) (lf 1144052852273938460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 974919) (lf 8265060189303468556360) (lf 974919) (lf 974919)) (node (lf 3211529) (lf 7231862345302922264590) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1071971071261786192) (lf 1597587)) (node (lf 51129237020685) (lf 123154966773776) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 1144006672785080360) (lf 614467) (lf 614467)) (node (lf 876647) (lf 14161313828) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3441021) (lf 104465416306736) (lf 110512261177481)) (node (lf 100616656707719) (lf 100065759117336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 116562057658446) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 78074452492296) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431687) (lf 954870333990141982) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062946280693907620) (lf 1134999473395925020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388905489) (lf 9371873831031705026614) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523833403) (lf 792721504743063564) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 109964249595968) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282290327) (lf 138549069316126) (lf 12282290327) (lf 12282290327)) (node (lf 761939) (lf 9372081009808703979598) (lf 761939) (lf 761939)) (node (lf 3293461) (lf 9530408974) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 792723701350400036) (lf 13221568645)) (node (lf 105014166282383) (lf 9371783738148436525072) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840311429) (lf 139649520484396) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 950367285326413872) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 9664225296) (lf 96764808724528) (lf 11476770955)) (node (lf 57727649128457) (lf 9371756720948718764056) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 9297978767246163886132) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 90169080578056) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398543) (lf 13087752250) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318390276241) (lf 98960341893148) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085556881) (lf 9298059835337991585850) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711436585663037532) (lf 93467883945996) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 954862087250813074) (lf 1144024264971190307) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439015923739) (lf 837756396404949022) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827019) (lf 1004407179635572744) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 104463537258516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8781587017975575740452) (lf 11208302727)) (node (lf 123156108083344) (lf 83567178907672) (lf 123156108083344) (lf 123156108083344)) (node (lf 15503777927) (lf 102266795671606) (lf 15503777927) (lf 15503777927)) (node (lf 129757741613220) (lf 1826920) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 42334217707533) (lf 918841536568459288) (lf 13959495760) (lf 42334217707533)) (node (lf 10994736881380117200906) (lf 927825091357048856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854107422429315212) (lf 9371846808334429126708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 8781442887394336833544) (lf 7449976881) (lf 7449976881))) (node (node (lf 114909770817679) (lf 17046986878) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816485367955) (lf 139646432968732) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 1008916274136809536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089185) (lf 8707800028486463782924) (lf 2089185) (lf 2089185))) (node (node (lf 10671546503) (lf 1144052856904466556) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 9371873817837565493278) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369941) (lf 950367283044712462) (lf 8389369941) (lf 8389369941)) (node (lf 3391789) (lf 1071946882005975076) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 13959954512) (lf 1138821)) (node (lf 1946378259) (lf 7600770206279531741200) (lf 1946378259) (lf 1946378259)) (node (lf 1144019321196298398) (lf 7822230227550390878248) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843297) (lf 1728672) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3482023) (lf 96768432144426) (lf 84122371432583)) (node (lf 125906229469349) (lf 7822176175558769311768) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514207752328) (lf 14227767360) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960235) (lf 5239505895649074839560) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 139651063988252) (lf 8781587035567761784900) (lf 918828891648401540)) (node (lf 11068532859376786243596) (lf 837756396002066460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 918834384642506806) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 6051171644292049518604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 107214866481210) (lf 10134659219) (lf 10134659219)) (node (lf 12148056213) (lf 7527028273677414498334) (lf 12148056213) (lf 12148056213)) (node (lf 1728711) (lf 9371900862525073948744) (lf 1728711) (lf 1728711)) (node (lf 3178765) (lf 7674611224670521081870) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 129753110446188) (lf 1409359877)) (node (lf 1279072873654468620) (lf 6862999522521609830416) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 122606553202724) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 129754184122416) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 112160387203096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 81372987424776) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 711647915559436422) (lf 1144021518340046878) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1062946280693858444) (lf 12214255644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223433) (lf 9298167919530025418806) (lf 6510223433) (lf 6510223433)) (node (lf 16980598971) (lf 1062937482385784844) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190509573) (lf 113254932676643) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405017) (lf 810734798640676894) (lf 12282405017) (lf 12282405017)) (node (lf 778315) (lf 9372081019704308629600) (lf 778315) (lf 778315)) (node (lf 3522841) (lf 8707800029585975410702) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 801730900605157412) (lf 11074183301)) (node (lf 8191210140627843104918) (lf 1008885487811166224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 9371765739143089799212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1062965522348212272) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 107212047908880) (lf 11946229810) (lf 13624270987)) (node (lf 11879653543) (lf 8264961083723387158552) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 7822257255745224917044) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 6272640657369000624136) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398537) (lf 1597504) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879678096) (lf 954863182198259740) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322158224) (lf 9371864826031473524794) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089087) (lf 792710507210866700) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1135019269370642508) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 9297996769550045495326) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056403) (lf 14161117196) (lf 2056403) (lf 2056403)) (node (lf 3260709) (lf 9933062164) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 96768163708966) (lf 13355835527)) (node (lf 417827) (lf 954846689523630104) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 113261912113206) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 15973638254) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 1144021517937393688) (lf 15838576744) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 1143997876692058136) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465414) (lf 9371864822732938641460) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315726417) (lf 107761266884616) (lf 7315726417) (lf 7315726417))) (node (node (lf 114908697043081) (lf 107214463828020) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213631667) (lf 1008916274136809500) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 1135019264605519936) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 81373390077966) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 6862873421732043227152) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 9298167906335885885470) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 950349691261059092) (lf 8389369885) (lf 8389369885)) (node (lf 3195187) (lf 91270203375654) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1310836) (lf 1138823)) (node (lf 2080595979) (lf 756683906530738192) (lf 2080595979) (lf 2080595979)) (node (lf 175926223028272) (lf 9297978760649094119464) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 122609506451536) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3277173) (lf 11409358890) (lf 110512261111943)) (node (lf 6641602578041397330052) (lf 6641602569237720039448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 116561655005256) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 76974940848136) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789794827) (lf 819744752982736926) (lf 8781713142954398154832) (lf 43432789794827)) (node (lf 95119232770189) (lf 1008893184392282140) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 1135007169977516086) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523800631) (lf 7010402336126691033100) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1008908577555300387) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 98966650126366) (lf 34638307680279) (lf 34638307680279)) (node (lf 1630359) (lf 8265069198701746569292) (lf 1630359) (lf 1630359)) (node (lf 3162383) (lf 7674638246268285353998) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 91270471270436) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 6863008529720864587792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 100067101294636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1004407181648838694) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3473791) (lf 8781505959779352690736) (lf 1138699)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 139653010145376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 855771899257929736) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927828394321764486) (lf 1008913530189774888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605713) (lf 13690830876) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 918836583665762362) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315707) (lf 90169349013516) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516071190675) (lf 123156241842240) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499289) (lf 9371756724247253647390) (lf 1499289) (lf 1499289)) (node (lf 614427) (lf 950337595827666952) (lf 614427) (lf 614427)) (node (lf 3473693) (lf 10738630676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3359063) (lf 11006705700) (lf 1105927)) (node (lf 88521357598865) (lf 8265060158517142978576) (lf 88521357598865) (lf 88521357598865)) (node (lf 5302198343) (lf 100067638165556) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 14966734898) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 89620398440472) (lf 12751536190) (lf 1155085)) (node (lf 97318121808009) (lf 7379535382582227583000) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629957) (lf 900818886352961588) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 747672311913824264) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 79724190736521) (lf 14227767331) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 954865381221548060) (lf 32439284441139) (lf 32439284441139)) (node (lf 680003) (lf 9298113878533520130106) (lf 680003) (lf 680003)) (node (lf 14093884494345342271550) (lf 107761535320076) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3691192343) (lf 1008922871206674499) (lf 3691192343) (lf 3691192343)) (node (lf 105015911211163) (lf 927828389891932190) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 116007872823308) (lf 2056347) (lf 2056347)) (node (lf 3211559) (lf 747687708834709540) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8781442903887011250214) (lf 1122313)) (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 139650191573046) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 116011228266558) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 1597468) (lf 15838642284) (lf 95117487743115)) (node (lf 1053944578863022218) (lf 9298077831044803428376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644899552838074382) (lf 9371900851529957670964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657385143260479568) (lf 130851011411976) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 97317584773257) (lf 837769597188259894) (lf 97317584773257) (lf 97317584773257)) (node (lf 8929043885775664726162) (lf 1135019264605519900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112082825364) (lf 1135020364117164096) (lf 117112082825364) (lf 117112082825364)) (node (lf 3285391) (lf 855771899660582926) (lf 3285391) (lf 3285391))) (node (node (lf 1261056275853262856) (lf 9371630615761105649680) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823350956063) (lf 98967321215016) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 14966489108) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 1062942981286101034) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1071961175657136190) (lf 1204363)) (node (lf 12550660251) (lf 102264245534736) (lf 12550660251) (lf 12550660251)) (node (lf 21475369008) (lf 900812289283194920) (lf 21475369008) (lf 21475369008)) (node (lf 15101206689) (lf 14161281140) (lf 15101206689) (lf 15101206689))) (node (node (lf 110511187370117) (lf 3219847) (lf 7674701312056231444522) (lf 110511187370117)) (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 116561923440716) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 720654014831771656) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593089371192508422) (lf 900827138461597726) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130304007577765) (lf 837761893560287260) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412305) (lf 8265060179407863906358) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615723) (lf 720657313635139596) (lf 8389615723) (lf 8389615723))) (node (node (lf 29138736029715) (lf 1144016568389681187) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819292339) (lf 109961766567966) (lf 12819292339) (lf 12819292339)) (node (lf 5973385241) (lf 9371954907919625748556) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 107761669537806) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 93469494558756) (lf 4630814725)) (node (lf 88521357615255) (lf 9297978747454954586128) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377215173) (lf 112161729380396) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 14161362986) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 878285499884830736) (lf 8707800048277673082928) (lf 2885804043)) (node (lf 57727112241161) (lf 7527082313574408159256) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 7527091336166825705524) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598604) (lf 6125057697579801018376) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 26939175854093) (lf 12214255651) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477609) (lf 16912449564) (lf 4362477609) (lf 4362477609)) (node (lf 114912858284177) (lf 1135009369000771642) (lf 114912858284177) (lf 114912858284177)) (node (lf 14020088513050675347548) (lf 8781388846397831544844) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 117110136316053) (lf 139648916504640) (lf 117110136316053) (lf 117110136316053)) (node (lf 1384601) (lf 7527091324072197799966) (lf 1384601) (lf 1384601)) (node (lf 1810643) (lf 1004399483054063624) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 93468420816916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 7674701308757696561188) (lf 2617368583)) (node (lf 88521290481808) (lf 9372080975723843518480) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503794375) (lf 116560312827956) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 14966882372) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217674763) (lf 878301993096364056) (lf 114362363281476) (lf 42334217674763)) (node (lf 1400875) (lf 9297996766251510611992) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1008905279020466228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663182) (lf 765686710423339016) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 88520417992841) (lf 15033172035) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031319405306755432466) (lf 113254932676636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728659) (lf 9372080998813587701818) (lf 1728659) (lf 1728659)) (node (lf 17114718399) (lf 130851279847436) (lf 17114718399) (lf 17114718399))) (node (node (lf 10268893319) (lf 1144030866671910996) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 1144001175226941470) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 950349690858405902) (lf 6510321741) (lf 6510321741)) (node (lf 3195179) (lf 882795697656070180) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 107763280150566) (lf 13745036271621)) (node (lf 88255274414894044227608610) (lf 7526983234382605828120) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485877768) (lf 113262180548666) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047028777) (lf 116011228364862) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787525) (lf 109964249595932) (lf 8707746012778725933118) (lf 112709673787525)) (node (lf 59926672416811) (lf 9298113859841822457880) (lf 59926672416811) (lf 59926672416811)) (node (lf 113813078204559) (lf 837769590544482358) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657384043480219696) (lf 855758702970912776) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6493974569610265067656) (lf 900827140072210486) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 29140480991253) (lf 1008922871206674460) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 1135030259721961536) (lf 729111) (lf 729111)) (node (lf 3350935) (lf 1071944681774759950) (lf 3350935) (lf 3350935))) (node (node (lf 10268893321) (lf 918813493921284112) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672799) (lf 112161460944936) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 1062965520469164052) (lf 794719) (lf 794719)) (node (lf 3522871) (lf 936845490254381104) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 1062947379332612146) (lf 155655)) (node (lf 720660063086346376) (lf 6862900443329807499280) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200551833759) (lf 139649252048936) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 116010289201200) (lf 1827023) (lf 1827023))) (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 936839988938145830) (lf 79790579942186610048679940)) (node (lf 95119098552453) (lf 6715371531134182948888) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455598217) (lf 13422362688) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 130856044576872) (lf 7449960523) (lf 7449960523))) (node (node (lf 7527046280383705464964) (lf 123156241842204) (lf 8781713133058793504830) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 10603446300) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297806) (lf 9297996782744185028662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329415221) (lf 1062924286098735112) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7674638256168252833928) (lf 1135014320695902262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170917) (lf 92369580261406) (lf 12148170917) (lf 12148170917)) (node (lf 581655) (lf 9371864833728054919240) (lf 581655) (lf 581655)) (node (lf 3227913) (lf 8781388847497343172622) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 129753110380648) (lf 7158066364012550996100)) (node (lf 1279038238836817932) (lf 138548129792016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 14966620196) (lf 843843) (lf 843843))) (node (node (lf 110512261243017) (lf 3473789) (lf 107763951239216) (lf 110512261243017)) (node (lf 819747502366670982) (lf 102264782405656) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 7010402333927667777544) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124972175) (lf 1008913529518686238) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 11543085084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 8265096208204882935862) (lf 6510223437) (lf 6510223437)) (node (lf 17114833147) (lf 10738565132) (lf 17114833147) (lf 17114833147))) (node (node (lf 46731190542357) (lf 112155286831139) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 139648580960286) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 9298167936022699835476) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 7674701296663068655630) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 8707655926492527198244) (lf 10000375941)) (node (lf 105014032031895) (lf 900799095143661584) (lf 105014032031895) (lf 105014032031895)) (node (lf 125908377182341) (lf 6862999537914772619308) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 950373882396278832) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 13087408144) (lf 8781713125362212110384) (lf 13624254603)) (node (lf 97318121824421) (lf 6863008534118911098904) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 9371765743541136310324) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413527748780) (lf 7231862342004387381256) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 26939175837705) (lf 524323) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318323159184) (lf 1008905279020367900) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085524113) (lf 9371846811632964010042) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980599021) (lf 96766418878476) (lf 16980599021) (lf 16980599021))) (node (node (lf 7822230218758660702340) (lf 1144024264971190339) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 67623924949035) (lf 7527109338470707314718) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056415) (lf 122604674154504) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 114359142055956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 1062939679261524004) (lf 13355786375)) (node (lf 303139) (lf 900803493189877784) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 12214337590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 15838576723) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 1008913529116033048) (lf 129756331606096) (lf 42334217805837)) (node (lf 102815948431499) (lf 954846689523925016) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898083468) (lf 7600977391653600460852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 97865662087176) (lf 7449944145) (lf 7449944145))) (node (node (lf 114910844559503) (lf 17046683715) (lf 114910844559503) (lf 114910844559503)) (node (lf 133603213615283) (lf 918844280247222300) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 1135017065582231616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072801) (lf 8781587004781436207116) (lf 2072801) (lf 2072801))) (node (node (lf 12282224791) (lf 5829855753602429288464) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 8265096195010743402526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1071972719321268238) (lf 6241820701) (lf 6241820701)) (node (lf 3211569) (lf 11141382182) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1310824) (lf 1204357)) (node (lf 1946378251) (lf 9297870661063897497616) (lf 1946378251) (lf 1946378251)) (node (lf 139650796044446) (lf 8264952085320225423400) (lf 139650796044446) (lf 139650796044446)) (node (lf 12986944728738600517712) (lf 1826976) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3506545) (lf 104465013653546) (lf 92918464454791)) (node (lf 99517413499013) (lf 9297915701458217795608) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699792520) (lf 15033172032) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846266603) (lf 720652915320127496) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 756694358199435294) (lf 1071964470836527172) (lf 1171471)) (node (lf 97318390292645) (lf 918821190502694940) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 927841584031465526) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936101522781798452) (lf 6124958620587021942796) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10403094675) (lf 918841538850160698) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 9297915704756752678942) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728663) (lf 9298167929425630068808) (lf 1728663) (lf 1728663)) (node (lf 3195149) (lf 765690008958222350) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 6272640672762163413028) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 810727102059282448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 9298167911833444024360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1071972720797663268) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 130853695766576) (lf 7379454317793297612932)) (node (lf 1035927981061849222) (lf 113259898847256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 138552693194836) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 7674512142180183867400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7600770206283894702214) (lf 11274838056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 12482723868) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 9371954895824997842998) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114816755) (lf 1071944681640542220) (lf 17114816755) (lf 17114816755))) (node (node (lf 46732801187861) (lf 113260637044800) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499317) (lf 7527082316872943042590) (lf 1499317) (lf 1499317)) (node (lf 680011) (lf 116009617580070) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 8781587005880947834894) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 104464611000356) (lf 13221666949)) (node (lf 8191210140627843104910) (lf 1134986279256588304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1071972721602969648) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 11946328114) (lf 11476885643)) (node (lf 97318121824393) (lf 9297978751853001097240) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306960662733) (lf 8264979113515059462196) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 6494001586253917896712) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035389090457605750796) (lf 13423370312) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879645328) (lf 1008906378532012060) (lf 11879645328) (lf 11879645328)) (node (lf 1008921229187940496) (lf 8265069188806141919290) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14093884496544902529118) (lf 8707655913298387664908) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677910035) (lf 1144026468625399884) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124557991190806554) (lf 9371783745845017919518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728667) (lf 14966423564) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 8707718968091217477652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 7674638259462424887334) (lf 11208417415)) (node (lf 1351843) (lf 1008889885857382424) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 116560447045686) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1728628) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098442) (lf 107212987154460) (lf 15972810856) (lf 81000834017453136398098442)) (node (lf 1053944578930204834) (lf 8265042148516679974936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100948774286038799349235726) (lf 9298086853637220974644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315726385) (lf 114358336749576) (lf 7315726385) (lf 7315726385))) (node (node (lf 97317584773261) (lf 1008913530995081268) (lf 97317584773261) (lf 97317584773261)) (node (lf 133603213598867) (lf 927853678659469340) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960574963908) (lf 1144026463994478656) (lf 120960574963908) (lf 120960574963908)) (node (lf 3227907) (lf 738678309348737038) (lf 3227907) (lf 3227907))) (node (node (lf 1261021641035644936) (lf 684626312492679184) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956091) (lf 9371954882630858309662) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 950350790772703252) (lf 15101305045) (lf 15101305045)) (node (lf 3227955) (lf 792727003643379754) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 936853186835775550) (lf 1204359)) (node (lf 3959676955) (lf 94567664025616) (lf 3959676955) (lf 3959676955)) (node (lf 21475369022) (lf 9371765736944066543656) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 14161281128) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3252619) (lf 129753781469226) (lf 84122371432581)) (node (lf 8412526040113757855906) (lf 6715389545532692463640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7181279307) (lf 138551887888456) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 7010393326728413020168) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794823) (lf 878301993499017246) (lf 1071986461069115496) (lf 43432789794823)) (node (lf 130303739125925) (lf 1134993975837704220) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1144014369366474806) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056315) (lf 7674485122781442850828) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 1008908577555374138) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 100066161770526) (lf 65425170161703) (lf 65425170161703)) (node (lf 122059885166742) (lf 9298086866831360507980) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293455) (lf 792711606722494478) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 819734301314039824) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 102266124582956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 116009617653798) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3506559) (lf 882802290967740464) (lf 1006739467)) (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 139654889193596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 936836692550746120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394254614662) (lf 1144006675268616232) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 13825064988) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 927843783054721082) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846250171) (lf 7231862344203410636812) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108257235091) (lf 123158389325888) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148088985) (lf 6863008537417445982238) (lf 12148088985) (lf 12148088985)) (node (lf 1007643) (lf 950340894362599432) (lf 1007643) (lf 1007643)) (node (lf 3490077) (lf 855771900063236116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 129753378816036) (lf 1006706695)) (node (lf 123705863954585) (lf 8265069165716397735952) (lf 123705863954585) (lf 123705863954585)) (node (lf 4899528711) (lf 102266661453876) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 12751364158) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 107212584484888) (lf 129755123646526) (lf 15944059559947)) (node (lf 11342749833) (lf 7527109335172172431384) (lf 11342749833) (lf 11342749833)) (node (lf 121509793800333) (lf 918833285130879028) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983758) (lf 8707610875103090622472) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520417992845) (lf 14227767363) (lf 88520417992845) (lf 88520417992845)) (node (lf 63225610018867) (lf 1008908577555300380) (lf 63225610018867) (lf 63225610018867)) (node (lf 1745107) (lf 9371900854828492554298) (lf 1745107) (lf 1745107)) (node (lf 115457101795695841518534718) (lf 114358605185036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3691241495) (lf 1008922877850550356) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 954849988058808350) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 950340894765252622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227943) (lf 792723705108496420) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 97867675353126) (lf 13745036271623)) (node (lf 1351717) (lf 6715326495137909162008) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 12482773050) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 122608298033214) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 100066497314844) (lf 15972860014) (lf 112709673787531)) (node (lf 1417261) (lf 9371864807339775852568) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 9298167918430513791028) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657385143260479536) (lf 9127755784) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 114909770817673) (lf 878304194132918326) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061900174174208146) (lf 1144026463994478620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729171) (lf 1008922871206674496) (lf 729171) (lf 729171)) (node (lf 3293443) (lf 882793497424855054) (lf 3293443) (lf 3293443))) (node (node (lf 1261056275853246472) (lf 756683904920027152) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638576148511) (lf 100066832859176) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353237) (lf 950363984912433172) (lf 16980353237) (lf 16980353237)) (node (lf 3359031) (lf 1071950180540858410) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 1071964474192019524) (lf 1335435)) (node (lf 12550627475) (lf 9664200720) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 918826688061112360) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 950350791846445092) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110512261111941) (lf 3375485) (lf 936842187961401386) (lf 110512261111941)) (node (lf 10846928731713944436742) (lf 8264916047727113371672) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 6051171642093026263048) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 918841536971112478) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577741) (lf 900812289282998300) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465169) (lf 9298077847537477845046) (lf 5436465169) (lf 5436465169)) (node (lf 8389615675) (lf 81373255860236) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 1144016568389754938) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282388647) (lf 112160789856286) (lf 12282388647) (lf 12282388647)) (node (lf 6510288969) (lf 9372081008709192351820) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 114358739402766) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 765702103586127908) (lf 9463472261)) (node (lf 88521357615247) (lf 9371765723749927010320) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111478853765) (lf 113261241024556) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 14966669354) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 107212047613968) (lf 8781587024572645507120) (lf 5033517067)) (node (lf 26940786647049) (lf 7822230218754297856024) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323595) (lf 7600878312461798129716) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598572) (lf 6272631650169745866760) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361898509) (lf 12215148598) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 17046683676) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573265) (lf 1144016568389730362) (lf 123709085573265) (lf 123709085573265)) (node (lf 1711436586065756268) (lf 91268860657676) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117110136283269) (lf 139651063988288) (lf 117110136283269) (lf 117110136283269)) (node (lf 100067639099544) (lf 7822239229252087496734) (lf 100067639099544) (lf 100067639099544)) (node (lf 1810635) (lf 14161084424) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 96766955749396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 7674728330355460833316) (lf 4765048839)) (node (lf 1008894837821472912) (lf 756688302966538264) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512007) (lf 123157382692916) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 14161674320) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 89620398735384) (lf 13154189380) (lf 15944059559941)) (node (lf 10994520700901422022666) (lf 9371783742546483036184) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8117504253868195217548) (lf 1135006070465888308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630414) (lf 96766150443016) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 97316511015049) (lf 15033983072) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816619602099) (lf 116553870213148) (lf 102816619602099) (lf 102816619602099)) (node (lf 1744981) (lf 918844280247222336) (lf 1744981) (lf 1744981)) (node (lf 1148555359906676926) (lf 9396191244) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12282175639) (lf 1135030264486920288) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 9371846796239801221150) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389402717) (lf 950350790370050062) (lf 8389402717) (lf 8389402717)) (node (lf 3244331) (lf 936838893184614436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 11140923430) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 7822131139562495524888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485861384) (lf 116560715481146) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282128667113555558440) (lf 116012436226128) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 112161125400604) (lf 936853183077679166) (lf 112711552868493)) (node (lf 24741897609229) (lf 9371900836136794882072) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 7379535399074901999670) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 8707718961494147710984) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 918841538581725238) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412517) (lf 1144030862041055260) (lf 64324987412517) (lf 64324987412517)) (node (lf 974931) (lf 1144037459110920256) (lf 974931) (lf 974931)) (node (lf 3514795) (lf 87970460631054) (lf 3514795) (lf 3514795))) (node (node (lf 88520954912905) (lf 927820693310242832) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732696719070832541726) (lf 113260972589096) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 778319) (lf 1071972719723921428) (lf 778319) (lf 778319)) (node (lf 3359035) (lf 96767761514544) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 12751994942) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 7379409277394614468624) (lf 1269787) (lf 1269787)) (node (lf 105015844192414) (lf 810740296198815784) (lf 105015844192414) (lf 105015844192414)) (node (lf 2089183) (lf 122607358967856) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605864921497911300) (lf 3441009) (lf 1062940778773151782) (lf 79791760605864921497911300)) (node (lf 125905692598437) (lf 756688304577249304) (lf 125905692598437) (lf 125905692598437)) (node (lf 114362699792580) (lf 13690830912) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449960491) (lf 14160920680) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648401546) (lf 123158389325852) (lf 1062953973449588798) (lf 918828891648401546)) (node (lf 59926672416781) (lf 810734797835190300) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125265038) (lf 9371783759039157452854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329300565) (lf 1071931485487693832) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1204243) (lf 1144021519950659638) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 6715371534432717832222) (lf 12148170901) (lf 12148170901)) (node (lf 974871) (lf 8265069196502723313736) (lf 974871) (lf 974871)) (node (lf 3293449) (lf 91268994875406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3293511) (lf 130852622024808) (lf 1089541)) (node (lf 10478164980977407000588) (lf 139647641436176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 950363985986175012) (lf 942187) (lf 942187))) (node (node (lf 6198790635083801870468) (lf 3506557) (lf 114361021104176) (lf 6198790635083801870468)) (node (lf 1035927981128999074) (lf 10201071640) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551710733) (lf 138552290541646) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 8781289765007005958152) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 1134996726899245086) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693907596) (lf 918828887084204060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395921) (lf 9298113876334496874550) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980599027) (lf 882793497290637324) (lf 16980599027) (lf 16980599027))) (node (node (lf 46730922074117) (lf 112161125400640) (lf 46730922074117) (lf 46730922074117)) (node (lf 855784546461073558) (lf 6715425577628246376478) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007709) (lf 9371954912317672259668) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 8781532962685419290638) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 8781442902787499622436) (lf 11074117765)) (node (lf 105014032031887) (lf 918813493921579024) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 8264952087519248678956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 116010288742448) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 878301992559493136) (lf 104465550524466) (lf 10403045515)) (node (lf 11342766245) (lf 819738699360550936) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 837768491032854580) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 738665112659066888) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 1335360) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879678120) (lf 100059853537308) (lf 11879678120) (lf 11879678120)) (node (lf 1008921229322191048) (lf 8265060181606887161914) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980484317) (lf 7231916387398939181068) (lf 16980484317) (lf 16980484317))) (node (node (lf 954862087049461892) (lf 1144024269602144328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957909018) (lf 7822257243650597011486) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826971) (lf 1071972718918615048) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 9932963860) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 1071946878650482724) (lf 10134610055)) (node (lf 319523) (lf 918817891967795224) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 15839420524) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 1134996726496591896) (lf 130855843250256) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 1008889885857677336) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 8265060178308352278580) (lf 1695823) (lf 1695823)) (node (lf 7449944113) (lf 801715507442368520) (lf 7449944113) (lf 7449944113))) (node (node (lf 88520417976457) (lf 17047249022) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602810945683) (lf 927851479636181020) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 927853678659469376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17047716064) (lf 8781713105571002810380) (lf 17047716064) (lf 17047716064))) (node (node (lf 12282159239) (lf 83572547584016) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 9298113863140357341214) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 116008007139342) (lf 8389369933) (lf 8389369933)) (node (lf 3309873) (lf 855775199403425830) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 15839002732) (lf 1335429)) (node (lf 3959660571) (lf 9371657637358869921808) (lf 3959660571) (lf 3959660571)) (node (lf 139650796011678) (lf 9371756729744811786280) (lf 139650796011678) (lf 139650796011678)) (node (lf 12986944728738600517712) (lf 116011228725310) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3539313) (lf 107763548586026) (lf 110510650499207)) (node (lf 125906229502117) (lf 9371702677753190219800) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699776136) (lf 16912449600) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726091) (lf 6051162634893771505672) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 13087522846) (lf 1062963868517335120) (lf 17043571204103)) (node (lf 97318390292621) (lf 927828389891653660) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 954863182198341686) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724904574675183108148) (lf 6493893502061884063756) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 954865386523361338) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 94568603549726) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 9371954905720602493000) (lf 1827015) (lf 1827015)) (node (lf 3244301) (lf 8781415869095107444750) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 1279072873654419468) (lf 9297969740255699828752) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681079912863791333380) (lf 9372080988917983051816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 14161330214) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399558) (lf 3408255) (lf 11812110384) (lf 7379454317793767399558)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 139652204838996) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 792721504474628104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927820697673220230) (lf 13087604776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737416605737) (lf 524316) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436416017) (lf 9372080996614564446262) (lf 5436416017) (lf 5436416017)) (node (lf 17114816747) (lf 87970326413324) (lf 17114816747) (lf 17114816747))) (node (node (lf 83418980840614172431630340) (lf 113254932701248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282306713) (lf 7822230222052832739358) (lf 12282306713) (lf 12282306713)) (node (lf 679963) (lf 116011228192830) (lf 679963) (lf 679963)) (node (lf 3391773) (lf 1071934784022577166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 107763145932836) (lf 13221798021)) (node (lf 8191210140627843072142) (lf 1143993478645547024) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 9371900847131911159852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 14161428530) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 107764890763326) (lf 13624500363)) (node (lf 11342766217) (lf 9371765728147973521432) (lf 11342766217) (lf 11342766217)) (node (lf 121510062301325) (lf 9297996781644673400884) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 6567788562548890320904) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389090457605750792) (lf 13691805772) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318323159184) (lf 1144014369366392860) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 9298086856935755857978) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902398014) (lf 8781442889593360089100) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080579607) (lf 1144027565989544014) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276715) (lf 900806791725056030) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 950363984375562252) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 8707800032884510294036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 792724800862027814) (lf 13356032135)) (node (lf 1368227) (lf 1143997876691763224) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 123157516910646) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1826932) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136196747268) (lf 1335324) (lf 950376) (lf 81000834017453136196747268)) (node (lf 1053936882281627786) (lf 9371846792941266337816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 8265096207105371308084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315529777) (lf 9127657480) (lf 7315529777) (lf 7315529777))) (node (node (lf 114909770817677) (lf 1144013269854748707) (lf 114909770817677) (lf 114909770817677)) (node (lf 6863008549520194945170) (lf 954875276826345500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990909030104334484) (lf 954876376337989696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3252619) (lf 792721504877281294) (lf 3252619) (lf 3252619))) (node (node (lf 10330573011789929414664) (lf 7526956208386795044880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 9372080983420424912926) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 950356288330924052) (lf 15101305037) (lf 15101305037)) (node (lf 3277107) (lf 11409817642) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 104464342908990) (lf 1335431)) (node (lf 10671579283) (lf 98965710602256) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 8264979106917989695528) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 129756533358700) (lf 15101305041) (lf 15101305041))) (node (node (lf 92918464454789) (lf 3449251) (lf 130853293113386) (lf 92918464454789)) (node (lf 8412490009117514285188) (lf 7379472332187444281368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99740291179273090748661770) (lf 139651399532616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 7231754255613330292744) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961376916589078724614) (lf 878304192522305566) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739125901) (lf 1144001175226662940) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465225) (lf 9298059833138968330294) (lf 5436465225) (lf 5436465225)) (node (lf 8523849851) (lf 639588119879991308) (lf 8523849851) (lf 8523849851))) (node (node (lf 1220629) (lf 1008913531397734458) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 102265185058846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 9371873843126332932172) (lf 6510288981) (lf 6510288981)) (node (lf 3375377) (lf 8707655914397899292686) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 747687705076613156) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 7527091316375616405520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 11543248940) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1071972720931880998) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3539327) (lf 8781532981377116962864) (lf 2885787659)) (node (lf 26940786663433) (lf 6862999526919656341528) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 6863008549512073887796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 87970057879560) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 1144008874291871788) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 14227767324) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 954865381221597242) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372081034555501134010) (lf 738667311682322444) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 117110136283283) (lf 138549404860480) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482921) (lf 819741997895434270) (lf 1482921) (lf 1482921)) (node (lf 104576584825608356753915930) (lf 1004392885984198664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522845) (lf 1071944682177413140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 130852890460196) (lf 2617319431)) (node (lf 123705863954577) (lf 9298086833846011674640) (lf 123705863954577) (lf 123705863954577)) (node (lf 98531217785703672605851654) (lf 12080119860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 14161526846) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 878288798956634136) (lf 130854635290686) (lf 24740957888523)) (node (lf 11879653513) (lf 7822257240352062128152) (lf 11879653513) (lf 11879653513)) (node (lf 130305886822541) (lf 927840484519837748) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663206) (lf 8781397851398063046664) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 97316511015053) (lf 14228676692) (lf 97316511015053) (lf 97316511015053)) (node (lf 63225878470707) (lf 109955995140124) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 17114816751) (lf 9396092940) (lf 17114816751) (lf 17114816751))) (node (node (lf 10268893331) (lf 1144030862041055267) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 1008893184392560670) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 116009215311886) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 11007164452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666164743) (lf 3309923) (lf 801732000116785190) (lf 22541666164743)) (node (lf 29140078370853) (lf 6862900447727854010392) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 109963645616186) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130857387475110) (lf 1071972722542493758) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 112711552835723) (lf 107214597963804) (lf 7674728344649111994430) (lf 112711552835723)) (node (lf 26941055131685) (lf 9298086838244058185752) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 9371954894725486215220) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657385143260282928) (lf 7231979435594699227144) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114910844559497) (lf 100066497396790) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929061901273685835922) (lf 954876376337989660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 1135023662652096576) (lf 729159) (lf 729159)) (node (lf 3318163) (lf 936836692953399310) (lf 3318163) (lf 3318163))) (node (node (lf 10268893333) (lf 9663905808) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 102265856147496) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 950373880517230612) (lf 16980353229) (lf 16980353229)) (node (lf 3424567) (lf 11812470832) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 114359947558992) (lf 1597579)) (node (lf 12550627467) (lf 112159850332176) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 1008898681950699560) (lf 565315) (lf 565315)) (node (lf 843877) (lf 950356289404665892) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 3391869) (lf 8781587021274110623786) (lf 92919001391241)) (node (lf 10847144912192706764834) (lf 9371720692151699734552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893197963) (lf 138552156323916) (lf 13893197963) (lf 13893197963)) (node (lf 8389501035) (lf 6124958618387998687240) (lf 8389501035) (lf 8389501035))) (node (node (lf 113809185431691) (lf 954849988058570782) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739076749) (lf 954855485616750620) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 9371864823832450269238) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523833459) (lf 738678309214519308) (lf 8523833459) (lf 8523833459))) (node (node (lf 46731190509587) (lf 1144021520219095098) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388631) (lf 116558836432926) (lf 12282388631) (lf 12282388631)) (node (lf 6510288921) (lf 9371900865823608832078) (lf 6510288921) (lf 6510288921)) (node (lf 3227925) (lf 9530310670) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 96768029491236) (lf 10000343173)) (node (lf 105014166282395) (lf 837748699823554576) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 14161412144) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 734173610343907344) (lf 1062946276331290672) (lf 9597722763)) (node (lf 57727649128485) (lf 8264952076524132401176) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 7822239241346715402292) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 6493992579054663139336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854089) (lf 12214362166) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 819754091852234780) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556937) (lf 7600959380553625829434) (lf 123709085556937) (lf 123709085556937)) (node (lf 1711436586065756252) (lf 747674510937079820) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 810731505810817156) (lf 954873085252239432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 8264961087021922041886) (lf 1531963) (lf 1531963)) (node (lf 2056413) (lf 14966390792) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 8781442893991406600212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 8781532974780047196196) (lf 9597689991)) (node (lf 123156108132504) (lf 10200776728) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503843527) (lf 138550545711156) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 14966980688) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 107212584779800) (lf 129755526299716) (lf 24740957921293)) (node (lf 10994736873683535806474) (lf 900803493190172696) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707800064226900869260) (lf 1144013269854847028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 7674638242969750470664) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697059465) (lf 16912769148) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617462112403) (lf 123151745286172) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610181) (lf 927851479636181056) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089213) (lf 7674701295563557027852) (lf 2089213) (lf 2089213))) (node (node (lf 10671546515) (lf 1144037461594194016) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 7600977379558972555294) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321693) (lf 14161133582) (lf 6510321693) (lf 6510321693)) (node (lf 3260715) (lf 90170691747876) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 129753513033766) (lf 40133852274697)) (node (lf 88255274414891845003001860) (lf 9297870665461944008728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614661) (lf 123157785346106) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 1062965524495695952) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 112163272884252) (lf 8707800055974254477374) (lf 112711552835717)) (node (lf 59926403964965) (lf 9298167903037351002136) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 7527109351664846848054) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 936823496263729160) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638247921714299016) (lf 954870335600754742) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412501) (lf 1135030259721961500) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 1144052852273938496) (lf 679959) (lf 679959)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567))) (node (node (lf 10805780629) (lf 86871082516496) (lf 10805780629) (lf 10805780629)) (node (lf 105015911309471) (lf 116559507521576) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040479) (lf 116008409792532) (lf 1040479) (lf 1040479)) (node (lf 3391803) (lf 1062946279820984368) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p37103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c30e5299872e1fde44b87f6a52f177c2cf923903e24a564349293912e1ea2948d13f247948469088234913f228444f8740a51f1c5c91a528d8e4648d2945c80d102a22b443787b910da08d42d48610a46b0fc491a9242a41b48344555289901a104a935c5ff0bbe49aa929d2530f714a1e2cf85fb042a450c11a528589f21b62941c72f0e5a191a924c045037e006c08445738aaa15ca3e0c7c12492105a940c6070e62100c3ae527f824a140a93ec5550be615c293dc5550ae149e621a856ca4ef14dc24c84dca4eb17742fd880d10ca227420b86130dde1d02939c07303e549c62aa856ca4df21bc436526d831e0dba935c59f24d349343085267841e08a2932c22924c748543d352078412073c9038234a287450c0f85261839e228a92fc1e3016311742ca40af815e0024058525d8af6184292dc1a52437154490d52598e3a1cfa92bc353218d49561ae83dea43b17fc90e5253915a219290ec61110ca22b43dc88ab2439487e2f5921ea4a3086408e8248a447166c2a892228ff720643fd524fa246493620a924b90da49264378814a48f2194922c8ad1155490e2ff871307e21d3a920c21b0c1244c41ef81df03ca0dca91fc865224548f62ff871307f61d3a91dc3ff03ca44c290fc3f3243d48e62cf8610a46f1d3c91ac8ab115a48ce4068414a4631164246522f9142227a451c60107d6085411a484d914621342b3522d90ce448a915c85110de229c39f484b81c21a8c79548299096228441452298e7e325c891484d912e21328adc5510b2e159c8ad9122a44f17fc38b920b0e9e489644f88a1115d488e2b381f12443212c45087a6a43f17fc38b920b113e22843dd88af243b08d42c3874ea437159c42688970f6208a264bcc97113d486643787c0a42f453c114521591421eba909c3ef226a484620a920f8f724836456880ca4171c5c39f5209841244d4903c229240b1ee445687aca407076489846c58c061b12900c219049509f601d827ca3ff17cc21a856ea3fb030c8bf47d1810e1f4444c8780a3f71a5c36b51c584de19d48e251ed84de165433a91eca3f318fc321819306e9478e02281088fb719cc36b410b819a1752083c1070016042a272c6730d2e139415646218d220bb230fc68723e509ee02d82650c420a8430f862304f6478c8f9462184ca1f443e9889911361f143ed827b0c4247ca8fbc12b23eb019c2ca51f381760b7a8f8c243080d47be2f68570a3db01bc15451eb81920bba8f4c04d038d479e20f84af086547962ea911b098604228f1c7d90f89208e4318822a3c321e43e251df8212477626284d90ba9476e22d848ca3b3063c8ebc045037d135626a85d48d571a0c35551d588ba00928e9c0b701dd474620f85610861473e03791cd80da16528e5c2730c6e18fc156801506ed2e9e1f583e9174d4726139801300360ab431c8376a38f02d409d80e6a38b01bc15551c38cea16528e0c68b0d7946fe10f821d004946f602980248f1b226c3c6517d8fba1dbc8be51bb8c7e1b5a3b4c769000d46e609d8340a36f08741ef476b8ed6001a8dac65f0d7946ce34c85d4889f109426b844ea363107c32b8561086546be2fa8570a35b134c26085d48fd322643f447ab83e61dfe3bf87aaa3571d6c20451a98b9e13828d3c425089d46960378594a3472084449c88111251dce410877311261c3a8d0c33d17f1467e03482a8a33b0a9415380130c6e0bca8cdc4ff0b2921e644c87d08fab09b4027866105311dbe3b787d48ef718ac3bd8878a333109c03584ff0ce211928cbc6bb232b1a3434785d4a3271a2c36b519180360b941ba518f8d220bba3f7c7730fdd46363ec878aa3171094027866108951e8e212804f0cc211323bbc1af0eee1e8a3ecc8990fb1462634886bea30f1f4c3f5c89b0fd50016135800500a60d641c782aa89cb004c17744df89ca16f426f479190c61e428c2c78f103f225440f518384da013c33082968f9322543e448758ede21d43155181819245fe34b82ee90ff1f6444c887e8d8b17b430e46c18d8218bc362517d84d2016c1504133915a1ee2098c131002604ca8bdd05307023f1a8bcc0570cd20a828bbc0cf0ba945d606585d4a2e7032434882f2a2e3180c2a2861ca2df180c8b6c5550b293b1e15c82b11d8d45ae30185350932140a8a4c605229145a6061830f0201374634b86d89b9f373c6e88594a2cf1a6417751658d2a1b528b1c3e322c31cd43998646a2bf44ec128915d8432009234ac6950d2617528adc86722b322844255157843203428aac5e50aca089c8a9c84d112e1ec28a8c5df044e183c8a7c7af192f228443348458c0e16523bec77d108931de63b8403192d16062c385810e9d45363028459093214cc281514b8c0614e48a4c4590a0d451e3958748a28b1cc437f83748dbb1a5c17946db8dba18dc36d51438f7222b43d251418e9e44fe3e0886f116944f610783c687bb1a6c2ea43db87ba174c1ed513b83be085c12851398d5a1acc3235137867e14a4070814ca26b18041049126a2671abc35a8646a263086c125512f87d244b61a98396a25702942455129883e14ac292842ea24f0fbc89051258dca1b8487551238bf6165c2ec8610a243075411a511f8bb6149c259511d8b3e183288dc0c1018a175288cc18f06e5445e132827c9d2f445c019802d1d2d445e79a80291d89) (ReplayFast.packedGroup 6 0x1b7214dc26d05350a661368298888f1094223444d884a1132380c5590e0106562ad8194852b09b414a429784da0a5a149c26d05250aae13782aa855b09bc15642eb84e20baa30ec6030c390aa613782a8854f09bc15342a584de0a922b7c5550add128621484a088931094224444b884a112a281c6050a051196213846485e709c417942ed84e20bb2178c27105e10bbe13882ee8a0b181428245018c0a1402283c6050a0d142630285088ebb181c3ae437584e60dd21bbc27306ed0dce139837286df09cc1b7437184e60dc288cc2732231093e304824e8493182412451318c1244c2125c60904950936304824ca5ab0ffc96a513b8c1244ea9a8c1d704094d3e21c84dca69b010c05342518c1209429a5c45b0b294d262168476a68f116429d848ca23b074c2cf85fb03e64a5488e5345893213823d5c7ab10e14a1e0e79286a68749440125341807a029a2b6c5550ad94cfe30284590b294cf615d9032a4a31824928533b81a610ac34e84de909b1c2c42653398c0617bc29f861ca5df17ec97753378bd6499a90dc70b2435221e104929090571be4443882aa66b229c41ec86f107921362a885eb10994cce42888a6909b1cfc0d6884c905320a423a52398bf648e2998c11d0242009290dc5eb24354cbe0ec92ae8c2317ec308532da4ca07b2995c4990bde14d426d532984aa48ea901c60304aa480a3d7c75f0f5d4c9e30081cf0469313e2f281a524cd21b694981f28f5f1ebc3b28c3e8f731ca439386468f5f177c61b87b917e230d498e833b0836203c40a88a110de1ebc43692672246065c62753258b82174c3a45153912e20aa2b2c551034a499c8a98564a6474a540f6532188224bd40f94c4fa35e313a98fc5a103e51ea63d488971022105298ec3ed0e4649a42bc9236a63721c493387b790321eda98cc1ed24c6499a455c8ad0bfe22ac3a752698bbe17ec1f692688fdb22543f653178e4617fc1fb87130e9d4c562ef8723041e0fe490ed21d262715ec2bc9140a6231c8c1fb92b0a617156c2ca527f8c12116429d927ea61303ec01252eb8aa21592967c0e104554b2e24984b68f731d943dc52c583464bdc20d52238cf63b82625c1a52445312630092c4953f48544074a9b91061be23ccc82b112e1e6254cc45308f51e5e41f8796952f17a49674887912e221a549c25922e11ee69758bf1186e4c2c5498a9d039e2a5c3dc88ad101a1d7c62883f325e12a5e1048601046a0fcc3af8c50952b065c8d74a93a6164bac61b86010bbe2a4c2bd85790b2e167c2ce8a9b152e17d493c8a990ebe2a7c1f992cb0a4a22b4432861295274bac61b930b26122a543af8a93075a3122549d30907e64c0c1d68a92952b4bac61b930b152a1d7c54f8c4b07de4c0a54ac5df041218041f986112606219454a88ad0f72449a984d3092622167c3af8a9ea6234c242ef82090ebe2a7c0e792dca61f1054908880f0b0e228491b87af25f14c2e9758c3707664c2a90dc1ad24354c362168474a617484c61953098bbe082430083f324ba1052983c1ad04514c161bf82288eeb001c4318774a607177c104929d8c024a728bfc27122fd4c060e781f0a5ff087c24e85d4a5fb065c11451218c020fec89052eb8eca4baa428c86f10a11e7640c879c9daf3c1c76482b51dad20fe456883ea4ab1cac92a518f807a04020fac271231d07b60fa857b03d94bee9228882a5f316d42d38228a5ef07c497ad293102149e62aa9278a5e70384289814ca3ff15548ff488991162222977c1d3252d4bae3af92ea8adb10ec2b65181a3024a02975cc43186e2e3c97792eb0e56086c1f083df04e64b54064923b17e20ecc131812502c20bbc34b833b187a1b3c85652eba5de30fc9798c3307e24baa979c6092406094c5f8834518660fc450a833921454bbe9778c3ea56f166c95b52ef87fe086c97745718aaa17d42b852ef87ce4bac2ef83e717e24bcc97a82430bfe30cc50a871306721064406881525de22b44378c3d115621b43a98613253e1b1c285914918714bd61a28bf1142a0ce47fb52f383b218241298249024a30cc3898c3d25de4bc619d8418a5df17fc40688ad11561b3c3a952ed90da21bc40a841aa5d749ac54852e9834a08a2908c60124214b9e2aa8570a5cb04e411552e387d6073c907c415241e228a970d22f101d4b7e2f592dd83464a9496dd26303e1460639884010436460496a52d987f245062ff9140a46f17fc91b52d7837a06dc01252d58c12079410d8250a5a7083c95252d18bea1d22967c0e1044d4b3624c85d4a56b17ec2ee871725694b2e3dc88ab046a16d43a752c98f6a21bc4535141a28208d2963c5bf0b820f7a91dc60924754b163e08234a587483420b52c1812a022c01247ff91421ffa082c03d02091fd645687f490a722b44298588a57f492c20c52bd8b6a48f240bc819102d4aee45988439116210a95cc07f03e54ade0d281f0a52318041fd9290a35f15548d752b58e9e491c3085181a3020f82959c3e908294ac61a9913ca55f182420191308ae306ec2b8460d8b3a14ac30652ad824a4532955c5590ba94aa688d8024a54f1c5c91e52a5834608a2951c58503dd4a8603f81eea5231c5c9489120a53f1674296860ea473177c91c525d901a2054456886f0f7221b492e8234a3df15548f7529da472073c43882350f8720643e1529b8bde)) (q (ReplayFast.packedGroup 6 0x340e15455834a3b1aa29d3ed09e1514600580a8a89f48bc39f544d83463b1aa22c7752889512e0238100904f0324012477b90ea209a03ac77b00ea001aa24c6a3096d511e38b884ca88b1b2442c5443834a4bba8dac691236951060d285e50412485e90b9238a87f4cdca1ed14f247150ee06182eea8734ec4432534180c64d02a1bc4290ba950d62ec860ea867494c891513fa27e1d4a95ec70b24b1486634d80cf05dd1fe63fc87f7243222c495e525584364952a18c65f008e0a6aa17c35d285b1cc41ef53e782224f9c277542b8b6612daa14c11104654f6e10a93da964f1a8c593542780fa4472a12c8250f9d508e36986d10c8d508632e844aa243082489053e58d9e1c5c92293e50ea204341f3824ea83f082411a53c788ca16529c2c1d5278d158e2b193850971507638e880aa837158423e4805878e2014454541987ce44c2a0bd405282b453c3085413a4de1842a08c1111eed503e05f8100a81b1cc43ae540b8a76502622c8500a6f74854917937aa80f16c425b5405841208a2a01c8a7280349bc30953ff8926202a9fec5d109c14fee229928aa7f317642cb851f085a4e0a9fbc12300494e269c48566a7eb113432e84e0a7e701a415653f1a7a21d22340c68110154fbe1b58700a03f1c4c9bf47798ef2001a7f4c661234d3f7680f8fe9056a3f729f6c84310d54fae287928aa7d31b3c27884ef0b0a4f9e2d98232a7cb491441f87170d9e1d342c184f0a7c71a2c35f53e1a42a089a9dcc0e127714f7e202824aa7bb210c4598752a7b70fe499353338dfe446239dd3330e7520c62ff81d30e2620c445a874ca7b313ac95d874c8eff1dfc45452a388fa11ec2b092a2a7af1b3c36d9028a7ab178c0d4870b0acd4f4e2c281f2a7a3173c27153cf8c36098a9e6c04301514f2e202875ca79312dc41d87b2a7534ea495b53c7842a4dba9e2c0a9278700540df45899162074c2c453c190861efa058c06701614efe3dc85d4a77b1c5c3a653bb808600f426f53b98bd2485441b82270b6612ca9dbc04502010d861b08700a76b16c43a653b38b6a1d3a9d8c133248a4af695e9120a75f0f642ea53ad843609429d5c01b037d4ea63bf88b686bf07841af53a7819245fa9c8c3fb272248f29d2d1af032e49c40f7842b0b0a11da9d1c69d0ded4e8634a84fd09414e7e22c8502a73b04e4276539b893a13729ccc45309d94e5e0218448a72b126c2ea5393817e04228aac1e722a94e4645a921904714e3e2ef861104124e36432813304654d1e0519346a717491c3085389a2b2219c3085387885a4bac25893859076213a9c1d2eb22b2219c30748298bc210b441492ea8efb13ac379877d11194e060ef8024a6ff1c5c3a7537d8492086c204537ba5f21cfa9bcc6a30ded4dde2cf861486bf0d7c0ca53758d8e4dce24c8500a6e3114c278536f8e460fd48a0536d892613b29b5c5b309d94da63279116a6cf077c0ca53658ce60ab29b1c6950db14d8636f84eaa6bf17ac92c535d82b6025c44b535b81860422952c6a30de54a7e027866105354a5e09988650c294a2e24984eaa4bf485443e525da4e249ec0de844aa4b701342255229a3e603aa905c4990a0512f625e85d4a40f1b3c27551f38eda1e3a8f3c05f00ca140a8cec19724f9464601f80430add45e60328594a2bf10fc938515b832e15ca8aac1e1004945462ee92289d8f17ec94b48ad8bf64a2a450c601240d226e2f2925a913317ec92e400584de001244bc60922bd22562a89154911717ec8a848818bb2456a43ec5eb254921de2fd929e84fb196c13e48738bd6482a437c60924bd218e138919c8c4309c4310486184ce47ca42fc65323cd139613884e490bb0adc7634857803a464240cc2bb22f108de3008236853b099c14e46158bf618521acc26b06b10d6e135835a8543099c150429f84ce0a7a16fc26905bd0b7613482dc85c309a417042e384d20b8a217c41f085d10c620f84308867107c219428184ca0a02276c5fd09d9159e2a885668ac715442b145698aa215a2309c5fb0c251d3e2ff874e8467180411942398c0208e23a8c5ff0ea11d362ff874c8eab17fc3aa44f38bfa13ca278c5fd09e113ae2fe84ea89df17f4277427f84ca09fa13cc26504f1201640c880490ab21bc42b483190de20c23dac86f0f6920b6437882c8edb22543b6479f912a1e7a3c2c8950f091dae44d876a903b226c40e47c791361f1a41dc88b10751e6e445879a8b13225c2c44833914220ca41bc8a1106d1fce45087f28fc722843f1480b915a21523fec8ad0ff91de6405877890b7202c43e48259016209224bc863092d115e43184568f2b218c3ca478790c61e1a3d0c8810f4118ae44c862a8ed322643b448079132201a3c9c8990f2518ae439862a90b321dc31545b790c216da42bc85f0b6d215642d85b6906721742db458990ae1622418c8590b1120be42a8588892f20c424b4827905e125a3bcc833092d115e4138456800f1de400347718ee2001a3b6c76d000d4b66391821525b118362fd860ca6b3075411ac6010469183e2fd860ea4f317cc93c535783b2092a3a9c5ff0ea5449e3009126a6ab17d42b6529b8c064a6a900c609240149b6139926ca36300e48d8461f84d2187a8f5c27123d5467e137919ea3fb09c48fe517384e245ca9a9c6731ba1459e1389166a28b09cc8a246dd84e2) (q (ReplayFast.packedGroup 6 0x3904ad98e3c889f012432e844eab6b13248c5495f92be2584323546584e609c41f153418186519240cc267103136ee0b493409b6f36dc6dd55b385ee3892ad8c00f021153e602394f8ab5f165ca1c55ad808e0a5aad5c16704c156a60b08130ab4f1bf41ad55a39b9a568c71255a5857e0c0c5f84e2180663882ad1c3031c811e7e3cf87dcab430854993559f80820a5aacec35d081d566e04395998f0e1f32715c6370d7d371630386030ecd36de6db8dc5057a38aa6dbc2bf1b6d565e01980b51c4355cc1404dbb9c4236ec1608e48aad355a45ed559587f233eaac9c0630555564634182de9b6f0b0c6db4ca78d9e329aac7c673054d56363678b34ab170e141ef558980d20a92aa8c3f307f63192a3ec6070c1251f45d2955118e5561e1dc8e0d0c06182412f558580c60aa2ac1c0630549560609c8055010955fe3e49542a70b1c4c9c2557d88ce151aabdd1e12aa555e61db8bf8aaef4d4c16c4d618b3a3582abac3f307e20fb45da5573a912039aab8c6030c120982ab7c6070c12103aab6cc7517320fe4648556b80ae19b2ab4c3f51a79559e31782f2aacb0b34ab1c0632ac319cc154555f826e04c2aaec05f0269556e34382deaab304dc081555784be3832aaac3a1081d554e02d866caaa30fd464142a180b60a82336c66d054151f6304947caa9f1ac4323554d80b619a4150554b81921b72aa4c2090bbe089aa1ac5972869551e30286070db55516339919eaa8700cc13c55418c0a1824a9fc0c900d204d2a9ec035085e4614074553b805a445aa9cc06f00d2140aa9bc691062247aa942c68b0ce64a12a9ac033222d54ce4128788aa6302dc16f552f84b24a6aa96c51909dd36062928d809b07144428b8d829b0314642958d80aa571a2c35d55298bea49c2a93c12722ad4efe2fb93be8ac716642b155258b3a14543075523831a031c01255218b3a5342a8fc59d0c29547603494d2aa3731ac98b8c7aaa33146436795170e9a15e42c1860f27da13aaa8bc8b3116a210c93784eb0aee183a9eec6cf240e1c4c9ee5515812a06e410255138bbe493430855118b3a14ac916550f9e8a40fc18490aaaa1b0bb417980c30655542e348865f062a1afa814d02920021bb481355098626011c084507782ce05d426e502f85e60c827f5c88910d53b362fa85f7234d3afe75f82bf05720b0c75d4ebf9d7e0b0415a8ecc9d7f40bc75f4fdfa126414c17b90a89dcf414c7ab830321513ade75b8feb05663f7a767cee705820ad47674ee7a0ee0acc7735507807e02b2a82d05105fa3d52a78d50529e23d0c17f8f32a9e30c04a7855059eb2415417e9094aa07055c0b88502aa03002c00d81c0a9ff002400a81c0a9fb0ad415c903ea9f7435484683011ea153e632f8296a9ef1e7443854f581c20542a79d0511eaa0c0c85354f1861240eaa77d11b276d53b68a7822aa9d71a5c176502f857640baa74d43d25a5539e0e992db8b3e4b6aa72d11b28de04029f9d271038d0a5632f8294808b01140e3422d8bd20394116422f8ce64fca112c2250b5208baa71c5db0c1d53862ed85250c1d537e09481270049537602480bf0205536e0618102a9b3012c027856ea9af18ec32086d8a9ab18bc36c54d3855a19cc3ae5439a8721842a38d47110cd53462ee860ea7c31eec07085e927c1533e2d884eaa99b10ac23e54cb8bda44fe938913f24f5532693d9271031e44fe02681bea2430fec89f9120a98f470c15654c58a9647fc2a454c3a276530412888970ba2118428154c18b26078c28194bf893e0092a5ec52901c23d22a5dc68f094151be02280490add4cc6a579330a6670f8499983daa6634cc48aed4af049e09340f1915ca893025c046802490b3011ca374495817e04ba22bc529289101662d68493092a214c42c805908ad52e62cf8610a96f173c26d5433843609329acd43326b152d623081230a0552ce327911723c20a82a58d0031f660dec7eb52b58e264ad2a57c21703be092aa56c70b11014e262ec9388a84b50942175367842e4d9aa55c1cf289952a60e78ec6a94f074ca2652db8346177c96d54a5842e175296dd2db25a5528e27c8548a94300f4081549f8a1e527624984eea9371b3c3a9538783463eca9c0c1e32701481e290849308a6481a9b0c52109264d849c35499834a166c1049142a6234c443ff88af262d525e2a2949581461232625c5e503a6312aa49c6a30e3a1d02a48c4a10ba94dbe389936e8ac71784216856290ab2154453514383aa450c9ac522ba456159aa47c1350a7a04aaa46c72f0eb9522e1759480a9131f243c746a98d521d02a43c32122e60caaa40d4812912521c845548985ee0c0c7a1548785fa3d12a40d03f290240eaa42c2f7060a4252a41c2ff2155520617c8f32a8ff062c0f4547da8f62e541fc8c62a8f70fdc1fd8b96a8f3073c8a19326a8ef01348d354758b4e1842a39c753248e183aa38c837096d39be7379012a45b48b4307546f8cbe0c7c14d546d83a607c2a35c42d25d551a6937860ea8cf002c1774e6fa0060df47eb4e539cde38941be8e52a8cb0c5c0fa42e785ce191a3fdc7fb116d4a6638992991161518e0e992b6a8c3083c2f5822a9edf3c2474d81451edd517e2988612a80b177ca02545d87de07544568414a8b71f6416f5459834607c2a2bd293256d48b645588648393485491641c38392) (ReplayFast.packedGroup 6 0x485497c56f9a4a644d2afac3ef18c53fae1f995f48df33fac37c56f791321052b7ac3a9045d55ae15b956a953b0cd454e56f384e609c41ed56b78a825adab78d4b5237d5bbe200940d074e4d4c1f256ed8cba49c2119c8470f8608cab75d2c90e81482e29b920aadd350f4a3056e78c6e1af269fc52b0a3234fab72c6430d795b8e3ea84e2acd7178cb3551f580d647d294ec5dd25395b8602f8024adbf105c54f822aadbb073c0ea8acc912b03842168894832b08740ca53f5a7ea1372b6dc33f14495b660ea8c48adaf0cec60156d58a861b12315c62b11215b4e2f480e504555b46b5493028eef06243bb56cf893214dc27056cd8c9e0a0258fc33b163d5b2e19f84168eef1ddc3f856c9a5ea106ab63c0df04555b1619a841aad870fbc59556c180d204aab5fc3a9055159beb3784b0a80f10f48c8946f29b201429fdc6a30bd60384294822b0f661edc41d88a9280d143628693faad7b162c2ea56bb81fa137ab5cc5e324b15ade07e8184ac271c74b09873ead6317bcb5856b5867e04443e056b387d63152b58c5350c395abe2a286c4ad5b10fc83356ab8bba1842b54c3ef18e1570619a95c089eb13d42ca56a78bce1d042d884b0ad4b222445256a3867e2862b50c33f13cd5a7e8cc8594ad3b038452b569b8676106a9e4c0e127924b3ab4ccb29034a2a829b6c50f26d95a5e1f583ef196d56561fd9594ad2b0a0c195563f83b658fab49c33918015a46200940cad1f1974223568d8bce1aa2b45c76f0f1d5a2641d84b0ac070cd4b01568787e62ad2b42d2e108295a0e34d84a0ad030cfc20d549387d6524ab3fc2db079159f6363940cacf7221437d439f873e1652b3cc4590a7212228eac42723a959de7d6861b1ef559d63c68782ace7204420c56718d4e12dab37c42b20cd59b629e86c4acd706a491556698e2e1c7469e566789261782b32c81900ae1f42b31c335187d598619d8c00ab3b0f8cace83e0acbf0fbc637565d8eea1f5ab2dc6b50e91596629d9148acaf595c69c83f31ab1595e1f583f91af920164029258acab0ab422f86730a11594e8e182aaac6b18b4b1a510f8c8a1904214910ea06f18ec2138641085240dab27c0bf2c9d594618886c0ac9f017c0954fe9809e3fa2b26c38b00960a621e6c26904d60f32b25d26d1cdd59260c78374981b39bc60656478c6a190c35f5645854a0a9c03691c2ac871a9c19b80e31e99590606782f2ac7f11748b644b984da09c419044b5896a169425c55e3abc62292b1ec18f070e0dcab1dc65d0d1e1aeab1cc65f053158de34886baac6b18dc35d56338d220bcab18c11109d958be02f80a6ac5b0c74360562b8c6218fc35d49158c022452a8bd5170ea558a632f829aa2870fec8a153f7823e4fdab13c2e507c1589634e8326ac47118428456218c0a11648b6561f99fa01fc519561d8cba51dab0dc45926c15866a95948d0d75585e303873122ee0f82a5cc08f091d4a5694a94b8ac2b464410255f587de0fac6835575aaea57d45e654938bce524cb09d2e1082d584629c9230ac1f0cec19a8bf0a287074c0f891430f4a16d4922923cac1b08541f58c48a80f501c3a0560bac0a403aa03c5a7280d5826351873cac0f3fdc30d90a6ac0b186c87256038d4e1bdab00c0f301f200929a8c1b526a106561b181d7032957fe0ed8070abfb429485785611f7957d61f595f494ab14a4292851114a9240e45787ff078d17862a885e1106524064808903004923d647b88f50049507636787532576527248ac2152839244e48989150049249e493892900494e7e29d939eabf714e430e55f9849a170430e55f78a7a1872a35c5e128d557d61f483ed178157ce2ef9438abe3179ca4952cf8bd24b3aa2cc1d328b14e460ea9390a2a31c2c8a855c78d22571aa98c2f92a61360e28c8d82a9070bdca41542f880250ba24bc423092d487e104921eabdf181caeb55ed8e2e490a6ddc2cd1b75549e24f9526aa13030ca8455eb81920baa9efc1e527bd49561ff9254a7ab166c9ea427d84ca09f242fc03510bd57a631f86390db21bfc3ae53838b2e17649c154cf8d9e533c3a855d9835a5762af3c71707e648723e0c7c1046d52fe283850508c252faaf2c60d0a5621acaf1c8890df5578628a845309d54e862ea80cb2741577e90d85b51099577610d86090e5617dc2ea55db84360922aecc5d90b2e505aaebc557084e1652aeac7232a31574e2cf859b13a948ae385922aa8d351a445350678bda49c281cc4290c82109c31d853d20cd3b5e21284290bde150c26d4ed39da63b5c15d82c1207144462a0906ea21f1cdc2ea5089a21e42e43719110a0cf1b5c28050378dae1422783c2d3052d3b8636789669da73c1c84482b320cd217675f8ee110ba40dc15e8ed2aa0b541484855d187f21d3cae7c58704690f4e1e985d4a2571094213912aa0df109421380a109113b8675f8ee120860acc83755cd884a109c24355cb8bb253b4a1a55c98aae109c0eec1dd0b29571e18886beab8b07a42ca55c3835a17949045361823e127c281482988a617a42d0842d034a4bac4148849107e4d8239dc5e30e76159a9bcc52926f1226e2cd889a8e870cdcae0473d8e7a169c3a155c18d4a1bdaaddd5bb1879491e91c9247262d56fe301860904b956f63099253046d56ee0888a14ab73169c2da929cab6f1f0c45b8750ab67)))) (q (q (ReplayFast.packedGroup 6 0x21868be8860a19b1d6c36d47118cae1c42254c4a908da10ba35fc2f50d7d1c462b091d123461c423b9c5610ee64742824d00707823fba7e5c3a323d93f068e291cd05552086abd827e8f434df420747718202030412441b18026002c05540db81b63ee482c837f2091036e06d8fc106fa3f2a06dc38106f6433206bc0130016029a003c3810ac2099432b841f2fd20a0406b80070ee220943d091b101ca06c206bc0d701b620840d857e98ac2107c3e287cb0f9a1da43d08823036203648d841af831206babf3c6fd06b15f9632c8381006e09fabe4c02f2f92021abf1d1010c36406abf0c1e50eba174c12857df87e6228295cc5a125714f761fd93dcafbb017c24a57db82be5f6610b8248afaf1a8c2f58717240e227c42044f38a7a13cabeac1db04a60484124539b814217cc21a91ff0a82501c24481b523aa03d49cd541d8a225072355c2ff0d5520864108432afa7116c24557d1802a006c09757cf831a0882be6c6cf2f4d5f2e2ec85db0bbe2dba9c6c209271a184abe4d59904f95f1e1918749228e1ca417957c58bd217ac6cc55498bbe5524be1d21510ce184abe0d6452bfd56f610495bca8e3124c28786a328e2184a8b8c25722e153de9798c01a9ee0532197cc01065e30fabdfd533085d5ef6b1c832705255eee8a79336af73229c9379434af6f156c2aa81c6ac2b06e4b0a57b581f60612bd9c055005204e404357b18c9a2064217881d0fa55ebe16b97ad8406029abd5c0c905e5543e28d96309e67543c799447b8af6161423d551d84361cc494093a707c1534ea69951d03c60942bd4c69905e1384e7088e130ba922ae38b83f30412312420b858711555e9e41f924523955e962f19640af434854bd057a38f5a5e8699b979f832e47babcec5010a0a1184095579b857e54d2a87d79b2a1e0c0c7ac579b86120c147a24f33a0aa3ccca8753c7a3864f1a1ccc71307315e6634c82ecaeeb068c45053a3a29a043419f93a2a5e7176c29386128f2f1e5c97953e7831a06fa95dc0ff186d49a60529610a39713c4277858327691d562cf926889e704948e582570b7a17042818593049108ce28d93e710ca5dd41194237847208dc2c285870b6616d427992bb0ea95e5e238842eaf2b0c54b145793826e5d342978d62af230fc496195ecaf1f0fbc0ea978d841231229ebcc3b0eca310436086a327ae40842908511187230f49a383472c1e3ffa9ebcc3b0d46310cbc5853d27ae30f2bc5c73918762854360834b0d460cfc7ff5789867e5e1e976945ea00328541a58535067e30f436d86cf2001489e2bc9226af0b1a448f557738bbe1842badd1bf259959060d288a0ac770fccb1d4977876625da911c33d0102488a989c2150e464c4c30a563ba48a04ccbb94d3d8d9e34f29f3c83f02664f9a119c6130c2a169411956318bba184aafbd75b10ca58c2ad0c867245e51aaabac06728fd51ae2ee973aa52f4a5cad04feb9fd655d28e5c2572bed4726260963a8d371664a3545ab8d3659021d2c3a5079e47248e582f280b316ac02c53a58bea4e92951c5a1254553962aa94e4abcf1774af354c183be5302bc1c1d325bd4906b79924090531444414578180e6122abbfc5dd2e7d574610a924502661c8cae8577d87e61b3cae757318c0e5cc2bbdd10121fe1b7c87e53a3829a034c9d157798ce647eabafc1d52ebd5dde1f98caeaee30fbc1f98d28ac63044428d97710c2a16a42d28577046e4f04b1842338af608cabbac5a90c2508ce088823309dd5dae9d8976aaee708dc11c85b50b01547e296951eaee3146c309975b10c95dbe2d78852a89f513c40748ab91562032ae7c133248a1d443a985b52b9d51d61f9880d102a22b4922926f28ea1602af2c67b2bc95db6193963906413cce1838f32aed721943095253a4a6184a7c9c7170e813c5678a81451f255da62ad855906e51c3644495c08c5718ac38657678ea6160ca67545d8b3e5172bb2c45f0a055d8e3d281f2ac471264b11572d8a565cb2bb0c07d03e556e62cf81cf07f61c4ca1c95b90b524502bafc71322815d76a0088b4a23b020c88e575b907e04cc0888239046e4dae2c2936aaeb3167cb555757a4961852b0dc53b2c355d5624e80d0a86f155ca1b575388be1ee2ba8c5310c295d3e522851b1abd5d36295853114895d2e296851514915d2621b84dcae8f14dcba2c4990a095d0e35c8748ae831c742ee96ab2e7f325c3a048218f422082afac3eb2be95cf62ad855906ed5af624c96bd0a115cee38e97398d4a1d02966c60525995cde220856ea7d304449f4487b903a21ea9f3c11127cd5cd6142832aa7471264299973309c21b1c9d153e7a7ce16142785733893214cca04573189321b4c955c64722c24aaab97ceff20c20acc84254178bbe505aa0ac5df282a5522b96c5191abd4aa62c681db25515cae22f8594ae53075c0d982048acf06942b35727834a5012b92c00f004206fab91c0e5190d5c8688d8108ae3f12942f0571d8a5614946ae571b8cba469ab8cc2ff1fdd5c5e543827715715c5691b96fdadfa1052b89c865026644d45515711866a105ab87c3091ffd5c262959708ae1b226420b570b8a561852b84c8652a3d5c1e0cb9266a7d7114ca8f8865107e4faab82d413102906560d98194ae0707541f78238a80f06e4a035701a5fa49eab7fc27304de0e9ab7ec80f2df7) (q (ReplayFast.packedGroup 6 0x1c8cc3a47fb8ff644b60e9912cb0db61b4979587d81c24bcc8a78224b07306ec2b9523fb07248fac3dc1bb24f91fe60ea87f9073108de28e8236aecf491441f86cf0a3a5d9a8f9d1f301cd08de1f98236b0f3144435187171f261b3cbf7889c90ab2154af8587783b2102412542378d9e472c0888236907b1a8c294883c8473073c08883f3239608e2c3ad2c30ea161ce0d49300a543168495058718c162e3a9e3c5e525d146968d293c6b0df082444d5205841250149028234a94b156ca52586da29e4b3a1eec3dd07c9498e93181eea25f1fd489753c5807e4f12c35cc4f24c64adabcbc02f2f2d61a600c802303d2575ac33c54109c14c7e041931eab1f0e84ac758658b3e5162c31c59f03a65d82bbac5eb2ee961860fb8594b0bf007c0118221286d6176104921aa84f149ca13585b80fa4cb2c2cc5df03464c62c2bd4d9052559062f29640a4af0fa492b579d8412073c96f5479841251e2098c247018e5e7409851e580924792c2ac231022d5c660b89854836306c47f782fb2e320bd47eb90091fee0b448c158558996041ac29c8791031614642d867c83633fbc17d97191fae3fdc0d882d3058a3ac48068fe5308b11c401786a72f6106c634e97191fae61140238fef05f63fdc17a8293201a61447d9901306f20bd40d880390d4a1c42c28c2f5008e0e2c14941b188ce11c40d88eb0a3a300e48e841b182d206c20fdc06103f6029ac27c013020106c60d88100b09b0624ad35845b08a3c92c25d719201d3c1e0208f06b093010ca104345868a2dba7f9c02909565e5a5b7cfef05fa3f5a1a2cff305ea0b441a240e396de038c510584785ea0d2ac22d00f06023fba7f9c87f1fdb3fdc79282f91fdd3c861d8837290ff0bd408346ab88ce02a232ac2f50d56041c32a46ab8d560c1c1808fec8d573fcc17c8ffe8cab3c8c79582fb1e410b86170865510fe1aaa6cbc4ed1b2d610e4089153252611ec95c5841902e4acac1fc79101d560f612b923ab07759cc0f6583987e6573aa76cf0308e2442a8a0c5df041e037ca7686128aff15fc2be9140a3971f0c45b87bf1086044436791cab06f22bc3dd87230b02228ac1ac57903e501ee034812e80eb01ec03a484990921a6ac19d3df0ba64f2ac18c26304c207649d6549987de5262c17c5e5034a0fac450582da7021652c15c3f32ba24a22c14c7230ea151d6a3a9434b04f082462484170b0e20344079245242a4be43a746a98bd61aa29dad3b52bc130062ef80df06663002c12c1a525d5608e1f99302b04350f49334849909220fc2865335a66a1d02b46d6d30b6a5a329d7c21b0ba90f5e1eb93ae8acf17942b3581f8346607c11287b1242a4a4c40781ed0296106ac0fc149028e607620d881ba5ea07b2219c0d50ed2206c219581b807a02a40098102b03317940d28226a6774cec3a05817a5ae49eac0ac5f50ba9579e10495e6b0271eb490a924510ce1d3c2bc8610b023086c0ec82530495603e0ec82532bb56036215819727715f6e0ec825324a25f6c9604c019802184ac05c10d027609441f38416b013051420d5673a52659cac03c409200d60162fb86b927e1537626594dcb00713e436d5801871249b2bcbc64d2f2d5ffe10d873108060f82b97d7ff206a0aecb9757ff84ea0b04b97479789261e5c2764faf9f5e3e9c2388ea69d2f00bc74b57fdab1e1d72991d3230c215fee9269238af17005c00e812eadcf19a43418860ac1f127409755f58d0602dc077918d05bd56ee139827107c952f62ac8374a90b12c436f8474900b1c2c40252a9ac1e30dc198833714254006065812e98873c8c09c8eae987f57d45ca83e9172d30ee8c280ee83bb181c0ee4c398c5a5b9a1facc7517320fd463241d783ae4aa25c7cc3f200230e4548825904aa2e3c592978b2b761d946208a15164a30dca42810d0bd6400430d820906960cfc4558c3b2dbe310cbf4813d0eb642c261dcb25142a30ec08394bcab7730dc5c78a152b7652161049484af1730dc5c783f30ec6310aa42c33f0f8130f61f982090e2e48dc2c39210987330fc61c8c310ec6310c61b876518824a3c1d68c3298731d8c6218c370eca3104800861b0c064a3c6198b250bd6068cbef8b8f04ae079450a834b067e38fc85385950a3a14bc61e845918714f5e2d0946c8b47074ca2c81a30f4a1e9c42992150b5e168c1145001a7ae17bc3b1861d2536310c8008c36a7af1d8c61b876518824f5cbc545478cba13242a39421088e01348f75483a906449689290e30dbe4392a41d0e721da1bac878503ba0765214a41908aa07740fc82a82fb20755fe610c8248ac4f00948df9626a60f179498357f784a64cbabfac64722c25fce1b28700ab53090cad444318056192c2388561086221ee43d867c9f973f2cb22542b83b20954aed483d8bd603847c988a70f6a20f4a15822aafe31b3c28e871726f2220cbf7c83f248a4a2c2c1874cafdb17acb9c54e38a4a184a64bcc9729c550fe0d1943e92071c8c1fb835312064c5a89ec71d2279504e2bc9412afd70fb420a5395a72a191abf4c5352e8945f61d4917caaf71c4c1f89714aa8b17742cf97052565201638e8353100951d6bd38864a7672034a3a8899248a15e49d9537d8b3a14ac37d888d24de5c2a989d20d262d473698995d110c946c62cf97570829468e07b80ff004945f63ae9545074d) (ReplayFast.packedGroup 6 0x2466489820924a6259c94889409227494cc5a89510022008c00f80191256244c48c860b12660fc4c5f91111236114c28a952510ca20fc92294cea4a762d4929890eb17f23b446b98bd03a6515449158bd884a62ee2f99270abdf17cc2b74235841208d40e595eea4a7182c499895129ae5a444a588f3128244d428c925291ab23ec2cf911111a962d6320863b316a1b6494058b9834a51b2c5ac60b0852155caee8766b14f48e4ae6585fa48a57b2bf0c4250852150c2f784dcaf1b497c433575d825e4b52974c5df25d15bde7db96d58c363f42a87c6410c8a18ec319895ea9c3136c26e948581fa1af2a08c5f5084a49c2289c513282150f61f496dea7d750f4627450da9c24fb428645d98a3250d4434915310ce20dc2ec859d08a6124c216948527d5215638e85fd09262152a2dd2251f254dbe12b96d4a53b04348c6c4052fc1443e2128197034a15cc4ed49bfb12625024b5d75d262d249e21280110046007c00c89232a52249a499c909120e17ac2f298aa922310944df9529138124262ee98ba91ff25ac98889bc91c7095c94d41dd83ba252a402c90b13b620a44e3457fb14226c2110c7631379077694e81dd044215fc3b288e88aff15fc11081dd0c0657243b289848aff08840ee98b5100a08541df89510bfa07542bf88ff09262424893936f11c61eea484d213121123fe0ea8765042a0fac4e5952f18920cfc46748e38c0617c4c2f87150e4a1784c5b457f871e180cc34422183ba62d494e89510afe1ce430183bf0aae008c00f88ff11c617bc110891091ff179cc3c876311d515fe0ee98b5100a254447f86032b920efc0088023003e006411088f50bd61d8c38e87390c0608541df85fd0aae443c4c385ef0afe124c4be48ff83ba62d440289511266075438e821507d65ad447f941f2f1a1eec19a92150ffe48bc4f083c891ff23fca9788bc93c31c742f59461266e1d0401880b701d64634ac849338e3a08542fe8493126617843dd912692671ce430183bf0c8219143b18737126617b4c2f49338bce61e44ed48a3832e48220eed29d11462394c5a880512a2155c21389072426260c0ee89e12efa20341d7969b1265249690a926692231d8c8874805914624943b2895111464a7446b88ed0032007c0088023124e249430195c912260fa4c5089230bc6154438e83bf0c8219141078805122257c4a2d87630e6d24462fe889d1152202c40b8493082e247419f952f118120162f1880491472544c5a98bd1222109445189292a52248c8918865248a47343af892aa39b0fb4c5348a392a262d4c5e8911239a543caf781cb114604cc43291233172177cc5451cd87d6254428c91ccaa1f0fac92798b692231774488920f87d60854b7b4911a41e1c7421280110046007c00c950f125621949229317122657242dc958724e224448a88922a41f57bc0e584270aae07740088023003e0064907891307d24934a87c5dd2a4a184ca87891b0a1641bc460520f87d6483aae6d5252b9a184ac5ed29d11b15736470850b2b9962ee2ef85d9315162e64a885190c2562d694e88d9312318240ec95d6b06f0764af7529da53a62444a8457f87da60dc2bf8832b14f1c8c3678750b1234b8c47998a7312262d4c5b872331621d54c5558b7884a276ca9489e2b1571094c5558b58b36313c0d287b1242a4a4c433946d247262bcc59c9e1130e0794c4a58af989e485440797eab14f624421280110046007c00c88ed1256249c1f695291246313cc52d2153147203c20a5891b15e624447698a51246219cc5092391249624638e8609316262440088023003e0064c5184250bd662ccc53915b12fd62ce947954513c162c6c50989313b648d44bf58af91e600440f580230aba070438e989d0bc6166c2a88645077e190439c87370bfa083c62781a50f5a1ec490a924510164a4c433849328da48e4a2d98af3126629ac57c71d0c121ce41df8557312625f44c385ef07da1d4488786c7312a624c11d8987315b1b3c7db545b9222247449295870bde617a94ed45b253a23b43af8929314a219c91c8763124962962129215189e4cdc8ad8922a53b10941f5929d0ec66294c54930331572774a9489d4b15310940088023003e0064480952912116296930813310ca60bcc54529d8ec608541f5929d24c21eec90a8425120e313c99b915b13a9516ec5287633156516c627921510ce448c3af89dcb1571d8cc52859b11e6313c90a88672d562572c54d123120d516e3af890891231c3ca2d8890b14b255c21285730ec6624c30395d70396065c212952924e2175cc5398a513ba3b1c48458a78022008c00f80191306608447a58a5aa8a241c9338a9f2565628e483954511e962862129066a4cb4994980589f8e566262c4ec59b2cd5626ea6b9280b133182410d9436b12f535cb4858958c06575ac25d84b1fad624e304989183ca575ac47c59924354f8610493e1283d20262e585c50b291db63b68808a65b020c99651d18c9611c48e857b9861a3c1a95ec5dd2f724af28a0c53122813a3609d8e8c896720ec259537fad5615e49bf588da4fa31a2c45c5f725996226922921525f2490ac43d52508a6514aa3ac5190d9e51d23fdc3f70e261fec98b58858492174493f588383a601fc2d09320a5130cfc1f89767251162060d1981c8c57043489b45678ace609432b862ab0ff))) (q (ReplayFast.packedGroup 6 0x10762ef95bc84bb095c2a195f8846f165c4264235a29e5b4a0a6c0df029908ce0d29388844317d4c4f412db06250ca089c113121e0974119822104ba04b42f7823312a226a4288823304ba04b42f689b111f208244a885fd0be226e438b85ef1352124c2f088af10821b3c9458583277904b63a5823304ba044c4a88641003e18ec00c86d50d9e08d409688cb02221474b3b42358c0608dc11a95c9152654bc4bc89a327ba26a211bc4250852109c28585110a2e18744d4841d134508d6367857f11be23e42ae8011004606940e096f6846708dc12e8603046a572408989510c82007c31980190466122409688d10eca044428e89e30962273435d86a31f56186c7bc44b191a223ac0088019096214fc4e380a900fe186c74d44b184b63dda244c6410c6612244e68ed72fc21d94a42448991d61444244854531422012244c4a311d6004432080230c661d944f186bb121662840e086a3221e3f3a11bc951046e23144a883f304ba62540e5848907e6507c47944898d9e109421484270f7e1f0c42188b729361d442c18717299e142c28885170eca272c4e0929b0bde107683b8488846b250412e823312ce23cc32086450c7618cc89a87c3116e57b43b2895e84671d8c12e41dd8a3a472a089c11312ba077412a98a1312608d4119811312a2190431d87630daa107436784b1118e288445d88bd07e21c4c0e993a90ea512c6367801104aa008c0e0851d2daa236494488f7034a25fa20ed8a111a262cc48589db11d60cfc887859b04235b24a3641dd846a08cc08981dd0eca1074258833f0ec6267cc59860f11d6074c28698990e2a242c20d8211316114364f180110c82007c31985ef1216040c35d884b139912c620e876531260774258899912ea0fc4af688b7102e5b2a258c74b083a1d94c4989510c8218ec30786d509624a244c244b1867e004400c97f109624ce405486cf067e1474212901d1d72143446d88e107e211c4bb38a9a8a1b01fc944897a89634a244be441d8eca624c46388cf0ec64a3c4684235846608d40ee898b083a183c46f8011004623e4c5089b103820694476441d9196254428e80110046095446f98a1038223e44d881a512a2190431d87630c3626f436a86cf1fa108d608989b48467252c08981dd12a208cc11a825d0eca25842f3987884bb044c4ae42358852155c11a825704a6265c4e488e5317a24cc48395dd2ba627544ee81a50e2e48ac947896d075a260a11ac95d0eca4a6cc4989cb251e25f2108d4571021044e089821104672444c4d896684230974089894f12a2143c2ed8493042226fc38986cf2a2d0846c49894107e2252a08ac10d2f4d044e12e894f03ba250c119850d121e04dc3af895129ae5a44a0683e712c21a8c28785db09261074309947110ca219c4388133106e205c11a84b1129622e44a080352e225c0c8938115022608448f9450d92a2243c28785db0c2621944a5977d12cd08ce12e850d12a223143058425084e152411987390a26044448e89270bb2121c48d45138466182c2a48019003e04b44a888c50a36190431d875f0daa3eb4367892b139a098428942338c16152400c801f025a2544462851b03ba190431986bb11aa23a447a8fab0a3623ecafb823307ce59f247dc91d0d4624a2474c60b0ecd235631986410d7626344cc891702221a8c7d5450d92960974286891112a2231428d860b084a0044320801f0c7623a4a9497cb020623542a486d51232184c43288fb12fa0fc4bb348fb8a3623ec47949198022007c081851b139a242c47dc0e11dc23d92474c8fb2a1d143648888fb12a2182c21284270ebe60dc9408549139623a4363859f0a1a121c4e048fb92221ce4305989b0ecd183e0ec801f0032183a46ac60924765724131425d91aa231446a860b04ba624413088fa92031c4c4c348fbb122254447d81cb11ea146c305890f12664e3447948fb92a2624447a801911aa007c0968dd92bad23d6088890e8c1f04bcaed425d91b2240446a80191222097400f975d0b3e254428d860b1266183c43492930022008cc5e81c111aa0064054854b11ea074c4ab8919257223ea48cc869252662e247ac0110046007c00c897b11ea25fc03f81a51d592406305890111aa098a480c25d312624442cf89510a36182c21280110046109c00f8019126662f430781c110d24a4c4768919120223d248cc59f084a109c0d2897f1203074c939848a91db2544c4d94d71dc23eda12ec91111aa182c4a880110046007c00c812d317a09740e0890111da248c0d289191bd2625cc3449018b3e146c30589330c1e219409984250022008c00f80190222073ca148f751ed2082448085611ef92a6603f8a989d531b3c389874c9533069475449878d9e4ed246ac8d5122307744a148d787e2533a46ac8d507662544305893311ae23ccc538867242a62f4104895725d2236246bd8b524a62354008802311da24441d988d7317a248c0e081a5123324ac4a886410c761b54c5649138cf62a62488d8b511aa182c1d9825e91ab494c30589510022008c00f80191266244c4888519121623d41fd871312321c5c916859d11a9246630589332b5e62a2488c91324a6254448c89110412261cc5b935907de26f2488c60b1266109448889850d9e54a44bc923f12fd244610483fb2be64ec4adc93590b3a2194ae691111221) (q (ReplayFast.packedGroup 6 0x21c075841f08ce128c2248de28cff0abcac74627821a19cc01982f9016e09a4aa187c50fb21fa416f867f0c52189c3b483590db2014c1c796549333062401983c3078a0efc17c80b706f2153c6d883a11d12196414087c50f9a1f1c3ec87e90f221f94bf38e1923e237948e3822305be3a144cbc2bf05f21a248dc85b7b08216da4c6c2c92b09260e121825e92fb37841178e768fdb38c46ee91f11c05001617c80b712fa260c4c686872ab61f743f0879105f202dc16d8269065a034c1bc8555058e37c473680310312001472c8fe92306128c19380eb0992052472e40058dfa1fb420f86570eea21d43328004931b1f7c1e082c71cae563c735498392fa1f7c1e083bf1c4e0e842048e290dce1d6c716497d8fbe0f041df82f9016e260c70e8e27075a2634716897d2ab526361e08e27077e46aa4bec7e10f2a38042038231048625f46ed498b857238a24c1c7df07820efc1d68e2f1cae0be405b89832ab61f743f0876f0f2a55ac6de8e0b00820b54101895f1bbe101c09d805b30a9260e73591ab1cad25f609d805b022d1f7e17c80b71be21f7c73647ef8ce65bd48cf47df923a1fbc3ef82dc92cf010416a97ac92c30eec3ea495f82b658ba4aec4670f45255e02085550ab60e2c10081c4929f010cb8d494d88ce02ba4a5c5570ab609bc03180250b9a17246dd80a702ba0342425c4711095250e95f912292831a2c36c493982ca0d32497c055027e021a487c03d0aae156c05f96e0921317cc27048f3a1563d14180908a8c67462c9384131848604c40b0825b081e0ebc1a6413182c2090c130861b0c3256a431981610eb604c4ad4875909f61d6c0b082430c361404319c5c90c652366316862f0dad231605f96c08f830294918464184121f0227dc6050b1613ec2ea463b819204aa319c633093e04aa319c06700d618142ca4089ab3202221eac46728410f4e1ea83d2883b0cfc511414daefe1852054c3b707620dc200cc21b2859004600c8763002100664a580a90f36204c008890712ce044c21384290c8218ec36b85010a6a253c4628019003e242c09586450c6623cc41e895f0c2e627cbf58942815300444838113084e10a4320863b0dae140429a894f118a242c086913711e5004608984290c82109c31d895d0022252c05486d71216259c280810d024a14ec487894d2c765c22054c75f12c200444ae81130852109c054890f024a49fc2848503129a1b1c285853713061674a90894f10ce21a44358837245e4a4c44495f10de6250c10d980f0806255c12888d908e225f2054c94b002225740898429084e02a44a6852b029a253c29b89390a0623cc4a1810d07d610720a6c6330c8225744b08011129602a44a6852b2a4221ac4448867245e219409981130852109c25195f10d461aec4a1814d1212142436386f30cf62504497497d839607ca4abc6a32d4d25062138113085214244a5875b12fa0fbc4c649098226043427c97032d2225020a6c113084a10a421385030a02408488486c702b61bcc2388f008153044c214853b273e41bc08688d90b3e073c9c788f280470cdc0a640118022262c4ab40118aba265c4a688c50022008c00c88f31212236405481c104c62a62484c63b0c661904322895d1296265c4a688db10ca491409989091286044c30284290aae109cae48941226a243cc1b86d712ce1404af6854d2bba257a4cbc95d1296044c302898b12ae448c43288710266205c47989972b9244ac4a0892f226a4bc448783f1306e259a4cbc97f12ba262c4ab912311e621a494985970022008c46c81c104c606947d8946d069a26361d8894093172574462894b0a621094a9489612c6221c44c3c8172d0124264ae88c50a62261c4c589090c25262e4bf88c5084a109c438879d13160434bc0814e9317219c91781130c82191431d8633121645344a795f10ebe257a4c3c95d129625fc4a692ed11b5261640b841a9273044c21484270a060494487863b0c6619044ae85010dae0434212896129c223cc2e085f312ae165caef938f12720754a1789409307044c29b86a3129d25fe4a5833f118925f621290fb0852044c2138503273e25342388efd02ea406203dc0bf02b213e403d471187e64eca1fac0390e2100de61f83f4800f00dc003497b88065472425c02f2f6100ee01d884a92db00a4ac042338b2e08ca4a8c5eb1f2524ce2ed94269257166cc1244a98ca612a2494c1732f5d249e181979a92470c548da491d86fe613248dc0731d2d24660ac94dc922f054cb2749118bbe5f12485d0370225241e81c811291f70c7ca7c48f9819e5a0a47bc5f322bd0166211805891eb1b44b9848ed8b424e92475c51d27d1239639896ee91c31814b5e48df843e585a46dc59d2e1523562cf930091a30fccaca48a58a4e53da2d8c5e9114a16cc2d896eb259d22962f480e1096e4f2441d85b5114a1d02467d2152f3e0892465c2150bba5c32463c1d92a2a4cc245ec03d281d22e639993ee909b00f4061816b0201212e32d942504f920163ad98028f870c141838f1e8f7f17ccb9b47738ee61efc82082b920c11efe15a82b121711dce842906d057e40d2307c6570ee5178630485d50b1a092a2c1c2710016007c064915c8aff40a42bf86e30dce40922bfcfff0dbe3ff2289c05b01ce045c286c7930f1512c63ea92708913406480d86e12029) (ReplayFast.packedGroup 6 0x1cc4396837104820e4c1ca83911ca22024228898b165a2a9463f859f0b45262e2df882287271fac48e892d04821cc439683710b96181c1c9907500d2531a1c9c56f0fd6247449687310b7e0e4c4118b2d154a513463f492d87ce174c2df824b295e076489f491d8e6230fa411c1ff24f51fae05487310e2a1d8c3f5915118fd2006a2796808fd71cc463e456f8e62318a1e0c5eb0b7e4854b8040a98ade1cc41e080a90762101a054c56f0e621c943968c81076202a448e456f8e621c9464087eb100215bc196872507d61044406813324c22aca3f5c7eb100208242b7832d07821cc439283b3187e5b64638480187821c945d1456f87821c942e586071f9615bc5d188230e5a1c9439883eb10020ecc1b8840724ae304a400c7310c520ecc203456f8ade0f043fbc76304bd15be30385cb0e4a1cc43f583c11f9615bc3b18ff71fca1fdc60c8b8d151a30b41f581a3250d1fde15b8cb119026164559456f8e4a1cb439885bf1fee3f942b782011d620adc601456f9f6606b4656856f0faa52c43f7c3b306e10f0639887250e5a1cbc2e985cb0c0e1fbc3fb81e5080a09441e0860b2f562004131815502c224b41d897bd12fb00341ba895d9f960e9a496c32129023102400c3b30fed0f063fb87ef0fd6200420285d303ca0944396872f0e4a1cc4bd58c811962095412b8ab3144a068c1e091452c92005400697d12db63ef44948eab00fe584464a43c18e4a172c30383a71f960b2c49683c12db6422a496d6db214120063fb840503ca1fbc3f587310e4a1cb42e586071962095412b8ab303463f0cb2483a71f960b2cb6d90a28fef1fbc3f587310e4a1c544ae83e7125a25f46408cb1256209544008ab325261fdca2c8579225925f639887250fd61fbc496897d04a63204a738ab292fb1fac2ef860b0e621c943f7895d07ce24b4121872d06e21c541318c81144a083c1a992b11f32200c10187b525ca3b924aec7310e5a0dc44118725123924b63928c70923b495c63847ef8fde208e392873119011fbe398872d0ba64f7c1b887eb0e4a1fbc801835310461d6412548238396076496d8acc8fdf1cc439685d327be0dc4392900306a61d8c69547ed8ffa20323f5c72516751f7e15d90a88cff0b048194629a0f2428c15c90d28c4f156ca5e46258d46578caf846238dc625422dbc72307da139620a9237282620521e2c24302c609821d0c3bf22e509ee10180ae84f312149cb4005800a39ac3738e6084d30c1c73340059be209ec1d080051c760de413493a705ea1fbc7178e23078a09e43e288791cc220647058dbd0406056c9e786f11cb90b7615c954c84d309ec1d082dd04d21394711455780b6099c43c87690c4a0a82272c2f50d8e0de415882790f8a1f343e388790f261e443f28ddf016a04ec02d82a1238e03ac8dc829d022e046c3379135092614449e084ea84d30b7413d83a1000a38ec19680d305ea1a5c13883790ab2155c7118e2f065619cc3238e6104d219741c68e6d0f9a39641ce882323a20a9c1678dbc85bb001471d82dd1c5e19cc8bf84e500265afa16ec27b07420b741e2c2b113150b7616e8379078a38a402d813b016a0c0c13c87c50f9a21e43c98791186e0a7408b9213238d0f166ed8303076e2fc216ec3790cd2388c6ef830304f24784150427b800a38ec1c282dd078a393c7368df11cc238bc135818900620ae433485b71bbe02d402d82a10fa61fac3b5891d125a0efc13d45b7806209c473085570aaa156c06493a72a960a341df8025123a014c02f87f11b7a208c3c3814523a2021c4ae8e58878b0b1cac742dd870a001471d83790b9a172c1ef954b078a0b722a7c2b92d16553216ece4f1cda37c47308e571bbe0b7471743c58d2e09c42ac85570ce6191c14794ea85bb06241c882b92a9a461cbf3427b850653aa002c00505ba00141e282f9006602dc1bc85590ab609a43e287d91cc256941d4827a84d35b341348280878b09d416d832d01a60c821e1c3ad06ed0e8601980311bd50a7e2aa858b053d0b761c28e22800b0014727429fae365a3c021848c84f70ddc1df82dc8447090c1e1400585f202dc1bc87df077e0f040028033044637d46ff865905021f1443c87d90f26556c6fe827b1bda0ac4a988623053e0e3c8d5427b816e563c33983a1059e1fbc15684071b6a37540298231028a045a111c00500660be405b83790446556c3ee87c904f20a0415f82698cb23a1a111c189000a00cc3ef83c105f202dc13483790c4e088c73b8e370562550c13d87c51bca1f64a9886291c321da412180571b8e080c1e1c15b04b5088e1e083bf04460f0c17c83792a861f143ec8879078a38e473d8e1b1bce54c41218623080e0e3c14f43c580660be405b83792a861f143f487d9031209a4bf3838f0fda54c4314876900ae46ac6f08e0f1b82080c0ad8e73279e1bc4738422384460f0e15f82b11c69088e0c4803307860f1417c80b706f2153caa1827b0f8a1f343e38dad0fb21fa43c887e505be471c8dc8e390d12088c2db97e68c4f062400280330fbe0f041e183c505f202dc1bc854f0c4e36bc73d865905021f143e687c70fb21fa43c887e52fce0e3c4be91c705be088c4cb8e728c4f062400280330fbe0be41bc85c9133219fcaa186270f9a1e1c3c882f9016e09a42aa83a12b1e1fbc16793651b66002402981450eea))))) (q (q (q (ReplayFast.packedGroup 6 0x38e6304837306de5da437f93ae8fd74cf476146518fd619445314e37830600f40c04e27a96a12647134e3582261814a1b4e319bc60112716d0af05ee4262715c20124f538a62aa946f2e41380670090509c4f002400981089c3b1cac1f14e1b8b7a17040684e0f85f2424a701c4711369380684882f7214d37fe7eb8fef05ee3fda280c427085214040894dfd86c646da6fdc72b2f310bc606182f09beb519c14b4ded803617d489f4deb803a56c26f4c5fd2ccd379e8578f5d05f242626f2ce411c7a0be46e648f391e637946f382f91eb1379e84a8de5860e0bec7a14de3803600340844de18aaa605225ac521085a12d23e1cde10f863f841818f2a9bc33f54b878f229bbf5a6462d4771807a22f43b84ddd819a09226edd29f2a5137660d681a315f9064e006819323bd375601f81be9b8f01041494dc1865a052c09f8f149b771b542bf4db58fc24f9ca484db38bde18726d8c71d029936be8e195849b5b18e48dd4c978e5631062fb9742986b17442e083192dc530b645387b50449304e2ee95f10a4a500a5f8c3e925621fb420a4ba998e21d7c63949978a521a8c4cb4ba78a4a4a925c6d2f90e811c6e2ee97388d031c6c340874096a7149c59f886725e52d1696785b3223e10ac2b94b3fa35e6034a944b07a77a4bec3794abf844a08a40f68029041a082c03e807724512ade20b880d102a4914937937e953717ac29480e10d46265c9674a998bbe2a4698d912285db0bbc90c82ed043e175246fc2ed11be0bba539c6b309c529862f5937a93c7419c92d91ee88ef16848a9929327a611da00cc4030031278602f84f902be2772329c653006a10ba4eec0c9025d276e7fd8eb5028a3ca24e6c65f06363c1c264848d0f45272e32782c1222d27262928a6c895b37ec2568df6938f0bf471149c18012469a4dfc62d1c5526d615d89b4937b17dc27049b58052599224ac15709290d9e1b38700936332345d08c5d195631bcae18b38934761cc62e499f8be64d12015c057103211cc01587d09333177cbe18224932f16cc2da9335096d262e10793fa92fb44fc0e148cb832e22823f7d04920051cbea07800909291cb600493c28d0b068cc2d46298a4a325caf840a98d0a18a439780a90e5a1cc446587ef0ec625f41c78371191a0d4c38a82370b7e400c4118c8a92fb1d8c3f788cb0d0a18a4397820f01520ecc38a8d11046e343c2f583c110ce184c30685251a1249e4685495da8d624b6af889e08cff19fc768491d8b2e486a465c7630e5e1fbc342862901523234a1f8aa68fdf02a462b47eb835a068c57247e180164eaa3bbd7d526851cfe8e183a68e5f02a43988c748d9b07fc06d468581522cba328c1a916b918a639280a9191d168e8a78214865f177ca7442158bbe21da05ec59f07d2544a054c7250152317c05487310e5a174c38a832f06e218a410a87570eb24d5c12982551652317462a8c53142e0fa486b8e55218e02f440784978722105a05ec26b041e17742fd92150ffe48bc41996c7259e0f2439f874108461a1405e82df0dfa19443ee87e110ea1b3424b42158e6202a419785a3080e0cbc054875721ae1d8c10a8b930e621c549098cb71982232c93a86e90dc604cc0a6857b283d0856197873101521c545a08b3f168a2c1c10a9127026649d2314c32f0152314c39880a90ec618a4397877714c22afc10792b3249e203c1e08abc8eef1cc405487630c521cbcaa28c5c8e5f2d0455b97fb199918a61f48c548b472e9cb4b8ba88313062401887772fcd0cbe3b187570e6202a419783e707661c9439785d30b9e1c542df83b10c524f7c0f282510b46098cbd59145299205840b18155001a520cbb686c10d7a5d249fa462984be404480687eb07d62adc3148ccc8fd729cc5d886298b3e1b9436f814c865f1d6480387630eb21d5c1d9832e87230cfc50b432fa1ae097c131918d02c2058c85186e921a102a6398872d0b9616fc30380a9065e0e443f587570eb21d8c86b825f04c64364869870b0fde0ec48c685a302c23f2ca64862917fd1fbe1b883bd218e0df482686e705a2428a3f5c7590e5a1cc40ff8fc321b20dfc3f790c68cff19fc83e456fa58208121c8c32f0eb2401a197c7310e5a16fc1c8832f0ade1facb2483b1096239ba3f5c56f0b7e49ea2b7c5d307220cbc9ef856f01521cc438a81c30fd61d8c7d99151035a06a453647eb8fd64e1c53e83eb15ad0cbe1c883b10ade0f9c398872f065e24748a2801b001a1fdc89d876304c60bcc0b081552f7a5db4a408b24923b15bc1c883e70b461fda3f5cb5307d62c422d1c5cb03ca2472197c56f065e08c43fb432f8fd60cbc2b787f6865f1d8c1f385d307220794128856f01521cc4396872f0b96098cbd5816102aa24748a29649001a3eec7de8f1d2eda168c17c832f287e30d248ec60712b91fae2b7839107ce1cc4396872f0ba6172c30381a314e20794128876304c65eac0b0815512fa168ebde976d29022a422b7c3b3072315bc398872d06e20f9c1c8925718da0e4438a80a90e621cb41b883e724ae1d8c8a88c6e8adf1cc4054872d06e20f9c1c892570ba616fc93d87630ade24740ec81ff049515be5958aa3287e31ba1c8c76307210e560ec825504950e4e1c9801505590e4e0df800905590e463f583e7123a0e442df85d304a2076489d913e872315bc3f5891d125a) (ReplayFast.packedGroup 6 0x106c0698c5d171e0cb4b4a9660895b06942cd85e528da0d643d3869d22b2137c215892a86b306942cd85e528da1e9c148d215245e2e3205cc75f052212b46f78abb11361d7c55985970bca1844433922f242a21943fe85fb071e04dc2a895df15e2067c0d58aa5041e4444b5c871d28d61c0c4ae880b079602e47ea835895e3165c2f2861110ce48bc8ac9215080a079411492eb25f20894103842b1c6a1d0255dcaf115e6165caef83ad157537be25682911136165c2f2861110ce1d7c2928def23562aca6f7c5970bca18444339159242a499c97591b515b5226e1488ab0895b15741d6923d09590a462ae81a5052212b46f7875f113648e44339215189e32042f2923910ce4564495842b245e48540d2840503ca4be497482250e82081c71ac0d30d3a4f7c128816309bd226e3af8c7f041e226c6fcc3ad23bd244e28b89129bdf327491c8867242a313c63c44ad880a1d7c0f296ff0c0e0eb410d8731275a44c49409181038605540928161024204740b1811311ca0da401284ad0bf2372436c8dd10d160c9402784de9b9319c42ca45f98bf24e82256cdef1bee1bc46fc4291834a1d7c2ae84a30bf20a440d2859b0ebe12b491c852510ce21c49c19215102e313c8da83b12d363062256c75f18fe313c3db88a92be232c2148c4a3080a1d7c0f296ff0c0e0eb410d8731275a44c49409181038638d40aa812102b604740b193a10ab6372425680252c320a7c148805093471d7c3b189a3246248fc5385253a4262b2a91fd23f0b2e5c4cbb9523f84122b2c1f791caa463268c53883ad246148f60d68ddea4632ac4916d5d9154148ae4ae83c8a4370fac10498a50451268e3b189a3243606942cd8ba1247221a4949946d1729486e12f81a50aba0eb48f9c1c31f65268ea20876313460eb48f8d4991a56597cbd249a3841206942cd85e504521ec494989a2a3bf31743858cb0a3a3484c55151cb95464d6455851bb8a4a1bda3d4c7a928d91dfe3bf87408deb1a8c37a51b7841217942cd81a524c946d697c8225095e05328d5d22f106e1a8cb0485612d4d461e5529727172d45f6389941ca2bf08241f596de80e304840385151841e50f2888c20f04551e7e201812c835f56443cf81ae91235b1454f96d28d4348e4432883f293e328a1abc5eb041e1c741f4911125662fc4406880f0ffa4854917913d079251849af874106ae1a0c05b86a111214516b408a9f153544be692928f1b4d44b6c1e8caa83131ffc0c4512b89f616520a8c52f02a144462f5973b25c25b12887d4db064544260089330a1b3043445250c78a8a14448115085995e1b3c65150798c7a190c36c45b18d4614a42d840598cd6016283bc5cf0ba20f7a83ad22f242a5a32837c0e52ce141b657d832f19e1412610796d2a083068c6ef50398dca42a23a1d7ed2d4a1d0a81bc89d2fd91fb696497ec88271fb42095035aba22194ba8857b0af24b6276bc0a12d6d1fb63f683c6839b07341d98ed6839b07346368c8b1d5a3b5c1dc8c5aa0531d6c80850218e463a6a80ec5df28bd406e06f83332dbd3a6e10785df248625acc0988b70456205c74d4e979d2e517a80ac5bf0b9e1372800c64300493fee29b84de98175a6c6054fd5b07e1fc276bc1cd1dae2abc197923910e2205c6458c5b07523f3e20d833b17fd3ec643288670ffa48540c4d22f03113df61f68e869daf07346368aaf017a322a0e6c1cd166d2486129923a839b31f40e68c9b12420ecc7d88c8b1efa2e7cbfb8ed69f8731b47dad28f19593df66578f7d082a203440a924524de4dfc6564fb19f623b5c6454fb19916325c1dd83470f5e0cd45cf82531fed3df61f88c6c9daf288455fc5df2f11248649081cc92ab500440a4921876624824a9ccaf2bce32b2490cc8b123f484c636476da42a48bc115874101a658920e6cb37039a31f20e8c35d0e6245f20e6caaf1dae182c4a981cd24764b541d68263021a049491c886510ce20fc90a8c5b195a328c0d1887d0a324dac76341cd9dae0eb4305825f1dae2abc4a9859f071e070c7be89550802316c91c88692526219c90a859f0bbe068c7da822503e24c8c980822907fa00a40e681d11242247c106876c92ab2fa4679979d1b51254e7d89255247221c440b88692526219c90a85df0762316c645895312aa2ffc0d196c5157d3ec61d6875f0b3e177c7be8be919e6073c10492dc9efb322cc118b9e9ef31464bd34f6990ce5dca76bced7155e3da459b4f7781ea4c227b4d23910e2205c645841b06760edc5ff4f43865a01cc1618bff2b160b62794c5091e0f164c9d64f01ad8e16d4bf6469f8d3e01d2770c4cb06553b5e75a8b3688670fc42cf8415086648d275acaaf18da48e4434929330ca316a73dc6cf2a5910ce2d3970482a35a04409879b10224a4c19f807f1cf64ae40f6815108ee19e40e681d1034210ca756c3e92a264acc2bd8579225e203274dc149082d3a5e19f92be9d131c745f84189841e44f42f5935f266e518498281889d0f167c92696aa9d0b4b0c921486d882e48dc40885870af221b273dc07f3086106a73bd0eb20a60c247ab4e7186560c84b7696369cdb23e41e9489f8e2e48f444f88ae8b5b4f642d68830906b1b3c38b85e70d46124cbf788352cdd244e2d08083122539ae6538cb49cab09540ec82049ca317bc96644fb80d6162c2ea84fb2001)) (q (ReplayFast.packedGroup 6 0x24b649685e509e60ecc57983ed23e20eeca978a7e95e708c49478b9094ff0ee4604492d84b213cca9785e50aa224b410783bb194257c442a88a91852205cb4d492d8772334438590128ed34c4467a45658aca24b41ac8bef0ed22b6c10783ed15e629fcae8923295e71c8c279825715ee4a6c8e68d0115e51da62b298af034a0d64496856517de01e42f287692fbe2f2a3b4c4f304ae329c6a7929b0db61da48638d4897df2fbc63d4d019bd222ba63dc5e5187a29c42798257253646da5f7c1370ea217940d297df172e2ed6279825718f64a6cc3c8c7897232ed427982571a024a6cc3c8cfe8acb24b41ac80790bca2e446ad8b03305e166c5f7856509e6095c6d1929b194210b42888d910db639ac8ef4b9186b224b403c8ab50bca166c641982f0e3a313c2b287b7085622a4b9d95f10e821a745c88257253632825c8cb9117c233962a196ba925b0d64672892d156632c48918867242a313c640492d826e24b47fd912310ca219c3fe9215245e2a9438b820f07da48aa7fdcab1125b1c5c09b85e5034a1d4463f912310ce48548ac922f25d2089449589510b66034c215869d0d46546463c8ffb18f51d4638b85e5189e0fb43d687b7125a188e92288a90c461d42672c07906b232f66598ab527d6320a604c71718121a8cc3c8f93197a617c44e4c0999ca302465d8ea9241a4bc28f8c5e50e16489ca2351b7955661e4556435986b20ecc8db8079196a47c41f99641156547c63908359307a2e8c8dbc35907660d6439091b7187a1c5cc1e8a710b3659ac1d68b92a36f0d6403c872123e246dc55a51f1b07a2e921acc35918e21c848f8807906b232d4907920b276220341f892f118be0ed4601520f835a55ea905c71307e22e8c27983bb1cd65b5c3a9d2c30ea547c603c8359196a31c403c8721241647c4a4c8ab2a4171c4c1f884f31cd61d4c458929328c62aca8f8c3f1235629fa1acc7210bca0d644d182092aa24a4490f88ab2c821c2c19d8bf515460ed462949a38e2e48d45ca84ad89e6095c94d8c6b30f231a21acc07906b2484c639435986b22e9490183e7077231840d6870b134610521acc4ad04ae4a6c1ac8c72a3bf1514811435999421a8c1ac8ab4895b2f0454083590d461a945f08b910a8603f4256472180f21d9a2b3c7210acd46d6385921ea35706942cd87a8a30f1c2c53048958b322252894c6b72a9d449e0f28405070e0e9a0e8c40503a13f562f78e358a6a4d120e8c1e503a24b526fcc5191fb937be2f292b7244224aa6eec17302ba50ca6a6d13b06e534fe54f8c4e87cb100c10d83e4970b1b74aa58ddc922b12fc26785d48ef3157491e40798ec601e205cc63901710e4619d8b8480f31de403c89150772165c2f2875f0c2221c440b841b2db6577c1c84b8d943244d44ff49158ef2245420e875f196231748ef81ad171924768e1919e8ef301e43bc891d1a9a0ee43af85e51a7e57649078c549a9b247412983bb0b2e17943088871102e1d7c806841b0de20cec3768bf71b62300a48ed7f70ebe0ee41d985970bca184443281331a7e08248938c53123a31c269fcb93083e2e8a5e4c5cd0491226e2e082488ef301e469f89150ebe353409b85e51792226a340c6810ef12f265e48cb091370ecc3af889b04a6477c809489b91362efa6a6d7f7076615744d84915877201e23bcc7fd041217942a8871d292624541e684230ef12f265e48c7e9a7f01e45f5c3bb2cc12576107895d0e3a0f2a5e4c3eb125b1c741078417101a203c3fe9215245e0f24b9d892c976306b43858b8d8836268e530880e91372fac5e48e891761107e0d694ac80f31d8c03c4233a8da4bd4b404079846601e455885970bca184443888172d42106a119c079083e1d7c119889b2472219c90a8c4f230e48e44339215288206942cd85e50452081cbc48a0d2bbe50bc500489b974237e4c37441f8ebe08cc0d2859b0bca107c91c944110d24a4ca3697891405107e8f88ba08467098c303841f04660794202983327be093c90094af0b9a37248cd8881825e1b64034863f074e0eb41ba4233834a166c119441f8ebe098c303855d0e62100c940923b226250cc20f81cb110213e40d2889b1d8e32c244dc1a50bca226c91c8867242a4564917822525f24cec4954881880644c40f1943313ba5ffa424cd3f1a8234fc28b8d4c80f31d8c03c47699a9e350c4248d48817318fc36c4079934602e403c87690b2e17943088871102e220455192b3154922062cb85e50c2221c440b8881035a2bc6550841b06762a0e1db8a8291034a04363875f156622042cb85e50c22219c8ac92eb0cae10ac917921510ca20fc09b92f9044a08a4bf6874101a600d42d9820d0d3a1a8c075878f103e10bcaf08aab1ff62ab2403c1252e8d1da64d180791561107e10d9131049a16342fc40798172166c0d28079046708cc91c886710d248549498c4f07fb51b4631423398de074cc358c7e80f306942cd80b90e962bc491c8869252651b45d482330bca48e443391591256195c0d2859b10d24a4ca368871102e454c9179215077e08c409b874b25f24ba411297ed0e82082c10680350d4603ac3c7878b103e201c217912900f24a8c37683fd082d01e620f807912761da2578c75f196202e444dc89b18dd2aee092920a9137166caef81a528da0d643d392930d3a1a9490a8811044a) (q (ReplayFast.packedGroup 6 0x28ae0e68da69137226c30e4a158bfa4ffa4d8c51f261925ae5c88c7292b70fc4637495986723012496c3f1176120061f883ed1a051ffe1848f248edb083c3ff967f0ed91e66432924519024c5c63847518b9a0942315c01100491806abd8c70821f1c4cb8a4079821e1d9403c4497a2564b521ccc125301d01e61cc8601092e01e431587510766165c2f28799241e57645ca4799972650e462947518aba31745d089b10d962002315cc61196657645d244978c020e6403c862b0ea21e641d9912310ce485443292450bca102449684970a6225640d6920f24ce318a4accc5312d63152496c1d904a6093c086812528ea546a3cccc5d18fe4c4445b47518bca31846598c83035a2a42315c3990766043c1cc860100f21e64496912310e2205c31587512d360eec5fa4751a24621c440b920f25e20eec5f9462ba24621c43ce83e730221d4464b862a925b317490788b7876631ba3ccccb3224621c440b969b077630123bdc3f12aa22e52315c3e707e204b450c862b18d11d468918871102e179434097111d2e2852340c3e707e204b450c8c33021a14c460046418e264482300c3b907310f3629494f487330f341cc8601156248b4538460187320f3412f81a50aba47ca1ccc3cd073201e453882092d0e0eb48e54399821e0f3439c80790c020e643209441116d19060d285e52fbe2e82300ccb328822e921e6c641079a1a04558912310ce48542f28aa50c022a82340c0790d0219061e680790c821d44558912310ce4854432883f0ef62a8c55092d524764c1c08682630b6639ec0928aac8ef7483c550475180f20f34320855d0386043c39c81a507321d443bd92d52476098c092912310e2205c4339215034a179497c92e92d3616cca8c83b117f91dee8918867242a06942f28c53260e4be4a26926b2f1216cc0e583e7143254649d6812518d51d4663792d52476098c09281610db632943678fbf0d970ec4b304641956a19046598c7325aa48ec0868263024a448c433921510ca20fc6308ca9260e14649b5944c879b1b2c3a88079075a0f323a8c0790d961a063408cbd0ea2448c4339215189e318c8918867242a313c43888172d36159a3a8d8af18fd1c8607e98048d0301e4340838f021e1ce403c839907991b2e08792550d9631bc8918871102e5a6c6d146cb821e1ce403c868107320fc4558912310e2205c9788a82873306940e98ec712b625641cc4681956a19060d281d31d8e32ca311c67122c918060d692668827083c39183ed0825125e24b820f260e28a498b8a30892f28ac521920f14650f362f283cd092e2b142db8ace892f125c1f8924e892f448c438881725662b721e6cad916024a3456543598bee49da0d5c3f3304d043e24b872106b201e42f2810f2db606ac640820f196a0fb4512987f082e5b7c653880d01c2574464f8ba304aa5ac20d5c079190232d41f684171a7e2aca087c497021e06ac19f9791079a318c30083b31549180619f9791079a318c0d28ffb0acf0ec45fb43cd907a0cfc38b85ff0bca154410783ed30fe584cb6f84170d921b2c36787030e0e035440687fd10160f34211877a8357043c24b83590356286c1f691f10772285a0d5ca1b0ea2279a0cfc7170f5a1edc311410f892e1c841ac80791896067c641810f1749067e19f819f04aa0eec1a68ff6833f31ec1d8819f156a3fec602419f834a2ad2087c20f067e17942a8860124360fac8af81ab033e105c32096b501aa2034407810f245e1a0224bc4970ace1c841ac8079144a0cfc65a8c290f322e8c62f880187e606b4c134799996a4ca453f8c7088fb14a42cc80810cf610b4a7a879908f91d4e29a9372892f159c39083590bca1d4c38b8497067e22acbc883b9125a2e4c3858800925b480c99483e723e2314a45bc3ad1729125e1dc849713fe46d450b4497a4064ca449683e7116e47c440b84968ea7159c1d9875298970d6403c8a268ea7159c390835900f2289c19f8c2918961d4c104978f198a6174604988f0af61eec4078d1928525a6c691926918291d4e3a98bb298970cfc90183e7082e203c6048c6098530ee42b3c07906b230a42b38ab300f20d646148567034a2894607cffb0762300a2b3c567181e279c41e83ad15422aacaef8c090af216644578aa9277a1b1c36797331559303e38b81a5313a303c7fd83ad07622fca607c717313a0eb450b4567956a06942cd95df144e0cfc60c83ad0762303a1ccc5ff0aa2074c2cd871328c61e9442983f10fea0e643378c4b072e1bf43d39159248a17949078567248530a66148ab306b230a403c8cb51bd20cfc63883f12ce6518a7fdc07d1037206cb404de993e228ec1f891aa98530d64614871719d20cfcbc88aa3034a627460c8c531b470edc5fa4d4f9d62340630d8eec99db037c61697ec99d34a3c50c4c2986b201e46398c29144d31ee6398c29956a06942cd8232983301f4c0e4c09835a461a5f7c3ed19012f2e1f68c7e97630fb46314b9187d2320a53fd20f18bd24b6af68a188ea70cfc5d84565947a44d4507435980f20d642b28721125a0ecc12c875314fd2bce98992f08ea754bc27983bb077232d43a9820f0e462bcc6908d1d1a024732579c723041e4c5c98888af19d237a467647539a9e306468286cf06760fc43898752925b15941d9807906b21594390892d04b229fe2058feb200d) (ReplayFast.packedGroup 6 0x15542fa91af2a5201341518253036a258c250c1d904a64944304821b0e560e64bea85d520021282151d1af032e0a8c5fe8ab4924b46bc0cb83ad0bbe24946198af5242a219ca7142a3a35e065c2fa85550c12312c89f94c9031631ec1518bfb159d312e395821b28ca312a65dc50f12a931ee1ff8c4f874e0ec47e54c4b8c1217d410d85550e5617548d79529009a451c0db942110de009406783871c3930ce492926715b930a66cd8d4b15ea02f41d68d1e981b4fb43094bfba472167c434929318c251646394ba990ce29fa449c2810ecd1f2e6758d4b065e2bd2350c5250c26219c90a8837245e1c3a140c75f04222444350828111261f2c1d98ba917d62e4491c8867245e20dc90a859f0e3232045f9c32f18bd2fae5558c9f18f250fc62c4ba9993a2ac46588c7f041e57c445387b510fa31723e5c28104221a8444989110f962ea45f585251722184c1dd886710e2485441b922f102e1c3cb6b841a97d731a463c8ead18b12ea65588beb0836203c64e8cb1245e57c463f47cb97522fcc3e54ba985222ea465d832f19fd2ea691c88692526619405e8cc891270eb41dc891111262ea45c883b915552ea61dc8ab09127224c5d48bf397e631c405e8c8097e748e4433922f106e48542cf8718975331a405e8c7891270a443e5ccb118de31fcaf892e125650a4668d8d4706ae3662140c6a104222444bfb828111260a4455887cb172314943098867242a20dc9178ab30e1f1a8c387874091274a042aa860903ca4b546e481251ba25ffa37ac43d0ae50a4614886452472219c9178837242a167c38c8ba9247221a4949986518bd1916634923910d24a4cc328c5885235fdc1de8cb1193a224c1a187310806086c94086c72b76244414893ad22762e440f186390c7e1914b1586d92c021bd4172973527011bd6a9386f485231a8c0868125194a124c28884ef18ba21040d182909723100c89d837300312bc6281811291274a0420197f72ffe00644bd92190d2e0bbc89d800b0fc20dcc2b986312bd24e7c22546f5864a0a149c0428192220de414086f50f965fdc292861310e2205c57847cbafee2aaa37ac6f5076e48e4438881710ce48bc41b92150b3e5a6c60187198a4a1a8c0a6870fad4e4be4215915a8deb0edc91c8871102e5a6c5fd4281afee32c45588c9d076e598420d88131112203c83a922f242a24441bc92810d8e01e435196090dea1d04325871925f21c3c0d088930f960a04bff8019070a40fcb2890548d430844488807919361a845f98c0d18520ecc577923910ce48bc5c8906d1aa530a66368c7d1d5a304c6784c0d99de36946a895f10e3a229c5f887b518da4b4c600c3b315f12fce03c86a119362a441dc8aef2472219c9178cad172357c463e4aef95f6304c56b4a9180f232aa350cc9b2fee4a043638cab15224b5408681250d422aba548ccab15225fdc75a4a91a5021b1c39884032fee086c64d81d11956534c6568aaf152231b2561c6a323752a4691c886b111221c440b88692526167c0e9841b03e63d0c5d3421191c608424b5c40912d6401a492c5df1249273e4e789df9522277c0d18bf295232b745678ead1585277e9778d07065e33124e7cd591b5634b47448cf6924b48e49778867124a341a49ad4c9074d0a8e9778ab48423128c03c821103b20eec12982a30e721d7c51598b70aaa15c48d795292a2a06d43ea893512c70ecc2048963266124d60ec825324a2182410d892107325774bea9645097600944ef89cf1bf224d2151c76704a60eec0ec84a32fee0ecc151987b11ee17cca8a82991522177c5778c5524fa065c9339215101e4acc6294aefac9649ea548c2531fae07641dd86090aaa47b47f283b32fee49ec806926d056a3032151c3b32fee07345c88d5118da0ee438e8bf119dd0846251807904222bbc6008a91235e49e43af819716020a8c56e4c01954246bc0cb875f19662ff62ef923910ce48549338c8295df17dc25186090ebe086c3958a2b0aaa2aa6a9491ad228d29fe2ef92390c221674577421194fe1d9c2518bfd04222ac41fed27d032e49e455282a38bbe499c90a88670c221674554421189462ff42f998bd0546084461480a90be6155430492cd0baa126c600923910d24a4c43392150b3e177c2f9927b032e0ff2108c4a317fa62f415185f3042230a610b913e980b1ac4817421189462ff4c5e82a3015217cc2aa8609259a175424d821118030794202875d1b921b62108c4a317fa49f430484a317fa62f415180a9032e31bc2f985550baa16acc5d9279235a130c108832d064e598a151c55524fa065c93c8c01040e08641518c050bbe485a151c5550c12079420296ff224e4b5c15191ec9803065c6008c050bbe167c91c886710d2485494983fda4ce0ff2602c19718de08441db9660980318240f28405224e094409291a4842308442d08d4106ae36325fec07915052ec62ef859f2472219c4349215252646745d84bf399a202f46624bb1a4ce51b4683435780f20d5a53fca7f0ecd2e4e8ca86bc9523073457c4a7f80f22a4453f4b91839a3692548ca91155b03f408e849d05ca455a548ca911543128c5414a918c12155494084031522086c2f986950db219c42ca8731022656ec9c0844124e12a460928f07157529fe251807914fe2a0e0e68caa94ff1cc410d86090aaa17cc2ea92192ffd)))) (q (q (ReplayFast.packedGroup 6 0x4343638911130e07642ca84ff1322038419f88a49347143c606949e932317a4292861310ca219c41f9215106e48bca4f870f14ad261e251879f2502528c13189818a4a402a488c0d90f3e043494085550c1224440ec87978b2a114427f8a230bd20cfc29482110f2e3682488c0d909461e7c94094a304c6288c294900a908f0d6c4238766878315542d984910782175245dd2cd2e564582423c5550c121e7c940810d0d8e22ec4c081d90b2a114427f919924f22444423945f0a62219441f84f11931211e6c9851d09e2261c423498191761e7c13188f512225e2464e48f5880644c40f1821b0e6256ec94098bd11e922ee94086c70f3e04342aa8609117607642ca845109fe466493c891114a625ce52888cd8a32514c30948bb8806086c39895bb25021e7c131913103c623344b988bb11ea27ba4b9d2ef233a287a466c4032262078c10d87312b764a0452988cd11eb23dc2f985e111ea583a1adc35b0ebe32ba256d23b0766098a1c1cd271a4a17ac10881cc86b7288455089111936038419f82111b52369486c879e842303844cb93fa81b301e4108874b01b21d94279825706b60e0c25686db194e40421c1c0790422036447184f30eca0e0a256c5eb176a129e1f697a131450e0e64d8cad0bd261e4651435bb07a238c3b2823106b60e0cc1e8c710bd612b21c1c71307e226448f7435b993617a47da89a31a4d0366108807901b20d6c2538383235e54a40cb8425009a13944c085df12ea27440ec8253036a49441d98973118e00941f397d5082a2a7c2be49d1a35e065c4c08975094e2a924c0c4e52a521094253874b1562094c1d989810812231a4c8c1972e2925d61f685df0e46604c9334937901a622440744e5a35e065cabd438381b2129c1c18937076626442ef84e50b6e3412272c5df03b2094ca8a8717031225d44b9933107ce13924c8c3b304a61d2c4009806926f094c3a5838f07e2601a1c1cab301b224dc55884a712b60e3c1c1928f15b63ab4560493781b2129c1dc893715622acc4adcaa503131c5c2ef83ed1f62604c9bf8189115d24de38f85df251e16dc56d471fa51e2bfa253c937094e46bca94804d04361cac11081d904a65f540da925128ca0092253c9370fea46bc0cb821b0c12256c1ff957b15450e0e57f928f15950d6e03c821106b607ac06c8609094e0e0c2fa871f03ca0eb4a6489910fe71554627471fa472219c90a85df235e065c933843318c50e0e25380d90aaa182438f895103ca0ec48f6926b247221c440b88670fe6167c2ef83e707da0e9c62a8bf706a2068c20d8383057a4c8a4a8c43312a20cbc6314951996e3df4661471f875a129c219875518c515f62e082072e01129e06c84a7235e065c5e58920894f03644e884a71aae33d439183ed0e3d129e5e587170bd617fc20a8397246e20344078197034615f490a922f24fa3334673946112a2083c253880a93a30eb406c85858b0a355c9468d2a8b0b20042ff85eb0e2e4a3c681820f082a0e5c91b880d101e065c2be880b242a48bc93e911112a2129c68d435b80f208441ad821b03d603643048585126e256c4c8c3e724d5263e8cc843d091d224e2198c528feb08843fa4585875a10cc91c8865107e03642aa8609076e59149358893127a00441f381cb0b0a4eb40868121023a049496b8c6b24fa4db4634496388662fd2449c433247221c440b88692526167c0f9841b17ea0b0c15b907c86b701e4108835b043607ac06c860911260ffc49b895b8aaa1cac2fa85d5299241da49bc74b0ecd24d62aa8609076247b449a489381b2224c66081a312b62486b7e839691271c4c1f8928f2e2a065c0d191af19e90d6e03c835b04211fd610d85550c121cac62585f515510d6e1d68c6f01b21c4c1f8928f2e2a065c8d78cb081b303641ad8c6d0fea300498e83b315ad1fc643888170fe11fd6655923910e2205c06c87f1882a1dd61f68c7c8e3f068c1cbd237082a161c2bc92f686b703641cb835b071e1d2c20485df07e21c4c38f81d904a64944a5785df0b6e5c544c78991032e15ba38fc5b715ad0e5e1f897fb06b70364140d28d1aa103661ad80d9124231b206cc35b01b22a8464d828118da4b54086812512c50a06140835b86b60fc45508c9b19562abc1cc85e9194632ec20a435b81b20fc4935889281b324dc06c925518d903661dc8aaf126e2a8464d83f124d627444e989d503a61c4c395821b28ca0de42f483bf246a1054b8a85b50e3e20344078197034206643fa9215072e5b4c115835106b6313406c838d26ce38743f8828d05ca46f43ba49379542326c49b8fb515ea3f0c490c921155d2bd663692d5021a04948968963a472219441f8c5b194651342c2936c926f0eb47e1489399de1f0e0d1957a850344b4692421184220a043b284f304ae1d8c4498ca10bd21f0c70489371906083cbd1871d142a32a249bc25709e61b6c73590108f87095cb5783bf307a2bd46398963156a18243b285ed04362fec12b86c52d5e1554279811303b2480ca1597d524a254543198e6d02b2057c0b287c3064a4d4449b802497f71554b76919692c707ac2f691ef227e065c4b194ae95eb60f41df82570bda5abc2798113077249748f78635032e06f49988c73156a258e1f387a90b4231da449c28100f20a8e3b18cae8503084403c828111261ce4c5b8cb3195e) (q (ReplayFast.packedGroup 6 0x2f406c8079042a0a442ef835b086612b40c485b7190106260f5851b03120ff2256c51b0c1212b40f284ed17de16045f98ab28b032b6c667981f236113b62ef8717132213b410783ed0312406c55b943f247230c4196876d10cd13b65528c791d0e17cc1f38497a9921fca219c35b09da16040f58a250312286a1adc21506b610cc2c281eb075a61ec24b8d1d0f324bca2c2c21506b610cc1d68c7112b63df46314433877210ca1adc35b075a28622c0c58114821d544f8458194361d544ad435b87720d6a28dc3f1251e40841f885df2af610544888197102a35248ff926f10ee350a276d28f14823ab451744ad92a22b340c48ac4892f26440c48cfe88670fc4219849720422b6a24bc43307e21c5c4c892b51d362b542ce927915a50d6e219928f13e10a4603c80d9017a035410a8291116e0d6c5e58c5d15620e3e0d1892086b70ee414883ad06b50a461c783b90521104e2f5820f067e104cb0998a526090e3e94787691aad0d6e2c28aca85230e3c2c2871e842b288465581cd30da083c63e40d5817a036403c80d50e560a440ec821506b615542fa95290856125c63785df1432220474b8c69192e1a0224bc21b0c12125a1adc21506b60a4210ac4e504290f261f88937082d0a46395821b0c12098c14883c904c648ec63643c984c61cac10d8609042a0a462aa82210bea46bca9487f52e4a1f8402688f4842b0fc45108cab1222073206ac0bd01b201e406a8291095a146c10a83b318e1085628d8215076624f210ac3c91322146c10a83b318d1085600881d9076617cc47b85550436182445d859508a2085493c8c66842b17cc304852d042a219c4389215102e31ac93e84ed032e602c11243c98792146e10d928f0b020fc42ef85552af648d420a81970e2a244440a926f10ee184c28d8c9f0be64b348ff8d888b034a3c51244ad81b2098c91d84ad18e212b406c8263247602f4148871714322a8c91c85a310ca224c922944d039650642c045a3a476167c91c886925263a1c1f3913103960edcbb08962895b036405e8291095a10cc55944ada51e02f2148c4ad052222da192d18b064912b61488263247631ba148d28f1961035651080d519560a441adc3b318d90a460e692f310ca4914af68cac81ab28843a58263247603540e692f310e2205c63683f1082903568978da4817b036403c835b017a03543af829112e612b42ef91af032e168c3e59267242a219ca2f47cb8766341a2d1c8a5095b15c42ef978914863ab4518429192e60a44131875f235e54a4026842b084a17d42aa8609095a07941d68595227e5c949f3888104921f2c27d97d111ee5d4a256c5df0ebe46bc0cb89df1866249490a927917510a462ef875f235e065c521982113e50356510875f1456369c6aa820f30d902f61ad80d9095a02f406a8291130e289c4c9820f30da0ecc68f85df24fa49e40cb8d190b46499a4c9c35b095a02f4641498786b612b405e80d505220ee46418ead18c1220607092f330da219c2d98837223d0a4606c835b095a02f406a82911102098c4c88987075a264c4ca8b03065e33e24cac993041e26443e585f31c12182438e8ab50bbe17ec91c886510ce202c90a857d0781264e2ef8add19a2167c91c981f034621c44cc9323102e60224c3cacf1762347a440ca4313e628f419783ad14610a4606c835b095a02f406a8291071e177c4e78991185249f493c819714fe453c619429194b6290caa289f281ab0d6c2568cb3017b036406a8291017a2afc1e443fd8766318a1e4c3b314310a4605e83b9157e286c7568a16817b220405e96a31432177cbc340bd957e286c2ef80bd07fa2e444f740d581b2035445b888118dd03564c38079052232c40f580d518fd06be411900681ab0fa438e820f0bd60cfc8a8901b17e2105c06a80dd101a203c3fe9215245e44f41e49337035e1d02148c98701b210741488d5715fe083c1f481d30822203c408921525264b3c95c8d9924f23632148c5eb071e01e4108899307d2105c407921524ce065c93e8290932717ac10889951326351c56c815124f23502440c5550c1207942ca840504c660cc12794af2402372427f8880930f036451144ad86b601e406c8a21095a2a42488d24d25e512b60e680e10bbe4bcc4339215222208ac4cb8d5286b7036403c835b095a24440ec91af12e6261c2fa872b13a2155410d8609225527462ef81d9032e04b4aed83e703fa10544078815242a49bc1128613027a051c75149878ebe289a4b9c75f19652446a9491af009a18242aa872b043617d43fa822104c65c943f088f5a70244acaed484780d613fc4ee44ad80f203641ad8847095922961d98a3c895b12b43b347978aaa23dc2f9870fa2c24e52256c79f021a1e5c45284ad0bbe1494309886710e2485441b922f0f3a1c3c89b8a3a914b1e5c2ef92810d8e1e7c08685550c1222940ec859508a213fc8cc92792f1225ca452c79f2502098c47a923b294628dc298900a8f2f4a043cf810d0aaa1824452891103ca1e5a488c5e91472084469548a5a5021e7c2aa8609114a07642ca919924f20ecc68d48a58f3e098c47a923b1a3513b62ef861310ca219c41f83c109d9211e03c80d906b6211c4528911130e264607092f330fa219c0cb9215106e2d124c3c5e90d42296a488c5e914b208446d548a58aaa0364304879f2502) (ReplayFast.packedGroup 6 0x105e2d0979c88275a4436384010bd6082405486071172104464e86a30762598420986f70a42144420d880f242a15f411495bb032e15cc21284170876508c652441799c2068c5764413930a223a208c5f324fa44fca64818b0fe50d561dc814d017a0d541c783ad0412177c1fe8411159a0fbc44c92f1076e2a32208d6d107fb0ff42ef8aa317222aac8ce920887fb167ca2e923910ce485441b922f280a1c640cb988c87a3304c53d927924fa29e40cb97bb11b50e3e1db8a71247221c440b839108350d6e28c89552d350d5613383b906a90d5e9718d0286ab0eb4171cab12cbe0824151c1cf2421099e05e8ba08467501490292150af63da210acafd295633ca0c4c1890466484c5644189977a2ebca538a7c829b01e410a80bd02a22a440e6814d0312099c1d98aee84cf073c981944d07d6332a0a6c151076607342ef8151029a1494309886704ce485457d8cf103465012133c9532d221b1c0e685df0a4a1a8c309886710e221ac90a88171112501437b833b07622a2c0d18c0a829b07345f38baf14fa1494351859f2472068c0a696fb10cd08cea2e81cf289a32fa10ac0bd00f20eb40a8418997ce304c5e34151950632b46558c6d173e1494b7c963081ab2f949098d24817b02f43b280d481b30fc474240d5817a036403c818901aa09543b183b3081225ac496900681ab01e406c80bd031203540a88763042a08cc5598bef075a0e3c62f42338ec632d210aca25042a47bc0cb8600842b356c5818d2f041e0cfc0e983e90822203c408921525264b3c95c8d9d24f236420a8c0bd01aa01e406c87630312099c0a88215094e099c552833f075a31540d18c190acd085610a8763190505460a88233067e5e446314151842a054456e42678ec6289c2538a1a84670fb4bd0880f2d950856bd0880f2d0105464cd899d228a352c0a892791a89035603c8cad00f2036451080bd031208cc3b180d504ce0a8c3639085107a085464d973319250a8e03c8abd15ae0fb420940d595fa33cc6ec80d484670eb411942678e2e0cfc3ba9874846701e406c80bd0312099c03c87631aaa0d5c69441898c121d8c10d82330312076412a920328561b141dc82a309ee45ba151c6c5300617b4b0a8555050215b41dd9279232e0d3414c8e6d0caa0c8cc3842818bda58542aa83bf22de469403589dd025e3fbc059900d20223f9434382e30fba1dbc40c8eb1077602aa0c4c23303120a0415185ed0c120d6c55983551986068c30043558f86317a151c3ad15665b6c83391ef032e28941518c7107e23a1420c85b5101e485454b8c9e854710d4638829187e2620c64a4281831208cc2f6860905220d541ad8281067e0a8a1aac18904660a442f6860906aa0d6e0f283ff092d0d560c4928f04660a0441e8c69127624fc93c815118cd0a461d682912d420a8ebc88aa2852347bc0cb83ad05024a3c7fd8da285030a0467481e507fe17b449a41f18e2e13c4bd388410f4a0f040f8858727b10a061d68ce8846706241198cad2652099e9478c6c846728840c4823304ce3ed4693426795f60eb467881a3181d08ce5108189067e5e446368aaf075a316c1d881a31ff62ffa10ac07f2082206a0c4c763031232bc5138215196a480c1f387630776256420b880f242a2a6c6504215a856480c12a86c50bda20140ec96150aaa4ca410d8763077e1824c3d93392d62044cbc597d10b2a469403584fb004a277423283d1016619947f28fef2006403480882670d0e0b8c63b8c6118e625943ee867906aa21d20c4c763156a0a8c10a81890ec608cc67c833f0346106cc40880f00fe48546c8822524f203846ce423384361d8c304823305020ff40d185eb1ff6084461383b11a3d0a063048763043608cc93c84a305220cfc7fd981d00fe34641d88c2484670a041fe81a306b6607c0d185eb0bda0cfc20d823304226204406880f0aee01cc41f921507820894b0881391b2d0ff62f5821119d50d6e2f58233042216846c24281a4f2128c1408291834625c44b7815119c50a0647b85ed314215548f7913f2e4a00540c3818b0b2a22ec23286650bd60cfc20d8233101e20442d09215245e29849498ce31386271443e92f90e821c2438281ed041a1a7a10ac3ad03121d8c10a8763156908568f78197042a3fec1db8c14842b32d48f78197042a17ac1088ffb076e309a10ad1ef032e49e47fd82330b420edc61241898ec6289a06ad81f0bd6275c4ec8211067e5a0464d81513102203440788130bde362c039883f242a1e6c44493a30a7e123443e82251b3e11442d9939c817b036403c80bd01aa062410a829105020ecc8d7819709ca25d46314291842a182413182810aaa17d48d795292822065c02689750522532489f87e12e4a4f9c00a818b0492165409784fb08be1ca43dc82f311ee5bb433081031cde53c41948c44852346bc0cb89752a5210ac1d6829106b62b1491c886710d2454c9498531277233fc93c8cfd2c3e23b21adc3f10bbe3a5a148ca3325de27aa140c215144207343f892f2842b085445b821514460a0439c98ab0c12098c14885550bea46bc89f87e12e4a005410b818b049204bcb10859508be13ec8cc84f70f725bb4a4142919aa233bc6368af907da068c1d88c2b2d2601f4c1d4281850215c46554281842a32ac8d783ad032e20044908aca842b1394140418981aa))) (q (ReplayFast.packedGroup 6 0x49e41518d2f159a345c1f985a128f10a8e8f78197041217ac114819f18e508e609b91ef037a065c10485ed07de44d41ab87bb0266485440692f12e2261c411c82912ebe169c11380d30546119c55981eda26a1eec90a820907de5d7c2d382270c821ef4949978f0ff207b402b956b00521f42151c6331ce20d0c6014291876e30ba11cc3ef226a1ef49498357041249e40d5975f0c821c54367823911ce119457b4239a26a1ef4949835728da168464a41ab96064f5c6c84189a3de065c3b287630a16186c0c481ab04665b746978acd14760fcc11c93e11a4214d468e4233841217ac11487ad0f6204cc949819f159e15940e782112542347c29f8d18833f0fcc0cf88aa835708242f683ef03aa44d43dd8133242a2034b88835730e206ac119975f0c82169c367822701a60a44afd969d1b290a463198e71065a2acc1488a248467296c9f08d9c83570fbc29f96b10356329c32041ab94b62c0c6c8833f3105062630d850b20ce10ac8f781bd032e1d94104853d0a8a150c087832d2f1e06246978acd1a2e348468e83f3264e4f049034189841217ac45582291a46347c3d984930d465a220a8c0a3091d053605e80d500f21d8c8f78197174a55ec5ca410fa0ce14f42a2854313c65084316862f1b7501e606a876500f2035408780bd07662e7c3b19777195a08241518c3d15f9043e03c891f017a01e45cf40d5829a02f403c810f01aa05440c483b3035646bc2ef875f032e52a4a02921510ce18442bd9687240906ae8d79529009a4f9c2fa94c90ebe065c0d582e312ea29dc91c8871102e5a6c1d88b88835746bc0cb872b03560f7c10ac3e7124229c20d5c72b15025fec1f383de8313054408783b3235e5c94a948425009a1f848aa93e70bea532412f8ba104121d7c0cb81ab0312595c1518355160106268d79529009a17d42aa88b9031106ae10491af032e085411983f303560a8c54e423384122c0462881cf066a4b1444885a11b3649e46c7421599ee311c19a81aa8313109464b91471c3a5084899831107624d2cb308e0682a3043c6558b9f0ebe0ecc0a8821481ab02f40a6807901aa06241e891af032e0ff41f9823288274fdcb2c43fd8bbe1d7c8d7819707fa501490a880f10ce5a6c80e861311b6305451e8519080334649a38d2287fb177c45191ae87a30f442728b9487a31d7c5d241898ebe46bc0cb83d103110d56104930e83132efcabd8bec81ab043c3af80d50bbe07341aa82092ee2062444c85250c26219409991352d360eec6084355977a2fa41f881cd0bbe14944aa841485c7177c540982117990546c118aae821f0eb40a8875f05c60edc08791af032e15c41aa83f30412177c90e871530461c442b897110f5e31041fe92f115090ff638883f32ed64bc42928a8886ab08242ef835507de4bbc44c92f1151d0d56a548ace821f46bc0cb857106aa0ff40878a75170e48e419d92be87fb15c48d781970ef60d565e092ef15010b8e0a88b9f0bbe0734292861310ca04cc89a8c6c82a30eb46558ba10ae20b8a0a6c151017a05341aa840107fa2afc1d989e72956285a1fecabf13fd0e0e1c18a20871f4674a0242678826280a0a8c079017a0534133838f02a20ff420e85df2f12484c50c441d84ce02f40a68079071e05441fe8c6f083a5e3a1fecba10bbe0ff42198a0317821dec74b44338bbe5e24209ca0f251e28321fecb9517422afc05486071742177c5068a0108663ab45048a0507fa21940998b8c87fb17cc45f88c10aaa184c46d8519140e282cb1f94072eb50e3e1c783fd0bbe484cbc4820913d228ec51481cf0b3e4b7a1fec2e3071f2e842ef978913ca280ca538a00870761b40e642678772053403c826707060824b6e96db2d5231221c1c38307fa0b8a1c1ca2124260e0a133c0bd071e099a1abc5eb241106be9098ace829b02f40a6835506ae10041d981af092e10cc1dd9213127a31a45fa939b2d36104c6334497a42631c20d7c1af0ecd10ee5ee928f17710d6e5f0928f177506be1d98ba306b6101c61f81af0be610cc5ce435b81520eec1ad85df08662e742aa85f324fa4b340dc857d08ca4854486880f2d350d6e1dd835a872306e43df435b8722181c2ef855508660d6c2f9927924fa10ec1f3940d03ee106c2ca880f0ce2485436c857d0d2911962aa85f30a6e1264c5d92cd296a10948df443b97361054209d24b11b50d6e5ef835b171510061ab80bd17420ecc1e8d21318dd0d5e3b380bd06aa05341ab83d10802104c55981cf260651341f58cce882705341aa80bd06ae0f4420084130bbe10cc5f58aa524fa065c90d4413839e4c0ca2696b28803100455981cf289a317a200c4130c0e4744200843308222aaa219c5df0d41104e2cf81cf247251344339215106e48bca028719032e49f462c43d186ae2e8c20980a90c0e097c21983d114ed10ce2ef85550b3e48e44339215106e48bc2be8719086617cc93e927931764b342ea81970976499c424900a88672f141978bac8827181c2098401082229c42cf923910ce485441b922f0e322e72209ca710b3e48e44339215106e48bc38c864524fa065c9778b9486af2e84209835715fe4b8c6ab43578412484c1ab843307d6484c1ab85eb08763274365949288772ac4465927c8867333456c887d242a0ec4407969b182d0d5e1ab9252882732c45d0841305c5) (q (ReplayFast.packedGroup 6 0x8943a680e10d8e35ac3a986cf1ae513ae2db8717313a10ee03c8c8a81bb03740c443c18782186c0cfceb1278a3eca0c4c079191d03762f685b700f203740f2818903e2067c8b89621148e1a1c524419f8b6e1c5c03c819f087613cc644443b8bd617b43018079148e291435185210e82229c3da92d310fa28fc103923b17f658120cfc4e70d9e067c12b86db202107c603c936f1439067e03c8a450b4207948b784510bda068c30186cf0a2e1a540cf858703e228fa0c4c1e522de17acc5085ed0aaa180c03c81370312084421d856d269613ac699820f0d0a0ec460e44eb80f2269c10d92d522c213ea21dc5eb042204dc0f580790876357403f852f1a9d062693c8079031232120f8c20f25bd067e10d92d5021a07c20c4c13703ca45bc22885eb034607ac03c807f0a5e067c1e081890a6a4c6469a41898a5e068c36786950b0e4a843d287a7107e48540c484ea8d2b1c5c9ec874d0b66497c457419f83ca62841ff96ff033d03762db85ed00f2037422a85ad22e228722d6c0790b5a29146ae84f31abe1a1e28888348b5b1c5c2f580790b4216b42798a350d0e291a2d6c5a10e2e17ac03c85ad1a1a359c343d4590d461dfa2d6c5a10e2e01e436797d708a6342c41885af2f05115603c936f146a49e452285a108a911e636784530b59115638b85eb0bda01e4a2c87a50f4e491491788cf1d521d0406984791491099ea2c82672f0503762f5807901ba084464340dd8b6e037493c807908aa34249888d3088ab04dc0d181eb00fe14bc1e091ef278a186c75843c19f8a4f1477640dd91ee07acc5085ed0aaa068c3018079043649e406e8e512d621cd439983c108aa1e5c36b9725134214bcb6a4455ad62126429a821b0c0618f422f88bb0482140a1e0c5350c061b1c9b989470b2622ea06ec21b0e2e17b4301807901ba34246af87131d521b3c28e88af11620f0494993d90aee516206ec7170bfe068c03c85a10d0e34344d589af03a61c4ca2c97830f4a1e9c2d7820b041a49144298a61119e1d3433584550e0a1c2406e94448d0f14bc03f813703d61b3c343861b0db63edc9e28eb88d0f1b6c7e893c51e051a0629a93748cab166caef419f83d60ffc0cf46538f4e4a82140c2810c8b1d94192428185022e3a320c70b10e518ce03c8d3b19ba4c44689460fa44a3aa2140c2810c030ecc2c2439580f2315a140c281064b01e46464281850201e41928395176e2f0c5ed931117550e562048079072a081c6488c6518ea240c62b432580f22b4455c8ac726222baa140c079173201e42c29203285609541f3810d050213cc94d8601064a32e466f8cd722fa3352300cd7f1a2635cc8be8d6a864b0954279942b240601e42db8c650e2e17ac94d810d07ce01e480f8713115e48bc60487410d3a0c9464d941d1add0c9694d86030aaa17b436292712d5e39b40b28159064916de03c8c908503480c1f3825503b250ac301807918ca315c6478a1d192217ac80f8211115e321c60493392d62322c36d82808b4701e45cc458580f22a9a2c0d1552c4115ee36e832683db126429b94b503d915be08981251215159e76e81391f21159623f85948a370bd417b82f91fae50c479244ed820e17cca7244e5a8420caa256c6092bad12a638b97ec894f1b3c7bc44978bca17a464d44798d3a38d2087c7b9021d119617383e0837312640dc93be88774f148f7443384a6231a20ec3fb0ff100e601c860e882f1404a5f44018bee29ca1fec16529450f9639883e487bb00b44e543d1895e194a1e4c7332fe50d6e0a988bc86af17944954355805e12a2171c64f124d075e2c881d6854701ccb9742919ede310c09f8e8c84cf5dbc3d2419f8bda180c2aa94c9227e22e4b56821d03c21cfc0cf4239843e12749554233a53e419a113c36326cd08560de87be83db3ddc0bf41b98c0a5caa0d7c4f70b2906ae0ec825324a215ba0c4c5b310f9043e89992d081ab0a6419440bd824a596203cc10f076601e406a80bd021e06242f6860323de1d8c0cb83ad227e53240c587f307ce0d541049211039e2ad20c4c3b30311067e8b083dd0c8d06263b183ad0bda180c8f7913f2992065c0c587f3042a2e92099c61b21c5043e06a8079017a04cc087818924261d8c61e8c7283131d9424b410f972a043c3b28ba2829b0964b36410f8ec617b497385eb0e7217b430191ef20ce065c215810f04ce0cfc10883c906b610d421d9681101a203c408883f242a48bc8a9857d044a4be41e080d30e821a740a68e3517c505362978453273213ac09c86df08f1043e8f781b9032e419c2f6952f04b22a4c4f1835b0d8a043c8c594210c621a8c1969119200a3f8481583c906fa2eca099c0d500f202f40a681330eca1d8c24b9213031247bc833819708560b8c12d82330d89062690985eb041247bc93c81970452067c66281af082e3462099c07901aa47bc0cb80bd0eca1d8c0a681891fd604cc0d586011a5d06ae2f588a124362b12099d1ef032e082489a83570f761ef409992152526203497881ab08ce49e411c975f270a169c56d8d49044e03840f6423986ae0a420d5c1ab270a2b6c9eb8d428313419c21591ef032e1d943b181890d8a096c11c82a305c634bc5668d1d0bd25f7a171c2090bd608a43d992150f6e067c41d880f1152347cb4d86a3182a5a9c288852108010a8e11c91ef032e) (ReplayFast.packedGroup 6 0x466286811888ab27b456f8081150d04464fb81111669104634885ab07ff042c17943cda3f21752133c2671af50d3e2f38f9286970d2cc3886a716e50d2e3528b26864b16ac8d9427796fe1a8c5b842678d4635a2119cf1b1e4e158479741f185ea451c3a497a92075067e0d8900e81bb01e406e8765191905361818fd681cb403c3ff8fd681bb03740a6819f18ba01e406e814d033e35f46bd8717034607c46b480e5185a1aa20f8c0dd029a067c03c8d7b1afa1c5cc4e8d7503d60bd42f981f117ae097c4438d1107625324c2b8e6e83e3053406e819f0c1201e46bd814d1afa1c5cc4e8d7501ba07ac0d181f124f2358c2d083cd04ce3444208847907fe34e20f8c2f500f2292c13180df1f660c94792419f80f2315c0f5819f03860d2c0d1860300f215e42f781f12536150c119827701a608943db88a909521c2213bc5791be20bd413b929f069e197c26f42779e3a3f1417a8fb908aa09dc18182fd1f7a3eec0b986911d561af432e8fc7091e0ec42398c1a846701e42c341f183d6067c0e181a303e2096c7d941f1834607ac0cf81c31f6601e40d1819f03d6070c2db834b03ca15e46f8861b09e63f1406f82250f6e22a4254856d0a5e4cfc6b2419f85ea068c0f58079033e1cd4360857924925c8c7ac419f869607c40cf81eb046647ba1a7c4df09ba17445c942338fc24a6c47b82f5046617b42aa860320ce44fc0c68b9307620d3c0b691e522ce40ea1a7c2f50e65067e0f584eb04b64ce40d181eb00f2067c1d8868483e30bd403c85b7069e07ac8f787e105ea01e427593b703e2293419b80df0e2107c638b81f1034633b21a5c1eb0696070c0d180790af215a424b85879af219546bf45698b6e238c2b4457985ea1cd438f4569834601e427980df044a1ec43db9293115212a468994631aed13ce03c8a4d0caa288222acfb91f920c2478e434b8bda068c2db84f3069618cc38b8ced08aa13ac8b885ac89e716dc24bc0791732068c104870510fa1c5c3f6434b8b6e068c0f582f500f20d2c1a7d36f09e61cd436084fb0db643c21a5c21b05ea08cc2f685550c0613ac47b8b93069e1f849db834a869f3ee47e487bf060a0c2417f8fbd1e3a45a47dd43258fc24eda0f0c2f503c108b694f927083bb14dc24c96f12599053619285b701ba0d3c3b282f500f207743608735029a15a41168cdd110e0ecc65c422d85ea01e41d9822d1aee35ac0d680e51f9238c47ac422d892e082438b8741113e229c3da80791a1e342c0d6822c8ad301e455c81c30ca23f220a6c07905ea13ac39a86c11cca15a40a683b30af21a7c6894579841201e42f587170e82227c44e8d0d142a342a2b4c2f50d8201e439a823320aa19141d8971689d70bd403c873e83bb01e40ee952f154d07760ee83b30b0d077603c8ae903ba27b21a7c5b701ba16143b2871905ea01e42758bab17b22f542f58717288e1c2c32081ad0af2166444e88a7179e4914428874d0ad21b1c21586cf17a659e4934914b2e66026c0508dc7069e4e4c307c6c11e6513ae17a807909d60ecca97890709e61b0439a860f01ca1b2c7ac460f80f235ac66a8c9b1ace342c38b860f0c8113ae17a807909d61cfe08386a10d823d6439ac6a50d4e35aa275c2550bde5ac430e850b076613aa38cc76500f22e6417a82330bda076412a83b32c2a1b1438c952f0776494436081090e670d1c79947198a160bd427585350d82041c1a5c34b1e6513ae12a81d905ea01e439980df0e3218ccb3487430d9e13ac66b93111a191c6603c942b0e5e1c62399c079149a292438b93e5206d1c7e3608fc88e3313ec38c46a180f21a8238cc6db1eb51c461a58f448d9737ac6f18e3103551a8606f80e5148d084682b8f5b05fa425a0f0cf3329025bb48c440dd81ba0844350832500f2315c0f086cb0e131d940c446cb80f2195464541e180f21d9464781eb0bda180cbba83e7227e53240f087f28d43037410880790b6e1b2c66d8d1103461a82365c0790d961c140cb81a3034a33748d78cd88e0b01e435087651a251b2e1048079252232e4aa897748d43082434a93b10f5a4be2108c3250eca084234ac3fb2ebd180603c8c8884230374300869483bb17ac104823100f204dc0ee821104b62b8cb588ae08d3f54bc6b58259029a5abc6b293dd1ae51a562db858780f21a5464741dd83ba1b3ca1488eb0b0e210c45993bc8d2b082403c929118c9191603c8ae9110e2b1a06ec64501b91a163428a1301062912342c07f00fa306a27dc6cf191113ae69e8d3488cb01e463a4281a2c2119206ec28101ba0c9223cc0791af6068c2f5820f07624cb460f41278a2e049a1e6c45108a62aec6b842678bfe074c389826681bb03742d143c1831644fa06ec0dd0729049e2d0871308f1037603c81eb034616dc06e81c309d635dc0938a4d09e6095c94d8d731ad6144436788291aca151436d8fd0824f037403c84eb1aee166c2a885b7034613ec68981271ad6038411287b30f360ec4610833d00fa0f32093c07901ba13ac2db8d770aa2166c27d8d1303ca26dc4dc81eb0386068c2f7856d0a6a12641e0933f229a156c0938129004a4aec9a743c180f204dc0f58d6500fe14bc1e0456d80f235cc28e856d0a7e3f122b6c0791ae6147409b81eb1aca01fc1e044fb8bfe068c03c81d30e2651643d287a7248a214c90a845125f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb40d0928112f60064bff91fd0f3e0e14177860e834301e461b859f2d56219c83a885512e2068497742efa50225ecbff8697275a47f4177859300162aec6e8862d18720a5c799497180f2264c4ca485580f225c467d419980f230dc2ef8ae9150e2154352833113da57948558adf0d8215040cc90a69223004496b484fa5022444bff47798bd6213a2aec55d0ef103a609c80e883f70b3c0fd4427884e53024eac4272985274e03c96c28adb00a42b6481b9c4e206a4e8c5711bb5273e3938700939b5edc6da44a1b13e128211cc01d0471272e046935c8327006c0c9447d867a11f24e4c3ed15e5268e2ed89a2938f27347f449c5863630d2015c2bb0055252e166894a93874eb479481e30b7a127cc0b49b7ae7e18324d9c5970b3e29aa4c3d239229e083c2ef904904522a544c341ef8aa206941ab885308d207ba4d7cc911357322ca3a8c88934f4e2c98b49a59a2201e45a6499d962e01e45ed499b97ae01e45894999af765aaa4cbc1790f6209424c4c9c914cd21beaa28a5e8847165c6b043e584e609c41f289888343065c93e8c86833314ac28c8adf255a2b8a03bc5dd0b3e17ec91c96e910ca219c4348423242a4a4c99b81a1033218a42b984250aaa167c4d38c1d1a162694c3181d303e601dc0418d5d10de1bd401280b32451265667d94431a6d264e2cf923910ce485431489869323225c012811d04c648024c3c1cd041e4ba22a9c0112505108e2118553109d261603c8b7e92eb14b42938d5c92e71774a35851928d121562f589728bcf179c42a4973a03a219c90a922f1e0125c6ad0923892df01e4632484f8e3a25ba259c84f0b6612ca4b7c20f101525964b28579010229924b5d2d51a9925960f5807d0af1258e03c8c8692b701e450e49598b0a297a4aac0790681254e5ec8079162911de23b968091a33fac46841278e2e049a49dc1d31275231e032916a8bc7178c46349519ada4c5c685493fa8b657b249ec54309bd24ee2cd81a524c6089249bc59b034a07ba49ac079165924b603c8b289257182c3b180dc924f1d8c460c8c1192123f64d3807911f924965ea807916212486522807913f1247e7bb84de905719ec4158912921713ec64848d191a255a468a48d191a2242a488d3a728651606b0d8580921b150cbda490ba8f62eda483c3b3154d24163678a68920701e4b4089f691eb10ac476c837245e5a9a1a7c6a3069d1cde31b86390e6d12a603c84a888ef11dc40848eb80f22cca473ce510269233e0e7960c91973abc7fc84711ff916262ff87130b1257b2463c5e71935230603c8b3c917f050c0a48e8a917b051c78748bb80f22cea45bc3f3160922ce03c8b18916301e459848ab91463c640a38fac914f00b416088a588e6566c1ee48a3828204e47b24891862a460a083c4d1020d1da63b488908fb71a2c3ed48a18746165244fc691062a197c6fa4899836e46ba449cf8905fa3e0243ac8751d251e8611f825e885310a4482415382a65f723bccddf0ef206a452f473f84e245743d0873f081122468718eed08e2436a43bc7b90e0244ca23ccd8108f121d676c82fd1d85212643a884910ed223e020829891030be47aa442980f226ca0efc1df2fb1109e213842915e121d643a8f1090ef3e4409e90a690831a44420862090eb3d140a18f5490e7004ca28485180f235c2424c14902763e72082c0c30209210e7118e3f0606372a420c72b05d920f678e8f530ac23d7241dce3b138e372a41ad0531eae0bf4849475396de3c9215ec2bd207e3b7416090a887b30f643a98edc8f971f2c758483184be403a414c4cb21bd206e004984e8e330bd417745678e32159a40cc1672941204e06183132895201603f8eb08ea71d4c853480188ce15323ffc161201d1fe60bc900e8fe305b480747ed943a1f4603c89f68f973c9409c8f708f8701848bc410185ea04023dfca4d010235923dec0570e3d1eee7588f25028e402a3dac5bf23511ece2df93d08f6317049fe47af83b209423ccc26304991e5e130819e89ab130c26a477f991a01e459c46938d261b5a3bdc73323ed1dd624c95388edb01a424a47698ed243742398eea8ed311ac2368eee85ff0bfc87541c5831607dc0e247558eaa439233fc7690cfd0bfe82982ff21251da63b482b505763b0a3b4d0531dde0acc83e4309a1ca41441848f548eab424417f90508acf159c7a2475382823e420fcc1f90b291d3634b8dd12c360bca3a1c013001602b21ffc8f91cda0ffa39fc2e527011cce304982c8d974e0412843d98d963bb40a18ea282230f6437f837681e3044458240ed808e013c271400181da0004078471f8052021a38cc7191d2604ec7514719827e05147884711828a3d62384c30521d507ee031803d02d607ea15ec2bd1d860b0c82942bd857e0af47774705aaa6478413e46fd88ce112a365c14b027e3e72354c13702551a7e18686971be9191634b86448ca31944a4495348ca300cc8e94645861e50ea074c029016a5eccb3a80e88c83080c1314633805a55cc1ee410782e20c7408341fb83f602ac24185948b5b000c0434587816a04f42c345a1806a30ec21745998592558a2c3c46b09561934a9e457993ea297403f8b1c8adb02d409c80e68ad313e46e840398dfa00e2279cb2f165a0fa459544eb965e12a659683ed1679125eac68b3c88f3360c6c385211b25) (ReplayFast.packedGroup 6 0x3560d1820f0bbe072419782370ebe085406a819704524854433901c81ab08dc19783e5041e0efc03b81d90bbe182c03c821530da06641c191ff2c42531466a8d6b1a161c741a99141203a14c461b886510ce43243fe921506e20f2c11586312c560eec37a82db01a603520ccc32f046e085403b81d90c1201e40cc85310776301c19e834d1c7e57f42b290a6842b083c03b81d900f228b45268199070649e4b108a47042a292211bc32f07ca083c2ef80792e9a184c43392150ebe4bf42ef80792e9a184c433922f242a21943fe8077046e0eec107986d0bbe01e4ba6861310ce4854114886922a648bc30583f7084a4d7c6b28d6b18421674af7867b0f7e5332212d27d0ae633542a6918b070241421fbc5df0c26219c90a820f045221a48a9922f00f2108c1c181ad19ba334c60392590cf60204a0d423780f228b451a8a4d06a625720e4c1a3041e177c03c832f11d20f9421281c9235e49e40cb82370451072610785df00f207241c18597035a0fda212c5df00f25d343098867242a1094b8391ae884b083c2ef807908460fdc0cc838287ef337c4d38cb887cb0ecc03b42378f5a48549228867046e4bcc4a8436ba21e0caa0e4c5df045207241c1432f877201da11bca4f262e28d20d1c2370ebe068a177c60d0a5619ec37c41a380ee01e40d189bb12ee4c441dc8968834701dc0ec825324a20efc30485df00f20eec1dc83b305de0cbc1b585c10b9a174410b8e39258206ac0d183e526220d4c6118595238a3b3c825903105763b021f2c077076625ba1b5c25330ed0cbe65c8cdf262e1c4c1fb8723116a54449378cd3065e335c0929884865f575428c8493286a335493c8cd885df01e447f8978846f01e46478079128e1c7403b81d90c161d9c1d984ad00f20ee462b823705de0f9c3ad896f2562200c3fe926f113a177c38e87410d3a01e430695f1290632142a08c8685df10cc64541ef8dbe42f20e8c6092b122f24b2241a38faa012c9f940bd8022548a03bc07903de161491c80770b3e074203bc60b00ee098c91d80bc833306b454c407785de07bc03b81990152177c03c85850b3e068c91c832f10ca219c434883f242a48bc949945919f6086c3af92811a261b1c32a887d25f2343c2d987410aaa1a8c68585f324f24b3468495e11a190bbe17792d5024a044c91d815b02aa04840b1810d0c16086c03b819901524f2c363840503ca5bfc0f786090ebe23948c0836906d626441f28425131e45b2212d23910ce45640d181130d8e01e40e184251346073432a83571ad610ac28c84df1bee3724894442580f235cc32a8d6e87cb01e45718ae90a3258c44328867107e30242788ae508a245b2177c199080a01dc05481e503de177c03c875f05de068c91c832f10ce34ec90a922f25f221f4112871b0e82081c0698c370d3a15ea177c1990ebe10140f281ef00ee182403c8ae915a21c7411b8ae505de049412887f30b825322177c60903ca066403c81ef0ebe2ba438e823715ca45b4107807701524f2c20285df15c6146410a8ae12c6249e44339199242a15f412842158bce15d431441d190d24a4c0e841ef80ee0e520ccc1990b0a48e443492930b3e01dc03c8c5703a3516463241a18bee2aec2c592cc83331614474923910ca20fc03c80bd25aa48ec0868163024a1b6c48586010a32527425384ef1d0235b424895dc817b01dc2c2807918ae0cbc63a407780ee02f42c2925500f21fd410a40bd833201dc05e97ff05ca00641b287310436100c1df807907ca161491c886b1112182430581a104c61e7c94092af00ce277427e86c7039616342f0945503de17cc0e8857325ae26a44bf8ac3137107462129381088a508a0d0c077033202f40e880790b0a25bc17783b7191e0efc03c83e500324a0436384a52472219c91788371262068460e85250d460e1c2b9842b2d4d12960e9923910d6222443492930b3e01e4977819703e649f46438ac305862e9a177c0770b0a02f403c81d1042b25bca218c8a83df182c2fc84a3039902f603b860b017a098c2c281ef247221a494980790fda618cabc41efa47625ba05ec0770b0a01e405e8947075a48e443292450b3e01e4632856f1922323c95a87130e2e3aa41f393bd19121b1c09289c2817b0eb42c2923910d24a4c433915910ca167c2fd896f03a6491403c8c91191e322c38b87131d5207bc9de8c89190a1b1c05e41a18aaa086c3048aad24fa085417792d708c61cca03bc19900ee0eb42c281a108c90d468c584e4834301e41a891af0ebe065c0d08079248e31921a8c4a50ebe01e41a894431a29129603c8c8b0e4648e44339159242a083c2ef85fb00f21544c0c83571066034c21584a5300a321a1a8c0791a1e491c6bc407788ca16141d68189041e48e4433922f10ca1ff40cc82f50bbe1c74b74874101a61a7403b835107960b6c1c2832880ef01e44c9859f1332065c93e9367076e01da2bdc24b04a21d7408e81610af50bbe2aa85f311ee0f2438741a1a5de34520ccc3b70b0a48e44349293034206643fa807905de074c95b8c8a85df01e40d0819924aa31920d0c585033201e461b8079130e31d20ccc079191e0d1c0cc81a10c161d9c2018405247221a49498079186e219c83a859f10aa25c40e992ef03e6065c039927d0ae630748c182bc834301e46478347033201e461b860b0ece)) (q (ReplayFast.packedGroup 6 0x15ba0f0c1e5269503660f08e710add01760e787170b364ec420e80d900ba1e940f940fd81fa15ba17bc2fb05f20bdc86a8f5110b241320f9c2b703e52396bfc862a91c338ec71f82f71c4523562f88748907b379cafe883d05f23eec2b0908e919b03ec88448c9abfa20f41838fc921be158487948b5a1ca414418290a684ff566c13f48b3a01e3f5c1828ff685cf1cb4a83401180220b9a140c01105010fde00883f68457004411548ad8022468a44ec01129bd088600882208b0300442c04877802221da3bdc0110ef51cfe008873e83bb00440ee473380221cca365c0110d9507b600881ec8e1f00443874239802208e2087c011021d06ae00881aa837300440dc4897802244a243ec011302d21560088f7690a300444e5483380225122413c0112fb5200e008938083af00440eb47fd80225fd23fac0112c011fce00891548f7f00449df47b9802246fa3cfc01122b91e7600894228eef00443dc471b80224582384c011112d1bfe00891628df3004489c46f5802244ca323c0110c8d1a5677686e51ddd19be31a96e48cab414c38490a88c1f004448f460b837e070c026952881bb0de406e45fba2fe0a8213bcbd100f22c32133c27700f2099a012c0110b22163403391bf22ea00922fcd72d1ac6145c6b843cd8c4e0f322f3ca550bce146428e8a528bcf295452885311b2517861378273080a07941d345b787620d322d8c94700f223ba25cc27104da12e4a40856e86470c8c81d856e8b4f325c2b7457d8c5a53522bdc5bf296d15d60088271104d159623081232bfd0e561ca8b28852b0a54149804706a5146eb2486ff0e9107560ea83ef0b2e159220ac7172b6d0f1e2358efa86a723cc193c3270add0ca618b935a836306c48078fef0a363fda150c32929e215ba109cb9719060fcc63a41a787d20d4c20a880d102a1ff493783c70c21017638b859b0aa210742c4914325224e4402e866f033a069c109965d054115be5928079186d159645692f0878f16a42d383c688670cb4219844483330664286c4fd0a2214064288b7889fb35a403c8b70833314640cc852509f701e45b644f18a32149464c44ef887e198a272c5f52cb50b9e13882e6895b0f841cd8e1c894f1b943709065210e0acc78244a58efe01dc594429182f60a443f644a191662fe223ec0770efd11960f790b9217e1b8486041ef83de1bac37290c483df07bc85d4445a1121ba4377911488671b9c3789112884b0a8c77644238b3e1674532441f843e0b9470e44138b3a18a21abd159242a6064b8f835687f7301419541138826044c29d850087bf169c34a4325864a0bca10ad077042a0f6a140d161237e00941ef836d05010fde2e587b90ce21cca1f2c5d10b82137418f84da8797140c282845f23f50e661c5927a87231324770438396ea1a8c5c1432f854e0a9431c801506e50b6e94a88d4846f07541fd9299254d007e00f80130016006c11042298dd61bbc8544221ade6589a10ac4db268213720e4c5250d4658c44339215280a065c47a8572836b0c1c85341ada33a26620d1c68b0da904b6bc69238822b20243ae40d58a1a046a03bc1c901aa04dc03b81d90c12182c08a80230ebe1e7c940916d021a1b1c228919909fe49e403c8531203a219441f84f11ae616c46b34115804601dc1dc875f0429008e01185b681ab008c06a807700f20454232821b025a54a48d782210ebe01340da89bb0456293a096c60b00ee035408a846503b218242ef807911d25fdc3cf928122da043436384ff08a223345244115804601e408a875f1921045603b80d500f2119447497f71442293420f83b91459008e011812d07322d4c08a802300f249e4643412d804601dc08a81c90e9601e447485f5280e088409681b5235d04b64a3821b046d008e03c8c8b00f20b6c011832f18ae06b4c3e402392c60b6c08a81c9094607341cc812d229a165c2988022825b01e464484a3039a0b6c09b81c90e96177c0d18c650e2604b20d1c07925aa04344d741158e96072408a81a304520e0c03c89750bbe184c4338079190e2cfc47443838aaa1d2c24c95dd11d108a6114811500f2321403b80791916321c23e93f917f206b41da8c56845301e408a81a3039201dc1cc85f70e56086c11485df0846076401188e125aa4eb436383e728e61c4c63240238bbe1844438879d021a325c03c8023186d08a630597928347072408a813700f2068c1cc872b0bbe184c432883f04361d2c304860b0a9608a46f08491070626b44d0890b2bc10e0e0e4821b07321cac3048de10bbe184c43381130e9601dc0ec80790db613ec8119529235e10ac0cb804d036a07f49dc8f03190e12742618025115601ac8b6422980ee0ecc03c8423039201dc0ec85df0452043463293ad0e260f9c1c1422980f226aa08ac1c900ee01e411481c90e9601dc2ef80792e5a0e444d689a111925494c07890b022a21921c8c2db073217d40e480770aaa54a48d78391009a06d4250895a87230b6c03b83910732044c0e4821b235e06d4115895a87331d2c47442db8e9601dc03c81c9045201e450e81c900ee603c08682da87075cb427d947285b701e44d74237943a08ae0ec82530eed04b62cb860b28ea1b3c28c810d28e60f9c09642298732287210ac0791916315c20f8c8e839301e406a8c7483475d2cba741998a4a14644d6939b1acd) (q (ReplayFast.packedGroup 6 0x3f416a817f0a821e8c19882af0c5627c44918dd10cca434c20d86ed2145106e77e91071f9a10c487d432784ba054413682852212139c05c83310c12048408e8163048218ac2ad85950ce2225c28c90ff064e42c2198c26d04ba01dc0a8828503c20ec4279821b13521b2c09280b906610c9e37786ed21f905460a881e18ebe008a0a8c0fd004609b40a8821b080626a40f0832709be14dc05c801906620d6414686ca864f0c54bff41e188061cc410d826d009e1f543658dfd2ffe04842ba415184ba01dc597825d00ee2cec12e807708362c6412e85dd04da01dc07e83270d2e0bcc10c800b003608ac0a885ab0d8e182419d82ef16621d34c3385bb2d5621c40f0881709e6106220dc25d00ee1b1c34e841b04a6272c2118b2316362c742ee871d136d108e5978b3b0bba0cec1778b3088371a7412e841b00ee2cb220dc07702a25d0459d415182a2108a1acd2d5275a44ec2c98373157602e212ec02304ba1d843bf425d80461d6c12e811d06b223dc0d5835f86be05540b0835286bf048413688cd221252bc027835302ca183a1acc02304da0d7c027804106b21dfc4e2831b12190d7e3ad910906b3095c3bf4331823a0484011875b0eae09b430497ff1246374433883310c56200c9854331824209b4006804f051a183c0b1924084bb008c3ad825d0efd068624c8537296a008c2fb8725034208644ef41ab8cbe19ba0a8d2791365037626f84dd0cbe126c35c40238f7e1d941368151001a012c0d584650f7e013c023835906be01e401185f915ce35f46b18d710d9e037460f882b06621c8206ec0790512037466d435f8f7e0544232804f2a52011c1ac88e308360d7c5af8b6316b62d5ca1a947508a62194086883f248a2404a678b4725aa13aa20dc7bf02a2013c02383592a52119402585a504da00340d589a5088a106c1ac88e30c2a29bc53486cf11ad185630a8871102e5b14390441b809e011c1ac88e3077627e420d48d78bee235a222c7bf02a2013ca9485f7134a011c1ac84650b4a238c22288d791ae1bda4d2c33506760a1425048d78d3a4fc22d2c8e3110620fc92285a516be2e045bc8b6b239a114cbe688d716aa043496a89a48b4b22349378883107e50d45be8b7716d21b3c30685a52bc11856471861511c62de45b58b21088a20aa471c8e316f2145c5b548e38a5614645b3446582a2013c0208541091d11165c086cf16f105463df84450a82238c0a884650a82054413689f7076e197c14b415192e2054414948e38a8207cc07e87b508391efe4718766888b11142fb87bf03e603f49f84615884618524ffc3b1081127e621197568f7f111413687bf13ef17dc3a493250af61ecc0ac816f01ea27d640182488f7f197c4a383b7052d0d7e5ae80231ae9089e113835f0811111613687a326de1d9c93e844500360864115838b0c1511163d187bf088921f6231916c8f7f49f42f986610f7e593400a8283077644fa3dfc97108cb0edc3d2444584da1e8c9b787670be61554330860910fa18ac4b88299042e0d0c3df89f48867119421986ed088927d69b787670b4e03f40f982f306a51efe31b849b0f7d27ce032916c8ff72d1c5b18a6316861fec5a849f181ea27be10c975493db011c020817e93d719dc32349e980f201dc6bd49e592e2136a4f1d0a31ea20be484649df8c125294136862b10aa013c26e49d987160e149b346bdadda1af217ac06b0c550bc617a82f08bf70bd42fd49d785ea37ea337c2f5238115be17a866e852b0bd414a441f883e15ba272c4e50add274617a948a802300442b749cb9dae15ba1fdc3fb0add08b617a822c85030a042b749c599ca15ba1f2c3e50add270ea43856e915b22b42b7436b86d615ba1c8c3910add007e00f856e844308842b7435186a215ba427c2f5109d26fe17a8c3893770bd48c7487790ee15ba420c2f51081041617a810493730bd4acf49af85ea56b239fc73f0add26b617a89d086970bd41a549ab85ea38a2276c2f509d9043e087856e93532ab42b74897912e15ba390c7210add268617a8b9283eb0bd40fa499985ea5c824cac2f51b8d264e17a8dea90370bd440d499185ea26fa4c7c2f529dd261e17a944a92ff27142b742ed85ea0bb21adc2f506b5064e17a819291bf0bd446f477185ea1dc2397c2f50e5d25ee17a92a8909b0bd4426497985ea5e124bbc2f527c525d617a971892e30bd494f496fb00a15ba4b4c2f512f5258e17a97a892bb0bd4bcc495baf8e15ba4a8c2f52431251e17a96288c430bd4310493185ea591a3fac7f50add247e17a94ea91ff0bd49d348f785ea45fa47ac2f5281d23ce17a95ea91df0bd48f548e985ea478a42bc2f523f91e9617a91828deb215c2b746c38dea15ba358c6b10add1abe357856e863f0c7c2b7431b863615ba142c2850add0a36146856e85370bd414d4313862615ba18cc3190add0c7618e856e862f0c5c2b740ff81fe15ba18ac3150add0c36186856e86230c442b7430f861e15ba174c2e90add03de07b856e85070a0c2b7429785ea0a5a149c2f505250d1e17a834686930bd41a442eb85ea0baa360c2f50d811af617a86c282130bd4084432b865615ba35bc6b70add1ad635a856e850f0a1c2b7428f851e15ba190c3210add1ae617a86bc86870d0c2b740f381e615ba07cc0f90add0b96172856e883b31042b741f38d72) (ReplayFast.packedGroup 6 0x1b9c8784a379eae383c85449cb93960be437390968203011c32f810085cf070c93c82e6946b1d1c4204a33a01e3fdc1838f2494633fa499c87a2945f1bac37890aa94570e047de49638e62258a514c041128d06be30281ae944f0bcc36e948c944b385c70a86df1c3127de75b8ed30dbe27dc7f049eb8b1615644f54a2382aa03cc07c86ca94433d8c7b086df1ec9287ea948a1d87621f522aec55d166d286e1dd825e8b530b5c1a443dfaed616a41ef4a19991a285e03b8b2e916f0d0c2504045831a0112042c99b0a4a09da014c0290109225629a869b8ec61b6a17ad3670d960bd439945e98e621d9a259c0cd22ed09ce808900d0dce3fda008cdc90021008607085e9112a1a6c21684b2801f0ee4139800f004222da50ad09905fa3d72509c32108220caa507c0032f9128367618ee506fa3bd2044c02d011254ea4f3c337066a287228dd1470a352486136827106451cd65ac851116b50d2e39a807906951a1628e852f1abd15e6342845513ce248403c80830af1282e39589628f2f204c3cb4a09857640b2500ca0120d20acc76d4a0185820ad476549f785820ad476a49c785763f4a3f5c7eb05820ad47684967877e49b2425d0eb1096437a4afd0a51dba42a4425906a884310844abc6970d160c8a1bdce4f1c460dec6f84445858a0d32031c16d308d00164b385551fd2162c00289710f4a0ed416a8a09091a382c29f8262800b259c2aa89f7090a271c16a87d512ae0ee40318e471cfa00143778dd3089e3a0a031c55512ce3fa416a804f090a28044af914d138e09b42e6855b0b1a282c22783152eaa18ac031808f088a096c86682509417282c37686f11cfd282e72286eb1c95271e2aa8fe90b92162c2dd89c706321382500c5550b16384470a86f10dd638144e38e1693ef259c2aa8fe90b1612342a0853f140227dc3ea4a0192ce15547f4858b091a14fc2a084c905a20eec5004a098b161504a4a4a0784b6525c12f42699b9609a471f4967940e2824050809112ce382a504c58b140e121c7058175279d281e2c5848a940b0cec5974a03963e2d72500c2631c2e38143768e1493f70b4c1a449f99c76372c17c8e3e93ef0ee41318e0a93e32b9403c8a6a93cb3eec17e8fb893bf149429889fa93973d5c3738f5a9103424444090a6920b241453749c5870e59224dbc38d1367036c1ca49b1928e27924d0c9a5232a268435f874523b926a637286f1215926963a384d90d81265e8a68951229125fe281850508be1b5a4b2cf8f1f1a1b947c5495da95e22743cf495191b225da406c6a7193909364a8880d0499160e89885831005256e3e180a69127224c78845e78bce384a080c87f02021364060911b121b1d144d042eb8cbe012c14b410b92a20f4c4a8895d02160baa480c92d168521de09b81009023134443f480d83ea002cbca474f8fe64c2c315472381861c62328c403286516d62ed94e28b5f49440ef883287e72dec8d78b7e839f073c1f984191892203440885b5248a4a4cc1a874e8b1316744d8456585fa1942256c72b095903c609b80f089df17e45974421aa1a0c8a1f6c6b309dd0e5e045856484d7520419041b98c0a06e20f8c1f112b508de35a88768327156c0c9405d8b36162411b842104d601720d4c3ed0e4606a41cb4589a52216bc2c4432b9e660caa471c40f266522fe71d8e3f05f6399a45bc1c107191a1609b845500f2259222ac68508a9068602f85748287068477688bf02863a822fcc079116e2cf20d0c1a10bf10c167788edd060a3b0a0a6cff7029a3c9246bc1f309bd23363dc83e2917f22fc6e08eec918f391c72485d4917f370445f484f8806213a45ec95109c1225e4bc817e90a301e48dc483d80be231a415ce731cea16523dfcc9118ca2e644438c8e815b119c05641fd83fa098a3a6d05f08e23b22390c5530eb91b3e157885d04020ef230ac3bb0385183e03c86328287050c09e8e90834305040d045f99e2a052c45e44f585b213d22d2d573222d0cbe1ce832e89eb217425044e38eea0ab225ec60509e9119626684bc888b162c2ac8677112d10c60ff825e88471dcc0af885c883714942948a4a86bf17e403c88e286b31d7c45d432780f22d3a144c3b10941097603c8a6e849b25c427141ed8b3e4a5a0f0cb4100f2331a0d0cdc11e2a04e47a441518cbe1ae2038c02304ba01dc0a8875b00e20684bff81ed03c206ac16883b109e60cc20d0c8ff123e0d6400c407180460544038891f070a0062038c0230eb605441368327049a07b4144835f0d1606ac0d086d90ce219cc4ec807086bf09b4011875b03da0a2488497ff02a2097403b83a909e653ec0b68331a1aa423417d90a283db0544011875b064e093412e826d068e0cc41af8353227626bc0f6857c86631e9403b865f035623ec14b85f729b2012c41e8b36849b09b40208803221221440b98167052e197c1a94071900601c43154151804603f40a8830d06360934146875b04da0c9c401835f132e4422193c11d13e10936011815106860c6c07e87d512fe137c0bc81650eb609320a8c0230eb60544142825d00ee09b41938b350a6e04944ea432782a20a0c13682852212094c193913b037e139c05c80fd058e0b540bf854124fa1e8c198801303c601c436584630b82174444b84e28663054414181e104da0a14884825309ce0c9c89d81bf24fa)))) (q (q (ReplayFast.packedGroup 6 0xac02990f106aa528c02d8353099601ec83f84f90946212c0a98ef0888b011c07f88ff06450d562cc826580b60d520fdc02b0c81016e0fd805321e209947d0805b1eb200ac7338e69028e439427c834d2f161114064884713ba00243bd44558076437a222c2d10541099602d8f59027207ee22a8ef080b71154778802b0112415402d907f21d609940cdc3dd30a61f12044c2d106920c6202dc05321e200acab28ef104ca016c222806f1f4204e47ac900f00a643c4ab28ef1005611140378fa100aa4154875864f069a0abc0cd826303d602242338471105215320cdc50b2c0901be339807b0ad20a8202dc05321e2559477886730056399c73490e5028e05047ac8fa1201e1db4462919f045e0794875847300b65844b4f405ba1ca00ac13187c10a625e4c03c8b6a80a701bc02982d10335014e82a912500a60abc02d8ef103f6066c19541fb9cce39a487582b503f5016e16090ea80a701bc02d826500a5016e33390ea80a743ac02d84790542032422a8ef1224a41540158e671cd2193c1ee87c50f9e21e442d867d08ce11c486f85a90a9a131c25d80530c1e175419295dd0bd1183e11e900e80a70324015863b2d82014c336907e8b531664892447988aa3bc4892805b20aa099439187cf10b643ac327866708f219f22ccc50b2c1511e6015847129ba437a22ac02b05ae0d3213dc04911e9016e02d806fa1561b9c875405b80de3e8482a8e671cd209ec7788455061e425430f87dd0ede016c872847903f707ec83f4479aaa60ad4875445584f63bc401585a884f701bc7d09055005609ec1a4887f055e128c22a897521d6437c327866708e221ecbcb44559f421b1c01590e52e8a05042748a4900f227f213dc30f212a187c3ee87c90e450996015984680df3e84037912481d700ac3f6406f865600ac03782af069901be03790df21d641547ac832b005603ac778813900aa11c4c2397c881d70cac01580eb059a0d320cdc02b069903ae82a90eb1eb200cc195802b20fe554c3e987c7308e4da2037d0eb065600ac0378ef1090a0b5c13d900e80df4154195802b058201bc3c0878310f21f1caa983dd20fe0b2c1a4406f80563d6409c88c320aa0b0402a864f006602d4195808712da119c0f580eb1f92066c83f82cb069201ba0cdc033016a0994aa988210fa6066c3b540eba0aa0b047ac896d03d604e402a80330056230c32780b504ca0134075907f2aa620843e983790fae1daa075d05505823d6409c832b00560b2c508406f8c1e115202dc6e521d500ae3fc90eb0ffe3e8423c8ef100aa04dc02d900f02f243942cc8f5908e65ecc3c08793016a046c23c8ef10ffe3e842cc8f590ff243ac02d900f02f2439423997b30f12216c01590550c9e0a8427384e921e23744332867c80db11b425597bf2f6500ae23c8ef10b323d6409b806d20fe00ac33090df1c0643aa036c7f900b60b14250402b80b620c40158fc90096016c018c2d1052d00ae02d802b006205dcab294828063016c01582c521d616647ac80310ff21ffc7d080b5026e39a4778900f02f20d1c87286e508e643c4bd995610f0601b4037878d103a03ac7f984a3131e437a015c05b00561fc2418c343106100ae83f84791de204dc01590ea88f311e402d483189421fe602d87f908f23bc23fcd0eb055e0aec83f8e691cce3f2a3f8c7f921c91e561c2832e8b331fc402dca391062016c83f90ab0ffe3e8409b90eb201e166477880550586298c7ac817f06a64d4c29d85372316437c238871f190a0cd43ca4831a1564154191832b10ae43ac15f900f0ffe3e8409b816702de3bc4872805511491f5e0c381be8f2b1e0c3c3878d0fce25542b6405ba01e43ac02d8ef1215605d4517405ba1561ffc7d082dd0fae1e543c382b900b604dc039900f14c63d640bf832b016a5ecc701896d022e119c86f81eb0462462c2a1883094c705bc517c6f121c91ffe51787fe94c3032409a80672d3d1ffe3ff835586aa439251dc07916c928be0b1900e931f45b47f4472387ba43aa23cc173201d0d5651790ea85ef28ec879429b8b1e181472f848d08f10a4ead988e1131d08b62fa8de12b0e08b4ad941b185ee42320aac04705260b444b890dd10b243ac0238293055e42a414d90e30e4606c40aa81671f3e1da4777802f06aa54cc497472390b243ac85482fb1026424a14dc85921d642a417d9093102605bc80641b1808e0a6c3178723036129761db83488dff1bfc1ed821b081d25464a8988b0db5296e0ff826294b3035c4dd4a57a35a5c6a502ca051631295640195da911f0b5444740e7806a217c8c280e68b4b00cc2d24a5384be008c1314a518f3a4d4a526d083095e421a4cbc6390c621ddc20e48a5805a22924bfd0a7207242b231ac6350c861aec49045478d221ae2276c4ed12fe151429e854692ff13b413585ed2dda1b144bf81610d8219bcbf48763149d25fe36285ed2dda180c3b091ef20ce0134526826b02c2293c4cb844b09821ab44bf4a4f8db6084424bc90b00f2125a526c4d71355292e2a28543089513b630184ed308e09aa146c37706e60b94146862a948b10940b98fdc878f0f1c77c90f708e243f21e3c3c71dee11cc87c43c788da0f1a521c3630c55290616a89b8947f0ad48384a3d8dbe42b251dd0af060e3d724d7c62f135d08a611490e30dda429a51cd0ab21d6) (q (ReplayFast.packedGroup 6 0x9aa25ec33106a6108e07c816f221106c609281e50bc21014128824f0ba2086417981b102de14dc20bc35304d60c8632f86ba8363049489d89d5296a27b470087f504d5060e2d4812503c60d6439c850b030607942f08405231a09444ea86d1043227b4179842104d603ec36080f883070d640f1850b0b52049439c807909e606c40c18e37051a0a5c50285b1084e16ba146c1251c6e077c4038635082d06c61ac876303c616a403c82530362201c4c48b2d165655143bf41b18b52078c03c84f306b2142c39c828d052e06c450242978eb6428a0d8c3b70b620a5c3ad81b121450a5e3688125052e03e43ad89d4852f0c841a9828700e21aea146c5a9024a078c13885ab0dba140c00585930b1612f20f1c5a90ec60d6403c841508065ffcb7997f7281a0a3489d93ad0396164c0f1850b06be4d844ea8abb11ee03e44c4842302fe20cc14b442380f20d0c14bc4a1263e4a4c43497591671078e201828d286616dca0680192ffe16a41ac8079082a108c9a981e31bba05e4af4857d12d60edc87184a10d3e1faa0f1c403281a5ffc9a9873103c61ce4201940d2ffe1a5c00c95e91ba215f438c885712d626fc00583b7052e0caa211c403275a164ca19940d2fee5ffc10d87310ec61ce455d94d30846078c360819283c74eb40f1943322765bcc10d81370462288c11080270a26281404b828505b1144e7c88f4520d602d428944238e7205e4b289361005623dc13383431656297c2ee8598851b16dc201940d0b521d8c092919906be100ca0697ff024a0064af4822f024225a4b7987310c0e183ca579241051a0edc250867f02ba108a307c24102c639742ca45b788065034bff85a90ec6181c0f2923b25aa04940b18dd106be39746e4406fa50a01ba2d4c7d10ec601e459c84152a3e21c440b89028b33447425044bd8c0e1d6cb4f84bd13a915e695f937689531a8c01541ed87d607b220ac8b119090fe69ed83f9082908960d287ad044900860d2802088db429c76e846d2149129e4f48b60891301ec83582bf206511f612f814c88f33f5c7d98381202511565ac807709f90846a8282110dca20d221fc24b23265d121fbd71d0a4a14ac51d43ed84c23fb21aac25f1fd90bfe8548a3d1e990bc6522877285c3374415042b18dc61b7c8544293860e00aa0f3c15112461a343478de513f217520dac02b036a3d520c9c6a5005502ee4d782f080c73d5c18390a8801f078403186b301761d14007819303cd003e05d800f04d607841db834683cf07841db81e70175003e0f0806309ae54a4007806309a21d940f080bb05260ee41588a5d04c637fa158c85510360d7c700816d20150a4e26b84d10772123c24383b7007a296407a91d48327561c2ad8193134107ee12f87528327561c0c681930719018e19182a10176018c0fd424b89325d920f3c34704d507863b281e10176079c135824b04cb54140bc87528497079c05d88350dca02ec108875f0a160a842d88745107609ac0f0824b04ca1be433882930db60d1c4a89547093252d455d83b1043a5712149c3bb068d099605d82110ebe36b2125c0bb054220ec1ca875f1b5a16c42fb86f90ce2092c72980db0b2a61840c5897c849716c41ba8371003600340c883b30e66555c2ca41e783ce02ec0f0832302e21d5408782fe83cf07841ca85b101761acc3a284d109ae092cad988e11c0226840f38855103652e41af424b898a13443a286b303c20e542d880bb02d205b41258605296a540c42a858b03ce2682125c4d104960d7c805424b89ae134424741e1872a02ec2fb824b0e8a078413289e7207e28ac7164265852609aa125c1e10645084e13584d1064507eec2580ba83cf064c0c680da83c3611c05dc75f017607cc19182a1038f03f41a640bb883a1c9c0f981c70b4e02ec15080fd03ce07ec12d81e1200d07ee0f982a101fa02ec2d381c701fe03dc0f99325083a1c9c0f385b11006092c131861b0426520a0f3c3b5072a036c1d7837083c312a4ab641c7838e07cc19182a101fa0edc1a641c78b4e02ec0f982a1038e03f43b2875f04c2079c4968a2d03c22eac66f903519b5071e2d380bb03e60a8407e8765094a07ec13185b10766071c06d41fb8eca12940f3c5b129620e6c0e3c99706e1070676984a7084904ae3b086da821f1bac01540bb83e60a8405d810f0b6222b407f81c70839043e3b283b903e6107439381e701760a8407f80fd04c60704132843f086a043c9e683b70255043e304801703c621f408741e7817607cc15080ff01fa1d9413085b1115a10742d389970b8a173c39281c707720704132843f021e132c231916d03ce55d428181fa838f17140e391d707da076c43e877684cb03fcc5d81c081771d9405d421391b20fda0fdc40b11a21b6c24440bb8ebe02ea095c5791d6102ee0c68739094607cc15080fd01ee00540c78e1d0176296c0c7818d1c3a07cc15080fd064652bc2db840881770984095840d0fde084c7f88fd920323dcc34180bb05c104160b58104827f11f427940eba0d61f7c76e407ba9fa42a4158905280b7100c3654053a5020bca015c0eb00b642ac0158fa1027e3bc4807835503f500ae02990f104ca0d5402d802b09f2528c2a584a308ce01ec82a8323065601bc4f088ff099619fc22a407b84ca016c855805321e201ec4f088ff1de20c4c388407b84ca) (ReplayFast.packedGroup 6 0x32e03180b10056052449e8765069502f6031848f029202c401586a70a8216da031c0b100560c1c195835302921e9402789710cc20abc05e84670196292c2a0847f00c6203435382b10dda23fc7a28f91052203a41da8077140d032e0588353005605240bf88ff0dc102f6058832b12e2561c1348353005605248c587a30be65b3c05e854326de05fc53086e0817b02c4195918b0f4617cc4b892e71466294c073825e81630fb413580b1052a56d414a841507da28dc24480bd08e2032a14ac2f907da02c40a485410d82379c39c826b0cbe25dc2338a37026e272c7a28edd1f2242b402a86670c960a543d282eb06f242941fa8fbc8c97192c157871f30a21e2217cc3ed016205240b18fec83bb47d409a40cb9d260be476c40bd9ea60be484740b1829205fc1f6826b0cbe27e46f284b90826013c4b881dd23163fa48ed80b10d7a1f948d780bd1222032c11647e583ba1b0235ec5bf0d1a1ddc35e41dd88260fb4135865f13f2379426981dd0d07174c48641dd88260fb413584bd03ba05240c2817f047a09ac20989710f4a0ea401b840713c5077620983ed04d6134c4b8804f146e22040a489f909720774378897f070a43341ed43ed8292225c0a483ed099a13242a084150d06248c3efc76b10821f467318e5b08e236fa3b5cdbd1cb211c47304683829205541f688430d061d9c34884cd2b46042a341c4cd0da10fb6360950b068b1d1c36841558a861d9436041498fda05241a2876b02aa1a0c2b387d112f237947f687df0e8a0fb423247df8fda05543b581490fa2159c4bc826b0cbe3fb425c81ab0ece26fc2a983c50eb91f46285861b2c0e05160a28f248ed71fb41a2856702920d4c0648a330c3616643b383c50fda159c1a988ff0192258c3ae45998bee282c3a44345868a1fb4b2185b6868b1fb42b385990fda055434183450d811a0e71f81451b950d163f681490cbe055428585672a16379435f8747232a1a0c7a283452c0e0fb611e83ec8d071fb40a28f25047a186c1f64155866e3b72081c171308d02260818155011119a63ab8766820705543b584f5008e0c4c18f802b0fbe42a4835908b0cd21a0c4308f91017e24643e881028fbf05543b584f5063e00ac376900d0c3612841dd82628fa70cfc8d0476b8fda0cdc3b547d18946257a3b5c87f0946132c4af415582e205640b7876b05b21f443e983b702a91f76392874882ab011c4a381550faf1bb401547d382e205bc7fb47d186260c7c01587d1215241ac84596e71f211f46376900c85630ac485686ed21d91f3e758900d08e24022244cedd091242a2183cedd060e3a4a3e3c263146505260a487c7214e051c7a247c7829605147aa41499dba3bb40a48e928217042c46f47c18eba1d9a3ccc32b22e609aa3bdc0570dc719a415a94b28dc31b8c37786e121591b8e37190a68ed71dac250877b02ce1e64015816f04511b8e37190e68f3323ec15e477b89421dac7fb877b11f61d4a3bdc76b1fee00ac3bd8eb102d61bbc805477b8ed63fdc250876d858640323b5c16d02d23ac4250876b005605c480586eb20191dae47d8fd705824032244c471214901ee03d848920f91d56ad988e10e8a446a3a9cfd7057e4032393d00b201211ac8064723a14e42a423590a48e233bcc870847121d91c360ef88e48d8b1b1451846f98b960c92368c26b2b46210c42046b3891a105234fc32b2c6e09aa049c09308291a5e18d84de8cfb156c399466d88b21052174c8f3144e0ba4bd54665a67e105220dc41b1ad214c4523413b827609f432d87c70b4a1f94428463b97a601e4587460f808226346d7862d2b0e0a622f0ca6700f22b822dbc8eb190d16be19181690541008629180208b570b6425045a986ca23322ccc97904d5145675b82c1138d144e49084d7097112f64b884532b0e46b223ac26f2c8a1fcc8f644538aaa00143d1442381421052209c7690817123c20a433191a2102c1984397814a10521acc515310d0a5e99c8414851b1264115d4090829060e50c807903062cea0f1c1c301b507463d7879880e301c450c41b181021282073c0e70ec61dfa0bdc93518e9039e50b80718ec6039c1af81e30b520d6403c8415165a1dfc59a81b10e3a16742ee94d108a625cc07e886510ce20fc91787410d3a05ec1968a050dc60cac1dd937100e24a740c1417b80f22cb43b1877f0bba1c742ce94d110ce48bc3a0869d036203f40bd86c700e20bbc45b842082f701e459687630efe177438e859d29a2219c91787410d3a21a48a981b102f61b7c23a842b31761ecc59b93cb257a060c1dc890082f71674a68886b1112177417795c1116e42b2073c1e30b521d8c1ac841501ce05ec40381b180f22cb43bf8413166505ee3b1832d0d8e1dfc2ee852b05de1834250886b0e1a0d0a073c5a9024a078c3b183590e72039c403918d0c6a06c40c1812503b20eec1298827040a07440ef925102f623a41cb87f4830701e40c141b18e7201e4146825303072cb4595886f0efd039e0c181e30b520d6439c80790da206c427980e70eb64342073c1e300f20d6439c85a903061b440d884f30a6e18d421186dd123e002c00d821904560a5c50283b7125a0dbc0df80db0016030c1a880b306b21ce43b185a9026e01e4491802b04ce1d6c8678f51249e039a211c53700f213cc368875b0c6a12f436083210846))) (q (ReplayFast.packedGroup 6 0x22d4191810501790ac619a85f72a12429c0b7819e84ff4fe40cb827e852b17c42fb8335052a203414dc29b0e8e3d340bc8f6285371d1c79542959e4a01e414a85f716650a062f885f5046a065c14085f5166d0a0603c8d7500ee552449242358be217d41408235053601e403b8d74853717d42fb8281193617c45bd8b5d052b175c14a42358bea17dc1408c9b0be2175c11a8b7b16ba0a56309886b11120cd4b0186c70e8e28840bc82fe846b17d449285f7193617c42eb8079041235d411a8612850309fc0bc8f5484ff17d42fb874706563fa4464427b881e0d74206418983122cea13ac5390829096612c87ec820f01e40838b0b13922672139cf4b217e12bc85a42659e6e3c2c16e8f30845b0b5447d421184d606661c283e282ab191c38d85a882275bcc1404107961201e45db41038656040c07e816b0646030c40c900b06460cac061810301fa20640838fff0de24092083c6eb0dde3ff2081c32b0646041c18280c3020626ea083c073005d040e0b388b2818b13a40364047856200aa018cff70eda3ac2017c047005e00c4081841280db180459a402f8062104c036802f0226041c062822d1f0204e43f68265008d044e08380c5045a00bc0368f8102721fb47118e250332044c0aa8211146a1b02134ce0b108101b60239847033201b434880310226055410886c10e8e275c13484150916162c2c782ec84d300c43ef42118d2200c42668541082a1f443b5884102161d9a036c0470422041c062822d005e224c09c87ed05fa00c4847865b1236011c036950504cb05e45b7422d8332011ca9b8107005e611c0b08b6e820f011c08381fb826e611a083c0470fda041c08941998062104c017804700c7018cc23410782f23c92017c031045a104c2858047065a09d40fd869d03320c2c3f18885018a041c79e805700623d4c017813702ca3c447ab84710576021c3c088792aa61bda0ccc0c5020e066401880470826611c09b81651f363e7c7018f86833303140838031008e04e43f6841302f206647f28139136a40320ccc0470fda00c40cc841283f703140838031008e00ac20981fb0332611a0fdc1fb1ea641ec86e9847026e26d20fdd847026e05940fd83d1104a1e241328f9f1f0e0aec3de426587a220943c497b304230abc1a341fb9eae611479e419982f21f3a089c0310825041e02382c5068d03160239847008e00c420981791d6102fe77682691f3900c6018822c8163030c0584031808e02fc0b681710062520c322819e817f00c4023827300c600ac18486eb1ced018e0bc80e48063041c05f8031009a46ba018c22d0cba00c435f80bf0aaa041c3a38063042209cc0629195008e25dc4988991284249ec0c6811304f607ec305819904c907ee2aa857103f608648ea873284f719743bb84ec84e7011c16887a48063041c10880bf0cba011c2208031001d041e10880bf00c61974360866f099210d420a827b04e6011c13d82d1020d09ee34a8ef284e710543d28107820e5412108c0bf0cba011cae38435098213242a387472a6e155442086030c0e21041e5835f1cbd02fe031865d017e1e8c2268447001613240fa84152a0a21d4083c473106902fe031865d008e02fc264971b2c3a3fa40138107308e011c0bc8fd6820f011cae38875106a119c32782c1020e3c74116813702ca224c02a8a15070209fa083c83510ea119c02389e505fa426417e82c12fca1f343c397b31f120594c2340c59b9a38f417e8e24817f011c05f8211068e09cc03180470cba134c0e884bd04f605f48a684c1018a041c3038a4e818b074434885470e32188406292ff2bba180c50d427389a619740e880630fda1eecab880c52359084613985c70b9a197405f84d303a2084435682ed001d0846031865d04e6151c108427baa6e003c108c66f042109ce32e80bf087200c40234269828204e47aa422db08e011a0e8c5cb0b8a1a0a083c4bd107646b2062c58b091902fe031865d008e25dc36086bf2b8e3fa4347950528121d940e640638cba135c22780470d82264449887470eee041c4d586030535011e03180bf008e012426b865d089e264c08483290182031436089910eee08b20a4c48b0829011e0a48063008e05bc2094047817e018c0e888592b0e197c02389a51c1626842e9899909a2104a0e8c0630292104c0b781d11bfd08a6252837501b507460318413029205bc42b8272839b13c42864149882602fc4088062817f02fc03181cd008e052447a40bf84f60a5403181cd045209a42448415017e052401582eb099e14cc29f89870f2e030488d81d10eb25f4c8b282b085d7052443f8062852b02fc0a48063099621fa13dc14913cd09a60e6814900c6204c45f422982921fb419b8e40839b05243f683370646018c42b90ad00561b7c32a40bf82921fb403183d9017e21fc47a84452e661cba0a5c5c32b0e26c205fc06302921fb41ec80bf082a052c4c388b4829705240e687ed00c60f6405f814b130e0c120e6c7ed07b2018c13d846c829302f4074c2290055039e3bb80e8819700ac85388b505f6542484840bd80560ac4031816f10ae067a058c96314161d9a031c0cb0162018c01586a501ce1ecc07498bb017a26146bd40bd816200ac35280bd0d4e032c20a80630b3a22ec5b084a712a60734a0b8197119103a62fb874881cf02c401586a70b6d) (q (ReplayFast.packedGroup 6 0x4d2a07ac0230eee03d2080c467004616442c785c50c0a51f4ab7848d0e9215247198dc310560c7c09b89b51b9d035e7f4804f0cc23b341cc8a1f235e1d7c0119147062a035c30485c711c5035e02786611d9a3fa48a38399235e02848c5806301ae11fc058916c81eb1b0c3a440d7804609b48ed823707125322057c143014b05fc3f640a19fd215c402786611d9a0eec25840638086018c05086611fd2462c7668571014a12c2050c063014202bc4a740a180c6010c01180d701420dac05080a50699035e0319397015f17d471540638086008c03180f5015e04048d384490c62070c08181e9020a035a0f4c1c30b5e1bd44d941038206068440c81730655040ea5082a10206098c0d0c4790729040e99286030be223548a386f88203018c07a81010b5e17d40578749228e17140d04101820202bc9a6872d235d040601180f50086018c0818100834317d42aa932524f61f8419241038bea02bc07a80630086008c051834308960d44318914702ce0e5473789c508f102be07a80630086008cac381a108964e5c27293250aaa17d439580af03d20d0c08141e9b03621cc19282a0815f010c225862f0e8602bc17985ae834303d40318043004612040d085bb020a561c01183ad0ebe256c08195870b2a1f0c4ad89290b5e057439f947f03fa07a20d0c4812b0e03d40318043004606848d3862f0e92451c2e58725075a0edc2ca87c312b616bc08182f302e6057400d873f03d107f60c8838c834303d4968872b0e4a173c44c93550aaa1204242958700c6010c011810503fa16bc13881a10eee140c36d83ad10c619da0fec04312b50416051810185ae0daa07ac0630086008c35a894f30923b342aa8485090203d4ac38101076e256a080c3ad014612843b2810104de23f4214852505e104063af808f235e0e1c44c95870aaa008c3fa891122da107c3a2947f09660474135892908121e7a07ad8490902121402180230d6a3b344a785b10aaa49ec07a81010b0204143a28ded27ce073439994bb0862384a080c5b1020203d693d83bd014603d41e0916c820b008c35786030e8a2732080c0f522da37b43f940f58c06170c2e285c70c0a56fc2f340b1878249ea031c0430cc23b347f48399111d008e07a81fd020a1d9403180f50ebe07f401780230e92451c058810107660cc40ec86410ee104063b2806301ea1d24058802304c6067a07ac02f01ea197c52040f583fa0d149a0802f007a008c3f681fd00c603d405e800f09a2135c262814b020200162c58005121e140c20a826906661a1472e42698b9a172c7218e4508d6231a126ceaf13b6051c791422d8b92114c26d40f5804621fa072c04f0f72295a011c0f501ca008a0fac48f08da1052084cf53209e0c0c852402383fa008c03186d10211008e084865f00460a54017402381ea07d43b281090cbe07f425c80f500c608b46f289f9049a00bc02089b9011a008c1aa8235232a1afa11ac23b0469008e0fe876500460d52126c4150212197c4d682930f461da2116c1092a161d9407a81090046097c031889f076a0932084c1fd02120416082835283eb05d4017410981ca03d6084819f021209a407a81fd2a1222ca07ac1f5021209a407a859883eb067c084c269021203d40fa810904d200bc116800e821309a4017803d02120ca411681fd00c61d52134c1fd146609fc0fe8063050209a47f64295814626e2149c09f13710a06ac38a29005d09fe0fe814c84ef1324b8d40718996469a011c071004508d611e823f0e1108ce2c6875083fb00bc0dac2d7068d055e27d8d66820b018c4eb874881c71ed43a440cb8a2e01b205ec26d04e2003a031c5bd0bee17c4031850b01c6032c0e680bd273e11640ae848c81971d1c2fa85f701963fa4031810502ae10540da846b1ea60a4c85241b5a1520a4c7ab41578bee018c3a3802f01c616f42f881051466056c9cf81cc820b1d1c2fb80cb005e038ca848167033d038e3a385f50bee032c03185f10fda038c20a887f0a163fa408287c7091e02941dc8994820b0d24169848e81c714b429184fc81971d1c03185f10bee032c3f6841b0a5201e44ef84fc8197038c03185f10bee16f4065832b01cb059c01740e381c61d1c45940e38e8e018c2f885f70b7a611c065c50b039a02f4a04939f2c36055c2fd40bd882a0fdc29084fc80c702f406980cb0e8e038c031832a81c7032c071802f02ee27ea071c5f50bee3fa405e8747019617c401780e302ea034c51940e381a61a8407188c903fa28ca065c747017a034c0da8309005e0b4c1a340bd8bee02f443f8747005e05a40b580ca817b0414c238105065a02f42f885f50bee175c2de80e516ba2d645af94350d4e219c4358837111212dc25a86f709261054363940b16b50396082832d053617c42fa85f7101a1a9c64d85f50bee175c2cb82770e8e065c11a82331fd20392082c1050e8e17d42fb81b5017a17c42eb829505022d745ac8b5f04fe50d420a88670a7620dc9658b5a85031d1c08282b1050228ca158c7470bee17d42f880bd06563fa47a982f70bae157c2b08c8d04ef01dca1a94151116219c13b85b3106e41ba14ac80d0d4e115413b8b5919360824ae541058be217dc3a381b50f8e15347a2897b014a00ba05ec5f7017a1fb443f83331e8a611c05ec295017a05b40b8900a817b0a543a385f70562) (ReplayFast.packedGroup 6 0x10ec06f855100f20a3c0bd9669041e0a6c9e38aa6853701dc2f781030bd61eb43db88a90e821a7499584db00da12442fe877881bf01e401780df00e60f2438b8aeb12760a6a1e4c07919da0694553428f843601dc08183e90bde0a3c35886b7079216c4323428f8af6136ca32849b051e1ff2278c2ff20cd13b61da8584824f01dc3b283ad076a01dc2f7845b1b6614d40c4807700f22a9c632806d0ec601e40938c9089d31d9403b44bd8eca06221dac3b500ee0954222c4a1069a0ae2137c0910c55076e0408d00839307cc99241ad8b7a173c3a4412d83b6111203bc079191a28645cc81c9190e01dc645812d02f64c5464881ad0ebe06220d6c12d02f606b42ce826e80ef01e450c8c8d2246219403b8aa7173212f464893b10766319225ec59700f21d7c64795df09c9072603b8079154e32340e4850b0a4e147c2878415086a01b2104c3bb0941072603c8c8d0bbe184c03c8c8d14322e644339215280a065c03b8aa70412322c0e484bc8413219c90a8209260e13961dc8394896f18b44e040778efe01e403b8b992472219c90a859f2e4e322c03c80771732505c0cb84b7097b46bc0c444b7825a05ec03c8629035a321a13fc52f201507fe0ff82628203142c297827f0a3a01b206bc10101ad12d616d86b289630efc4e144af8cbe0f6418a44a78cbe1324050952a894b132437e41459fee0514758448f8b260c2a246c479031e39ba245c0a30309121e18184a0890b36cc3b344838646135c135448185c21f0c359447f876e0e5223dc2b90941093612681848747030caac43878f8602b2164c18f04020e1c6ea42b99fee1d4c018c03105720abcac183a31c160b2215ccff71fca0ae480644738fde11b61ed817a88cf383470588a088bb0c2c03186b288b7040c30e44598c0e1d3a127c08311b614ac33d886922a64a4c23d931e83cb0794202983309f2093a184c499084506f62f6807f05fe49c2028d46f037a4644a6c830900a1115617f952884b30964226c3fb1b65112e01180fd0755112608e870c888f0474315444585c21652220c451269219b2147c28f05d6198a21cc415040910de8149006883319b418543e985b60c2a13fc66d0a0d069e49a843704fe10e40d380fd0b3e01e42db85db134e1d7c59e41a78872167c1f481a70af2106428585190a4a205493786110bae01b42db81f32689069e2cf81a7125a10f603c83b7140910e6aa2818884ff008c13f8188886f01e4298833f0af20fa459644358cda1aca13fc02f00e609fa211c66d0a0504de09b86aa815704dc055441f826e2002199c1370665029e09b80a6883b04dc2a4412f826e04ba20dc1371299098609b8260869b04dc1a64263826e098a12dc13704b506160c287ec82fb05f43f6418183021fb217dc2fb0fd90be617c87ec813302643f640a381461fb2047c08f0fd9105621187ec81fb03f43f640fb81f61fb21fdc5430fd90fde29b87ec868714f43f6415982b21fb20b1c1630fd905be0b787ec82f305e43f6416d82da1fb20b2c1650fd905c60b887ec82c305843f6417382e61fb20afc15f0fd905d60ba87ec82ef05dc3f6416982d21fb20b5c16b0fd9025e04b87ec84af095c3f6430386861fb2046c08d0fd9048609087ec8247048c3f64125824a1fb208ec11d0fd903ce07987ec81f303e43f6416782ce1fb2045c08b0fd9094e12987ec812b02543f6411f823e1fb20adc15b0fd905760ae87ec82770c0c09d41e78046079a1e8c58f0c4503761e880dc85930b24307410b8c0e042a180c0730a29016e10d805a846f0c04afa4227842e089a0e8c023046d052e2dc814a827f16fc0e840e783e6039a01bc13f006d0fd61388a5087db09c42c1412d80ee04b2116c5bb045901c60248070817702ec18943df8046265a1ecc0230a8d0f4601188d68357008c0d54151804605421e5c02312dd0f06011866e875707cc4de43a780461b0a1c7c0230d710e2601185a686d7008c360435f804610721a8c0230add0d2e01189be8693008c35741f3804607ca1a2c0230d6902ae23380aa8667119c2a5433188ce111a194c46708990c9e23384488617121c20a4309887a1052183c53308290c16242841485ff10d420a42fd8872105217dc54108290be629d84148133026420a42f789061052178c48108290bb623f84148147028c20a409d813a1052175c4370829023e04784148123024420a409b81361052170c45d08290b6e22d8414858b342c03c8b48856335b403c8b7484bb0974575429b864e345214ac8dd00f2234a0dcc94900f223c205ec0bd03710a4eaa39362850327441fd4215a58e085213fd7590b3e074c3d5426980561b7c777412d80f22e640968c6504d21efc648802307be169c29285b684d301e43af81890392321c13f8867242a09a213fc5df0c1a09be93c841484d301e41c78c8683fb0edc250412d8b4607f4104807903120eb41ca812d120d07f62d185df00f20ecc8d78aa7032e0b6a0f4c4970db6435a0c5c41522e21fb20bfc3a707560dd20a3c4150a8a1fb20a1d1cf0551027e04f87ec828347bc0c594ca827b25041704105804617dc0f987dc820714fc20a410182023a5409e8ea4820305040a38f1281af3e947af81391df10286031826d009e19842298fe923163b3405083990faa46bc50f80d73002273c07a82c70732287c3b281010162))))) (q (q (q (ReplayFast.packedGroup 6 0x29a277c72b0bd113b6298851d0a0113ae274872b0e62040c3b344e98cc2013c19482830923593493e4457a3ea1aa219cc33903b5078620482e703c206e420482e70db6434429790a3069a0b4c21a41e18372115c24890b103c25dea248c6e521a5115e88090b3220607ec18d86eb220911567748471219d113600e812e80430084710443b8042565a200c0210b490fce010855c846f008411b43df804228121e4c0210e690ed60108904875700843fd4397804215921c7c021140503c601080f087130084277438380420e0a1bac0210c650dc6010856c86bf00842c34359804216821abc02109e50b9e01084ea853700848e340ef804203ba000c02100010a660108b2a851f00845a5428580422dea13fc02114d909be0108b7c844b008459b420f80422c12105c65d071d07de4bf90e30dce439a0f0c1fb06350716143834c8383019c35441a58bba0d62058c0e90162069416b8412816306940e080b105a210ca058c1c1034a08b433880b10c0605062ca8971050a18b41dd81c502820ca2058c00f0c5a07044b881a5050a19c411687670776071442283290be602c20e3c67d0c55070607480211202069431c862d0382036c93e82d7096a0ca40068f20838300840d2800f041a0c0c4808639009a070416b8a0d077600840e182ff00fe297a0e0d119031e0ebc0df41a58042071c26f81a50faa240425081c100ee19ec16d86b3069a05cc23c41c18042071c26f804d2f6e078425089010faa07dc105820f037e063c7298595238619c40e0420f8042082c25089010c720ecc88c8e53238619fa0fbc5b10fe607dc1de41c7801e071c106c1930311071e0e380e88417080417341e189be006c24e890923d1071616a86b2834b069426f41b9804206e20d2c7d50655037e01180de81db3eb47d486df1f55003e07681a5001d06de29781a984c6402a007c0211202003c3b2875f03e61ce41c481ad02f6112c1dd802104c6402c29883f316be2e040d48a6c834b03b400787650046069407e83bb0386098c13f845481db003c0f980ed001e07cc011835f0af61f540f0830f01d1069600781f301db06b41d540bd80422404bdb837a8177098ca58400f801e03b405e838901761f541e540bd804202f40f980ed120206dc25081a508aa0d7c2e285cb0b620f7c2fb802301b60cac1c881c301fe198c0e283b301ea470c36741a5804206dc22a890106be003c05e8023061e0c341e580db05fa0bb40d241b781da12841af85c50b9607cc082800f017a008c33d81b701fa0fdc1e587d5065605dc7e586db092e3b4a0dbc02109422404040833d21520c3406d8a0d0402106a076c7650042003c05e890101da11540db861501b506de17d802306260c341e583bb060a049e131814481db0084480835f0b8a172c0f993250712003c05e85f701da036c0db832481db07cc0d6800f0bee008c18980ed050e0f2c194812724fa06de1dd87e0824f17dc0f9800f06be17142e5932507120c92007c0bd0712041400781b70eca049a0edc021165d049e1dd826313fe11ca007c5f703e6003c0d680ed024e008c14c87d5080203f418c84a10cf60cf485441b9867e2cba0dbc1f3004603f41818352824f0e2409341a5838a2022093c02102060c1c17d800f03e604141af81ad0e52049c1dd826307620b447fb833f0ff5049e2fb81f3001e03b401182990faa18b420086d5024d064616d880881cf0f3c92040bd8b620f7c1c48375032217dc0f9835f0b8a0dc43139325020a1d9401180bd05f60c1c2ca82ed05b60f441d983cb01ce098c33183190afd02f62fb81f30a3649ec2d883df07120dd40c8800d0c4e4c943b28023034a02f419483cb066603f20d2c00d0036005401181a5050e198425083cb01fa02ac040867b1ddd06961af872907120bcc0f041278632011a03bd17b21dd0086010892b00ed026e04d826e81c30e5c35940df861e0c64007407984ea106203ac6db086500860108079024e2e6403b8765031201e46488887075a3192028c0a308f50086010805100ea01dc12b80790c3a17c42f781890952321a03ac051004201dc1fd8147068601dc03c8c8700ea1d84254818880eb01b403b807919225f5c25e405180ee008403c805107f6051c1a187630eca01b40c48c872fae3242028c077097a008402880770ec6016403687392c6a01e46438941092e1444873405984ae18742de81250a06164c44d405180ee095c226402181be01e4643812700b201dc01080df0c0613a40c4898b02f6086c21d85ed00a22fec0d281b700ea173c03b80790b623244343806d04ea19b444e850280eb01dc2f6855504361a8c07085290c0601e42ea8c910d0e01b413a849f00e906968f7807680eb55647b1405981be16dc01083ad00ee01e427681b9128a31940e9812719221c4c25e85ff0b36069407085e50aa21a8c38b873b0e061c1c02c85b3041608341128457248a214c41c93bd0cd64a4c3648075126d016638b85ff0b3617942a8981906ae1eb43d388af105e202c49b80592779049e3b180768043037c1da812700f22a9c6458021190d049e29780df076a0eb403b85ed24f6419c0cb842b00f22a9c6328c8703a64ee432940df876a049c06f852f076e01dc250841b03b5037e03b84f1075a01e421d80df085613b463281d31bdd037e1d683b509d2062403b876309e2) (q (ReplayFast.packedGroup 6 0x1b1412d86190c061d8c3ea804f08a609b416882d50d6610d4240823507a2049e0fb897f0de21ba487640af8cc2009444780890d8a18643b18257004a1f54330804f0c060284229826d015e10d437e832901fa3f5418a812708be0502093c3950762532420786ff02f60eac92b8298815f022436286190ec6095c01287d50606198430180a100ca114c13681270fc203cc04580af2392031c2ea838905ea12d438d840d03d1049e04486c504ae00943ea830308a6049c0d380ae824f180c0ee4089804a019405087d5009e114c13681cb01120b440df8127030a02bc12f8125023a260c399876701521d743388941020d06fe01287d505a202240d3c31f01d1022605080250faa0b4416381e1004a01943b380a90c12072c05087d5055e013c330845304da022409381a702c647d408e88030e6618ac95782ed042e1bf42328194834f02840e580250faa0abc044812700ca1d9c12e8189009e114c136827b008e00ac1a9875b0d4644ec0df82f505f60bb41338c870bc20b1439982e5034d0bd6027866104ff1bf493e832884f70974050802500ca0c54bff818283c3097c0f0900c84bb009450e41e19fee1bb4373802b094e40420e6c6df2021072e0128661111d066612f900a820f0d4c6e8843281a3098430482350ba90286012896080cb003c05040258772076c06882830942009413182590632561c03287bb12721f2a012c0d1004a02841418189094216dc3518107033201d2083c02501420624330804f1fd21bf406885b70d46041c176802505063fa4027845304da1ccc1cc80f3023a386c448802a820f062414185b70d46128419d810703330c6c015412d803205ea083d58704da429c0e6866d024a109c8b640d1804a3fa42f6839880eb097c15c402580ea1984027828309220ca408183b9004a1d943b183ad03c205ec06884a1031204b419d81073056233c12e412d954e2e64648812d07f219b4340412d954e2e6448583f9192103461fd82570d8901d6330804f050601d41dc812d04be039407e8283009e1984229826d05f659341c2819901a20c6c18687b12eaa200c0e540d184da114c02783b901ca04b433082832c9a0e140cc825f13b20bec07e80a5011e08d4315849d01a22244074419984be260c11e811d05e904b60128199061a04b41c28473075a101a096c199061a039407e804f04da04b44018219023a5d52096c28301ca09b4027812d0397561c027866108a609b4b2689d924fa18ac2ca832905c10666141847a832b0d4c5c28325098e10ca096c0130891039614180e508f60ee413140e58772098c18682830772561c03280e5070a11ca072c32d0cc20f9c25084911d6201f44f88aa7128609fa045c353019202ba012c28301160d34012408b811609b4027819508a6561c0e580e50c560a0c012812d04da013c315958708a61f0a096c1990259087e29781bb8cf642e2072c21f01ee0b948d6835281170394045802503960a0cac38453094206640dd82590bde0a5c97f825b04364b342ea84c3015e47d4097425984c60ae20ddc4cb0206049a0ccd2230941039601282830699022e01282832b0e019602784530836029c1828480804b0094032407589220ca2032c1cb0506561c027866108a6128403282fb098e12ec1fd82590652175410d92e704be3ac4041895880cb03f403a8065014901d607e81cb0506561c027866104da0c6c18680650f620f841f183b502fa0d7403a85ef0be60ca4170808b04be100c529408b88a65f0203ac7b107c60d741b2826d009e0ed4ac3866108a61c3c23197c10f6205f403a8a5304ae567203ad7ff0fed0096ac3804f08a609b403a802523ea1ee2012c1cb00ca00940458161032a013c07e958708a646b41a991f50ae9022e07e818506360c343d88198804b0654330804f04da0bec2638163065200940dd820480eb0a0c250807502ca058c15c40758396561c027845304da01d42e0821d0f720094072407580ca072cac3804f08a609b48d6808b00ea0f6c1f088cd06c6111c13d43db81fa0c341728575030a37f4529824311cd01d609081232b3a0c3403a408bab0e114c8fa808a81cb01ac2ca408b88a6072c032804f04da022c1c288cc811703f418682e50aea06141b18dfd0032239c4c1406585061284032815d02b60ae2032d58708a6072c072828301fa096404591ad009e19841368065076a5ee417284330c561d6c6fe43b5919a5d545214065ab0e013c330808f00c201948b68328811703f4027866104da086c3dc87b1011e0184032808b06360ca40c0916f04bd09660ba817708f5039614184a101ca05d40bb82b881cb0394ac3804f04da09643dc806113e50966ac3826d08a6013c0e580e50be60ed48d6825900e90ed61fb92cd0932479c3dc40e581fa072cac3804f0cc2114c136832905f6023c3dc80e504b201d47ea988b0ecd096607e826d02e60574186959d2eaa29520e5c2832b0e013c330845304da1c542e987310e3613a417f82db09d603f417d87b5095e13bc14b825904ae12842ca86b30902072c039815b2eaa45ac315836307b60f9c1da84f309e261d412e826f0b364c82278cc9117322a9c2788c8a89e7128419d838f19222e6455384f18b36573cbb143b5876a242c19d932110da166c13744eb8cc209b438d84e905b60a0cac3804f08a613ac24086b30772) (ReplayFast.packedGroup 6 0x1b6c85640af81ce12841dd81db015e0094006830501ce07840df81e903361dfc13184a105da142c4ac937710d24a4c05d83b1006e0a64a1983f11232230494082a107fa0bf41f640bb8efe25642cf85f9041e181c4e993010752065c1f98395017615541cf4235a47605ea0cdc4a10596098c7f38eb3202e066c7ec41e98efe0f9c05781e1037e0cb428581db0af225620e0c8030381078600680af03d2039c25081e104761814176802504ba0edc2aa8605072a11e42b5823484bb155413181d90b29078607384a1015e0414264961d01ce0784250423b801a07a430284c901ce02bc01284a104c208ecb0e81a08477098417681a104c215542b583b7046b0e54246986112f908ce0638015042e1aa20f4c4c9083a02ba0e5c65d2a55039e057800d060a009415780e70395078e5008ebd141240f2073c0af01ce009400683051b6e0abc05782ed067a03647238e1f058236e20e5c34d10b9039e157834c815f072c0068305015e009407382690941072e00681cb0aaa039c17c82ed01b218243039547092e0e24aaa8e788397039c057800d05f60bb423382a5096e0a9a073c3b7001a0c14012830305b202bc17c82fb072a039c23c83951cde0eec8ec40e784d60cac14888f90cba45ccaa0953f00d21a7c91d872b04360ab46f0863928ee039c06d40d991425912057c00d060a00940bc84f5004a05bc0bc832b001a0bec05782f904d6058c176830501b236dc15793530e8a0f7c0e5839503c60e741d296452ffa125c72641e38e8e1d1447c8349071a5874218855507fe01920e5cdb7055e0de41978fcb141a42a41608e1e81b3082412f800d05f200940b7817904d60cac17d80af0e8e1d1447c816305da128430483b700ca0e543d083a51bc2078a032c2330b2a08ec2ea400d804a0034032816f02f20cac0e5804d07220362082c3bb04c50196012810507220194006817184c604461dd834c820b019420f40cf81521d9a066c20304c500360668025001a033c0e58323054205c42659558819f04140068065004a00240248043054209ac32e84c9083e0cc418191af094258d433d81e8801b00340828025019e131c25d81a1094219ec12e9587071a38541eb40cf819e010c0248009020a0194012841f01b20c0c250867b02220cc431681e985523ada088c065083e009408280cf00920364abe800d235e04443b385550c0a503436981e882230f3c4db40d98656197406c91af0661033e012810508f20e540129587075a0edc250867b05720d340bb80cf0aaa591475b40cf85720d340bb81cb064e0ca41fb862d0afa0a9c4fb400d819a0414088800d019d044608880cd020a0194012823504ce107c19984c709761814179834d0d320edc1ca83cd01b5099e18184a105e619ec31f8077072a0f0c1c642358092033401296330655044608280cd019f0bcc317827e819b0414012800b0036072c11a80f306560a8418180cf05ca0334250867b0222097603b83948223561c1c683ad2e7a04441bb85d50c62131c37e42358016072c08281bf069a078601281a1876e0682082c23503c2009402681cb04ba132c15080c9072204141a682d70f95041611a81e1004a01340e5825d09960a84172839107ee0c0c0bb84a1009a072c26582a1002608d4133862d065209e400781050db6125c76983ad10c509e62aa84a11b8a12cc39b80a9075a5914134c3011d61099e25082a90cfd097611a81e1009a072c0328025064e1bf42aa862d083e55f430280f303d20caa11ac04d098e15ac19341e180ca078420f804d03c21bf431683270396019401285552afa18140f48555065605ac27a814303ef0eec1db83b1072507a61818177094219ec0a18eb683c301340e581e1228e019401284cb09760e440f4830302ee128433d8dc5009a128475b8e6108e907a6199860505420d340f483d7076e5eda0f4c34d1cde11fa0f0c025009a072c03281e1083e132c150827105e61b7431786990652155419992cd031a5f3c315889d2c4506fe0128391037d078602681cb004a078426581710dfa559c19141e1809a072c012832b05420c0c0bb827105e6128431786370c7e0ca407a85551b8a050c33f41cb8cba1292032c76500c906fe195832300920e8a0d3c05f025d036637e80490d3d01960ed81890a160094215806507f6069c37e8331009217b406c832d0606128433d85b70d4623b4b3d41a78cba050601586a30b6d04ce1958323008e05ac9a984f4815f05bc0bc832b0cba1a7a032c61b0a160624044842b015e010c13c86fd0bda1974015927b0d46080403285e0815f142c0c48089015e0cfc402813300561a8c2f083af058a5e443b182b08267201432e86fd0012002c024804d0f96523c72a8958815f128433d8133094219ec80640898a6a1d8c36d84970c364042032c07f08ed0096330804f004a1f540508089015e019437e84c907f6076c19f814105a6069c0dec07f12b1069e13488951de50506285960680cb02bc2858089004a01943ea810304ea051c7f487630312041c19f82d12c0d041e6488c870d0e3222057c661009e022430180a1004a01943ea84530d8a1864057825b0282532c00d8217034e0bfcaac9197111e12d421a82d1020d069e04480a1004a0504a658015015e013c33086fd026e14bc77681bd12b105060278025014202bc33083290112))) (q (ReplayFast.packedGroup 6 0xf04012803f86061284ab0867e802705cc30e401181f60044009803f0bde18740aa865d024e1b6c1e087db087e00940ad84f4803300bc012401380220734009801101f601c42f7801909ba0e2424c86db092e032cbf14013802203ec01f8019081e01c426f90150026180c0df85ef04d602bc24c84970db60ec41ef8196807f00440e640138022073407d80dd09be12bc80a80110032103420783e306d203ec2f784dd093a037480a81bf1ca2006430184b901b2066c020862a802303ec04a80190c0e12e4008801303020614090811d008618ac401855b042e4abc0ca879909a6079c012401381f605a404a801904a6004c20184050305004e07d8095003200443038071007e016c12281390d6e0094269832904d6270c1408555014a004c25980ad076e02a202dc6070e62503410d97ff00b6042447b820b0115016e09c86b7235a1554194403f81f6025400c80110016010c027844305020cac13583d90429006612b8db2802303ec26f807103d209ac08482410022002c5138019042a056c04b847a803309ac08480a5012e00fc1ef84a10cf601dc85a90431e963e5486186570875004607d81e904d6090404a801905d20a0410c87af0021006612080fb00e2137c0f4826b0212405404a84b907da007c02d815b0429004607d90150972137c0f4826b00e2042435b82410eba06fc04a8607033608a400c801f04420db44018010845303ec80a84b903d209ac038824131761d740df80950c0e0ba414080a513aa44eca80838701720edc114424181f601c426f81e904d604240df9015012a181c0b48403080a270c50981810bde09720f4c1e9048109761298182848303ec06e84df095e025425c82410082097413b40dd8b8203741f24277aeaa1b2a12ec05f02b60474a57862a8483025407d81bf202a137c3038169014a0614092824104ae1f046e48940812b03ec03881e904ba0254052821502f6270c01281db041e0fac1e3421582721cc4a068277042a09ec1f2831507c109ee135827989ea4d4c3ba839d26c909de09c86b7281a009413584f526a61dd41fa88b926c9025607d825d03d201c404a826b004a0f9480a83e102f6076c012872307be027c4ac92e3041d025607d825d02721adc34e81e900e21d8c13b818105d2017c064940d2aba1b4c0898095012e01d4250427784be027c1ef84a10cf64df43bf425d83d203ec0388245805e082e10584df065605549dd86610be60ca2105c10904d6197c0d5813f0eb9042634884af041604220f4c75b024d05a601181f3027105561a988bd0271036607d81dd014902be1e9841080e301c4057812680e301c434d8071052e0c24336815b0d6501c607d80af00e20c24336812501b2105435940d980ea097c24584a080e302bc03880d90146102c01295770905036607d80710942036401284df07d2250206cc0fb015e09ac9a9807a815f05a40b9815d052e0c240579079013210540ae8173219a1e7c0cc80c18efe146403640af82d2057404c8415011e03ec0388303015e137c80a83e90d621adc18880c10eba16c432380d90e020e6c1de40d98c8e05541b08367080e27bc31540c182d205cc14b81cc815f05a40b982970132105404780fb00e20c0c17582ff05e2073413394830d620c44057860712960362057c607015e16c4b488459075a27ac00d9501018102be33b8607077a16c44f580af0aa605542ca91ad048a101a0b4c169051a07a412e8763092d09760b480fb00e2099c181825c84cf009434b425d894208ee35984b51da60b8415441e9881601c401283030942073430386b30b26162c8f6867e839b1d9c22581f3035905a603880fb086a102c012813d896a04f2038c071039a0d1a038c12701f601c41a5894103561a2c184826b023e1c62038c0fb09be0cac1a984330f4a23fc03840fb81fa03ec0b4802e81f703f401180fb09ae083207dc0fd03c21c8c07d41e1866a076a028c16700a103ee07e80fb039b028c01740fb81fa03ec1a383df094207341a884d909ae07d4247816706b6023c20a870d08b601d20e6c0fd068e03a20e5c16708f61c9c05141bf8b76172426e41398272137a084d4f3021211ac773419b8f8647d4052413b816a04ea0cbc197218211ac85e4197a21a42dc378910a82830b940bd412388c2048c2814139804a0caa095c0012afe1e3a073c7c3026d029e27e828d0a01018603081d9014d036e1ca836f01b503061ca80db073e0dba057c6770e4101c605180a4804f321c64497f11921003600680af04ea040c01380710db61d840a0818880e302bc013861b201a07340154027801a02bc13a8103004e04ac0e54027815e186c0608311063a1a7400680af028e0d3415781b904ea0c142858025004e1d8424b86f71fea409c7f18eb91e5a220c3278139107e0e5ca4e806c804f1974013800d015e040c30191c90d761a3403886170ba901c600680af020658ac0608311063a009c0a382750c060bb418287cb2abe08cc123821b08e60e7c1bb4027801a02bc0a382750b1a15542e6802704ee0024005812f0c3609240788dd6804f02bc006855504ea040c182802501ce15f48d38071004e0a847118e6126a638bc3bd8dbc81cf186c51240c1801a02bc0a38103004a06fc073865d0c061a7c024844f2ab203042f68bfa81cf02bc0068147037209d43b080bb892e) (q (ReplayFast.packedGroup 6 0x8440bd40f1877e1082077c8cd02f50376256817a81b7044c0bd401f803e05ea06cc3bf05cd034611c817a819b22e40bd40cba85605ea061d6f302f502eeaed817a817357740bd40afa65e05ea056d2d502f502a638d817a813f0efc36e40958e5605ea045c21d02f501de10d817a80e70efc2044067801e002c02d83b904b1017e00580110062016c12c833d09a2248407f84bf099e03dc0068edd077202043b380a90292181c0eb858b05c2245431580d1031a081202dc00b2446040a01bd5ab057100c600880370d6e002c01881b900b60d3402f82870541017e0088037001a1adc018800b0372016c186866280b71adc1958287094219ec8544031806e0c1c2be8011006200dc35b800b00b618bcbd58353038a0a8202dc011001a040c02d83070062002c940955e806300dc008800d00621adc33140318062004401b828700160d34005805f00ce040c13182030acd019e30d833280bf004401b82870942002c183833d0cf642a40058011038a00da018c03700220a1c2508031009f0d340054037806e0c1c03b4037809e0044005809503723c947fb8073016a02dc7b88fef061a013c01b860509ee002c04586a900ce017c0a2834d22da0eeca7f81a0812b0224199800a811702cc039c00b0372013c008800d09464024792803501de1e3c3e48ff7001a40241a682af04fa0b447eb4037806e01dc183804f002200343e74037806e02243b380770112013c01b800b012a0d3416682d300e60abc0dc8011001a142c0f2808b06ae027c3cd814f20123f5c7f28705086d027e0c4886b2c621dfa04ac00b0372013c7fb408b8ca213e49404077809e02247928011001a402400584a3066606e47fb834d055e00ec8068fd70c9a0c341ac80b71fdd00de008803680e30044006800b0946557c0788f6d00763dd2027c08900220034027805b87961d9a027c089009e002c13182030016016c082800a80b70d342b3404f8112002c131826103b20f1402784f709f20452027c089078a002c008800d0666016c398801f009d016e044800b04c60ccc04583c504c20764008800d00e20ba4027801b00b601dc05c928502fd022e00b844c80e3022400582630666098411e83c503b21824008800d00e201dc3d9875c80ef07cc3e081910e4101c61ab87572a96016c72b846480b7002c1a982a105a20d32027c00b025e069c023c2e1029101062ac855b04020ee427283b306e60dea01fc3b70762036a014c679072d004600581fb005e00a4020800b008e033400840298046084c426832b10861334348810b0ece00a400540118022084c426814c805314d401f40118052002c43b80c30021011e00585350ec600fe19b80ba802313440cf400b8016004401180fd006f00341e54029946612bc7f6401180160fec3b3802900160fdc17d83fb002200dc01f82130266132426887cf013e011c23e884f0c41011e01b800b07f60bec014801107ee00fc1098133099213443e784cd055e181c25180472c6602cc027841101520de402d812b1e49016e829903f0dce19a482b404f9c4639640278dca808f09c4303873105ca002c04680970f7218ac2ad8464806f0044303800b05f60f7c250867b1cc242a40bb8fcb0cfd004600583fb05f6142c251803707be128433d801101fa00348548f5721ba0c6c1868035005608dc8494037801600dc01fc17700b500de1dd81890052002c1fd803705060a2c0f086a51ffe134425781ab06aa04fc42793cb030500de0c4802900160fec1fb82fb006e083407e82d5052204342bf86c700da06943bf40378052002c268803705aa0a4201bc00b095e132417d815f07621dac005815f099202a430383fb07ee0bec23280c703ba5ffc1238037007d00a600583fb05f6142c0ba817900ee003403880290cf61284141800f0312011c34e84af01161dfc2ce8db102f65ffc50d408b80ee01c400582fb005219ec25083fb0506003c3b340478fae1222014c07100ee002c006816f02f2058c0ba83f705f6142c25184891dde3d5c7cf90dd08de11a400080b500aa1e3c3c587910ede207c3c287d90f261f9c014835321261a7430f811b05be1a243be40298f26015401a80b5062a011c015935310be41f415b855700520d0414e8117033a0fbc3d4407180ee002c006817902c605d40b783f705f613d4109935300e2122415e8f571f3e414c09d90dc80ef002c0ba802e80e312243738710809f196c200403f88aa434a008c0230312078435286fb111a49bca90877e8017002c03880cb002201c401f830305ae00ba01fc4a1003319ec871400b8016104c005801100e205cc393400b8932048c00880710016010c00c803f06061284056867b040201dc272403f836a004200cc02505a61e92005c00b007e197400c80110932048c02783c106061284ab08268809f03ec0be860500224dcc2c9858b009e016e0178302809f128448e8268807f03ec005817d023e01c44cf803f0652013ca4180fb268a175c0458011065a01c436385fb06061284177877e807f03ec0be80110c5a18bc33082a111de0c0c250919f04d1002e00881610016198401797450932048c01f8010801703ec02d899f00220584ba28499024601c4194800b009e17ec01f405b80220584ba284990246197402d408b8932048c00880fb0bde3f5426e865d002636cc0b0974500b7) (ReplayFast.packedGroup 6 0x14a3b4053800a1aea027c0051935011600285e0808300140ab403f800a321a01ec005193900de0028b9c806300141b58192805314a4008401f85b6052200dc4270036092400ec5d10245006e213870c802f00141ea4011800a16da007c273056e2932005d1c52b260522002c0110016003c002834d024d00161dd801d001e005c008800b000a01ac30185ef00b6013c14686b30b160b8400d82a10f6a1384259849b025e014c08080ed092e228c781401b803a003c035805b002236cc002804f051a007c35982e10b16164c20582ff05d612d42f78603002e002c26085d500361d641218497020222ac781401f801e005c008800b047a040405f401b80b6002c2e9801f04a204bc00d9501007d007e06180a8803b0b5c007805e800b003c00b80050022099c093400f801600a400782d70699003e005800f0fa6128400e8011043e002a00ec00b003e003c2508259000a004400b81390d6200a4aa3801d0ce219b436c401d800a01c402280250081003e00b84b90022001409c800f003e1d9c33480292a8e002c01884ed0a5e0c243368093013a01c400e803c805300a400b80050022002c0128267037207d2014c017002200a421a813c8053002c297801f002206dc77683bb0361007e34d801f0022005c7ea8763087d007e00f85ef0022005c24c84dd000a00a4021861d107a009449484b0803b001435b801d018e1e742ac91ac803f17bc00b8fd5005220f4008849909ba010c002803709fe18740129547003e1d6c11181310fb6018200fc5ef0022005c24c84dd000a010c30e883d0016030c01e8141003e549c2e581f900b500f60e386a8806f001435886b72a8e0044125843f01a21d6c06d4029800a004400b85ef0932137401280370ce6092c30e84f50262001400b8fd5002217bc24c84dd004a00dc339803d001614bc27a83110da6187421280291dda0e2403f825512b100f600884348053001400880170bde126426e80250016035c01484ff0d6500a600b80110016128c29790fd1ebe426c014905a806f001400b8fd50d621d8c36b4017800a0044005801700ce00dc0dc803d03ea009426b848301e213d413c93532ef219cc27187752ac204b41d7805a807b001401b800b0372019c00b80ff002200f429790b90cf61d8c25086db107a0eec09b403d806e17bc0338005002200f4012831f045a0f941f4932b052500f60338017000a03dc07f8011001601940a984ff0616144c01e4065802e019c4ab8037052e17bc30180110612433436d86d90eae19cc33883e900c2130c032805a807b18140e0890f233500de005803d0372005c01b403d801e371400280f701fe0044005852f0a6213b43368309086a10a4487803c80d7004400581b703520a3427640678022005c0934061840613d200bc0170222002a00bc0610c06001407f80110016005c02d8db300ce45acbf483090496162c29780e700d62754776807f052901ae11f875b0d263942033c00500220c74033948280b717bc008805b0015019e34d8060802f01842f78005063a03dc008800b002e069caaf849500ce36cc035823d00e60a4c72e852f0d6501ce008948280cf001418e80110162002c1db834c802f01842f7800501ee03fc008800b002e18f422f80890c3a156c399825a802f018400b855b0b62022200bc005063a0184995860301ee004400580670112005c3548db3047a13540399482811317bc00280ff0022002c44e805a80cf01840058005063a4cac301823309aa019c039c7570d25019e0028011063a520a030c00b0022018408881b680c3002c1a680110946018428e853109da10a4053866d00ce098c0088309000a03fc00784850eb610d44ae891680cf004407040618022402c0b8800a800b002c0fd8004807b1ccc22b4005802203a4030934100c20044005833709ae07d401e84d90696001439195b311c238047ef89a900e219b40d1875700cd01c6008830a800b0184008800b066e135c0fa803d098a13641a88151029600143468067a23621da030c01101d20044005805f035609ac47f884880bf0044093405b84b61872027c00b0a5e00440de8eec808b07e415c40378022429a018c011001606e4853400f802217dc0f9800f01be038a007c76503e60044219800f0ebe1b6a007c023002207cc09c80f70bee003c005849909b603940f84011808a1284027806700be016c044800b00e20ccc0188011008a128402780670ece134449080ff01ee00dc17b809b00c2156c42240718062004400580450942013c19c80ff0c0a0c1c0408edd015638fc3e140678112003c3af81c90062004402284a100e20c1c33d800b009e0ce402d84bf01fe019c7238037015602e409487af075a01ca038c00f0112002c0188011008a128402784d11242016c07f80f70666019c250803702a6024417b809b00c21c242ad81b3108a089a027c045009d016e022800b069a011400580710836128402d825880e30114250800b02060d3412c404581120424c5d8113002201141dd81c329fe0a0c067800b04c20abc1838070819f002c018801104c203fc08481370f9d011630481130062004408580ff076e5edc02280cf1229044e0058105001600c4008811306320682089c1b91fed042e0188011001e134407b8283099e037c0f841098022003201fc3bf007d03f61df987681f7)))) (q (q (ReplayFast.packedGroup 6 0xdf486440498312005438580930ec6014464580d120ce01240068017011501460c480150c061c2c1bc80930d3a00ac07c805120ce17b48f7800d0c3a01fc41193e680a31d8c044826f127e3e4c14788a90762205c7e7404784d6076c02e806f008e0144015826b0826059c8054051805605bc0b587ce808f01bc1358093072a076c01580f301f201440b7816b02b2051c27a9587014e052402385930b1618ac386972900ea12841d494c680df024c019c00d0065017613581db0312142c02e80338cba00ca02ec50b00560e5402885210a56145c01e804120ce013c27283ad0ec6011405c806b00b2017401b40518056014420540578a42106404e403589ea05ac3b94015805a0054250803521de024c181800301561a2c85786e721e9005615783df002a024c85790ef21020c6c15a90588013024c18d82a70552050c1d6800901790056157806500ce015c1d983b909ca0aac00480152c720dcc72980bd1f81015e1578067012642bc18d82a705520eb41ce872d136500d601a886700ae01a600880638b6a1dfa02bc01100ae148487480d30d3a14842b18093001a419c112405780c242bc87781b90de2051c8744035a45e1a7439e81888067017c0934027819e009a018c173201500b601581da8007024c01a864f00f60afc00180070dce0c5c01d8f5b1eaa00347a9827d0f8a21e416e8f3d26a60be42388e9302ea3c92003c0b50801000e03d86e700de00b40af81751ef600b4049806f00f600d415f84a1012e02340af800d0c9e0c5c1388031028218ac0c38f111f360b8c20087c500063e8c3f480071ed6063c0318f98806300b4037807b006a0afc327817502be024c18b8f09080202cc04f402d812601bc0068069005a00c42388f9a806301bc0348ea2805b024c18b807b0dce00d415f806f001a01a4040864f05f24d4c0168e8b1d3e00cc20080030dc500b632783dd005a1f343c38031010e015c78640819d4e3e9c7d78f19141e0dd2034c093001a01ec01a82bf0dce12bc18880c90122128416c83a10e2201a40b182f9026a08d41568675029101be037841301260c5c18880a50d221974029808f024d01be01d80811f39018e1be95a6806b01bc01a80a307be01ea01ac03b006a018a040c15b2015018e2579050806b01bc0ba869100c612bc7ed808100de05d403d8093062e12bc0618fd3006a3c7a061c4af00de05d40af8f6c810301bc33d82cf094101be03d86e701260c5c257831100de19ec040800d0e9a024427a935309ce3b0c238891b1e6a3e0c14d80b500aa0352048d2850b550206037807b0dce024c18b84af0d220c4401d8eed014a418c238808f01024172037c07b0dce024c18b84af0d220c4401d806f014a418c205808f010101be03d86e701260c5c2578311001a0be4037809126a63afc0618e9d1d8a3a3c75d8035806a153c14d40c39236030c7858f7f1c063e0a061c92f0f021e0c43c878d05360992048c6e720be3b247c28f3b006a0b0c4979675053501be04984af0622058c27a806f1fc501ee04984af062240fc049831700f60c4401d8f4901223a440ba8f228123024c188807b062e00ec7a4800d1e8e11c416097c900aa3c3c0b18f2280f7024c188803b214e01ec32784af01260c4400682bd1dba12248528a0f080101ee32784af01260c4401d8091016a10ec2008379055e19ec20a83bd1c8238fc853807b05ee2282048c093062200ec7c8815f214d00ee378803b021e024c18886910122018c8524091821e024c18b84af0d220c4437886e50a1607d432e8053005202940478f4f208e3b8c1ba8003114d023e2578093062209c427a8673045e0e740e8403b8de21bac28580910076023c0f788ff1f2e0d7c42b8f4c811f00a4215850b08d6102c01d80a3068d00ee048842b0a1611ac205864d0dca1bac000808f061e0c347b38f392aca3d0415a803b0a52121a047c02901221bac378864d08d600047a68313208a142c0f7842b0816023c05184a12ac228fa048c093062e1bc4188864d08d63d14000c029095600d421791850001018e03180818cba014a018c5ad080100be2548010805700bc1dd802a805f00441a6802f00560cfc3b18031010217e485140818766103a018c03103120cfc04097f100da00bc01580810122032c0ec8529069a0cfc8538e3f035d024619f803103125fc4294834d094200bc312806d214e19ec13a408b8cba472402f822a805725640158081924e00ba015c02b0062062419f9791075a0a62015c031031200bc1ca9681101e456491793d500560d3c008402b83121d8c301809104de01ac01585ed2be201fc04594ca80631d94017c03104c6080c061803104c2098c3bf853100460cfc01784a103b2182406b80810143128420586b30142162c17082a30766594a06bc34d1dbd030e0828031806211143bf853120160b5c0174031867e3fda011c02300620622017c0cf005e009e061800d0cda0522002c005004d03460028106819f001420f40c7800a55f2061c005083902fe002845c80c7001403140b9800a0b12058c0050d3d02ae0028416815300141904085800a0212053c0050c69027600283c88137001440c4093800a0daa048c0050705022600285e280ff00145fd4073800a253a038c005053d01ae0028ca080cf0014b1a4065800a58aa030c0052c59017e002952a80b7) (q (ReplayFast.packedGroup 6 0x6c21185c9000e00d425c80a50132109c33240358036108c24f809b0869006600c820e80370064092820e800f006c0928161000e0064042900a803700dc008801b02da05cc01183030942006427385210cf63d8477f8fa900aa0dc405a81188037004400389810035001e00c8007041d006e008803502fa00644cd84290036005404c401d803200744cd4035805e062400c8021003a1d944cd401d804603e4079800703be10a4315801d13e900660088035005a008c18184a1006e148400c4037805e00dc0c44035805e00d42508189006600de33680be806b00bc25e8035005a028c21a40358022148411883bb033100ce00881db0a420cec0dd4031897a00be39c80008053012cb1c40278b6a0042010c98100210056290900a802700442ed84932ba9002e359800d029100263a580d93051001e1a18058800b031c8054001800200bc0c4400183121a740498065002a0004136865f063e12bc18d80a9004a017c34680050a16076c003800900960e2cb2683bb07621cb40e1963d01de419c38e876724e21d742eb83e72d0a1d02004c0250ae6022400483bb076227c4147893f04de1d8c3ae828507ce46c2004c4a1071e00241c28795111e03aa004c38f00120e547de837f214100261c784a1009e0de41dc83ad13e20a3c0e980090c4a42947de90a10cf600e2004c0fb08da081c03b83e718922492003c0250e160e54141838b09420cecafe40058002197c02f80930636049a000c01500ca019c04980010d8e0014003800d2392197402986910016414c09390e300c200241a684a10d8e196400980211e2e1414062402182ba467c74c82b31e7d004e21d8021016e25940ae919f03c5002e0038093001a001400086c7024e438c0148302800f001400a8065000e414c1db8395001345ec1be803b2195001e003800507be42a2003c00b000a0054049831100c2001c196800b000a00540328067031200240234007a1ba414c84980071ead002e002869d0312004401580290016128419c86fb110a2234917926f00d21d8c1a78c908017062401580150026419c005401399160edc3858394801700a400a809303120edc1dd8395007a06a2002c013072a561c00086e500ce024c1dc83ad076e128433d8005001a472432e80710116014c0a1849703b6190c3488773084a1d8c015806100860574178819922ae1cca002c4a10cf61b9c03381890016009c008802b154e3194499877f0ec601e400240278cf61b94001803300621b940138033806a09aa013c1770cfd004e00086e50dce005403280670126062438580130cba009c828838106fa3f1401d90c88027062400a870b00021b94373806500ce024c0098033004f009c004c00906f240fc71280368013024c385802706f20e041be800900763ef46f9803782ee00da004c0931ca64284181817700123b3c250403b859258f41d8839d0cfe1282019c0010dca004c00a905107020df42098fc505924322009c01500ca024c006905106f20e041be8fc52192016c2b5963d07665322000c093000200cc006865d00be43b487380930cba017c00680290606128433d808b0476030403985ed002500ce000832d002a024c34e818900660044015852926f22234937882d007600fc1ca84e500920edc0318aa703521284645859b0ec601f433d800508820c2a01fc1890d3a024c00a803300020cb40089379111a49bc01d852900561c2c64580510ae500ee01d8395007b1c2c013403b802214a402e8048806700ec01980110a42144420c806c8077000404983030942019c0bb81791b8a00dc13483ad054d00de0498303094219fc1978008806700040498303094200540338033072a011c873867b08322502019c00100c2024c188801506f200cc02f910b20c6427c7b280078cae001a019c37901260c0c250806106221924019867b006300c42054033a13a3d848308007816e0082000c01500ce024c34e818900660c5c05886490cba001c1ca803b00de000c01f8001087a42e2000c39500ae00042958517007a010427283b70ec60114250806b00b20cec04181cf006d000620580a309420cec7a580012169015e290840b0146128419d8f4b095642d201fc03f00ae438a037c0110a5201241db83ad094219ec005877280c700442949067307206a201dc18900ce00540198093062e02c4324865d000e0e5434e850b00760044024805d10d622249bc833903f90176008802b076e128403183390cf61d8c13a80048093004401586f3111a49bc1d6806318ca1d8c6488713160d00ee2858007072a024c18b869d00061bcc441888d107e49bc416803b087a0124a1a84e50efe0edc5538147068612844898c8880773d2c86090430ad210ec7ca400781260c5c34e870b0076142c01380030de6220c446883f24de01247ab90a920a643b419d8569000e3e7a024c50b007e322c833877f2a42534417c857725163222013c02b1916419c2b9807b004d00ee3858093062e011c001803b0056322c8338573035207fc1dd820107be0932023d17b0826414c164837d219500ce049826b008e0124015803300ba072c209405d82de05ac15e84a1077606841bc848d23ad012613580470092062400a870b007e322c3bf852500de15cc028805d02d601ee164820104c639ba02ec06709ea0af40fb84a080a3005420990510592) (ReplayFast.packedGroup 4 0x1600a802d04a60012009c00b002a004c00280230002002c4cd8003001a006ca9489248037008c0008003001a236c4349153003600b401083bb0942006433d82ef2bca00e4363869d08a206b428481652149004e005899b005a0074492802f0c76000c0bc82090046000c0068021003219ec85a400b80160de4272400b800200b401e875f0016004c4cd400b804600043af85b1082a094c0ec83b30872259c07e800b264a273c16d83a680272674009863a807b0be40014037806200dc3bf8011004e219411888c10712125cae7403780622564011800100060034a94877f044a082401b83b3053100463af8000801f003c008403b83da076a01cc589002100de0ea81da806b268c00840339392076a017c5d9002100ae8d881da804b4b8c0ed4021885a004200dc5db0021006619d81da802f0fc40ed40158a420042003c5250021000e0ed802b005e06243af802f002a006412982570036001c0c48023006612840018025050654a4008877f044a0fcc9fc4003802a001c001843306560c8c0b3977909e9000e008801b000e148400a802321c6429c373800304d603e40b3801709ea1f6ca76401d805e062401185f50ae20e54a9491af004a1b3402680170a35005600880150037006c00384230b7a00640c580350302008400e40358032))) (q (ReplayFast.packedGroup 3 0xe540e1801b002600541a284790636223c465401b8002008c005800320160034a9481c3072a170423c83b101ba12841868074802b008c0058001072a0034a9481c30b6202540098345019a11e407a888f003d004e3a48000801f02b4036810d0069000e28580030181002e0f5800592b200dc0188005041e00b412981d9017602bc11a8125092e1b6c060800b0046076401682530872105430483bb07721284ac483df002600340b281591dc621748398f4f00520aec0074013804600b420a80a11e05002e06086db092e031c81140058016004c3bf802300020014001801b001a0eeca9484a100220ecc1378033051d) (q (ReplayFast.packedGroup 2 0x1dfc00280070006000414c80170055001e00888c080030014016877f000200f41278288800300043bf802710ca4914008849700122302000c001015a1dfc008802d024a125c0074001800a0004012899b000a0004003803b041d0006005825f075a000400c82888003002c00080230006402c0069529012a) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37103 : (runProg 6 (evenMask 217) (s37103,get4 s37103 0) p37103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h87 h92 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s37103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7340 u16 16),(R u1 Z4 1)⟩,⟨(R u92 Z605 92),Z4771,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1611,(R (R Z5335 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z160,Z3823,(R (R (R Z7537 u30 30) u94 94) u122 122),Z160⟩,⟨Z908,Z4936,Z908,Z908⟩,⟨Z1867,(R (R Z5540 u23 23) u87 87),Z1867,Z1867⟩,⟨(R u49 Z2687 49),Z6662,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4166 u78 78),Z7805,(R Z294 u78 78)⟩,⟨Z1105,Z5050,Z1105,Z1105⟩,⟨Z2043,Z5656,Z2043,Z2043⟩,⟨(R (R Z2942 u122 122) u123 123),Z6870,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z403,Z4494,Z403,Z403⟩,⟨Z1327,(R Z5186 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2221 43),Z5789,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3351,(R (R Z7073 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7384 u16 16),(R u65 Z31 65)⟩,⟨(R Z665 u78 78),(R (R Z4820 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5380 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2491 49),Z6304,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3875,(R (R Z7634 u30 30) u94 94),Z185⟩,⟨(R Z959 u23 23),(R (R Z4966 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,(R (R Z5565 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u56 Z2745 56),Z6736,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z331,Z4231,Z331,Z331⟩,⟨(R Z1142 u94 94),(R Z5083 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 Z2061 56),Z5691,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u45 Z3119 45),(R Z6919 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z470,(R Z4554 u96 96),Z470,Z470⟩,⟨(R u92 Z1391 92),(R (R Z5230 u23 23) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2251 43),Z5845,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3417,(R (R Z7141 u30 30) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,Z7428,(R u65 Z64 65)⟩,⟨Z755,Z4857,Z755,Z755⟩,⟨Z1775,(R (R Z5429 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R (R Z6460 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3984,(R Z7679 u116 116),(R u65 Z225 65)⟩,⟨Z1005,Z4989,Z1005,Z1005⟩,⟨Z1975,Z5593,Z1975,Z1975⟩,⟨(R Z2784 u120 120),Z6782,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z360,(R (R Z4376 u23 23) u87 87),Z360,Z360⟩,⟨(R Z1222 u23 23),(R Z5116 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2088,Z5720,Z2088,Z2088⟩,⟨(R (R Z3182 u30 30) u64 64),Z6955,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4616,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1477,Z5257,Z1477,Z1477⟩,⟨(R u109 Z2317 109),Z5998,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R (R Z7239 u30 30) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R Z7474 u116 116),(R u65 Z116 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4908 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u107 Z1828 107),(R (R Z5520 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R (R (R Z6582 u30 30) u94 94) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z4088,(R (R Z7779 u30 30) u94 94),Z262⟩,⟨Z1067,(R Z5013 u96 96),Z1067,Z1067⟩,⟨Z1993,Z5620,Z1993,Z1993⟩,⟨(R u56 Z2843 56),(R Z6824 u116 116),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z387,(R (R Z4416 u23 23) u87 87),Z387,Z387⟩,⟨Z1284,(R (R Z5155 u78 78) u96 96),Z1284,Z1284⟩,⟨Z2175,(R Z5755 u96 96),Z2175,Z2175⟩,⟨(R u128 Z3293 128),(R Z7022 u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4708,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),Z5291,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2334 45),Z6138,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3524,(R Z7303 u16 16),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R (R (R Z7363 u16 16) u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u45 Z622 45),Z4776,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5344,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z165,Z3829,(R Z7558 u116 116),Z165⟩,⟨Z923,Z4944,Z923,Z923⟩,⟨(R Z1885 u108 108),(R (R (R Z5544 u23 23) u87 87) u96 96),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2700 49),(R Z6702 u122 122),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4184 u78 78),Z7819,(R Z298 u78 78)⟩,⟨Z1114,(R Z5061 u78 78),Z1114,Z1114⟩,⟨Z2048,(R Z5663 u96 96),Z2048,Z2048⟩,⟨Z2964,(R Z6885 u16 16),Z2964,Z2964⟩⟩,⟨⟨(R u1 Z414 1),(R Z4514 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5197,Z1341,Z1341⟩,⟨(R u43 Z2225 43),Z5800,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3359,(R (R Z7098 u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,(R Z7392 u16 16),(R u1 Z36 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4826,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5402,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),(R Z6330 u116 116),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z189,Z3879,(R (R (R Z7655 u30 30) u94 94) u116 116),Z189⟩,⟨(R Z985 u87 87),(R (R Z4970 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1955,(R (R Z5571 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2754,(R Z6748 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z344,Z4248,Z344,Z344⟩,⟨(R Z1146 u94 94),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 Z2065 56),Z5697,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u109 Z3139 109),(R Z6926 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z475,(R Z4560 u96 96),Z475,Z475⟩,⟨(R u92 Z1441 92),Z5236,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2301 45),Z5862,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,(R Z7158 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R (R Z7435 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z772,(R Z4861 u96 96),Z772,Z772⟩,⟨Z1779,Z5442,Z1779,Z1779⟩,⟨Z2522,(R Z6476 u116 116),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),(R Z4010 u96 96),(R (R Z7699 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z1018,Z4996,Z1018,Z1018⟩,⟨Z1981,Z5600,Z1981,Z1981⟩,⟨(R u56 Z2789 56),Z6790,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z369,(R (R (R Z4383 u23 23) u87 87) u96 96),Z369,Z369⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5130 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R Z2099 u120 120),Z5730,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z3209 u94 94) u122 122),Z6976,(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R Z511 u78 78),Z4632,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1490 u30 30),Z5263,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2322 109),Z6034,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,(R (R Z7261 u30 30) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R Z7496 u116 116),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1841,(R (R Z5524 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z269,Z4116,(R (R (R Z7785 u30 30) u94 94) u122 122),Z269⟩,⟨Z1078,(R Z5019 u96 96),Z1078,Z1078⟩,⟨Z2006,Z5630,Z2006,Z2006⟩,⟨(R u56 Z2850 56),(R (R Z6848 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z391,(R Z4430 u96 96),Z391,Z391⟩,⟨Z1292,(R Z5159 u78 78),Z1292,Z1292⟩,⟨Z2180,(R Z5763 u96 96),Z2180,Z2180⟩,⟨Z3317,(R Z7037 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z559,Z4739,Z559,Z559⟩,⟨Z1573,Z5302,Z1573,Z1573⟩,⟨(R u45 Z2338 45),(R Z6172 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3553,(R Z7314 u16 16),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R (R Z7367 u16 16) u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u45 Z631 45),(R (R Z4785 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5357,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6270 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3842,(R (R Z7599 u30 30) u94 94),Z176⟩,⟨Z928,(R (R Z4952 u23 23) u87 87),Z928,Z928⟩,⟨Z1890,(R (R (R Z5550 u23 23) u87 87) u96 96),Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z6719,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,Z4204,(R Z7834 u116 116),Z309⟩,⟨Z1125,(R Z5067 u78 78),Z1125,Z1125⟩,⟨(R u56 Z2052 56),(R Z5667 u96 96),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2972 u60 60),(R (R Z6892 u30 30) u94 94),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5221,Z1371,Z1371⟩,⟨(R u107 Z2237 107),Z5816,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3378,(R (R Z7109 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z7400,(R u1 Z40 1)⟩,⟨Z724,Z4837,Z724,Z724⟩,⟨Z1755,(R (R Z5418 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6370,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z193,Z3883,Z7661,Z193⟩,⟨Z990,(R (R Z4974 u23 23) u87 87),Z990,Z990⟩,⟨Z1964,(R (R Z5579 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2770,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R Z350 u87 87),(R Z4276 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1214 56),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2069 56),(R Z5708 u96 96),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u109 Z3147 109),Z6932,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z484,(R Z4568 u96 96),Z484,Z484⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5242,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u45 Z2309 45),Z5943,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3454,(R Z7176 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3713,(R (R Z7455 u30 30) u94 94),Z87⟩,⟨Z776,Z4876,Z776,Z776⟩,⟨Z1784,Z5502,Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R (R Z6499 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z4048,(R (R Z7770 u30 30) u94 94),Z244⟩,⟨(R u92 Z1026 92),(R Z5002 u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1985,Z5607,Z1985,Z1985⟩,⟨Z2827,(R (R Z6797 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4396 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,(R (R Z5138 u78 78) u96 96),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5738,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3235 u64 64),(R (R Z7001 u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4673,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1505,(R Z5269 u96 96),Z1505,Z1505⟩,⟨(R u109 Z2326 109),Z6072,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,Z7280,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z7508,Z139⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4923 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z5530 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z273,(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z7791 u30 30) u94 94),Z273⟩,⟨Z1093,Z5031,Z1093,Z1093⟩,⟨Z2021,Z5641,Z2021,Z2021⟩,⟨(R u56 Z2859 56),(R (R Z6852 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z395,Z4467,Z395,Z395⟩,⟨Z1302,(R Z5167 u78 78),Z1302,Z1302⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z5769 u96 96),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3323,(R (R (R Z7059 u16 16) u30 30) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4749,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1579,(R (R Z5313 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2358 109),(R (R Z6198 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3560,(R Z7324 u16 16),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7373 u16 16),(R u65 Z27 65)⟩,⟨(R u109 Z659 109),(R (R Z4814 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5371,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2477 128),(R Z6282 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z180,Z3866,(R (R (R Z7603 u30 30) u94 94) u122 122),Z180⟩,⟨Z933,Z4958,Z933,Z933⟩,⟨(R u109 Z1918 109),(R (R Z5559 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R Z6726 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z322,(R Z4216 u96 96),Z322,Z322⟩,⟨Z1133,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1133,Z1133⟩,⟨(R u56 Z2057 56),Z5679,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u45 Z3111 45),Z6898,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z460,Z4548,Z460,Z460⟩,⟨(R Z1385 u28 28),(R (R (R Z5225 u23 23) u87 87) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2244 43),Z5830,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3394,(R (R Z7119 u30 30) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,Z7408,(R u1 Z44 1)⟩,⟨(R Z749 u16 16),Z4844,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,(R (R Z5422 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6394 u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3918 u23 23) u87 87),(R Z7673 u116 116),(R u1 Z201 1)⟩,⟨Z996,(R Z4981 u96 96),Z996,Z996⟩,⟨Z1969,(R Z5588 u96 96),Z1969,Z1969⟩,⟨Z2780,(R Z6776 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z354,(R (R Z4372 u23 23) u87 87),Z354,Z354⟩,⟨Z1218,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1218,Z1218⟩,⟨Z2080,(R Z5712 u96 96),Z2080,Z2080⟩,⟨Z3158,Z6942,Z3158,Z3158⟩⟩,⟨⟨Z500,(R Z4584 u96 96),Z500,Z500⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5249,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2313 109),Z5982,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,(R (R Z7193 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R (R (R Z7459 u30 30) u94 94) u122 122),(R u1 Z92 1)⟩,⟨Z821,Z4897,Z821,Z821⟩,⟨(R u107 Z1815 107),(R (R Z5513 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R (R Z6574 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z256,(R (R Z4068 u23 23) u87 87),(R (R (R Z7774 u30 30) u94 94) u122 122),Z256⟩,⟨(R Z1038 u116 116),Z5007,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1989,(R Z5611 u96 96),Z1989,Z1989⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6809 u30 30) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z383,(R (R Z4401 u23 23) u87 87),Z383,Z383⟩,⟨Z1278,(R (R Z5149 u78 78) u96 96),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5746,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z3241 128),(R (R Z7005 u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4691,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,(R Z5275 u96 96),Z1510,Z1510⟩,⟨(R u45 Z2330 45),(R Z6108 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3517,(R Z7299 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z150,Z3774,(R (R Z7531 u30 30) u94 94),Z150⟩,⟨Z904,Z4928,Z904,Z904⟩,⟨Z1860,(R (R Z5534 u23 23) u87 87),Z1860,Z1860⟩,⟨(R u56 Z2640 56),Z6620,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z285,(R (R Z4152 u78 78) u96 96),(R Z7798 u116 116),Z285⟩,⟨Z1098,Z5042,Z1098,Z1098⟩,⟨Z2032,Z5652,Z2032,Z2032⟩,⟨(R (R u56 Z2865 56) u64 64),Z6857,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z399,(R Z4476 u96 96),Z399,Z399⟩,⟨Z1307,(R Z5173 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2213 43),(R Z5778 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3327,(R Z7064 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z596,(R Z4759 u78 78),Z596,Z596⟩,⟨Z1588,(R (R (R Z5330 u23 23) u87 87) u96 96),Z1588,Z1588⟩,⟨(R Z2381 u78 78),(R Z6214 u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3578,(R Z7336 u16 16),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R (R Z7344 u16 16) u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u92 Z608 92),Z4772,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1614,(R (R Z5338 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z161,Z3826,(R Z7547 u116 116),Z161⟩,⟨Z920,(R (R Z4938 u23 23) u87 87),Z920,Z920⟩,⟨Z1870,(R (R Z5541 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u49 Z2688 49),(R Z6674 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4168 u78 78),(R Z7809 u116 116),(R Z295 u78 78)⟩,⟨Z1107,Z5056,Z1107,Z1107⟩,⟨Z2044,Z5658,Z2044,Z2044⟩,⟨Z2952,Z6871,Z2952,Z2952⟩⟩,⟨⟨Z404,Z4496,Z404,Z404⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5192 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2222 43),Z5791,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3352,Z7075,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7385 u16 16),(R u65 Z32 65)⟩,⟨Z689,(R (R Z4821 u23 23) u87 87),Z689,Z689⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5381 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6314 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3876,(R (R Z7652 u30 30) u94 94),Z186⟩,⟨Z970,(R (R Z4967 u23 23) u87 87),Z970,Z970⟩,⟨Z1943,(R (R Z5566 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u56 Z2748 56),(R (R Z6739 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z333,Z4232,Z333,Z333⟩,⟨(R Z1143 u94 94),(R Z5086 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2062,Z5692,Z2062,Z2062⟩,⟨(R u45 Z3121 45),(R Z6920 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z471,(R Z4556 u96 96),Z471,Z471⟩,⟨(R u92 Z1394 92),(R (R Z5233 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2298 45),Z5852,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3418,(R (R (R Z7143 u30 30) u94 94) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R Z7429 u116 116),(R u65 Z65 65)⟩,⟨Z758,Z4858,Z758,Z758⟩,⟨Z1776,(R (R Z5430 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u113 Z2517 113),Z6466,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3995 u23 23) u87 87),(R (R Z7680 u116 116) u122 122),(R u65 Z226 65)⟩,⟨Z1008,Z4990,Z1008,Z1008⟩,⟨Z1976,Z5596,Z1976,Z1976⟩,⟨Z2785,(R (R Z6784 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z363,(R (R Z4380 u23 23) u87 87),Z363,Z363⟩,⟨Z1239,(R (R Z5117 u78 78) u96 96),Z1239,Z1239⟩,⟨Z2090,Z5723,Z2090,Z2090⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z6962 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4617,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1483,(R Z5258 u96 96),Z1483,Z1483⟩,⟨(R u109 Z2319 109),Z6000,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R (R Z7257 u30 30) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7476,(R u65 Z117 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4911 u78 78) u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u107 Z1830 107),(R (R Z5521 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R (R Z6584 u30 30) u94 94) u116 116),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z263,Z4092,(R (R (R Z7782 u30 30) u94 94) u116 116),Z263⟩,⟨(R Z1068 u23 23),(R Z5014 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1994,Z5624,Z1994,Z1994⟩,⟨(R u56 Z2844 56),Z6826,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z388,(R (R Z4418 u23 23) u87 87),Z388,Z388⟩,⟨Z1286,(R (R Z5156 u78 78) u96 96),Z1286,Z1286⟩,⟨Z2176,(R Z5756 u96 96),Z2176,Z2176⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7023,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4732,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),Z5297,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2335 45),Z6142,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3528,(R Z7304 u16 16),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R (R Z7364 u16 16) u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u45 Z625 45),Z4777,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1621 u96 96),Z5346,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2435,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z172,Z3830,(R (R Z7569 u30 30) u94 94),Z172⟩,⟨Z924,Z4946,Z924,Z924⟩,⟨(R (R Z1887 u108 108) u116 116),(R (R (R Z5545 u23 23) u87 87) u96 96),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R u113 Z2708 113),Z6713,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4188 u78 78),Z7820,(R Z299 u78 78)⟩,⟨(R Z1121 u30 30),(R Z5062 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2049,(R Z5664 u96 96),Z2049,Z2049⟩,⟨Z2965,Z6886,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R Z4516 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1347 92),Z5200,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2232 107),Z5806,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,Z7101,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R (R Z7393 u16 16) u122 122),(R u1 Z37 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4827,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,Z5403,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z6332 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z3880,(R (R Z7656 u30 30) u94 94),Z190⟩,⟨Z986,(R (R Z4971 u23 23) u87 87),Z986,Z986⟩,⟨Z1956,(R (R Z5572 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2759,(R (R Z6755 u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R Z347 u87 87),Z4252,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1147 u94 94),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u56 Z2066 56),Z5700,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u109 Z3141 109),(R Z6928 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z477,(R Z4561 u96 96),Z477,Z477⟩,⟨(R u92 Z1442 92),(R Z5237 u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2303 45),Z5868,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3439,Z7159,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7439 u116 116),(R u65 Z69 65)⟩,⟨Z773,(R Z4863 u96 96),Z773,Z773⟩,⟨Z1780,Z5453,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4012 u96 96),(R (R (R Z7700 u30 30) u94 94) u116 116),(R u65 Z233 65)⟩,⟨(R u92 Z1020 92),Z4997,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1982,Z5602,Z1982,Z1982⟩,⟨(R u56 Z2792 56),Z6793,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z372,(R (R (R Z4384 u23 23) u87 87) u96 96),Z372,Z372⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5132 u78 78),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R Z2100 u120 120),Z5731,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3211,(R Z6977 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z512,Z4644,Z512,Z512⟩,⟨(R Z1491 u30 30),Z5266,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2323 109),(R (R Z6066 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3493,(R (R (R Z7263 u30 30) u94 94) u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R (R Z7503 u30 30) u94 94),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R (R Z5525 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R Z6590 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z4120,(R (R (R Z7787 u30 30) u94 94) u116 116),Z270⟩,⟨(R Z1089 u87 87),(R Z5020 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2017,Z5631,Z2017,Z2017⟩,⟨(R u56 Z2852 56),(R (R Z6849 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z392,(R Z4432 u96 96),Z392,Z392⟩,⟨Z1293,(R Z5160 u78 78),Z1293,Z1293⟩,⟨Z2199,(R Z5766 u96 96),Z2199,Z2199⟩,⟨Z3319,(R (R Z7044 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z565,Z4740,Z565,Z565⟩,⟨Z1575,Z5305,Z1575,Z1575⟩,⟨(R u45 Z2339 45),Z6174,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3555,(R (R Z7315 u16 16) u116 116),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R (R (R Z7368 u16 16) u30 30) u94 94) u122 122),(R u65 Z24 65)⟩,⟨(R u45 Z633 45),(R Z4789 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5361,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6272 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3847,(R (R (R Z7600 u30 30) u94 94) u116 116),Z177⟩,⟨Z930,Z4953,Z930,Z930⟩,⟨(R u45 Z1892 45),(R (R Z5553 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z315,Z4206,Z7837,Z315⟩,⟨Z1127,(R Z5068 u78 78),Z1127,Z1127⟩,⟨Z2053,(R Z5670 u96 96),Z2053,Z2053⟩,⟨(R u43 Z3018 43),Z6893,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z449 65),Z4533,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1372,(R (R Z5222 u23 23) u87 87),Z1372,Z1372⟩,⟨(R u107 Z2239 107),Z5818,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3382,Z7112,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R (R Z7402 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z4838,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,(R (R Z5419 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6372,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3884,Z7664,Z194⟩,⟨Z992,(R (R Z4977 u23 23) u87 87),Z992,Z992⟩,⟨Z1965,(R (R Z5580 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2777,(R Z6771 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R Z351 u87 87),Z4296,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1215,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1215,Z1215⟩,⟨Z2076,(R Z5709 u96 96),Z2076,Z2076⟩,⟨(R u109 Z3150 109),(R (R Z6937 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z488,(R Z4570 u96 96),Z488,Z488⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5246,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2310 45),Z5958,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3455,(R (R (R Z7179 u16 16) u30 30) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R (R (R Z7456 u30 30) u94 94) u116 116),Z88⟩,⟨Z808,Z4878,Z808,Z808⟩,⟨(R u43 Z1789 43),(R (R Z5509 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R (R Z6500 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,(R Z4050 u78 78),(R (R (R Z7771 u30 30) u94 94) u116 116),Z247⟩,⟨Z1027,Z5003,Z1027,Z1027⟩,⟨Z1986,(R Z5608 u96 96),Z1986,Z1986⟩,⟨Z2830,(R Z6801 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z380,(R (R Z4397 u23 23) u87 87),Z380,Z380⟩,⟨Z1255,(R Z5142 u78 78),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5741,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z3236 u64 64),(R (R Z7002 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4675,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1506,(R Z5270 u96 96),Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R Z6082 u116 116),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3500,(R Z7293 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7509,Z141⟩,⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R (R Z5531 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z6610 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R (R Z7792 u30 30) u94 94) u122 122),Z276⟩,⟨(R Z1094 u87 87),Z5034,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2022,Z5642,Z2022,Z2022⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6853 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z396,Z4470,Z396,Z396⟩,⟨Z1304,(R Z5170 u78 78),Z1304,Z1304⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z5772 u96 96),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3324,(R Z7060 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4750,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1582,(R (R Z5327 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2360 109),(R (R Z6200 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3564,(R Z7328 u16 16),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7374 u16 16),(R u65 Z28 65)⟩,⟨(R u109 Z660 109),(R (R Z4815 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5373 u96 96),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2481 128),(R (R Z6286 u16 16) u122 122),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z182,Z3868,Z7606,Z182⟩,⟨Z934,Z4960,Z934,Z934⟩,⟨(R u109 Z1924 109),(R (R Z5560 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z6732 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4220,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1134,(R Z5077 u78 78),Z1134,Z1134⟩,⟨Z2058,Z5682,Z2058,Z2058⟩,⟨(R u45 Z3113 45),(R Z6901 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z462,Z4549,Z462,Z462⟩,⟨(R u92 Z1387 92),(R (R Z5226 u23 23) u87 87),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2246 43),Z5831,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3395,(R (R Z7138 u30 30) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R (R Z7414 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z751,Z4847,Z751,Z751⟩,⟨Z1771,(R (R Z5423 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3976,Z7674,(R u1 Z206 1)⟩,⟨Z999,Z4983,Z999,Z999⟩,⟨Z1970,Z5590,Z1970,Z1970⟩,⟨(R Z2781 u120 120),Z6779,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z356,(R (R Z4373 u23 23) u87 87),Z356,Z356⟩,⟨(R u56 Z1219 56),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2082,(R Z5715 u96 96),Z2082,Z2082⟩,⟨(R Z3179 u64 64),Z6943,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z501,(R Z4586 u96 96),Z501,Z501⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5250,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u109 Z2314 109),Z5984,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,(R (R Z7218 u30 30) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7462,(R u1 Z100 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4903,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u107 Z1818 107),(R (R Z5515 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R Z6576 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z257,Z4076,(R (R Z7776 u30 30) u94 94),Z257⟩,⟨Z1042,Z5010,Z1042,Z1042⟩,⟨Z1990,(R Z5612 u96 96),Z1990,Z1990⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6813 u116 116),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z384,(R (R Z4403 u23 23) u87 87),Z384,Z384⟩,⟨Z1279,(R (R Z5150 u78 78) u96 96),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5752,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3246 128),(R (R Z7006 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4692,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),(R Z5276 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2331 45),Z6110,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3519,(R Z7300 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R (R Z7532 u30 30) u94 94),Z152⟩,⟨Z905,Z4929,Z905,Z905⟩,⟨Z1862,(R (R Z5535 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u56 Z2647 56),(R Z6622 u122 122),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z286,(R Z4156 u78 78),Z7799,Z286⟩,⟨Z1099,Z5045,Z1099,Z1099⟩,⟨Z2035,(R Z5653 u96 96),Z2035,Z2035⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6858 u116 116),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z400,Z4480,Z400,Z400⟩,⟨Z1315,(R Z5178 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2214 43),(R Z5781 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3328,(R Z7065 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u92 Z599 92),(R Z4760 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1591,(R (R Z5332 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6218,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3579,(R Z7337 u16 16),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R Z7349 u16 16),(R u1 Z9 1)⟩,⟨(R Z613 u108 108),Z4773,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1617,(R (R Z5339 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6246 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z162,Z3827,(R Z7552 u116 116),Z162⟩,⟨Z921,Z4940,Z921,Z921⟩,⟨Z1876,(R (R (R Z5542 u23 23) u87 87) u96 96),Z1876,Z1876⟩,⟨(R u49 Z2693 49),(R Z6678 u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z296,(R Z4170 u78 78),Z7812,Z296⟩,⟨Z1108,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1108,Z1108⟩,⟨Z2046,Z5661,Z2046,Z2046⟩,⟨Z2953,(R Z6874 u116 116),Z2953,Z2953⟩⟩,⟨⟨Z405,Z4508,Z405,Z405⟩,⟨(R u92 Z1335 92),(R (R Z5194 u23 23) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2223 43),Z5795,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3353,Z7079,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7388 u16 16) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4824 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5389,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6316 u30 30) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z187,Z3877,(R (R Z7653 u30 30) u94 94),Z187⟩,⟨(R Z983 u87 87),(R (R Z4968 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1950,(R (R Z5567 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u56 Z2749 56),Z6740,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z335,Z4236,Z335,Z335⟩,⟨Z1144,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1144,Z1144⟩,⟨(R u56 Z2063 56),Z5693,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u109 Z3134 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z472,(R Z4557 u96 96),Z472,Z472⟩,⟨Z1397,(R (R Z5234 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u45 Z2299 45),Z5855,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,Z7146,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7430,(R u65 Z66 65)⟩,⟨Z762,(R Z4859 u96 96),Z762,Z762⟩,⟨Z1777,Z5432,Z1777,Z1777⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3996 u23 23) u87 87),Z7682,(R u65 Z227 65)⟩,⟨Z1016,Z4991,Z1016,Z1016⟩,⟨Z1979,Z5597,Z1979,Z1979⟩,⟨(R Z2786 u120 120),Z6786,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z365,(R (R (R Z4381 u23 23) u87 87) u96 96),Z365,Z365⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5122 u78 78),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2093,Z5724,Z2093,Z2093⟩,⟨(R u128 Z3186 128),(R (R Z6973 u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z509,Z4619,Z509,Z509⟩,⟨Z1484,Z5260,Z1484,Z1484⟩,⟨(R u109 Z2320 109),(R Z6012 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,(R (R Z7259 u30 30) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R Z7479 u116 116),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R (R Z5522 u23 23) u87 87) u96 96),Z1833,Z1833⟩,⟨Z2575,(R (R Z6585 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z267,Z4104,(R (R Z7783 u30 30) u94 94),Z267⟩,⟨Z1076,(R Z5015 u96 96),Z1076,Z1076⟩,⟨Z1995,Z5625,Z1995,Z1995⟩,⟨(R u56 Z2846 56),(R (R Z6830 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z389,(R (R Z4419 u23 23) u87 87),Z389,Z389⟩,⟨Z1287,(R Z5157 u78 78),Z1287,Z1287⟩,⟨Z2177,(R Z5759 u96 96),Z2177,Z2177⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7024,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4734,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,Z5298,Z1518,Z1518⟩,⟨(R u45 Z2336 45),Z6158,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3546,(R (R (R Z7311 u16 16) u30 30) u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),(R u65 Z21 65)⟩,⟨(R u45 Z627 45),Z4782,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1622 u87 87) u96 96),Z5347,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R Z2456 u64 64),(R (R (R Z6260 u16 16) u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z173,Z3831,(R (R Z7597 u30 30) u94 94),Z173⟩,⟨Z926,Z4950,Z926,Z926⟩,⟨(R (R Z1888 u108 108) u116 116),(R (R (R Z5546 u23 23) u87 87) u96 96),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R u113 Z2712 113),(R Z6715 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z4190,(R Z7824 u116 116),Z300⟩,⟨Z1122,(R Z5065 u78 78),Z1122,Z1122⟩,⟨Z2050,(R Z5665 u96 96),Z2050,Z2050⟩,⟨(R Z2968 u60 60),Z6887,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4524,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1358 u94 94) u122 122),Z5206,(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨(R u107 Z2234 107),Z5809,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3373,(R Z7102 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,Z7398,(R u1 Z38 1)⟩,⟨(R Z696 u30 30),(R Z4828 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1742,Z5410,Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z6338,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z3881,(R (R Z7657 u30 30) u94 94),Z191⟩,⟨(R Z988 u87 87),(R (R Z4972 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1959,(R (R Z5575 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2768,Z6758,Z2768,Z2768⟩⟩,⟨⟨Z348,(R (R Z4259 u23 23) u87 87),Z348,Z348⟩,⟨Z1201,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨Z2067,Z5701,Z2067,Z2067⟩,⟨(R u109 Z3143 109),(R Z6929 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z478,(R Z4562 u96 96),Z478,Z478⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5239,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2306 45),Z5899,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R (R Z7453 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z774,(R Z4866 u96 96),Z774,Z774⟩,⟨Z1781,Z5494,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R (R (R Z7703 u30 30) u94 94) u122 122),(R u65 Z237 65)⟩,⟨Z1021,Z5000,Z1021,Z1021⟩,⟨Z1983,Z5603,Z1983,Z1983⟩,⟨(R u56 Z2793 56),Z6794,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4388 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z5133 u78 78),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R Z2101 u120 120),Z5733,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z3232 u64 64),Z6978,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u43 Z516 43),Z4648,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1492,Z5267,Z1492,Z1492⟩,⟨(R u109 Z2324 109),(R (R Z6068 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,Z7268,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,Z7506,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R (R Z5526 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R (R Z6594 u30 30) u94 94) u122 122),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z271,(R Z4124 u78 78),(R (R (R Z7788 u30 30) u94 94) u116 116),Z271⟩,⟨(R Z1090 u87 87),Z5024,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2018,Z5636,Z2018,Z2018⟩,⟨(R u56 Z2853 56),(R (R Z6850 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z393,Z4452,Z393,Z393⟩,⟨Z1299,(R Z5165 u78 78),Z1299,Z1299⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z5767 u96 96),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z3321,(R Z7053 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4741 u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1576,Z5306,Z1576,Z1576⟩,⟨(R u109 Z2356 109),Z6178,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3557,(R Z7320 u16 16),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7371 u16 16),(R u65 Z25 65)⟩,⟨(R u45 Z634 45),(R (R Z4799 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5362,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6274 u16 16) u116 116),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3854,(R (R Z7601 u30 30) u94 94),Z178⟩,⟨Z931,Z4954,Z931,Z931⟩,⟨(R u45 Z1898 45),(R (R Z5557 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),Z6723,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z318,Z4208,(R Z7843 u116 116),Z318⟩,⟨Z1128,(R Z5071 u78 78),Z1128,Z1128⟩,⟨Z2054,(R Z5671 u96 96),Z2054,Z2054⟩,⟨Z3105,Z6895,Z3105,Z3105⟩⟩,⟨⟨Z455,Z4535,Z455,Z455⟩,⟨Z1378,(R (R Z5223 u23 23) u87 87),Z1378,Z1378⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z5821,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3388,(R Z7113 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7405,(R u1 Z42 1)⟩,⟨(R Z747 u16 16),(R Z4839 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,(R (R Z5420 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z6382 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7668 u116 116),(R u1 Z195 1)⟩,⟨Z993,(R (R Z4978 u23 23) u87 87),Z993,Z993⟩,⟨Z1966,(R (R Z5586 u23 23) u87 87),Z1966,Z1966⟩,⟨Z2778,(R Z6773 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z352 u87 87),Z4310,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 Z1216 56),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2077,(R Z5710 u96 96),Z2077,Z2077⟩,⟨(R u109 Z3151 109),Z6939,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z489,(R Z4572 u96 96),Z489,Z489⟩,⟨(R u92 Z1453 92),Z5247,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2311 45),Z5962,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3456,(R Z7180 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R (R Z7457 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z810,Z4884,Z810,Z810⟩,⟨(R u43 Z1793 43),(R (R Z5510 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),(R (R Z6569 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z249,(R Z4052 u78 78),(R (R Z7772 u30 30) u94 94),Z249⟩,⟨(R u92 Z1029 92),Z5004,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1987,(R Z5609 u96 96),Z1987,Z1987⟩,⟨(R Z2834 u120 120),Z6802,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z381,(R (R Z4399 u23 23) u87 87),Z381,Z381⟩,⟨Z1258,(R Z5143 u78 78),Z1258,Z1258⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5742,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3237,(R (R Z7003 u30 30) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u43 Z531 43),Z4676,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,(R Z5271 u96 96),Z1507,Z1507⟩,⟨(R u109 Z2328 109),Z6102,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3501,(R Z7295 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z146,Z3769,(R (R Z7513 u30 30) u94 94),Z146⟩,⟨Z883,Z4925,Z883,Z883⟩,⟨Z1858,(R (R (R Z5532 u23 23) u87 87) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z6612 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,(R Z4142 u78 78),(R (R (R Z7794 u30 30) u94 94) u122 122),Z277⟩,⟨Z1095,Z5035,Z1095,Z1095⟩,⟨Z2028,Z5645,Z2028,Z2028⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R Z6854 u30 30) u94 94) u122 122),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z397,Z4472,Z397,Z397⟩,⟨Z1305,(R Z5171 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2210 43),(R Z5774 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3325,(R Z7061 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4752 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1584,(R (R Z5328 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2361 109),Z6202,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3572,(R Z7329 u16 16),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7380 u16 16),(R u65 Z29 65)⟩,⟨(R u109 Z663 109),(R (R (R Z4816 u23 23) u87 87) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1678,(R Z5374 u96 96),Z1678,Z1678⟩,⟨(R Z2483 u108 108),Z6294,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z183,Z3873,(R Z7618 u116 116),Z183⟩,⟨(R Z957 u23 23),Z4961,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1925 109),(R (R Z5561 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z6733,Z2734,Z2734⟩⟩,⟨⟨Z328,Z4224,Z328,Z328⟩,⟨Z1137,(R Z5079 u78 78),Z1137,Z1137⟩,⟨(R u56 Z2059 56),Z5685,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u45 Z3115 45),(R (R Z6908 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z463,Z4551,Z463,Z463⟩,⟨(R u92 Z1388 92),(R (R Z5227 u23 23) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2247 43),Z5837,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3399,(R (R Z7139 u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R Z7418 u116 116),(R u65 Z62 65)⟩,⟨Z752,Z4848,Z752,Z752⟩,⟨Z1772,(R (R Z5424 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R (R Z6416 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3980 u78 78),Z7675,(R u1 Z213 1)⟩,⟨Z1001,Z4985,Z1001,Z1001⟩,⟨Z1972,Z5591,Z1972,Z1972⟩,⟨(R Z2782 u120 120),Z6780,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z357,(R (R Z4374 u23 23) u87 87),Z357,Z357⟩,⟨(R u56 Z1220 56),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2084,(R Z5716 u96 96),Z2084,Z2084⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6950 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z505,(R Z4588 u96 96),Z505,Z505⟩,⟨(R (R u92 Z1460 92) u96 96),Z5252,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u109 Z2315 109),(R (R Z5994 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,(R (R Z7229 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7468,(R u1 Z104 1)⟩,⟨(R Z825 u78 78),(R Z4905 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5516 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R (R Z6578 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,(R Z4082 u96 96),(R (R (R Z7777 u30 30) u94 94) u116 116),Z258⟩,⟨(R Z1063 u23 23),Z5011,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1991,(R Z5615 u96 96),Z1991,Z1991⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z6820 u30 30) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z385,(R (R Z4404 u23 23) u87 87),Z385,Z385⟩,⟨Z1281,(R (R Z5151 u78 78) u96 96),Z1281,Z1281⟩,⟨Z2155,(R Z5753 u96 96),Z2155,Z2155⟩,⟨(R Z3263 u123 123),(R (R (R Z7007 u30 30) u94 94) u122 122),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u107 Z548 107),Z4704,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),Z5284,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2332 45),Z6114,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3521,(R Z7301 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3800,(R (R (R Z7534 u30 30) u94 94) u116 116),Z158⟩,⟨Z906,Z4931,Z906,Z906⟩,⟨Z1863,(R (R Z5536 u23 23) u87 87),Z1863,Z1863⟩,⟨(R Z2652 u60 60),(R Z6654 u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z289,(R Z4158 u78 78),(R Z7803 u116 116),Z289⟩,⟨Z1101,Z5046,Z1101,Z1101⟩,⟨Z2038,Z5654,Z2038,Z2038⟩,⟨(R u49 Z2902 49),Z6859,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z401,Z4484,Z401,Z401⟩,⟨Z1316,(R Z5182 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2217 43),(R Z5782 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3337,(R (R Z7066 u16 16) u122 122),Z3337,Z3337⟩⟩,⟨⟨Z602,(R Z4761 u78 78),Z602,Z602⟩,⟨(R Z1598 u23 23),(R (R Z5333 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6222,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3589,(R (R Z7338 u16 16) u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R (R (R Z7362 u16 16) u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z618,Z4775,Z618,Z618⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5342 u96 96),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z164,Z3828,(R Z7557 u116 116),Z164⟩,⟨Z922,(R Z4942 u96 96),Z922,Z922⟩,⟨(R (R Z1884 u108 108) u116 116),(R (R (R Z5543 u23 23) u87 87) u96 96),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u49 Z2694 49),(R (R Z6682 u116 116) u122 122),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4172 u78 78),(R Z7813 u122 122),(R Z297 u78 78)⟩,⟨Z1111,(R Z5060 u78 78),Z1111,Z1111⟩,⟨Z2047,Z5662,Z2047,Z2047⟩,⟨Z2963,(R Z6875 u116 116),Z2963,Z2963⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨(R u92 Z1336 92),Z5196,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2224 43),Z5797,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3357,(R (R Z7086 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R (R Z7389 u16 16) u116 116),Z35⟩,⟨(R Z693 u16 16),(R (R Z4825 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5396,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6318,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z188,Z3878,(R (R Z7654 u30 30) u94 94),Z188⟩,⟨(R Z984 u87 87),(R (R (R Z4969 u23 23) u87 87) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1953,(R (R Z5570 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u56 Z2750 56),Z6745,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z341,Z4246,Z341,Z341⟩,⟨(R Z1145 u94 94),(R Z5094 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2064,Z5696,Z2064,Z2064⟩,⟨(R u109 Z3137 109),(R Z6925 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z474,(R Z4558 u96 96),Z474,Z474⟩,⟨(R Z1412 u123 123),Z5235,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2300 45),Z5856,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,Z7155,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,Z7431,(R u65 Z67 65)⟩,⟨Z764,(R Z4860 u96 96),Z764,Z764⟩,⟨Z1778,Z5438,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6474 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4004,(R (R Z7697 u30 30) u94 94),(R u65 Z231 65)⟩,⟨(R u92 Z1017 92),(R Z4992 u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1980,(R Z5598 u96 96),Z1980,Z1980⟩,⟨Z2787,(R Z6788 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z366,(R (R (R Z4382 u23 23) u87 87) u96 96),Z366,Z366⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z5128 u78 78) u96 96),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R Z2096 u120 120),Z5727,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 Z3198 128),Z6975,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4620,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1489 u30 30),Z5262,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2321 109),Z6018,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R (R (R Z7260 u30 30) u94 94) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R Z7480 u116 116),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4913 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R Z5523 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z4114,(R (R Z7784 u30 30) u94 94),Z268⟩,⟨Z1077,(R Z5016 u96 96),Z1077,Z1077⟩,⟨Z1996,Z5627,Z1996,Z1996⟩,⟨(R u56 Z2847 56),(R Z6834 u116 116),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z390,(R (R Z4420 u23 23) u87 87),Z390,Z390⟩,⟨Z1290,(R Z5158 u78 78),Z1290,Z1290⟩,⟨Z2178,(R Z5761 u96 96),Z2178,Z2178⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),Z7031,(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4737 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,Z5301,Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R Z6162 u122 122),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3550,(R Z7312 u16 16),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R (R Z7366 u16 16) u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u45 Z628 45),Z4783,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1623 u87 87) u96 96),Z5351,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R Z2457 u16 16),(R Z6262 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z174,Z3832,(R (R Z7598 u30 30) u94 94),Z174⟩,⟨Z927,Z4951,Z927,Z927⟩,⟨(R (R Z1889 u108 108) u116 116),(R (R (R Z5549 u23 23) u87 87) u96 96),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R u113 Z2713 113),Z6716,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,(R (R Z4200 u23 23) u87 87),(R Z7833 u116 116),Z305⟩,⟨Z1124,(R Z5066 u78 78),Z1124,Z1124⟩,⟨Z2051,(R Z5666 u96 96),Z2051,Z2051⟩,⟨(R Z2970 u60 60),Z6889,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4530,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5208 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z5810,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7399,(R u1 Z39 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4836,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1754,Z5417,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z192,Z3882,(R (R (R Z7658 u30 30) u94 94) u122 122),Z192⟩,⟨Z989,(R (R Z4973 u23 23) u87 87),Z989,Z989⟩,⟨Z1962,(R (R Z5576 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2769,(R Z6767 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4260 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1212,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z1212,Z1212⟩,⟨(R u56 Z2068 56),Z5707,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u109 Z3145 109),(R (R Z6930 u16 16) u122 122),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z483,(R Z4563 u96 96),Z483,Z483⟩,⟨(R u92 Z1447 92),Z5241,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2308 45),Z5923,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3452,(R Z7164 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R (R Z7454 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z775,(R Z4867 u96 96),Z775,Z775⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R (R Z6498 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4044,(R (R Z7769 u30 30) u94 94),(R u65 Z239 65)⟩,⟨(R u92 Z1023 92),Z5001,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1984,Z5606,Z1984,Z1984⟩,⟨(R u56 Z2795 56),Z6795,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4392 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5137 u78 78),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2102,Z5736,Z2102,Z2102⟩,⟨(R Z3234 u64 64),Z6979,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4670,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1503,(R Z5268 u96 96),Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z6070,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,Z7279,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7507 u116 116),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1852,(R (R Z5527 u23 23) u87 87),Z1852,Z1852⟩,⟨(R u49 Z2591 49),(R (R (R Z6596 u30 30) u94 94) u122 122),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z272,(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R (R (R Z7789 u30 30) u94 94) u116 116) u122 122),Z272⟩,⟨(R Z1091 u87 87),Z5028,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2020,Z5638,Z2020,Z2020⟩,⟨(R u56 Z2856 56),(R (R (R Z6851 u30 30) u94 94) u116 116),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z394,Z4465,Z394,Z394⟩,⟨Z1301,(R Z5166 u78 78),Z1301,Z1301⟩,⟨(R Z2203 u108 108),(R Z5768 u96 96),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3322,(R Z7056 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R Z587 u16 16),Z4743,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1578,Z5312,Z1578,Z1578⟩,⟨(R u109 Z2357 109),Z6186,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3559,(R (R (R Z7323 u16 16) u30 30) u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R (R Z7372 u16 16) u116 116),(R u65 Z26 65)⟩,⟨(R u109 Z657 109),(R (R Z4813 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5368,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u128 Z2475 128),(R Z6278 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z179,Z3861,(R (R Z7602 u30 30) u94 94),Z179⟩,⟨Z932,Z4957,Z932,Z932⟩,⟨Z1913,(R (R Z5558 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2720 113),Z6724,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4212,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1131,(R Z5072 u78 78),Z1131,Z1131⟩,⟨(R u56 Z2055 56),Z5678,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u45 Z3108 45),(R Z6896 u116 116),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨(R Z1383 u28 28),(R (R Z5224 u23 23) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2243 43),Z5822,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3392,Z7114,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7406 u116 116),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z4841,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,(R (R (R Z5421 u23 23) u87 87) u96 96),Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z6390,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,Z7670,(R u1 Z200 1)⟩,⟨Z995,Z4980,Z995,Z995⟩,⟨Z1967,Z5587,Z1967,Z1967⟩,⟨Z2779,(R (R Z6774 u16 16) u116 116),Z2779,Z2779⟩⟩,⟨⟨Z353,Z4366,Z353,Z353⟩,⟨(R u56 Z1217 56),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2079,(R Z5711 u96 96),Z2079,Z2079⟩,⟨Z3153,(R Z6941 u116 116),Z3153,Z3153⟩⟩,⟨⟨Z495,(R Z4582 u96 96),Z495,Z495⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5248 u96 96),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2312 45),Z5972,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3458,(R Z7185 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R (R Z7458 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z812,Z4887,Z812,Z812⟩,⟨Z1807,(R (R (R Z5511 u23 23) u87 87) u96 96),Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R (R Z6570 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z255,Z4056,(R (R Z7773 u30 30) u94 94),Z255⟩,⟨(R u92 Z1032 92),Z5006,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1988,(R Z5610 u96 96),Z1988,Z1988⟩,⟨(R (R Z2835 u87 87) u120 120),Z6803,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z382,(R (R Z4400 u23 23) u87 87),Z382,Z382⟩,⟨Z1267,(R (R Z5148 u78 78) u96 96),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5745,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z3239 128),(R (R (R Z7004 u30 30) u94 94) u116 116),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4689,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,(R Z5272 u96 96),Z1509,Z1509⟩,⟨Z2329,(R Z6106 u16 16),Z2329,Z2329⟩,⟨Z3505,(R (R (R Z7298 u16 16) u30 30) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z149,Z3773,(R Z7517 u116 116),Z149⟩,⟨Z894,Z4926,Z894,Z894⟩,⟨Z1859,(R (R Z5533 u23 23) u87 87),Z1859,Z1859⟩,⟨(R (R Z2626 u116 116) u123 123),Z6618,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z283,(R Z4144 u78 78),Z7797,Z283⟩,⟨Z1096,Z5040,Z1096,Z1096⟩,⟨Z2029,Z5646,Z2029,Z2029⟩,⟨(R (R u56 Z2864 56) u64 64),Z6856,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z398,(R Z4474 u96 96),Z398,Z398⟩,⟨Z1306,(R Z5172 u78 78),Z1306,Z1306⟩,⟨(R u43 Z2212 43),(R Z5777 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3326,(R Z7062 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1585,(R (R Z5329 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u109 Z2363 109),Z6210,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3575,(R (R (R Z7334 u16 16) u30 30) u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R (R Z7383 u16 16) u116 116),(R u65 Z30 65)⟩,⟨(R u109 Z664 109),(R (R Z4818 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5377 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6302,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z3874,Z7620,Z184⟩,⟨(R Z958 u23 23),Z4965,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5564 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2736 56),Z6734,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z330,Z4229,Z330,Z330⟩,⟨Z1140,(R Z5082 u78 78),Z1140,Z1140⟩,⟨Z2060,Z5686,Z2060,Z2060⟩,⟨(R u45 Z3117 45),(R Z6917 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z466,Z4552,Z466,Z466⟩,⟨(R u92 Z1389 92),(R (R Z5229 u23 23) u87 87),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2249 43),Z5842,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3415,(R (R (R Z7140 u30 30) u94 94) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R (R Z7425 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z753,(R Z4849 u96 96),Z753,Z753⟩,⟨Z1774,(R (R Z5426 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R (R Z6458 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3982,(R Z7678 u116 116),(R u65 Z221 65)⟩,⟨Z1002,Z4986,Z1002,Z1002⟩,⟨Z1973,Z5592,Z1973,Z1973⟩,⟨(R Z2783 u120 120),Z6781,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z359,(R (R Z4375 u23 23) u87 87),Z359,Z359⟩,⟨(R u56 Z1221 56),(R Z5115 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2086,Z5718,Z2086,Z2086⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6954 u116 116),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4600,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1466,Z5253,Z1466,Z1466⟩,⟨(R u109 Z2316 109),(R (R Z5996 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,Z7235,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,Z7471,(R u65 Z115 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u107 Z1827 107),(R (R Z5519 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R (R Z6580 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,(R Z4084 u96 96),(R (R Z7778 u30 30) u94 94),Z261⟩,⟨(R Z1065 u23 23),(R Z5012 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1992,(R Z5616 u96 96),Z1992,Z1992⟩,⟨(R u56 Z2841 56),Z6823,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z386,(R (R Z4414 u23 23) u87 87),Z386,Z386⟩,⟨Z1283,(R (R Z5152 u78 78) u96 96),Z1283,Z1283⟩,⟨Z2169,(R Z5754 u96 96),Z2169,Z2169⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7010,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4706,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),Z5285,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z6134 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3522,(R (R Z7302 u16 16) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3810,(R (R Z7535 u30 30) u94 94),Z159⟩,⟨Z907,Z4935,Z907,Z907⟩,⟨Z1864,(R (R Z5537 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2681,Z6658,Z2681,Z2681⟩⟩,⟨⟨Z292,(R Z4160 u78 78),Z7804,Z292⟩,⟨Z1102,Z5049,Z1102,Z1102⟩,⟨Z2041,Z5655,Z2041,Z2041⟩,⟨(R u113 Z2937 113),(R Z6869 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z402,Z4492,Z402,Z402⟩,⟨Z1317,(R Z5185 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2218 43),(R Z5788 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3339,Z7068,Z3339,Z3339⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4770 u23 23) u87 87),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1610,(R (R Z5334 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6226 u122 122),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3591,(R Z7339 u16 16),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37103 ok37103)
