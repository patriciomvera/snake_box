import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s25773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 10994736881380117200906) (lf 954868679756480558) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 110514274869385) (lf 1153014972222357512) (lf 110514274869385) (lf 110514274869385)) (lf 13429788193594314408036)) (node (node (lf 11476787339) (lf 954868685058244672) (lf 11476787339) (lf 11476787339)) (node (lf 12685041813) (lf 131953878499386) (lf 12685041813) (lf 12685041813)) (node (lf 1744981) (lf 7010555459613533536270) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 10268893319) (lf 8264961083723387158552) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 136353267253326) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827019) (lf 1153025969620500522) (lf 1827019) (lf 1827019)) (lf 14020088513050675347548)) (node (node (lf 10805829785) (lf 8855355976573503766558) (lf 10805829785) (lf 10805829785)) (node (lf 105565935583390) (lf 122608701145156) (lf 105565935583390) (lf 105565935583390)) (lf 7315693605) (lf 3195173))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 1062952877965025444) (lf 1117015860944044078) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893197963) (lf 765690004797243404) (lf 13893197963) (lf 13893197963)) (lf 139104127393965)) (node (node (lf 113260302033034) (lf 1008918479804039244) (lf 113260302033034) (lf 113260302033034)) (node (lf 1098981675520901284) (lf 8855392024062220468288) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 103367511432038938879508502) (lf 1153055654555844622) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712114405)) (node (node (lf 88520954912905) (lf 8265069170114444247064) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029082) (lf 138553498501216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 1153052358302613552) (lf 15101305045) (lf 15101305045)) (lf 141304224751841)) (node (node (lf 1466531) (lf 138549069316126) (lf 1466531) (lf 1466531)) (node (lf 106115691323553) (lf 950367284923760682) (lf 106115691323553) (lf 106115691323553)) (lf 7047274567) (lf 3244337))) (node (node (node (lf 13221798021) (lf 107213927677976) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 105565330604086) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 1071950177184858124) (lf 7449731087) (lf 7449731087)) (lf 131957436235982)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 113263120072776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 140749837697080) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 1269907) (lf 900814494077878302) (lf 1269907) (lf 1269907)) (node (lf 16980091067) (lf 116009885581324) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457348696) (lf 1153029269363392572) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3252619)) (node (node (lf 10847144907794593103878) (lf 918844286689706056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 140750105501756) (lf 614467) (lf 614467)) (lf 13282160193960349040712) (lf 3277117))) (node (node (node (lf 4899151881) (lf 1597612) (lf 4899151881) (lf 4899151881)) (node (lf 11289668611578869858322) (lf 7379562422871689527354) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 925775) (lf 140753058463756) (lf 925775) (lf 925775)) (lf 132507192107185)) (node (node (lf 10268876933) (lf 837764098891923480) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 116561923440716) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 1153014974101405732) (lf 16711950553) (lf 16711950553)) (lf 9445854497302812360920)) (node (node (lf 120958896832666) (lf 7527109338470707314718) (lf 120958896832666) (lf 120958896832666)) (node (lf 35738356244527) (lf 1004392886386851854) (lf 35738356244527) (lf 35738356244527)) (lf 1876131) (lf 3178773)) (node (node (lf 15637815461) (lf 16107536496) (lf 15637815461) (lf 15637815461)) (node (lf 8412634141899923931268) (lf 1062924286097981448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449976939) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 1053944578930204834) (lf 1117002666804314158) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 972888033719779464) (lf 1153018270757289992) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507057873069)) (node (node (lf 1207006482449645572) (lf 1080971125838446656) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443138197) (lf 7822320312737077985344) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632852) (lf 8781442890692871716878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727597867123)) (node (node (lf 10671546503) (lf 7822257240352062128152) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 9298167936022699835476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056403) (lf 1153019372953288752) (lf 2056403) (lf 2056403)) (lf 14020088509751603462204)) (node (node (lf 12953329817) (lf 113260301500446) (lf 12953329817) (lf 12953329817)) (node (lf 35738356260921) (lf 17181696160) (lf 35738356260921) (lf 35738356260921)) (lf 15906709733) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994343) (lf 1135043453861691438) (lf 34637904994343) (lf 34637904994343)) (node (lf 7315497029) (lf 1044913185854963724) (lf 7315497029) (lf 7315497029)) (lf 9298240007368015970476)) (node (node (lf 3288457229) (lf 13690830915) (lf 3288457229) (lf 3288457229)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 140748898172970) (lf 2023641) (lf 2023641)) (lf 16443547861)) (node (node (lf 101715631349897) (lf 8855392002071987912728) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 8707718984583891894322) (lf 14832804045) (lf 14832804045)) (lf 141304224555201)) (node (node (lf 1315106069256880132) (lf 900819992575541302) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115557105825) (lf 1098994318964588586) (lf 106115557105825) (lf 106115557105825)) (lf 6912794663) (lf 3309875))) (node (node (node (lf 2617368583) (lf 1080971123154092056) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 9298077847537477845046) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 882802288551657484) (lf 131405532684431) (lf 131405532684431)) (lf 7584211053)) (node (node (lf 46730922074131) (lf 16107462768) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515577) (lf 8855446071655795523656) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 140750643003460) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164280)) (node (node (lf 10671579275) (lf 11544018974) (lf 10671579275) (lf 10671579275)) (node (lf 12953559213) (lf 122607894986764) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191840) (lf 1153055657642852412) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326211)) (node (node (lf 127005875298439) (lf 1008918478260535372) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 1071979319612260414) (lf 1613893) (lf 1613893)) (lf 136904835915977) (lf 3440961))) (node (node (node (lf 13490004103) (lf 1008906383028650038) (lf 13490004103) (lf 13490004103)) (node (lf 12550856883) (lf 9298059835337991585850) (lf 12550856883) (lf 12550856883)) (node (lf 794701) (lf 140748226936846) (lf 794701) (lf 794701)) (lf 141303419347177)) (node (node (lf 1745045) (lf 1080958478770372632) (lf 1745045) (lf 1745045)) (node (lf 12416639129) (lf 123158993305676) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 1153025969217847332) (lf 16711884953) (lf 16711884953)) (lf 9445854497302006923448)) (node (node (lf 10551960965571011592206) (lf 9297996769550045495326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356146207) (lf 1004403881503293454) (lf 35738356146207) (lf 35738356146207)) (lf 1990891) (lf 3375385)) (node (node (lf 15637881009) (lf 864791188308672558) (lf 15637881009) (lf 15637881009)) (node (lf 15503794375) (lf 6124958618387998687240) (lf 15503794375) (lf 15503794375)) (lf 7181262891) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 1117004865827602478) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044953874296242312) (lf 8560145008904202862600) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104396091621)) (node (node (lf 3154370575) (lf 13087801408) (lf 3154370575) (lf 3154370575)) (node (lf 12416491669) (lf 7600977398250670227520) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 1153022669206519822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936103172250681444)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (node (lf 138001528627387) (lf 131955623329876) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056347) (lf 1153024870511509552) (lf 2056347) (lf 2056347)) (lf 139105067245805)) (node (node (lf 1008911880453079192) (lf 116558836432926) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806208975238779568176) (lf 1004399485067329574) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443613413) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 61027123601455) (lf 7527109351664846848054) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886871749) (lf 17181179916) (lf 130305886871749) (lf 130305886871749)) (lf 62129856700463)) (node (node (lf 401423) (lf 1080980469741125716) (lf 401423) (lf 401423)) (node (lf 93696104730989123407855638) (lf 136352327729216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 1062946279820984368) (lf 1728663) (lf 1728663)) (lf 8121147495)) (node (node (lf 7969822186296669536392) (lf 9298167903037351002136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 173731159187514) (lf 950352988990685192) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810637) (lf 1153024871048380472) (lf 1810637) (lf 1810637)) (lf 141303419248833)) (node (node (lf 1351813) (lf 12215222326) (lf 1351813) (lf 1351813)) (node (lf 141300197630113) (lf 1004407182319927344) (lf 141300197630113) (lf 141300197630113)) (lf 15638257831) (lf 3506487))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 9298113876334496874550) (lf 7583834161) (lf 7583834161)) (node (lf 1071978770998018190) (lf 140749299908620) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7584210993)) (node (node (lf 1243039678052057092) (lf 774706007527112728) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023577) (lf 131954818023496) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 1071986464424575084) (lf 8120901705) (lf 8120901705)) (lf 141303956300021)) (node (node (lf 10805797013) (lf 10603577374) (lf 10805797013) (lf 10805797013)) (node (lf 139101174472877) (lf 122608700391436) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 1153051259730493502) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 12416589991) (lf 1008922876307046484) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115941660810297348) (lf 1071986467847127148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145189) (lf 3178821))) (node (node (node (lf 13490135177) (lf 918836589504331834) (lf 13490135177) (lf 13490135177)) (node (lf 16308986035) (lf 7822347331036307374138) (lf 16308986035) (lf 16308986035)) (node (lf 925769) (lf 1153011674090078222) (lf 925769) (lf 925769)) (lf 9445818464107210014896)) (node (node (lf 2080579607) (lf 918817891967942680) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 136353133035596) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 1153025969352065062) (lf 679963) (lf 679963)) (lf 16980599027)) (node (node (lf 88521357615247) (lf 9298023791147809767454) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638307647519) (lf 140752454795278) (lf 34638307647519) (lf 34638307647519)) (lf 1990819) (lf 3522841)) (node (node (lf 1044936280432230564) (lf 12214255662) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646665) (lf 8559928836122088685576) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3228021) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1008922871206674478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 1153051256106614792) (lf 13893214411) (lf 13893214411)) (lf 139104396091565)) (node (node (lf 113810124955783) (lf 13423108168) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443220133) (lf 9298077853035035983936) (lf 16443220133) (lf 16443220133)) (node (lf 729111) (lf 1153029266276384782) (lf 729111) (lf 729111)) (lf 16980549875)) (node (node (lf 10330573028832560988180) (lf 109961363914776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 102816351084699) (lf 9150666047623862812768) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389402717) (lf 8560172052492199690288) (lf 8389402717) (lf 8389402717)) (lf 9445872513899808129212)) (node (node (lf 417827) (lf 123155906297886) (lf 417827) (lf 417827)) (node (lf 1441187618913452080) (lf 950360687853895722) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443547813) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 9297996782744185028662) (lf 61026049810471) (lf 61026049810471)) (node (lf 129756131049668) (lf 1044926379994693644) (lf 129756131049668) (lf 129756131049668)) (lf 1080995317913796814)) (node (node (lf 401417) (lf 1080987068958376032) (lf 401417) (lf 401417)) (node (lf 105015642841255) (lf 8855355999663247949896) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 846777895753318456) (lf 2023623) (lf 2023623)) (lf 16712130743)) (node (node (lf 2080595987) (lf 136349643374616) (lf 2080595987) (lf 2080595987)) (node (lf 12953559227) (lf 122605478772748) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 1153051259327840312) (lf 1843423) (lf 1843423)) (lf 1157563658807279808)) (node (node (lf 1368103) (lf 1080966176693944378) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 140752455073840) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9076870068535266164902) (lf 3391803))) (node (node (node (lf 11208417415) (lf 100067102187574) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607917) (lf 123157516910646) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510207049) (lf 140750239547404) (lf 6510207049) (lf 6510207049)) (lf 7584161841)) (node (node (lf 14295408787) (lf 8264852997332330070040) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732695576) (lf 8265069198701746569292) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 14564368585) (lf 140753864228980) (lf 14564368585) (lf 14564368585)) (lf 141303956283609)) (node (node (lf 14832607393) (lf 8264961087021922041886) (lf 14832607393) (lf 14832607393)) (node (lf 2072765) (lf 134155384815628) (lf 2072765) (lf 2072765)) (node (lf 1892581) (lf 1153055658179723332) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 15637880999) (lf 1117015864433901664) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853765) (lf 765686706262343688) (lf 117111478853765) (lf 117111478853765)) (lf 16712081641) (lf 3342661))) (node (node (node (lf 2885787659) (lf 12483584058) (lf 2885787659) (lf 2885787659)) (node (lf 12685090995) (lf 9298113878533520130106) (lf 12685090995) (lf 12685090995)) (node (lf 1745107) (lf 8560054940210190172174) (lf 1745107) (lf 1745107)) (lf 1153054011597586608)) (node (node (lf 2080563207) (lf 1134990677302951960) (lf 2080563207) (lf 2080563207)) (node (lf 16711622809) (lf 9298167932724164952142) (lf 16711622809) (lf 16711622809)) (node (lf 1810643) (lf 1153019372550635562) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 8191075032088930599054) (lf 9150485867354883948574) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309471) (lf 122607358967856) (lf 105015911309471) (lf 105015911309471)) (lf 7047258181) (lf 3473695)) (node (node (lf 1044936280432214152) (lf 1116994970222805038) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7047028805) (lf 792721504474628104) (lf 7047028805) (lf 7047028805)) (lf 16846250155) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 155653) (lf 155653)) (node (lf 102815948431499) (lf 1008911876090232878) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 6936768480020026228744) (lf 128106595147913) (lf 128106595147913)) (lf 13429734148749317144652)) (node (node (lf 13624270987) (lf 954870336271843392) (lf 13624270987) (lf 13624270987)) (node (lf 16443220147) (lf 9298276008120105762874) (lf 16443220147) (lf 16443220147)) (node (lf 64327135043605) (lf 7231916388498450808846) (lf 64327135043605) (lf 64327135043605)) (lf 16846315699)) (node (node (lf 12282175639) (lf 9297978751853001097240) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 138552290541646) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056415) (lf 1153029268155433002) (lf 2056415) (lf 2056415)) (lf 14020088513050675347516)) (node (node (lf 12953329823) (lf 9150503881753393463326) (lf 12953329823) (lf 12953329823)) (node (lf 105565935550622) (lf 127558315409512) (lf 105565935550622) (lf 105565935550622)) (lf 7852564549) (lf 3227941))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 1135030259721961518) (lf 26941189349415) (lf 26941189349415)) (node (lf 8634004080183119200394) (lf 792711602964119564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9298240007368016167116)) (node (node (lf 113260302033030) (lf 1080976073842098252) (lf 113260302033030) (lf 113260302033030)) (node (lf 1098981675520901268) (lf 9298113881832055013440) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1777875) (lf 140748226986004) (lf 1777875) (lf 1777875)) (lf 16712114389)) (node (node (lf 119307817394325) (lf 9150512885654113337368) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227824150619963546) (lf 9298276037806919712880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 1153055656837546032) (lf 15101305037) (lf 15101305037)) (lf 141304224751809)) (node (node (lf 1351717) (lf 102266124582958) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 1044951123436044330) (lf 141300197744817) (lf 141300197744817)) (lf 7047274535) (lf 3162419))) (node (node (node (lf 1105927) (lf 918841536568459288) (lf 1105927) (lf 1105927)) (node (lf 61027123585039) (lf 8265042165009354391606) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717255) (lf 140748897206284) (lf 131405532717255) (lf 131405532717255)) (lf 131407344877774)) (node (node (lf 12013707411) (lf 1117024659922944112) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8265096218100487585864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 855787294031331388) (lf 6510288981) (lf 6510288981)) (lf 66528306077753)) (node (node (lf 1269899) (lf 1008900885134966814) (lf 1269899) (lf 1269899)) (node (lf 12685107373) (lf 122606955347980) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441441) (lf 1153049060572987452) (lf 141302345441441) (lf 141302345441441)) (lf 3260675)) (node (node (lf 10847144912192639614982) (lf 1080973873275338824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 140751649865788) (lf 1614019) (lf 1614019)) (lf 13282196222757368004680) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 107215269134382) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11289920815357227327522) (lf 8265006138411358617658) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510190665) (lf 1071986461069115404) (lf 6510190665) (lf 6510190665)) (lf 141303419363561)) (node (node (lf 14295441557) (lf 918828892184739864) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 8855446073854818779212) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 1153018272636338212) (lf 15101272217) (lf 15101272217)) (lf 9445854497302812360888)) (node (node (lf 120958896783508) (lf 7822257243650597011486) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738356244511) (lf 1004393985898496014) (lf 35738356244511) (lf 35738356244511)) (lf 1925351) (lf 3277077)) (node (node (lf 12416491657) (lf 16644407416) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 1071931485486940168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742795) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 13422362670) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044945627757707400) (lf 1153019370268934152) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127639757)) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 12685090981) (lf 9150485886046581620800) (lf 12685090981) (lf 12685090981)) (node (lf 102762974726246480931749908) (lf 1153018271159943182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727329415253)) (node (node (lf 12282224791) (lf 8264979098121896673304) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 123159530176596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 8560118009296671146032) (lf 1728667) (lf 1728667)) (lf 141304224768245)) (node (node (lf 15100813465) (lf 8265096195010743402526) (lf 15100813465) (lf 15100813465)) (node (lf 35738356260913) (lf 950352990869733412) (lf 35738356260913) (lf 35738356260913)) (lf 16443580645) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 16643981358) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167947789) (lf 1062927584632881164) (lf 5167947789) (lf 5167947789)) (lf 9298226494919463764140)) (node (node (lf 122893) (lf 13691805772) (lf 122893) (lf 122893)) (node (lf 34638441930803) (lf 123158187999296) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777815) (lf 855780696961564720) (lf 1777815) (lf 1777815)) (lf 9298276040563618513108)) (node (node (lf 6789122479188201341064) (lf 9150539907251877609496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 116009886015530) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353237) (lf 1153025970157371442) (lf 16980353237) (lf 16980353237)) (lf 141303956250849)) (node (node (lf 1315106069256880132) (lf 918834391085056054) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115288670369) (lf 140751649718314) (lf 106115288670369) (lf 106115288670369)) (lf 16040927463) (lf 3326259))) (node (node (node (lf 4764852231) (lf 10200834072) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 112162400469046) (lf 4362477615) (lf 4362477615)) (node (lf 1071978770998051014) (lf 1044931877552914444) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856946225)) (node (node (lf 46730922074117) (lf 16107724912) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558553) (lf 9150593976835685220424) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 1062977066146562152) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 12550660251) (lf 819741997224280094) (lf 12550660251) (lf 12550660251)) (node (lf 1581245) (lf 122608163454988) (lf 1581245) (lf 1581245)) (node (lf 1153045214564941984) (lf 8560172060188781084734) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3350935)) (node (node (lf 1035927981061849222) (lf 1080976072298594380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 140751649882174) (lf 46734412161093) (lf 46734412161093)) (lf 16712016103) (lf 3506497))) (node (node (node (lf 10268778629) (lf 1135014320695902262) (lf 10268778629) (lf 10268778629)) (node (lf 12282388627) (lf 109963645616186) (lf 12282388627) (lf 12282388627)) (node (lf 925773) (lf 6493992582353198022670) (lf 925773) (lf 925773)) (lf 132507057856689)) (node (node (lf 14295408773) (lf 1116987275789402136) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 9150666036628746534988) (lf 16711622839) (lf 16711622839)) (node (lf 9150593986187708924056) (lf 1153052357497307172) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 9445854496202495295672)) (node (node (lf 10551960982613777399830) (lf 102265185058846) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148527) (lf 1004407180038225934) (lf 34638576148527) (lf 34638576148527)) (lf 1925315) (lf 3408153)) (node (node (lf 15637815433) (lf 954863182198259758) (lf 15637815433) (lf 15637815433)) (node (lf 13490512007) (lf 6272532570977943535624) (lf 13490512007) (lf 13490512007)) (lf 16040960235) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 1135019264605519918) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1153025967338799112) (lf 1663051) (lf 1663051)) (lf 132507057823949)) (node (node (lf 5301854223) (lf 918844288233209928) (lf 5301854223) (lf 5301854223)) (node (lf 16443187365) (lf 8265060184905422045248) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 1153024868229808142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724918087124272316500)) (node (node (lf 31337759285257) (lf 9150449835259330035736) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 9298276022413756923988) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 7231979457584931782704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719085)) (node (node (lf 303139) (lf 8855446048566051340318) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1004407181648838694) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 7822257256844736544822) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 792723697592205324) (lf 130306960629957) (lf 130306960629957)) (lf 110620845065368920025317422)) (node (node (lf 3288440841) (lf 1117009266760155220) (lf 3288440841) (lf 3288440841)) (node (lf 93696104703966975552176150) (lf 138551351017536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827015) (lf 1071953479075741744) (lf 1827015) (lf 1827015)) (lf 8121147447)) (node (node (lf 7969822190145161576584) (lf 123155503644696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 173731159212093) (lf 1004407179635572744) (lf 173731159212093) (lf 173731159212093)) (node (lf 2072797) (lf 7231979461982978293816) (lf 2072797) (lf 2072797)) (lf 1157563659344281824)) (node (node (lf 1876133) (lf 900822191598796858) (lf 1876133) (lf 1876133)) (node (lf 7121298999747529801888) (lf 1062965522348212272) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040911015) (lf 3211577))) (node (node (node (lf 13355786375) (lf 954870333990141982) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667154990) (lf 116560447045686) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8781650092016033906830) (lf 140749434142732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584194665)) (node (node (lf 10268876947) (lf 711652307095502872) (lf 10268876947) (lf 10268876947)) (node (lf 1405158271937331224) (lf 9298276015816687157320) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5973286937) (lf 1099008062188847212) (lf 5973286937) (lf 5973286937)) (lf 141303956300009)) (node (node (lf 12684894363) (lf 6863008537417445982238) (lf 12684894363) (lf 12684894363)) (node (lf 16980123837) (lf 127558314950668) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1153052359242137662) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 11879637129) (lf 1080980470345105492) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 639585914816921608) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712016101) (lf 3195205))) (node (node (node (lf 900803497552822404) (lf 918836583665786938) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 133603213631667) (lf 113262180548666) (lf 133603213631667) (lf 133603213631667)) (node (lf 925793) (lf 7010510423617259749390) (lf 925793) (lf 925793)) (lf 1085498367919587504)) (node (node (lf 1677910023) (lf 954846689523777560) (lf 1677910023) (lf 1677910023)) (node (lf 16711688377) (lf 138552156323916) (lf 16711688377) (lf 16711688377)) (node (lf 1007643) (lf 1153052357631524902) (lf 1007643) (lf 1007643)) (lf 16980599019)) (node (node (lf 88521357582479) (lf 105563719991326) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691405495) (lf 950352989795991572) (lf 106115691405495) (lf 106115691405495)) (lf 8929278100447367282850) (lf 3359007)) (node (node (lf 1044931881714614408) (lf 864793387331960878) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259987013) (lf 8707502788712033533960) (lf 57729259987013) (lf 57729259987013)) (lf 16846282987) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 1135023662652096558) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772262603) (lf 1153052355618258952) (lf 15772262603) (lf 15772262603)) (lf 132507057627309)) (node (node (lf 86871016292486) (lf 13423370312) (lf 86871016292486) (lf 86871016292486)) (node (lf 16443220117) (lf 112163071557696) (lf 16443220117) (lf 16443220117)) (node (lf 974931) (lf 8707908115977032499214) (lf 974931) (lf 974931)) (lf 16443662549)) (node (node (lf 84628054252196339615170568) (lf 7600977376260437671960) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 131956428636256) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 1153029268558086192) (lf 6241820749) (lf 6241820749)) (lf 9335178535360133824700)) (node (node (lf 1351843) (lf 9298239963929923944478) (lf 1351843) (lf 1351843)) (node (lf 106115691421857) (lf 950362886877184042) (lf 106115691421857) (lf 106115691421857)) (lf 15369543845) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585067) (lf 102266795671606) (lf 61027123585067) (lf 61027123585067)) (node (lf 129757137707210) (lf 1071947978161569804) (lf 129757137707210) (lf 129757137707210)) (lf 131957436268774)) (node (node (lf 1225005487863463944) (lf 1117015865977405536) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 105015642742935) (lf 9298077857433082495048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 855785095008075832) (lf 1630359) (lf 1630359)) (lf 16577880247)) (node (node (lf 2080595979) (lf 138548666662936) (lf 2080595979) (lf 2080595979)) (node (lf 139101174472891) (lf 14966587404) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 1153052358839484472) (lf 1827023) (lf 1827023)) (lf 1157561459784024256)) (node (node (lf 56628540203047) (lf 1116994973712973882) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602263833815416992) (lf 950363986925699122) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1908841) (lf 3440955))) (node (node (node (lf 13356032135) (lf 107214598930486) (lf 13356032135) (lf 13356032135)) (node (lf 16174817457) (lf 131953610063926) (lf 16174817457) (lf 16174817457)) (node (lf 647241) (lf 140750642249740) (lf 647241) (lf 647241)) (lf 13577312605488510992432)) (node (node (lf 10268876933) (lf 86871619387416) (lf 10268876933) (lf 10268876933)) (node (lf 12953526455) (lf 8855365009061525962828) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 6272640672762163413028) (lf 16711885013) (lf 16711885013)) (lf 141303956283577)) (node (node (lf 103364831690900) (lf 9297978755151535980574) (lf 103364831690900) (lf 103364831690900)) (node (lf 16980091053) (lf 17181597708) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1153052362060709992) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 15637733513) (lf 1135030262943416416) (lf 15637733513) (lf 15637733513)) (node (lf 125908377247941) (lf 792708304429219848) (lf 125908377247941) (lf 125908377247941)) (lf 16175145161) (lf 3293515))) (node (node (node (lf 2885804043) (lf 13087752250) (lf 2885804043) (lf 2885804043)) (node (lf 12416606373) (lf 116560715481146) (lf 12416606373) (lf 12416606373)) (node (lf 1728707) (lf 8781415869095107444750) (lf 1728707) (lf 1728707)) (lf 7852679219)) (node (node (lf 3691241495) (lf 10200924184) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 123159127523406) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 8707709972986590625834) (lf 1810635) (lf 1810635)) (lf 1135045111048913082)) (node (node (lf 8191210140627843104918) (lf 9298059819944828796958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299327646) (lf 122607895838776) (lf 864796144299327646) (lf 864796144299327646)) (lf 7047258149) (lf 3490079)) (node (node (lf 1400875) (lf 1135009369000722478) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 846764700003172360) (lf 4899512329) (lf 4899512329)) (lf 15772246187) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 1116998268757737518) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 7231916385199915925512) (lf 128106595131529) (lf 128106595131529)) (lf 13429788193594314358860)) (node (node (lf 13624500363) (lf 1008911880586788928) (lf 13624500363) (lf 13624500363)) (node (lf 12013838485) (lf 136351925076026) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632900) (lf 8560081961807954444302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9224480056519836713138)) (node (node (lf 10671546515) (lf 100065759117336) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 8855446078252865290324) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 1153052357899960362) (lf 1826971) (lf 1826971)) (lf 14020088513050675216444)) (node (node (lf 15100813471) (lf 9298077834343338311710) (lf 15100813471) (lf 15100813471)) (node (lf 105015844192414) (lf 129757338665068) (lf 105015844192414) (lf 105015844192414)) (lf 7852564517) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 15033172014) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 828740400519954444) (lf 1679437) (lf 1679437)) (lf 9298240007368016167084)) (node (node (lf 927828394254614662) (lf 13690830883) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675118133396) (lf 116561118134336) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1827033) (lf 1153024868632461332) (lf 1827033) (lf 1827033)) (lf 16980549861)) (node (node (lf 101715094446217) (lf 113259898847256) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224218816401005428890) (lf 136355548954736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980386013) (lf 8707709977384637136946) (lf 16980386013) (lf 16980386013)) (lf 141304224686305)) (node (node (lf 160531180961796) (lf 1409070) (lf 160531180961796) (lf 160531180961796)) (node (lf 141300197744801) (lf 1062965521945559082) (lf 141300197744801) (lf 141300197744801)) (lf 7449927719) (lf 3195187))) (node (node (node (lf 1006706695) (lf 954852741401444376) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 109963377180726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 828759092217905164) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 1135039058432458864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9150539933640156676168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 140750106132540) (lf 5973385289) (lf 5973385289)) (lf 66528305946681)) (node (node (lf 1532059) (lf 1080958479173025822) (lf 1532059) (lf 1532059)) (node (lf 139100906021037) (lf 122607358050316) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942040) (lf 1153051259596275772) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293443)) (node (node (lf 12282290311) (lf 1117002670294368328) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 140750105600060) (lf 1630403) (lf 1630403)) (lf 136905372803303) (lf 3375425))) (node (node (node (lf 10268778631) (lf 1597486) (lf 10268778631) (lf 10268778631)) (node (lf 11289920813158002606098) (lf 9298023806540972556346) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7583932489) (lf 140753326931980) (lf 7583932489) (lf 7583932489)) (lf 132507192074417)) (node (node (lf 1220741) (lf 954857689203769368) (lf 1220741) (lf 1220741)) (node (lf 106115288719513) (lf 9150593979034708475980) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711885001) (lf 1153022670682914852) (lf 16711885001) (lf 16711885001)) (lf 9445854497302812229816)) (node (node (lf 120958896832660) (lf 8264979101420431556638) (lf 120958896832660) (lf 120958896832660)) (node (lf 35738356211759) (lf 950352989393338382) (lf 35738356211759) (lf 35738356211759)) (lf 1990887) (lf 3293461)) (node (node (lf 15637717129) (lf 16912842876) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 140746615259144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742763) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 927853678659469358) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 1153024867827154952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127639725)) (node (node (lf 2080497675) (lf 1135014321366990912) (lf 2080497675) (lf 2080497675)) (node (lf 12685090965) (lf 9298059838636526469184) (lf 12685090965) (lf 12685090965)) (node (lf 134704470204565) (lf 1153019370671587342) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867109)) (node (node (lf 12282159239) (lf 9150422813661565763608) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 9150666041026793046100) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056395) (lf 1153022671488221232) (lf 2056395) (lf 2056395)) (lf 141304224768237)) (node (node (lf 15101075617) (lf 9150539910550412492830) (lf 15101075617) (lf 15101075617)) (node (lf 35738356228145) (lf 1004399484933111844) (lf 35738356228145) (lf 35738356228145)) (lf 15638241477) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 16912449582) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315496973) (lf 1071934784021839884) (lf 7315496973) (lf 7315496973)) (lf 9298240007367613317292)) (node (node (lf 3288457225) (lf 13826023502) (lf 3288457225) (lf 3288457225)) (node (lf 31339772796967) (lf 9150666030031676768320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 882802294725836848) (lf 1728711) (lf 1728711)) (lf 2023543)) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 173727132655674) (lf 122604673400840) (lf 173727132655674) (lf 173727132655674)) (node (lf 1810645) (lf 7010609525898806263864) (lf 1810645) (lf 1810645)) (lf 141303956250817)) (node (node (lf 1417381) (lf 1008906383632629814) (lf 1417381) (lf 1417381)) (node (lf 141300197695665) (lf 140752455024682) (lf 141300197695665) (lf 141300197695665)) (lf 16577798375) (lf 3359031))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 113261912113206) (lf 62126769446959) (lf 62126769446959)) (node (lf 999912930287337614) (lf 1062946276330831884) (lf 999912930287337614) (lf 999912930287337614)) (lf 7584211049)) (node (node (lf 1243006692703223812) (lf 16644595832) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023607) (lf 123158724870216) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 1071984265401319528) (lf 8120967257) (lf 8120967257)) (lf 13872496543862660726840)) (node (node (lf 12550627475) (lf 864777994169073694) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 116011227922444) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564909216) (lf 1153029269497610302) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3547567)) (node (node (lf 11879637157) (lf 13691617356) (lf 11879637157) (lf 11879637157)) (node (lf 46734143692805) (lf 140752455188542) (lf 46734143692805) (lf 46734143692805)) (lf 15638257865) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 13087719478) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308953267) (lf 9150503897146556252218) (lf 16308953267) (lf 16308953267)) (node (lf 7584096329) (lf 8560027918612425900046) (lf 7584096329) (lf 7584096329)) (lf 141303419347121)) (node (node (lf 1237015) (lf 11543969816) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 9298239989218691383372) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007709) (lf 1153018272770555942) (lf 1007709) (lf 1007709)) (lf 2056315)) (node (node (lf 10551960982613777399822) (lf 8265006123018195828766) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 1044957718626762766) (lf 34638576148511) (lf 34638576148511)) (lf 1925283) (lf 3424537)) (node (node (lf 15637880969) (lf 1008906378532012078) (lf 15637880969) (lf 15637880969)) (node (lf 15503843527) (lf 6493893499862860808200) (lf 15503843527) (lf 15503843527)) (lf 16846266603) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 13690830894) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1153029265873731592) (lf 5302231115) (lf 5302231115)) (lf 132507057823917)) (node (node (lf 43433863667727) (lf 927851487487967304) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187349) (lf 8855355995265201438784) (lf 16443187349) (lf 16443187349)) (node (lf 9003002017000365523092) (lf 8781505941087655018510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936101522781798484)) (node (node (lf 10330428896601853558792) (lf 105563317338136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610995) (lf 136353669906516) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321749) (lf 8560145030894435418160) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345131196)) (node (node (lf 319523) (lf 9150593953745941037086) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 950356289807319082) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906676901) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743847) (lf 8264979114614571089974) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472097464516) (lf 1071946878649925644) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192090831)) (node (node (lf 106505) (lf 1135023665269669972) (lf 106505) (lf 106505)) (node (lf 93696104730989123407757334) (lf 7600977402648716738632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 140749300826160) (lf 2023647) (lf 2023647)) (lf 16712130803)) (node (node (lf 7969822190145161560200) (lf 9150666008041444212760) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953559227) (lf 140751649439752) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 8560145035292481929272) (lf 794719) (lf 794719)) (lf 1157563659344281792)) (node (node (lf 11611185285) (lf 954865387127341114) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545776) (lf 1071979318672736304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577781927) (lf 3277113))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 12953460909) (lf 9150593966940080570422) (lf 12953460909) (lf 12953460909)) (node (lf 6510207053) (lf 140749836845068) (lf 6510207053) (lf 6510207053)) (lf 62129722695729)) (node (node (lf 10268876947) (lf 6862900447727854010392) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058732695606) (lf 136352864600136) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120901657) (lf 140753327358060) (lf 8120901657) (lf 8120901657)) (lf 141303956299961)) (node (node (lf 12684894357) (lf 7084369466302363254814) (lf 12684894357) (lf 12684894357)) (node (lf 1548461) (lf 129757338238988) (lf 1548461) (lf 1548461)) (node (lf 876647) (lf 1153055657777070142) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 15637815463) (lf 14228488276) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 738665108095467528) (lf 117111747322053) (lf 117111747322053)) (lf 15638241481) (lf 3227973))) (node (node (node (lf 1138699) (lf 1008913531397734458) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 8265096210403906191418) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728595) (lf 8560036925811680657422) (lf 1728595) (lf 1728595)) (lf 1153054011731837104)) (node (node (lf 3691192343) (lf 1008889885857529880) (lf 3691192343) (lf 3691192343)) (node (lf 1515673) (lf 116562057658446) (lf 1515673) (lf 1515673)) (node (lf 104576584825608356753915930) (lf 1153018273038991402) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980598971)) (node (node (lf 105014166282383) (lf 8265042151815214858270) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691405471) (lf 122606553661476) (lf 106115691405471) (lf 106115691405471)) (lf 7315726437) (lf 3408159)) (node (node (lf 1044936279761125512) (lf 954865381221548078) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 8781289765007005958152) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025450) (lf 14227767342) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 13758980235) (lf 738668406630367244) (lf 13758980235) (lf 13758980235)) (lf 139104127590605)) (node (node (lf 927828394254614662) (lf 927853686511222860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443023509) (lf 8265069192104676802624) (lf 16443023509) (lf 16443023509)) (node (lf 679959) (lf 8781695092272004923406) (lf 679959) (lf 679959)) (lf 139104933028053)) (node (node (lf 10330573028832560988168) (lf 8265060162915189489688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010609527555859234970) (lf 9298276029010826690656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 1153049059767681072) (lf 8389369941) (lf 8389369941)) (lf 9445872510601273245884)) (node (node (lf 1368227) (lf 131951999451166) (lf 1368227) (lf 1368227)) (node (lf 106115691389089) (lf 950363986388828202) (lf 106115691389089) (lf 106115691389089)) (lf 1892455) (lf 3506479))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810447) (lf 7822284278442500816950) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 140748628738060) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1080995317913796814)) (node (node (lf 3422724115) (lf 1135030264486920288) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 112163608428616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 1062950677867495480) (lf 2023575) (lf 2023575)) (lf 16577781943)) (node (node (lf 3959676955) (lf 819749700785061918) (lf 3959676955) (lf 3959676955)) (node (lf 12685107373) (lf 122606552645644) (lf 12685107373) (lf 12685107373)) (node (lf 1826975) (lf 8707718990081450033212) (lf 1826975) (lf 1826975)) (lf 9482761497348356702400)) (node (node (lf 10846928735012479320070) (lf 12483657786) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565315) (lf 140751649783858) (lf 565315) (lf 565315)) (lf 66528037642313) (lf 3195197))) (node (node (node (lf 7305658333200028598407) (lf 112163273670732) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281685164) (lf 136351656640566) (lf 131954281685164) (lf 131954281685164)) (node (lf 7584096335) (lf 1062977062656868364) (lf 7584096335) (lf 7584096335)) (lf 132507192107241)) (node (node (lf 1253525) (lf 94568200912920) (lf 1253525) (lf 1253525)) (node (lf 1515703) (lf 113263388508236) (lf 1515703) (lf 1515703)) (node (lf 14564368537) (lf 6567788577942053109796) (lf 14564368537) (lf 14564368537)) (lf 141303956185305)) (node (node (lf 120957017735316) (lf 100066161770526) (lf 120957017735316) (lf 120957017735316)) (node (lf 1564735) (lf 17181696012) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1153055660864077932) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 12416589989) (lf 15033794656) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167502018) (lf 846751500762972168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712016073) (lf 3342667))) (node (node (node (lf 5033287691) (lf 900827140743299136) (lf 5033287691) (lf 5033287691)) (node (lf 12416606357) (lf 123157785346106) (lf 12416606357) (lf 12416606357)) (node (lf 1990867) (lf 6789194530728616263694) (lf 1990867) (lf 1990867)) (lf 16846332147)) (node (node (lf 10268893331) (lf 6863008534118911098904) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 131955220676686) (lf 16711622809) (lf 16711622809)) (node (lf 2056413) (lf 1153024870108856362) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 8191210140627843104910) (lf 109961766567966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105565935583414) (lf 122608164274236) (lf 105565935583414) (lf 105565935583414)) (lf 7852630117) (lf 3522847)) (node (node (lf 10994736881380318601250) (lf 12482723886) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729259970569) (lf 140748226887688) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 3539297))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 155655) (lf 155655)) (node (lf 837764100167843978) (lf 12885426222) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1044953874296258756) (lf 8560081958509419560968) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057873101)) (node (node (lf 909820593553129611) (lf 1008913531800387648) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16443138213) (lf 138550948364346) (lf 16443138213) (lf 16443138213)) (node (lf 102762089264516544363790356) (lf 8707655914397899292686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157)) (node (node (lf 12282159251) (lf 7600896311467144855576) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 9150593983432754987092) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 1153055656434892842) (lf 1728715) (lf 1728715)) (lf 14020088513050138345532)) (node (node (lf 123705863954585) (lf 112160789856286) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 130856850292846) (lf 1581121) (lf 1581121)) (lf 6778560549) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060971) (lf 16107044910) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710789) (lf 846754799297871884) (lf 59928551710789) (lf 59928551710789)) (lf 8855504637150434525356)) (node (node (lf 1006739465) (lf 13691543628) (lf 1006739465) (lf 1006739465)) (node (lf 1098981675520786580) (lf 8855446067257749012544) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1777863) (lf 140748495519780) (lf 1777863) (lf 1777863)) (lf 16980549845)) (node (node (lf 119307280490633) (lf 8265096191712208519192) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227823600260169882) (lf 138554572243056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843421) (lf 1153024870645727282) (lf 1843421) (lf 1843421)) (lf 141304224686273)) (node (node (lf 160535408844834) (lf 837769597792239670) (lf 160535408844834) (lf 160535408844834)) (node (lf 141300197728441) (lf 1071972721200316458) (lf 141300197728441) (lf 141300197728441)) (lf 7986798631) (lf 3227955))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 8265060179407863906358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 846773490995822604) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946281)) (node (node (lf 1220629) (lf 16107044899) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 140750240350270) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 10671579283) (lf 1116987276192055326) (lf 10671579283) (lf 10671579283)) (node (lf 16980091067) (lf 122607492284428) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764448) (lf 1153052359107919932) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3318163)) (node (node (lf 15503646887) (lf 13423181896) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 140752455172156) (lf 1663171) (lf 1663171)) (lf 16175145191) (lf 3408193))) (node (node (node (lf 110511187370119) (lf 918841538581725238) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920815357025861650) (lf 105565599039546) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 630857) (lf 140753461166092) (lf 630857) (lf 630857)) (lf 141303419363505)) (node (node (lf 14295408773) (lf 1008900884732313624) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 9298167931624653324364) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564270233) (lf 1153024869706203172) (lf 14564270233) (lf 14564270233)) (lf 9187586568371679461560)) (node (node (lf 1302559) (lf 9150422816960100646942) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 1004399483456716814) (lf 35738356211743) (lf 35738356211743)) (lf 1892547) (lf 3326229)) (node (node (lf 12416589961) (lf 837769590141796398) (lf 12416589961) (lf 12416589961)) (node (lf 13893181639) (lf 6051171642093026263048) (lf 13893181639) (lf 13893181639)) (lf 7449960491) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1008918473160097838) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296258696) (lf 7231979435594699227144) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 130307900154029)) (node (node (lf 2080497671) (lf 12886237248) (lf 2080497671) (lf 2080497671)) (node (lf 16443220153) (lf 109964048269376) (lf 16443220153) (lf 16443220153)) (node (lf 9003002018649834406084) (lf 7010591488410552565774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093)) (node (node (lf 6715326495144419672198) (lf 9297996766251510611992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105016045559987) (lf 9298239993616737894484) (lf 105016045559987) (lf 105016045559987)) (node (lf 1663131) (lf 7010609521500759752752) (lf 1663131) (lf 1663131)) (lf 141304224768189)) (node (node (lf 123708011454617) (lf 9298113863140357341214) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010417) (lf 950352991003951142) (lf 35738222010417) (lf 35738222010417)) (lf 15638241445) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 34637904994319) (lf 7084387493895012302902) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551661581) (lf 140747017928716) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 122889) (lf 1008922877850550356) (lf 122889) (lf 122889)) (node (lf 34638441930791) (lf 131954281152576) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023635) (lf 1044931881311469616) (lf 2023635) (lf 2023635)) (lf 8121147507)) (node (node (lf 7969822190145161576596) (lf 9150593950447406153752) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1423205656265465914) (lf 1004380791356112904) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16980353229) (lf 8560136028093227171896) (lf 16980353229) (lf 16980353229)) (lf 141303956119745)) (node (node (lf 15369347237) (lf 1116992774689718326) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695649) (lf 1004403883784994864) (lf 141300197695649) (lf 141300197695649)) (lf 15638257863) (lf 3424567))) (node (node (node (lf 10134560903) (lf 10201096216) (lf 10134560903) (lf 10134560903)) (node (lf 7583703087) (lf 8265096208204882935862) (lf 7583703087) (lf 7583703087)) (node (lf 1071978770998050958) (lf 1071953475719790604) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 62129856913457)) (node (node (lf 1243039678253408274) (lf 16913031292) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 66524279136281) (lf 9150666034429723279432) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 140753058922600) (lf 6510288921) (lf 6510288921)) (lf 13872496542763149099064)) (node (node (lf 12550627467) (lf 1008893184392413214) (lf 12550627467) (lf 12550627467)) (node (lf 12953559213) (lf 122608297689100) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1153049060707205182) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 11208532105) (lf 13825835086) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 1062977069569114216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803301) (lf 3547567))) (node (node (node (lf 13490004101) (lf 918836583665713187) (lf 13490004101) (lf 13490004101)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 794697) (lf 8781388847497343172622) (lf 794697) (lf 794697)) (lf 141303419314353)) (node (node (lf 1677910035) (lf 837753097467314200) (lf 1677910035) (lf 1677910035)) (node (lf 1581241) (lf 131955086458956) (lf 1581241) (lf 1581241)) (node (lf 761883) (lf 1153024869840420902) (lf 761883) (lf 761883)) (lf 8389615675)) (node (node (lf 10551960982613777367054) (lf 9150449838557864919070) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576082975) (lf 1071979316391034894) (lf 34638576082975) (lf 34638576082975)) (lf 1990851) (lf 3490073)) (node (node (lf 828759099600830600) (lf 1135007169977434158) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893165191) (lf 6936615357632695353352) (lf 13893165191) (lf 13893165191)) (lf 15906726091) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 846773498580123812) (lf 13825065006) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291179273090748661770) (lf 1153049057083326472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104396091597)) (node (node (lf 113810124955787) (lf 1117002669690388552) (lf 113810124955787) (lf 113810124955787)) (node (lf 12684927125) (lf 9150503900445091135552) (lf 12684927125) (lf 12684927125)) (node (lf 974937) (lf 1153025967741452302) (lf 974937) (lf 974937)) (lf 16712114419)) (node (node (lf 10330573011789929414664) (lf 7822320290746845429784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 138552693194836) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 1153025970023153712) (lf 6510321741) (lf 6510321741)) (lf 9445872513900345000124)) (node (node (lf 352291) (lf 9298167906335885885470) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 950357389318963242) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547845) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 9150422830154240180278) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960038027460) (lf 140748494503948) (lf 120960038027460) (lf 120960038027460)) (lf 132507192058063)) (node (node (lf 401421) (lf 14228676692) (lf 401421) (lf 401421)) (node (lf 105015777091751) (lf 8265060189303468556360) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 140749435043890) (lf 1826967) (lf 1826967)) (lf 16712130791)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 122605076070412) (lf 106115557187757) (lf 106115557187757)) (node (lf 778271) (lf 1153025970560024632) (lf 778271) (lf 778271)) (lf 1157563659344150720)) (node (node (lf 15369347237) (lf 1008908582655885370) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545760) (lf 140751649767472) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15503777959) (lf 3359035))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 16174686381) (lf 9298167919530025418806) (lf 16174686381) (lf 16174686381)) (node (lf 647245) (lf 140750105313292) (lf 647245) (lf 647245)) (lf 7584194609)) (node (node (lf 1220755) (lf 7600770210677578252312) (lf 1220755) (lf 1220755)) (node (lf 1405189058262908952) (lf 138551887888456) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 15101272277) (lf 1099009161700474990) (lf 15101272277) (lf 15101272277)) (lf 141303956283625)) (node (node (lf 14832378005) (lf 7822239229252087496734) (lf 14832378005) (lf 14832378005)) (node (lf 16980091053) (lf 130856849883148) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 1153051260133146692) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 12416508041) (lf 1080987067414872160) (lf 12416508041) (lf 12416508041)) (node (lf 125907840344261) (lf 747672307484426248) (lf 125907840344261) (lf 125907840344261)) (lf 136905372803273) (lf 3293509))) (node (node (node (lf 1006739467) (lf 1116999922454822970) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 9150539925943575281722) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 7010528438015769264142) (lf 696403) (lf 696403)) (lf 1153054011731804336)) (node (node (lf 2080563219) (lf 1116976278525034520) (lf 2080563219) (lf 2080563219)) (node (lf 2039993) (lf 8855446074954330406990) (lf 2039993) (lf 2039993)) (node (lf 1827037) (lf 8707664936990316838954) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 105014032031887) (lf 8855337962174994251806) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372703) (lf 116009886548010) (lf 106115691372703) (lf 106115691372703)) (lf 7852597349) (lf 3440927)) (node (node (lf 1044936280432230536) (lf 1008908577555300398) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 1152999579059339272) (lf 57729259986953) (lf 57729259986953)) (lf 16040943787) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 1080987063388209198) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772278987) (lf 747675606019325964) (lf 15772278987) (lf 15772278987)) (lf 130307497500845)) (node (node (lf 113259295359110) (lf 1008918477656555596) (lf 113259295359110) (lf 113259295359110)) (node (lf 846777896962130068) (lf 113262583201856) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 974871) (lf 8781713106670514438158) (lf 974871) (lf 974871)) (lf 16980582645)) (node (node (lf 10330573028832560971784) (lf 112160387203096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150620029098) (lf 136354475212896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369933) (lf 9003074054247129382960) (lf 8389369933) (lf 8389369933)) (lf 141304224751857)) (node (node (lf 1400995) (lf 136350046027806) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 1004407181917274154) (lf 141300197744825) (lf 141300197744825)) (lf 7449944167) (lf 3211569))) (node (node (node (lf 13221666949) (lf 94568939978776) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585063) (lf 9298023804341949300790) (lf 61027123585063) (lf 61027123585063)) (node (lf 129757137707204) (lf 1044928579017981964) (lf 129757137707204) (lf 129757137707204)) (lf 131957436268750)) (node (node (lf 3422740499) (lf 15033720928) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 8855365006862502707272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002143725928598) (lf 1098979474886524984) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1117028513516142774)) (node (node (lf 1302683) (lf 837764099294576670) (lf 1302683) (lf 1302683)) (node (lf 1548475) (lf 122606686879756) (lf 1548475) (lf 1548475)) (node (lf 1843297) (lf 1153025970828460092) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 10847144912193109418018) (lf 12886310976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 581699) (lf 950363987596787772) (lf 581699) (lf 581699)) (lf 13282196226605860044900) (lf 3244349))) (node (node (node (lf 1122313) (lf 1409059) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 794703) (lf 1071984262045827084) (lf 794703) (lf 794703)) (lf 141303419363565)) (node (node (lf 14295441557) (lf 819749700382408728) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 8265096220299510841420) (lf 12416639129) (lf 12416639129)) (node (lf 15101272265) (lf 6567806592340562624548) (lf 15101272265) (lf 15101272265)) (lf 141303956185273)) (node (node (lf 990895282853200020) (lf 7084387480700872769566) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35738356244535) (lf 122606285078542) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 1153055660998295662) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 11879620745) (lf 1117024660526923888) (lf 11879620745) (lf 11879620745)) (node (lf 7822338331541218279556) (lf 1044909887320064008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9150666052579048063176) (lf 3375445))) (node (node (node (lf 10403045515) (lf 918841539252813888) (lf 10403045515) (lf 10403045515)) (node (lf 16443187379) (lf 9150666026733141884986) (lf 16443187379) (lf 16443187379)) (node (lf 1728659) (lf 6936768483318561112078) (lf 1728659) (lf 1728659)) (lf 16443662515)) (node (node (lf 10671562903) (lf 7822239225953552613400) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 9298276019115222040654) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 8707718980185845383210) (lf 1810587) (lf 1810587)) (lf 68727329366077)) (node (node (lf 8191210140077751713934) (lf 8265060166213724373022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144299327646) (lf 122608298491966) (lf 864796144299327646) (lf 864796144299327646)) (lf 7315693637) (lf 3178789)) (node (node (lf 10994736874783047434250) (lf 918839882200645678) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7047028745) (lf 1153011673687425032) (lf 7047028745) (lf 7047028745)) (lf 68727060930637) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p25773 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38ca713c4790a5a389a750c0a116cd3a7e08c8dd50d950afe41a8822857b0af425e82be9d3b037c0818e9b89ba04ba74cc4fd09fe0c8274bc4770d1e122274ac6a7092535ae29e8d6a9d270cac1c94e9189c639ae08182df1cd53a3e0b58e8d9be60e5a745c26905be0a8a744cd7b104536ae23c8daa8f7320d43dc4e8788ee0f2c24247ad907a1eb2742c8230d9538562968e149cfb0374729c1451cf91f9e41e87e709411f3e1b387cf1ca536a623c8da89d0711e4713c0df09ba124a708c53909be15123e7c773065638423e6c7cf0f9938663e28769072604641948e188ff31fe41958e269d03037473e4e7f84960e5a73ec53306b2057a73dc061023939e6353852b0e2d39de39485250a9139d626885bd0d9939ce1b9833907650dde09f83769ce311f42894e6f8c3a2e1a736c6f10e2d39ae06e812e9c77018408b4e138f8a1f2c41e87fb0ee61fe471d816a8efb384c07887fd02d61f3c3be4e698a221c5a3d7c8270f5d399e3fb8e65904e1db2731c5ff1ab9398635b8e5f8d6a15ca06cc0d90049397629986f5068e1c5a6facdf502d5389e71383929cb71f143e5883d0ff61dcc3fc816b09de1502717ce2f0ee51dee3bd8e270729396623c85290925395e19f81629cab11e4249448f87aa123a729c0fb1c11195e28c87c510620e5432b87069ca31f2c6fd816c9c9f104c21e4e4d88f2123a725c5331c8539263fd87f89c8f037c2494e4585c21b92721c3590e2d390618f81189c7f03c47044e3d85960e5a71dc4990a8138e634b86a10ae5093612683969c6f09a418e4e358dde0cac3824e3384d20c82718c4e9025d38be41e87f286ef14f41bb810b02f538b62748dfe9c07132423b8e029c57359c1c98e298ff2389e3fd87ca9bf314e40c58df89c4b13942eb86e88e5f14e4270872e9c47175c33c4e218dea387e29786170e31387635c810b1c3709a417082c09c33031c0af4e1781ba057a70ac0df02bd35ae1bc810b1ad51cbe0c6872e9c27133c2a04e11907a1f141c940d381b6034c0124e0f8a7237e2706c3e7081d382e41a88329c1314dc1b1813d02d51cbe293872f0a911f8e41387e29c0f11dc26184891c0b35f46b34e03891204643f0c7e1106a1daa6fcc4e11bf1380607f812e9bff040c0974dfd84d20b026fdc7fb0ef537e629287210a9137de3fc87fb105137d61c98df38ee620f43e24cbb86ce0b3465d462d8a7218b20d4c035035137c626c852d092137b629483d50921378e16884d5023916de2db85b5097d377e2fb863a9bab20a43b7c7fb0edd373e15785a51bc51e562d88dd48f07373c3c1478b8bd6087a11ec5e7047a01ec0ff4237809208dc0c9878b0382153c2aa81a71bbe37b23c5c1930f161e34416882f0efe1e540d385511bd937be04d8055097d1f0640787c09bdb01ec11b81fe9bd705d41bd4de98d72379e27285dd0dcd37960d082b904ee36242b280150395378e0c9823f037d3786040820a9bbf1e4c3bf47d78fe21f5a6eec78f0efd376e2d685729bb3191c6ec41fd8bce07f26ecc5e10c01375e01681a583260692375c02d0357064c2bd81aa8beb00fc2fa46e38dc612a43754803903e200a0a7c14f029a00926eac05703951d5641787549ba715a431d473f8e7e002a6e8c195055a098a6e7c81f0f7d37362cf864f0b7d372e2fc85129033206440f880887a70ef42c1848307a510c621984310a2537263b087a3905a1e8a3b8c11d0e9b1d343b8481d8a1a10ea34ac69501a21d1c40e481b8f4e207c3cb47158e2a13f438e43e587860f9202dc05b097d202e407881a8e971d2c405478f905a1e2a3a0c7410f1d371e322863a9b8b188c6e1c5ed0bde144a6e0c5eb0c7536fe2b98025039215cc01286bd1b7b04341624dbb8f1a36e641787949b6f17c41054db5817a09826d9c145064136c61e180410b360f823b2c3c30082166c1f147478e8e1d923c9c82d0f251e963c6843f905e1e9221cc43f09f610e26d7c41d087536b66c081628eb31fc43ac4dab89b236a629684928fab1d5c40f87d49b4f01e40444da5903e1e0a6d1c581006206aa316c52109ae151a314c6290ab618b255fc197009208dc0e040a3907a1dca050c0a1002a028a55acda3156a2ae422b8abe956b11ac2308ab49b4711c4233845b15b534ee6ad86c31a75368602385a30381367e1aa81b501ca0a9a6cec67f0b161aaa6cdc18d0696366617783ba9b2f1294251807f0106144a6cac0810be208326c9c5b30bd6190a6c8c3971b1f209441387c89ae714e46b94d8d827e05e26b8c53b1ae1362e2fb863c969b2d345a784be9b130c4c13b85690419361e2fc820a9b0b0c940a4c6f90dee15ca0a3c14702fe0524012441187d20fac0e5440b8822129c20545f5878612342cb83e48be717d42f985129b07139c0984d818282050c0124d7f89ce04ca6bec7f51af720d43f04d798292021a6bbc19b033a07d26bac53b07ce35ce20c844c9ae30f9c2284d6f87ce14e42264d6d8a72148c2a24641883210d231fc5f70419187632085630c7d0c7e3b9883d0ed1081e17684e9026504d6103820b028a17e42fd8512825704d4255812a863b0c7c288831c828f04140a3817e8c17182c30e85729ad7052c0bd4d6989aa0b3c3654d6386ce358a6b3c535098614542a04d65827e05ea6b1c0fb02d507f60cb823b060607f26b0c1930351) (q (ReplayFast.packedGroup 6 0x3a8e0a28ea29eeb05141b98db69ee7031c0b14f71857a07341504f65801e3d927b7c76f02393db623989dc9ed717743744f698306251a49ec18312793d9e0c189489ecb14c46d649d18fee39943f987ad01ea046408e80c700be0a8c0fb825f03720aca472cf6511ca133c4e84f658992130c4734f639ac21f643c44f618bb21b8a7afc59307c13d7641b87009d133a243634f5b8dde13d27acc59707b93d5e0488c8a9eab39242a04f5385ea04aa7a8c3e708953d3e287843a9e9b165c1f14f4b89d2176417e86e89de33bc42444f4987c6164c21d4f4780ae072a7a2cf2b0e353bde37a8ef68e93129c25d813080171d240054f438ba615ca7a0c4e905fa04c26d7c5330c2e36ba6cec29f1b3a0a9a79fc0ff02653cee06e8f3a9e7b0db409e8ee29e770be40954f3980a207c279bc0eb09113cd676787009e67149c0b04f318a4e3cbe26f85468fc31f842444f2d852a0a3c0af4f2b8a1a10f2313c145068e1bd43134f29809a01ca313c7190e2e144c2c885ef0c4d1fee34387fa9e4f0bdc3734f2589b203a46f64f23893e1b2a790c61706b23c7e40e8e1e9e3b1aec13686849e37135c38e482789ae209a78cc573083f107c31a844a9e2f09a47538f1586420c7437c8de09e270c6c2894dd59e0a375475d426b806e01ca083c10704d53c467828dd51ad13b1e3438ec68be717cc22384229d770b3c75d4f0f87ce1132786c4d90e393c2e1ac871a9e130f2c77a4f07883a10da782c0f5059e0472781c03b07bd3c062c886249dff106c2894825821a209277ec4e10e56151277dc4e10e42151277cc0a30fe6150277bc3470e353bd628a868f1afb359c6be84849de7121c778cd7b0fea1502777c0e90d55041608280249ddb12ac6c64de589ca17746f2840c9dd70db40b5426b84d60312774c59707c13a1620c844a9c071324347851d0912380c6bd849f1d090fd635984c908ee1a3c28e8d691042208c3f38d7b07ea1212773c4951b620a9a3f0c7e1022d36f60e28dbc9cb71cfc3b04e138d1e35a2703c2690579379625c86e69bb316341ee4db5836606c41f24da38d721b9a6c4c3e7080d20f63438700906b00dc01d8490905f0434416c053097d209e2908544904b041c01248178a6a396a407c5351c25051e29e8146826b067c09a480d8a2a381a403c1a11b1106a62c381a88fe30c4c6f247ef8aea37623f6c1991b69099e0c98da282db14dc0b641bd832a06f2132c19904c9098e0cc826284c3066413341ff833209820e0c195038106fe0ca81be832f065c0ff4201832e08021e7c3bd079d0f461de83d0834f064c0d3448988ee1222242c4770909122e23b848a82d314dc0b4416f8a6e05ba3e9c82f0fa51ef641787bc8f0320bc3c0475f902e1d7a250c82709411f7641388248f8720d43ee44f5907a13d23dbc83d0f6d1d263e187488fd71f0c40347d98f861f6220bc7f1082d1d463f887508f6b203c3da4763901e1d8a39fc82d0e7d1fa6416880c89eb1fb427a47dd8fde13d2250c7eb09411f6e3f484a0882f1f6c20b47498fba105a005c74900151d0e3a1800a9dcb168c0e1c19503853b8e07d816b8a6e05aa247c4d90a52123a770c13f030203fc0bd4d698d6635a26b1c5371ac53afe2748ebe9d23062c7484e2d85da38b26f8c4791be139de29c8e7687a700cc1e94795833a1e5211ec197047937860cf8de09bd30bac6f44d8d8a7a36326cac19f1b2910460ce84109b0f067c6c3463f833e18fa1eec3c307b90f8e1e183e28d0b11f434240c588fe03120e5c19d0395152e29c854a8a9314e42a445478a72151a2a2c5390a89125623c8494892311e42484423878e108a1efc3c307bd0f861e183e0889b14ec226454d8a721532106c19f041908260cf82088417067c105444f8a76113a225c53b0895114629d845088a714ec2294277834209da103c103040d359629e8d6482f314f40bc417b8a7a05ea0bec53d02f93b7e26f8ed09d4f0de4753437783060dda76ec4df1ad905fe29e817e8927136c296847901d2124a76dc3e9097d124e35184929db3133c3b88d669daf106421d47718ee21ff2370c71f0a661a7c1ac86e10e2e1a947624e9581ea0ad238ec52d08f203a474a46a58c221a9438e4ed58a760f9c25f4ed386f2042c1604ed18a72148c2a34ecf8fca20e22a0c5350a813b3629184349d9714dc078816a9d931a7c3724ec7818e3952762c6f30de215ca761c5110e353b0673381148edb1db441387c907253ac62928eb0903f14e429287250a911e9e40f87a69c8b1ae434f8e449d7f1ae417686e89d7b1a7c17c86e29c9f17f47274ebb8d661b326fac4dd1be9121e23b84869d7314f429284e3030e1522747c5371d1d1dce29b83970f8a1f2441e88270ee620940b5849f0d991d1600587f10e891df629b877c9beb1a9c6fa4eb781e2046275ac36913491fee23b80c709111f963fd87e49d671bd41a0869f0e2d36de37a83411c65047e0cf8db6822b047c24c81149d631c947084eaf8f5a1f12756ce650f91123e23c848e9bdb11e46f64815902e2052723c4ab097a1b92370c6b70b8a1b826fac4790a56391a3cdc8170f3520ce29b8df4857f0afc4194eab86c603c41c98df31c11394629b824b012239441ca4ea99c161f1a74fc4d51d3d03ae74486ca81b303ac06c4ea78a7a042c0a5817e9d4b143c21e4ea38dea) (ReplayFast.packedGroup 6 0x12d429c84b70a7a12940fe8b4503521dfc3c4878f0e9608f41088b55169a16045a18b3f20562d5c2f08b5d07460e0c15c82b7053e0a845a887390d3e1cea5a8cb550a0213dc3228603087610a42fa8b50968714ec29e9029166e01241208b57206a18745a982591dca0aa41c1424180920904820423da0722d140d4877f0f2607f429d853d16862e7c5b88bc9047a02845b54b718a7618743338bcc968740e40d4877f0f2614ec29e8b4304b20e841d180a11cde2eb411e8b70968714f4816838296732de41d28bb883fb06b4282850306ba07f4191832104d22ce45a189f11d420d9c50382ef175e0abc5c89021207a2d9a750c53d12a12d0e29e8b4306e20d944b982ef175e0abc5c8902120562d9c1218bb4968714f44ae853b0a7a293404a8ea09673084459c8b43208e0da47da8a40a08f2d0c29e895c968714f41b88365208d2ce629e89f112a20d9c59c41fd835a07f45a28211168641244fe83691f6a299a824cb430a7a25aa5a1cb430a7a25441b090479f6a25ca5a1c36306de2ce67da8a0683fb2d1481c904703521dfc3c981fc891b096439941fd969607f45a141a9832606a40d281a7005200c42bd858516a62d445968b3916b21234808504796ae14ec12b861ca08b02845b850438e820702820c5a5038140fe29d865d0c3940b68168380a07b14ec29e89510126285a81dc60f0ae52afe55f8dbb047940e60d68b3ca06f01242d181c0a05714ec2fb902aa06b14ec2fb85ab0c8540ce040863ea063028459b502f966e0204813502d8a0a140c1348324a05716cc32150298a7614f405047918fd61e42813c04d0139409629d90238c8a1872810c53b0a7a020402b80a4a03f138c2a4501d805235826f0c5f10422378280dc59f0af63fc480cc02d1ac1405e0c4815a9c9b0d1c7ff452b89b614ac34e8e4ca02b18dc1f6844aa02714a420c861307b610d26bcc0971af14046202858d00760f8a668c2210411174e2e986e6999b00ec2c6840507c132ce6688cb30caa3332807c2590c75403606f8490a017083410b50098b26165c38a5007854e4016061827682e305c403f809aa0070bbc12a83b49f5b36946b04f47860a34020c7c18f1ced396e2d98f468a43148426b85488c7b101c0f6840882cb060c0b244f1899a1502250c099012e0092020c03d008212421dfc55b0c7901160138ecb02de13c409d8139008a128406883bf1cb53b1e3ee8e651d8d37b626c848f1bda1a1c0638fac833306540cc82b2a003135408c4dd589aa37527ffc14502c13b1e26a8d691d8e04627d6c6b31f593ff627e84ff06453fee21080249ff313646f64165827e05820adc15b09fe05927fbc6ef0e093fd6267854087730ce41dc4ff39ac23fc62e08fef8fd61e227f6c13f0a62057a7c4c14b02f93b8e7c48ee29fd7165c2064fe98e4e387a778c5151de13f960c18fe49fcf06e415a4fe58a660d4c7f1c13f02bd3f863108718900b188421e47518ea220127efc6190e3104160848104922f131c26889169fbb09543144fdb95ea18c450e40eb8d1e03aa7ecc5230a953f5e2ff87069fab0f2c66440eb81d612127e9c6b31f613f466d287569f9f085c6ca82209f9b1acc52f4fcb8c3208827e3c4cd1f8d39060788e411d953f2601f83e49f8f131c26a89269f8b146c24445af8b5e16b425f4f699256133c58347838b163da2199c1a70f060cca7e1c53d07093f0607a81189f7f0f2c2434fbd8d66294a7ddc6b312093ee63598a589e6f1a3c79b4fb789aa1f7473286cd093e04627dac25504413ece10285729f63131c7d7c68f0a3a3cda7d6c0f51d3d3eae26f85489be30d9c07d881707250f6603882e9020635fa073c3d901ce37c27d4c0cb080d3e9e1b9833504d23a627d2c2e70d7238927d1c52f0c2e10d27d0c37305c53e7e34786ca9f3b13942eb84069f37003c0394f99810200927c9c06900493db61b983b49ed3162438a4f1584d23c52197c301065d002e4df818d0015217e27d854480173db44df800b10be277447689d51eea3d9c7c489bd1dd704f4765836f134924f6732811690bf277447689d510be3d9c49e835313c21c9c6b380f10fe6028c177825b076a0d74765813d1dd6269a49ec1831f263da449e89450e4e359c72e87f71f2f1a1c3ee8d689f271bd41a9853313c21c9c72e8d670fe6028c7c9835d01e23e560b7809113493e4e0a283211f1f0a240b14d7d8f5a1da242fc9e10e461a7c1798f608a6b14cc75940cb80760f92064c3c70a25002e4728d7d1f1e23b44ee89bf1ece27544f2851508ee03c429a8d670fe61fd46bd8e0b13c61a3c77a8489018e032c0648f93077a028c42f800b13793e4e4df8339028a0dcc16d826906420a8c14f86f71f2316643554f8f91da27746be89d513ca359c3fb89e30fba384c4d842e385c63e3a005c13d0dde05a427a8701011a024c04785e3084e002a7c6ce131bee359a6becd7d1f193e3e12d83b49f1b27747c5c46f138d38963968e249afb275447289dd09ca3db44df851513c21cb42eb82f31c4a1b8c25c8687080e0f246be4f899c5e359a7b6c9bf031a3db27c3c5cb1d893e162998f838e463aca6eac0610b7a3752775c0a3137a04f47754f818a62058a7bfc3711efb02440b74f7b9ace0db409e87f301463b8a105c5fb010a082a6fec4ab09520dcc6fe4f7986de05b27bbc14b1b6d))) (q (q (ReplayFast.packedGroup 6 0x3b3606f8da8825f037417a812e9d7714b40a2833f1d4703a40af4e6f8a4e39ba750c51f0d1e0f2c71a8ecf090939be26b80e91ca9394628d8fbe9c9b04240608024823703d435984d50fba39943d78bcd02360ad42dd805f037206b40f94e3386be2572716c4d51e21132e2658f088be713ec2f94e0186d23942599c2ef166537f61a490029b9b15ec0d34da19f8e3da26c9c0fb1efd35e62618ef4979b135475d4bc989aa3c1220bc3591d450f061e0841696f30d345bc4bb5884235e25d8c5331c99245e26a8916975f0b6c6fe4b9f8a623c1a5c9c3791eed2e460c584b2831f138c0c74b8d8a4a3bea5c2c77b02d92e0e228844f07de3fea381c269036606c4381449d814614dc3778e09027a127427a45f3810617ca5c0c1811c012dfe153829f0cfe1aaa0bcc14b02f12df61e1852d16f703a42484b798e462dd634f871496df1cb41dd4b6d89520b0a5b5c53302c12da6194815a96cf03747164b498a5a2d225b1c3c3078e3b325b0c34907752d7e37d851296bb1a3c27b4b598a7622725abc0dd02b5114e31d845296ab232c5a9c63110c92d4612d83ba969f334410c489d8a660f1c23d81450dea144a44acb3d1696227422a84631129227644e845911252d2e1e183c71f452d2626e900c968b18641ab8714967b0f0c1e28f9c967713a47224b3989b614b42484b3789d211ec1e286b9020612fa599c1ad04aa07e24e0c87f0796220a384c2d120011c0e15e81c5038e053c0a483208d470cf434ac1ad054113de28e8f35091113b634e8e5c896f172c7a144b58e0613b438444b38a4e407a252c6670c3911061b78948858f07f40d489be856f06840cf8324832b06546d042998cf61a52121cfef0b7d07f612181fd20522d7a0fec44103fa090c1c39029096a2daa0fec38703fa2e440d4833f058d07f60d482c703fa0e1c280853909ee2cec5bd838d07122de45c48b7d06822ccc39b873913820a6435186a10dae191433384b308762dd45c18b8707ba0fc480d41fd84860e1c282850309ee0adc0fe8b6b094a12dc19f8b38894b2dac0d482c7067e076a163c53d12920d8c4de41fd870e0adc25282df166e07f4282850303b609a41639021064d2cde29c853d03222dfa252c2b7166e12941c3853905ee0d645a844a5966e0e1c2524b37856e141428184f7166e2ce65d68320966f0adc1c384b7173d0ade1c38b36853719ec1304243870e14e429e829b04862ce459e82b70e6d2d0e13e8b3f87060c8259ec29b070e0d645c84b3984860e1c282850305ba2cdc5e684b7067e2ebc1904b378a7a1e82121c38704860a6a3f4c13d1d9518ce19f83808bc309a41c142438486110425ac33f166d11061c38b9084870e1c0558b4f16920e341c48b4516ba2d2c1ac85390e6e1ce44e08b330d821914333866f16aa0a645ab8b53167a090c2cf85e1088215ec2df86330fd21ffa252c33f096d0a6e1c38505096a14e427b84a502c205741ac828d05362e2439b87390bb21b9a599c4b50a72129439b87390cde1b9a4e0c5390cda1ce2259cb811676140425984f7094a19bc3368b83080e2e1421e83f9085e2702597c09316bd12de29e8b93096e2d1c4b944b797262902163c4b5096e0b1c13c82c48f3f206c132432f8bca065a13dcb3f140d08ce13d832083fb07f411942538bc2180a119c9fd0a7a0d8c4a841db8a0a140c71941a983b62d641aa81a9035a0954177821704a608cc19783a516bd08ce0548b3883b72d641aa81a9035a3ed412a82ef042e2d0c129823303b62e340548b6084672dbc5da41db8352375c3c0879f0efe1e3c0d68b5904aa0d547da821705de2d0c1298233070e2ccc05581da84a702045b641db96d22d9c1298dcf16c602cc0ed8b2e96672ec4599808101522daa599c53b0a7a02a45b580b3013a01345994b6f81522dba5b6c53b0a7a408481381ee84a72d9c5b68b6f0c9e094a5dccddd048108ce1198bb8968740fc81581f0846708cc1188b42846708cc5d84bb996de2f241178bb4975f141427b8bad84fa058a5cfcb9116fd2d661aa8b9116b12e4e29e81fd12a20d9c4f84b918a0a13dc0b185390a7a2dc606e819096b30d5427b850502c12d4639b8bcc839307241614b4d808e41025a3c36d14cd2d0e121823f16ce40845c84233846608b45b5902117252cfe1b7897283530d540d44b378a7a0e020fec53d06d20d844b541a983fa02e40d44b2d808e070a0d4c1fd049206b410b81a903fa40e45a18b57165a40fc5a9857b034e1dfc3c78b47166e40ac59f4b378a7614f42d181c10086012459b808101492d1e29d853d1b262cfc115902e968707f412481ad04411e8616e8382865f14ec29e9044847b15ec327859f1fe2069a0d4c1fd049240e40d682211696085c5a1823d0c8a3f2c19787a11b4a06a2197c5390a7a094c5ae8387071e1cdc5a48b3b056f0be40c8423d969612cc25a8539096e14f4252832f034e08f43c0879f16ba0adc1c3838b071e1cec5a68b4905c20c4c1bf42b78ca20ada5a1c22d04662cfc8108b36865f14e42bd858516a62d645ae86d70e261cca15bc53b0a7a0adc129423d834e1e143c487c110161fac11e8b5c856f08cc818423d968e2d2c29c823d16b20a8433d82b70dfa1a44360873b070e0e7c1978b4e856f14e439982f30e7108f629c87130e661b0436b8dcd16a507f681c81ad0966) (ReplayFast.packedGroup 6 0x10948374cbf81d217ba5a8c0350b0e3d8c1e84b458ac6188a403c5f1041915b617780e9070e059c5a2818d1f460d3c8448b510ada354465f456d8ada0e1c0b38b45031a3e8c1a7908916a23dc4840456d9f4603a45a880c701ae03941c38167168a06341a79089209217f42938cff0d8209540d683b320e60864150855b0ac615b42b58807057200940f781f100d2177a844c731210f09641dd4fa39f4627827b8c3731ce609a47b84fa3870e059c7d1507d8e62152a65fc38702ce2d140c68cbe96a31b0437e80e9053a0d2c69c838702ce2d14293818d084a2d4484289e119fe3ffc83e5081926e0b3c52d507d84aa41ce1068218a09342045ae8b1096a30a541a5838702ce2d140c6873116a119f633e86fa87d70fac034840ca08f24b41e589189aa31a3c5884d398ab615a435545efa10617ba1d1c3a319a917be1778d39209217bc6a85039842a18a26a8c34b070e0a9c0d6800a9a730bbc36085ef0dfa109481c9085070e059c2ea85ff20e634e46a8904720f9354636084250dfa42143438d50a03707c480d81f8a0df1b04842906f19a942162ae90768bdf17bc841c18d209142063778a80a0ff0d3c0ad45ef85de41cc1a5838702ce17542ff852d2072147c2128ee70d0e1aa42f78d391aa2407c83ec933059e29626a8c5ff0a3e41ec8318d50a0f70d7483d813d14f917be29684790dfa18a431181a90bde17b42898137028a418c83dd07b10621c043778a7ca0f7028c7658932a0e740e4837c6fd0d821cca833c25f053d15762ae85690c4540e61c381670c8a3e8e5a28f7d831a1cc41a582ef16a13cde347892c9e1314dc7844ac3898e13445614b458baa11a44cc45d588d224cc7df8fa30baa3cdc07d86b3018e0b3c7be8b4516413df62ea8fa3018e0b3c07d8a7d1e7a0c7c8004f37926603ec35980c7059e3ec407490011d3f1da40518d931431175623485d4857f0afc36546a584060c8a2eac9331f7e3e8c3528145067203c426a80c701d2175474f8a57149e40e437a851b0d0e0a2424483210fbe27b41ae80a31ef93a7e7ba8b208bab3e8c7df80e90d4a051419c80f1018e147c26a8f3714b2230445f8b0b04d20dcc3478321057a1f8437b86f9038e096c381805f00c215cc0fc85d515992d1674f868720711a9683380c701d229f48318b210a661c9c1a586a501e2135452c88c1117e2c2c5a282db0fd2146c3ba87771af6399424481170d0e017c725825b0bb63b140e381f6a0cf03a48334f3785920b6c7dc8f37149d418e8318a7c9f4711a44cc8fa308d241bc499833901f641d417790710eee41ca83cc0a31b2541de2c886aaa0eb0dc451250739b262892838c2cf0d661f743d78d6905621a1c12f82a2a0df24cc53e82cf09aa03ec4ee8f3d0eee1f747328bcd023a41b62dd805f166541ae1ce8cc49f4711a47d18998a0cb08643798cd09f4711a47d18932a0c30d3c1a989daa0af02445124fa388d23efc82b906114b213548238a7d168b0b6c1a5842516422b343938fa31616146c1e582e306ba1fa43ba8d7b13ba2d14242506194b2418437782db0a3e0d2c832883113ba06b415390418d0e4102830d04714f9415e2348fbf20c2296412d834b05b62c843938f0d05c60eec82b800aa0d30714012506188d24184343868f1b562c2a830d06114fa41a4418906581464192834c6ef0a3e1c042fe902713b9419e29b8a7d027a1bbc58584270eea41963f4906386de2892830d04714b13b1e2968ec6a0bf364c79e88eea0bb364c47d4f399e7207e282dc36f0fd1416612c83b4a0af176c0d6829f20ab0ae40f850538fe6028c7fd5051838e413e3048572a09b2ccc0d68f399e7201ca825c09113e13fee4888ffb06de23ea083c141020d2d163438b44a0930d2c0ad504786960dcc81e50458a22058a820c7010bfa409a7fdc9111ff623ea81fc7e902de02444fe503d828a09a474c8162a0731c9c72e503581e23df2818c3591f4540be1a5815ea05b06447294ec789b23b1a7e4c5931f9140ae1a590028d93037481544279c1635ec28f84c70d1e121421386c8a05713741f08e151e0a3602814c0c701d23a5c5885027869640860d68fb49dcf3b9c72a501f85b60dcc13483b5057a073414f4427884e1c02773c4d91dcd406e02881caa01b066c14f500381ba405a7fdc13d1fe302440b64fbf88d22c6a7d1c53301d21a9c7734f9d9d6e3dfe7338ff49eef0d9c1b18a3a9c6738cc4b54f69827a0cac7004f5b86563aaa7a1c00d001e026a79ac4df1c193a3604883691d1a05ba757c3971d5e0ac269ec36701e20b447168d69104220ac05187cd02de02b41cb411b835a03d435987dd0f5e046c6b482b1018e1a1c12f82a49a5304f41b18e8e97a30d8c07887e9063e378a5bdc52709ae2dea5e7c4d505a21b3215fc2bf0e012ece5d98bcf0c9e2f42692c35501ca056a67fc14302c133ee16e81ad03dd33de67b8cff1a520c1469e4cf79a4a33ec1808cf69a4b0c1c1818d249d9b0f1423d84be81fb2d2426e8ee91d99031613780fd01893c460d0819d05851c3e29985110e1e058277dc3eb00b938ce1b18e328f8714b477d43e181ba2d2429684dd1d9a165c1f0883502560a3c0ad46c988ee146c3e144978d92125c3674f09827a3d6a5aec4c716b93c1e153829f0cfe09da782c10100ce04b277dc0df02b93bd60a2833f1c2d)) (q (ReplayFast.packedGroup 6 0xf9c20442bf884e0afc7588b7b05a23f16078908e857f2dec16880f1057e3e8c84a8fc5211628b27e2c2bf16f6425416880f11f46135485080c70e121dac6bd8fc51439428615f9081828a0cfc840509f94be1a3c52950958a4e42360a2833f2129109e2358b7b05a203c47d182bf084e1bd41a38527211a4276168909781e23e8c4d2508d944e3a1e3928fde884f109c5bd82d1057e05140788fa3211a28b416880f11f463a1c845c68f14393a1e28f84d521161dac6bd8a0b1d0e2872845d08b1bc52dee2358b7aa1271cd42a2502d86e2281a5bdd02d084e0afc84b8b7b059e290416482cf21262a9428d84df01e213545578ab30d1e176c84880c70fc2017c7068457153d424e0749092a12f40b421382bf212e2dec55281450a4e2acc7b98e02a12f109c84b82bea137290484ccd93140d425e0a2908ca12b03a40b1509394824246134829f035a26fa846c0e92103149c0b14427867e0afe84082bf05a2109a15fd08105a203c4694825101e2420416882bf211a3ac4847cfa3144d423684082d101e22f447d1908b80c2282a7d4c3e709be3ea479a50838b2616242035081857e11ac8168b7b9d622aba15fcb7b057e41ce168905181e23e8c5164b7b96f60afa7eac7c9072d35be1b489fc96f70b447ad842781e23e8c4fe42bf95660afc5338aa5084e1dd47ea87e8857f1b0415f8e6f16f61aa434d82cf137e0b241e1888f148240b46b78735104d35be0d685db04ae35bc82881f0a05b119c54742bf9cde1a1c15f85fd0bfe26fc6b78aae9fab0dbc5034d6f86aa126e0d68257044110560458d6e857f04ec28f80f109aa0afc380849b106220e453380a31e121dbc09e81690826105408e808b153e01846b78a8e82771bbc533404b809604e409d87438e861d8c0664e778d660b343654e1992020b343e7890a8237046c4994cab85a21f7473287af179a35a43848de305620ad433d80bd20e5105e1b18e768237105c08d86fd200a0b4407881fb02ce3f5465582ff205a031c80087691cca1d3405187ad0f9220ac765839302720cc43df87a71c321acc158829b1ad138667d189ec882f046c299900505a203c426a81fb02ce42040a2841706ba064470c80a320ae05ba840d00503f632ae53182d101e2059c1c0904902ce34a41248cab144941ce13087a50329408627e90448237401416880f103f6059c839811b03223aec810907b13da286469ec68f1a7941ee168907581e23e8a810cfa31445276e153859116fd046e80290731faa0b4407881fb02ce1b041bd902113b60644663873d04ae412416880f11eb6382452b811b0eed41ce80282d103f6059c360819120df1cdc830c2dd198141267d189f693b7276c7ad89b6a0430ca47558355136d178619285e1064540262878162a00f064475d500583f62aaa801c3670ed2399405187ad0f9205bc15a822b072d3f561b4836713d93e8e1258e8c995706441258caa9f270da45124ee78286144a73bc3671469298e531836906c627da531ca6306de280a5afc2d11eb52d162ac8b44905f15bc2b583c716bd177e2af85670bbd1e560f7879503f1034e0a1850b02063c44766882f01a5114e2b383c50ad60f1c2294db1a0ea29620fdc34b200607ea6a8c2a719ff06b44ee4cbd82060b12213c537027a1bbc2134cad842218a24e1c04d013508261778255077507ee0fd8209197a270c177818d1cee137c3948cbf06a610946a8825513aa3f544e349c3938609544f249c39386149c0c68f2f05de10942c68ad7162e0f2c656824f145916361ef83dd1b6200ec2c681f8938733fc0c68ee71cee1ca426f842506a6354412d8255138633241e589d29dcf33fc12d8b2699ff0bbc67f4d9b80c22ff26a8d00907b933fe65f8b270e62366a65fc18d06a61ca41dd4cbd870e059c23585d496bb06b4153493da00e0a823f8c52d02c51eee79c806903f117be296834b01d23b9a104c1fb0bde0822362c0e902b517be07484d7031a39dc83f89e48adb03a4841420981d208222aec08504190ae60cd819f042d0826177852d03f610948308b210d4e3b9a0fdc5ef041232fc6a88527031a2d740c6868f0d0e15b42ff80c705de0ae41a580d70aba09540d683b30542086412f81fb0fe207bc02f8cbd125a1b141ae868f0f7629ec09e86ef06191eee078893d0f75157634789d485730bbc293818d0d0e15b432286fd084a1b04314855d069e095467f82b907653546104868f197e2c2a669c0a902d108262f78cbf1aa206342b685ff0412334c212856d0c8a0bbc104834b0a4e063437e862904aa0ecc7ff85270c8a109437e862919fe157436082b981ae03940d682a10342401415c81ef03e2162431185630ad63e4c2ef4cf7898e3a5a104c56d0c8a031c37e84250d82421469c834b05120a741048527031a2d761a58ffe87470b3c5294209831a17fc10483a3031a149c5ae8cff20e52d762938f2f0bfe33dc5ae89d499ef1bbc2328a6a84130bbc1d98255041233dc4de4d518bde35440aa8cbf070e3e8c810800a9f4717bc2b68cbf1aa23e8c0aa85ff0c8a147c37e84250d8218a4399825505de0ed483d81ad0d463f7618982169f47055432286fd070e10943609085053a3ed40054d518bde15b42ff8645084a35447d186c10dfa19143994fa385de1bf41a583bb1fba35726a8ccbf0bde15b42ff86450dfa) (ReplayFast.packedGroup 6 0xb7c06e811b02562ba403580651b02212a067c045019e03ac1158a3b01ba0cfc0ad422b81d6133485087fd0f9a1fdc3ee87f30f5a028c35982cd045509862988ef484570d9c07d90b3216a358c15a86cd072e05bc34481390092168c11582610f4a0702075d0b901d5033e022807d070e1b0415480eb10f209a439b8cb70222033c06e8ca2819f1fb405e87a90e8e033c06680331af121e615480eb008a0b7c43c887b01ba39ac09584e700d601945358d8108c629bc425c53102b906662af8024808b066403e884b008a23f4480804b1d76249a47ec0f105a23aec08d88fd0d6623fc0638e032002400c50c48ff82363aec86885311a7a2b7a47ecebb149e291c701853121a901164258199008a24140259004808b133485087f71cca1fcc3d680a31096066403e83870d82059c1688eb7018e011439b8cc1067e3aec868909f19b209fc1c18e98808b13340788e6505a2047475b85370d660d9c7c680449097066403e88fd1096386247ec90b11fe03ac47e48ff899a42843f980a303f6012c6b1832911fe04dc2968ea29217133407890a10fee0b447ad8fa313ce23d607886b306ce32aa0ccc07d070e1b040cc82d120dd212e1688f5b01e201f4824419983320aa403e884b099a146485087f50ffa35ec3e680eb11ea33dc06388ef06d2092c5b4839481d7133485087fd0f9a1fd470587f30f6e028c28c813d06c60cac07548f5921214b407488ef0ffa1f343f980a306d2092c1ca832902be04dc7f8484b92163da447a4199855201f417f8269033232dc49984cd0a3242843fa8d7b200a35e467b80331095066603e83870d821cda022c1990089418629890d6a00b3aec4964feb86aa056a6ffc0c702b537261689060922f17fc4f0407d99fe01f2075c6ef1c6a1274704830b02da0e5418487070d12178c07b807b044a4014132404b8d1e147426384770a6e1acc166836701f639dc0758fb110420ef401980a30f5a1f9c6b1816f0332012a427c7610199212e05e81ff1b9203323a6c2df1bfd1d0e2938ef48d9f080c19243cd84d20a7c0d6825c80fb3fac76f862d122e436403e82d101e23d6c53d8a6b0a3a1a3c0308de30ed61d346bd882b090a0fe4367407d922e213c425892d1232244428e868f027a0d8c71a88311072028c24e87e51c1205b403e8cf7090a03dc07c83cd0e8543667f5852321af0cfc7ff48ff91fe42e448450d5818e43425c2c09304a204f41b1832b17093fae7f5891f05a23d6c537862d15c2380c06390d38a4e434619f814502bd433e2ff868f19aa421466c50cd818e3ec23bdc057013505ae3bd816aa197133485050c9818e431e28e8cf6a18b0f545a450c386860582860c473164d42fe2568512a17b147471a50bb85a23aaa85cc2cd0f9d42de1288093170942ce35980fb05621ec47248dfb216542d673b88211052028c72490b39ac613bc2a050b194260514857c53102c142b630d843aa14314642a0505786d20d9c4f74f2389323c8a802c81b032d3fae29f811a9d430da473f4903859a0b444814d5186c63a4a0fdc4cd059a37c208dc1fb023634ce0c58cff8a4e138c2a34b5d85ea32ea28dc3cb0a35298e17a8b5c8fbf149c0c58ef48a37131c28d84848f5f1ebc24c8d288f5f0d8c85b41fba00a046c0fd842502ce1ebc67f8a63159a29f43ef837f14b20b3407d87cf1a522c841248df5215e0f2c17a858d1a651f7e3d7811b084a040c3ef82df1fd51f7e3d78acd19fe29f40fd8a63200a046c5858ea10a360f2c3ef868701ba0b7c1ac8d508fbf04f426884850fbe028c82b816ca0cf0f2c5274feb81be20d267fd005216a046c8598feb0592037419f826919fe0a7a7f5c7af159a0514802811b1fd62c2c833834313b93fae268851b079612146bd88230d96127c7f550678a5a037c0b14c8b98a230240538c8a8f5f401408d81fb2162298c8508fb9215a29f452c813d01f63cf406e88330eee0ca43d789dd056206b417a9066a143428408d50b79a52127c21350b1a00a42c485aca59059a03ec7f550b38d0e3a2e06e833f1d1542c608d8103028a230445f80dd067e031416f82691b0627740368067004a080c19284fd02c542be6fa8b0aa15b0b3452c50ab84a22c6a854c24b14493fae7d18a248e93139c03882f5035a1d245bf82a71b3a3faa41ac52d09ba03f441a8130a14f0d0c0b150a181ba0ba21eec59307b9422e299908aa12b0d640ad50939b023a02174c10300e20ba46c1508b828a0d1c0b14f378a3e38d2750c4d116423a845854d9181be104e08182df0261046e0fd811b057e104c2338d911d6224626c8c46b126d2dee1ac871891f3240c07d8fa311f1104e20982bf1275104e15f8b7b1e6e104c84a84df0a4e1b0484944279b221b2a209c2bf0826115c4924413a12a2dec213851f057e10942098911067e422c85082c9059a137c48282690bb636247d48db50b2e0a82850c51f09be24b426390a7072e1f1c3e48d7b0fba12148508496a14f092c47d4ea986560d8c71a8ea90725429619184238bf6108a72bc1451cad104e09e83631c6a20c405184130939428e12588ee882b05242894413882610540b650a1879216ec6c45095857e119c48c408f811e1cfa746c24b059a03ec746508f84d21a8a5bdc427057e2dec84a8910a1170da447d4b7b9ed223ea213c915057f11ac15f440989be)))) (q (q (ReplayFast.packedGroup 6 0xd5435384949b9303c43844a65835a0a7a492c5150909213623f847d04ed0fce06a84cd0a7e059c42683f3059a0d9c0fd90b521660ca4343825f0322037453243f387e6035429f8167032224946fa8a531476359c3f980a31d4524960b3853f01aa06441f98347028a03747c0484d909a0fcc06a853f02ce06446fa8aa51ace1fcc0519098909b035452043f382ce14fc06a819101ba1334492884d07e6297c166836703f642d485983291b910fce1f98ff908de2a322eac1450ba93726343825f14cb0bd4151492581aa2134492822b01d628ea492c4cd21421fcc05189251e7a299a492c4cd21421fcc0518a2f1ac627a2426c0d502ce14fc354c1910c23051406e85d5867e3e021f9ca3f15463dec53243a38d4e1c520edc5db080d035629f8189070e059c06a86450baa076c1d1891f1cd618421d1c1db0a7e06241c3816701aa19142ea891f03b614fc0c4838702ce035432285d5099a14dc2988851109a24ec85087f301460fcc7dd890501f6417c0a283a3125a1054308c45f1249105623c853b0832405420a43a3899a42843fb87dd0fea35ec3f9868f07450fce0ed818912760fcc1b983390312213442882db1df50fce266905321410e8e1f986c683b703540ed83a30e4e117c30843a383b614cc06a83530e4e185c78f41db81e214fc0c4838702ce035432285d5099a076c1d18a4b15e611bc1678f8d21422af47638ae08747076c1a584cd0d5242843f987f5014635ec1d18ec31e921ea64fe8d931475184e29d8419202a190430986071b990e8e28c84cd018e03a43448e9707451aa60ed8ea91b91076e1a5853f03120e1c0b380d50c8a175426682db1c5e2bcc45388ab0a3242843f987f5014635ec75281450f5209a41b981db06420af40e387030a1a1be46e682a1053e1aa40638e9715c138be16d834b0d8238bc5d783731eab09a418e819f028a0c8437b8efb0abe00845be8d870d561a8a717c34b01e21334717851921421fcc3fa80a31af63d244fe809102d204dc7c080c701d23a5c53d4f4981e204f46b181690116024c50b8d7508de282a717cdc91c5e0f6a6e4cd671b922c5a77dc269057a051419085310e06071c15081490b222072763cec70fed03560c48473126e14fc0c4838702ce11cc2ea80d515de296c23782cf15a237b45888d670fe6028c6c98a2681ab11cc06a84cd21421fd46bd87f301461b0429f86fd0e6614641a58a271ac62a04814901e81ab11cc06a8b269adf10646b740d58a7e06241c3816708e6175457780f11eea2a0409e845f15fa03545888d670fe6028c0b4808b1aea3bd62378ad09dd30ec40fc4ec3828a3e02754c7f30146297c6c98a2c9d4b28546b18a6e87b70f6c5434ea39ac627c274ccd6314153966078903e9aa33e042d0c5311d49125629886211d863e021edcd6314590356353853101d212541ed8e59095612a416d834b0546068406a82c5074a41146a840d5878614c406a81c71d8903561e181c701a90fce28c84cd08ee3a5c6bc87e7006615e42d083f30b820f3c3e9c7d310013a3e296908c9d1314c4846410781ae041a2f7c2db0bdd166e298861f0442166c21e4d63827a358a73fc4191ea139e620c85331ce3188421d4e6b8a66185c76b4e1f8a7640546e64783942a41e43f946119c3e1bcc286835308d211bc56e88ab114e2af480a8f511d8a27343088783201e19e270fc3530a66387c38c86191cab11a44e64415a026105270cc419202a14ec1f3841f1b9a184c1eb86409b9b15cc0a48e709adf14c46b74dc98a62117c2378b0315ae10646b7c3d5086d358e0488f789a7b14c469e4d5186b239e269ec48509120f240639009086d33fe1ac80e91cf214443f84cf79d121222070c2f501c132ee1f684be996f0b7c06e812a9947164c1f24b47968e29025b4cadf1981279e1b389e692030b341688900901f203c1ca4adf996a0e3c6624a759c823adc2778f7e892312447748e54946b0d8c6b7460b9eaa1f2a06acf1d0c161c6a03ec0d500f9279e1b489f0924f03ec1b3816e921f0d8c535490b838a3bea481c1a1033e0c72126c369049923fe074909491fb1cdc66048f98b26189247ac36d0ef921e64148e492195212e28781608efb14643be47a984d20dcc74c46898a323e720a6c4c71f3d0316101821680fb05340624045808a0e1c0b3868905fe01f452f837f19760bd43d448339e9210da03ec07d008a3a443d4d07312751d0e6e68ddd1dc91a2603e80450d120b343d489030e8628e2070c06b01c204aa3d4c68905a201f40228e9112751e961b380fb1d1d1a2603e868919fe1e9429f8045023623e402280f11f460cfc85847a5808a28e448780fb0a4e3e8c1b388f50eee1f246b18393026e1d1e19481608d1301f40228e9120a224ea03ec045164201141c386c102ce01f439b8a5f06ce0e0c66340cf8f9a39fa03ec045070e1b040b3807d0e6e033c17f8363082f0e0466340cf87b22b5c543826108c62bca03ec045070e1b0439b8dc91275012e28e868f1c69011602280dd0d12033c022811100fa105c3d2804b0e8e046c1308ade8f4b046c1308a468e8f01f402280cf0d123aec20bc417059a3fac4d644178222105c3a3851d0d1e012c7548a348e8f293c85c8a74882f105c3a3813d0656354441987c91c4e1f743438f228e8f3fac4db4689819e011403e88c1117e) (q (ReplayFast.packedGroup 6 0x1cb471286e309721ae434384070d1228ca567c01108de29aa495c49307450f5626d872d0bae0f5420384b905f61ba21d1c06d0746360c3f98d6716290e8e0368acf02ce14fc0c8892b06a6185c39383a2959f117c5808d6f08de11cc5674d8380da00446d7492b802201b46c185cf1b5e1fcc6b38ff5125536be0518a851ac628aa6c1cb491ade01b42378ad4969301b422f8b00961f106437a82b70c2e0ba4309871b15ff165c70f4ac581021dea550c61b087929363f980a3146b26c46c989a4945f03745094a1781ba13a408182ed02621ae419f8269053e18460e782c2802318440084a13828a0d0c7c049efa05a290249ac3471c4124a62378a60918f176437448b580da24e2276c72309d922ce7338116912f1bd47f44641812a190241ac68710191f6672490a08e93133c1658df086731da473280a30fee0ce2381c3ed08991a261e489248b9f146428a8b12896b39246fd83399fea13bc765401180220d1c37a853100da14fc0b381911fd23e0c2e742e3899e1a22008c01105c601b42e781670a7e06441b982db04d20ce40a283210df212d423988ca8b9f11cc59244b584d20af40e389030e0638e415042e380da004417187f3014611cc20aca271b26296a171cd6705c61054249847312511056239893485c7133c23990a1096a124c59140118022059c29f819106720dcc20a872d05c5105619c837305b62ebc7aa401180da059c29f8191028a14c40088d67082a1cb4179849308be2bd420c82e9111e173c45a86c7108910566b381450a62117c23787490832223c20a88b31e4a225a20ace19082a2b12008c1670a7e06440a2853100da1fcc3ec872d05e6124c41a8419111e0ba42e78019003e004404d8f0f10650ba637c863505d1223e00d8021078a026c22645cfa02a387c71c85cf0dc520d622f8a4d0146364c50b47d98fb229723f8c0f102dd1f6605187679b2628aa3a4caff12461b1e26790a08d371cb417983b485d314ec20c90bf1d0903567d18a1480db1a6c075806d01aa3a8c06e82e91bea133436385170a821fcc05187490ec311bc74c474988c629aa363cae11ace1fcc0518ea489eb0d8c53740d589ea03ac03680d51d2e1bf46fa846915c2359c52584cd01f60b341b381fb1f463b0a27ac69b01aa01b454d8517099a150427a87f28d3703ac24d8ea281d70354075853f02ce2dc2320c36902dd116616e81f887b70dbc51740eb80da035429f816703220f6c0758459099a28b43208af30cfb145c2a087f30146358c543464185be0cfc134829f035a27922f4c5171df2358a22cc4591d1a297a22cd057099a284c4f78517059a07ec761854081d70f6c22c85e905be040c0758a6f15420ba4265883514f517a6075822b0a6f11a4518445988b20cfc16f8269053e11a40d689cc88ef06b44d2445987b603ac11586c10a7e059c39b838313e211641b4824b1a2e095c4d843db899a0f6c3f980a308ee13d6051888f14cd11de84d82df067e424222cc22b0d82116452d8145067e1fc423689b10e92291222cc22b14750fce1668367072d0f6e85085410a2e2a62043c41d010d0c36310821e819311ec06440f981e20b44694406d87b61164751806d07e60354360853f093619f439d82df01ba0d6429884250a6e1a6c23b85151ace1fcc05187b7146a03e4343871705461bb412f8641027a358c22f816d09ea0c3404685e907830f043cc81968c83190454040f99ace1fdc3ee87f51af61fcc0518515022213342448925077a00cc546813d1c1205b424f80f901ee023436380cd0af21d843b3873f0fb2231c2de83ce951b11cc540469b88be2bd473c89d48cfb0f6c30b8ea301ba0d64298867d0d0e411438d467d899a0f6c75180dd08b2185c33e8d670fea35ec1ac89250792354233ec53108be3b5c57a449b81ba422a1edc4591d4601b41f9849b099a2a8c3f980a301ba184433e83db01d61906236869a896b359c2398b0e89371164751806d07e6126c3438e8b099a2a8c3f980a316920f6a24dc45900da3a8c2668aa30fe6028c30883db099a2a8c3fa8e0b1af614c40758a7b124a0f2425a8329137a186c24d44b5896a117c2fe864115192d26075868f14f52a8e8508d67162d2a861748ad701d629aa544cf91053d1a6e1748a6a8c0f037472b44599d4601b422c8df50c0e11b459380eb1d122a0233eca8101d62c9a303d0c50a622b5c075908d14d511667518df500da3a8c06f90c51c4e2d241e183f31512165c23c85311d121164546853b0832405421d86070cfa144c0a982df0d3622042b94a8d94e603ac5814a898a622b5c44c80eb14d6051420a8a6188be2b022d0c5a102c501b6237806c911f358c503488183424032036c3f31d460b7c08180dd020e0354266888f2142359c2398a611ff2360c5518aa11102220c033806d1b5e0092530ca8d1bea2a22447c3f31d460b7c081810701aa298472780dd15663bec447889106b200547b24e4f8fe6028c06e8e4e94c33a8c1f980d501ba14c472b82e914c13bee77d8a8f00da360a727c5311e3e393c6b18a009c9f1bbc28c87f51c161fcc23b868f1af23c2438083c91c9d3c7e7fc8a8e9df72a3c44788911b06019c0124ec78832113a761c6b301f61fcc3fb80a30f5a1f7479e816f056a1b3419880490b46410c3df4ea381aa3a5e29f8167032138be0a290a68d4f) (ReplayFast.packedGroup 6 0xb4475d8d6b15c2292c34786b31ad23ebc41480c71c92434c8658ae881e70cfc0a581811d8a1f7c70a8a4b15d22b8435982cd10f20532077c7f71cca03bc06380e90af22b82077c6ad14961fcc05180f307d62b8407786cb88de2af2356c7f71cca1f743f980a31536135473b8e6b08de1a1c0638abd1b562b847c68af3205e03ce54d853f022203ca1f5c6c107d515e654d84d50d823724735898714960fae16e802a81df03a43fb87dd0fe6028c54d853f022236ac3438d690d96292c35680ef01e7261c0c88e3f14de394c02240ef89b211e40858ed508be2b72015ca9b15e200ac5258f8d15e614cc1ac87ce80572bc454d8d670ffa1f343fb8e650fea35ec28a82d1099a22ac45288a71152041c81f80c701ca1c247608fb7090e03bc07985bb079200ac1fe8579157a1f4439f8f0f00ea00946de84a907d540fe3fa8e0b15e22a6c8178af30d1e42f4537833f06f240f2817c13f205b14cc1ac81629e1f0d7480783968f9f359c3fb8e65027e13347b98e6a8e0b29bc57982c90e0a2ba478789871eb61f3c48f82df14951c16164832b0a3a1bbc6b38e2b0fea0d7c7058a4b0e0a0b843478af09e1f0b24816891f205e292c1708af10d1e3c3c85e502f899224a43e48e651cd6031c2938185027e057c1aa89cca05b0b2417c82df15e2292c263868f1252363c73b4f0f90761f347878a14a053247c80fc2d1202703c406a500f8496285207ec0fd07bd403626f885f1ea13dae27286b905d63daa804c26b02b93f7e39383511fbd401608284bea00704f4195816a85fb037c26e8130826713a417e8132872b092c1ca4ffd859a24a2789cd8d0036008404f46f18de23c72778c68f1de10c6618c8f129fe33ab408a4f538bba3d4a7f4c20f03e93e1e09f81811d0138c60c08e309c971a7c1ac87151c963a8c7c386e29fcb062c7404da981d236a27eace651fa9126624c90a09fb304f43be4e518a6239427a2c52f0c423d12402c52f10093d4e272840e925714c47a942bd8342067415e45798af224aa004c009000a0ab41328fc18aae070a0e0c5a50bce08e40e04fbb80da046a7cfcd4719fa08e46774f9d85ea35fe0388d7e9d833b042a04f91839a0eca7c1c69f1ec30bdc7b04f7b865626ea193c1a1033e0c9a7bcc6b321993d4e0a290c2929b093c4a64aad82362ab2780c0dd1ea527064e0887c8fab1f540444d399a723c027bbc585203927ce347896293d327cc4a6836d13d138761bc8e1c9eab031c7f24f499ec60f3a352c025029e1a923e9c17501410f46013857707fa120c1e887d30b85377600181fe965b00a45968ddd1ac139362c09018959f052c0bd8acf01ca39340b080811ff93c8610180248fb31f6441c4f1f8e623f6224ec35109392a8e30c871f1545182e30583949e1f0cac1b083929e13062c0224eff9dfe15ca14bc21d052e086a782c1851ad5386e35c8e1a9df7138439085498a4e06142a44e7b8a32133c3058e7a84c300441304e3181fe037417c8e3081d703ac0224ec586f23b82759c71f1d651c5e1be8ee08dcb13843908e448b5b1c5c37186e50b5a3b1277cc0f5059e046277ac35b04b93b0e37a83450e311b8627086e09d471a842c486e297732ee46b04e99996a31a40548c309d2f19ec1324e898b0a00c46b04e21855a38820e0c1c1000a065a73dc2cb125139ae1658fc09cbf134c73d4e51869e0592727c13f02fd1b26392854a87c303940b140e79c4e0f8414780e70d9138ce05e80cc9c4b30341fe8d40802f005c00e809e9c431e3c3d18b2d0aae099270cc6510c9a34726fdc531083242b26f8c5750b460ffc32985c09bdb02041064d83830604fc29680e9205d35d629e813f01911b2e26a82d10d950b960c482e51d392dd62708b498a4e1512581c44b089e0fbc04d4acf827e05f2561c5330dea0d1c38c4aa386ae2dd2546d047123d2a260c28f3094e306146b2492b87fa0f3a494c35f1d250a8e54482a28bc704cc0e983b2893b1c9c82c416d827a0d8c0b64169893a05a40c4846f1ace2a3c8628aa4893b1fcc051849d1ac605a40c48a06893b00440b4818914cd0f06298862106b61c6a046c08d02d2359c22f8929218a2bd2046cb4902d2117c1e0849d06c61fcc3fa8e0b01191276008845f14e50f060c48a9e811b028c09e816d011a358c21289cf07822c0c1ad80dd0d3e12521e0c13d0f6e1464377832b093a1c1c18585e30781249627486e0920f04440b448f98032007c04d48979eee38ca2f9c50f0be50cee19d88968fc3130c4924761899a2b0a262c4c51ca11a762738f048abb17ec2ae46278a66189a1fac0f507e91a262998f208c6b0b3c6f643d589921f821d1c8f9086d05a600883a302d2124c49690531acd05a61d183d50c6a1a2409e80f1092611cc5888d670fe6028c0b4808b012635d457e448f8d3a123a344c3d508e63bd231ac3d500222a32047c08d011d0f561d181670a7e064431a87f31ace1a241ea8761099e24b23b0cd6708be2a8c7358af48d1318d43f9846f1ace0e8c2498ac68c6b0e8c0b3853f0322028c31a8d631e7a1d847d289f08c6b24ac1d181670a7e06440088acf0bae2cf42728689083240546ba8e7f1b12383431a83d713860bec00f8e5f1c491a263448d6708be29c2344c1670a7e0644344845f120d1a2605186891b2627f2344c4cf0fea35ec17d84e50bae))) (q (q (ReplayFast.packedGroup 6 0x5e607f8021003605e240cc24b06ca38f234dc2590d3505e604f8178900b0dd404f8f888e5303ec43d445d858e227207dc0fb08ba23322efc68f115d1176402845d1efa225222ec8cb115a117446080fb0c0615bc2af85df0d56206445b868f119d177e4028729100a063407d85271f56177c66788cb0b7a226a40cc805031a22b42b585670c722d5466b480590b621244218819112220144608a890316232c12880f910a12a2676f88df823600aa402c8051512237c42b4a89912a061442b489590b62302402c85b1092210c44888ad10d6232c049816d01461f1409e8363216e046c128832b07e62012435c81910b6215c54488c090cf0b341cb485b9092232c22e88ac909322b422f881903b62302402c3c3078e21ac433880510b5210e07d88cc903322b422d889a8f73149c38bc3c3078e10da349c527030a152a32bc68f1105180e26b8b7c8bcb14c41e183c71541076e1e183c509be076a07dc0fb11220d2c17f856b0042218412a81ad201515f609b877c8a571cbc44840fb8a5603ec44a88511bf2233a295c0fb0e2e215c44a88ad0a560cac09e836308ae210c69490b7109114ae07d871710ae22b45c88b8503fb1cac46540fb91821c5c42b88ad0e2e2cdc07d813d06c614fc1e188cf0a5607f454f40fb8d82215c2be80fb03fa21b22bec51906561bbc1b1813d1c121dd405187b91c161fcc32b830906161c1c71a8d670cf617942be84550d2620643014b37912a214238bc89510a214f41c382ff166e1c5a46fc10b1e25225644a88df195534a6270872b1ad932ae42b80f106c604f47ad90030efa0b2c460886d118e26be12888ca91bf15bc17f856b112a1bf437d8d750a4e14c446088ab1cf621b446f84e508c6226a44ac9af10ae233c77d88c1195622544654cab915a3bec22e88c0935f38fc05187f3092626bc4608d67116d2a7e46088b71dc621b24d7c36302ce22b41c382ff0042006c27088cf0e420274722809306fe325a471c8c110da042c47149ab814e30324d4c5390a4e051406448e38d72238a411c14d0d1e208c70590bc83fb07f459b49a78a7a052c06449358a722272475c4cd1de1238e29c84e11d99237e35c853d02163b32281c5090a0612fa46ec99d01262bf242cca2506c229f2420ca9f0c62281a41fc36315011bc630a904e87770ed41dd86e182ea270a344c349041113c61a7908886a71dcc0ae418f81ea0b3c8008e6709e1038e0718e9a81cf2794378818f06a6061407388a50e4a3bec6de435393ca063c34486e1137e14941a981648dc3061445289a506ca092c37084d381ea134a370ceb911d91a2637889b0831f063c0c68949031e1bc44f289bf031620fc370853f108223a434488e302362e3447546898e4a1a22420c841137d1b860c5853f10b6216452d88df1d621c944d4806111ba1b844d748dd82362f444d58935134d20fe4df883f136226fc16686b306ce03ec1288e8d07e634a43e48cab11d920fe41f89b091a33ab472f483f907e21061659096907f210441f88eb0e4223441648e4a91a303ec7d188dc89a7018426982cb103f3f5408e46c9831623420c7c9e50de21b244d8894909c6207c0c789bf1c1e22944f189e10d660b341288e751b1e0fca364c9e50de2388429286c89c4322947078dbd93c626c44768dd513c11bc64f286f10a7e36f44df8377031a2524452811b139a3c7c23889e09b7b1bc46d58949030a229429284710d9227826d5c9a51a6641ec47646f18dca278a34cc6990de1231e35c82eb118d35ae35c85d905d61ba247fc52d01be389c26e8181027e3cb45c045e38bc6381a463c4e10e56231a099c071026522a612e8cb4914b3cc44e3487984962692405c2db066a3dc23e8c4d31c7504ae3b98f0302551f3e0ce819b03e1032e2cb80ca8f871adc2e286e88047006c011810f1d991ebe09e8e408ee700fc1ef43b983060ee23a8c18512911cfe7338e6a82ef162432e862480ff05dc03f870996060282382c7eb0b811ab605e8e20853702f414d46918b0a0ff47bb87850f12202c3f586910aae170a34ec03b1ebd0fae2e1875100c50a661f8807281df02f414c402b939a0fac3568a6f1a4a403c077898700562bcc45588a701f2247c06e90930d3a0b24032812a8d3b1ab4537900f01de261c07c891f01ba0fac4558d25114e00ac57990930d3a2af4740851111fe2b84263813d06c60d6c29987af0ee61a1c2de871b0c322bba356c3eb01de261c0158af31cfa40a21f5c0ef130e40a4036818b15d103ce30c8ec281df03bc574818500562bcc29980f3157a11c43648aee81e714cc79740ef81e6247c0158af3070e03bc2378d67157a3c3457040f380563e1c57940e7827e3f92015c02b01e62b82015c3eb00562ba437e818b008a261c09f87c2805722ac45380eb130e1ab4015891f09ba037c0738b808d5b06041f5c02b123d03ae37e80ea81e700ac48f86fd098e1a3c0798ae91ace1fd43fb8e0b0fba42f473b8a6f14963b14075898681e700ac48f86fd031601144c384e301ba1f7c3828b8080571bf4360838705a213541f58ae10d1e147480f898701e629bc38290bd005620e441b8ae90ede1f943ee8a89090a3c8c24b8abd0af30ff46f143eb870e15e41f582d1030a404c4c343eb8c5a0e1c2bc40f3953603cc48f83eb030a15e657480ef21950fae079891f09aa) (ReplayFast.packedGroup 6 0x40c0ac87d302ea0c443d0877b061e0b0a447c17510d6422c1d08b70901f06b40fa477b80ae1dec0b88083026a112a0acc0c90742149c299873902ea0e840ac84ff09fa13ec06487d30cce2c0c040880e910711bc2398ab890f706dc10f486b82ea0e841c046138036008404d445d874209740ba833d0bc206b46f082e9874209740ba821f158a21aa064c3a102ea0d7404580c905d206442938b750a8a137c22e896f12262a2c078816f0eee39943e880c71cae0e0222ec175074203241c0838308ba25cc0ba83a107020ba40c885270a8a137c41380c9154a24545598a8f0d1e03c428e806107aa031c72b42e982ea0e8406482e912e51176134845c85d305d41d0838107063a2c0c580c9074205d43e9807f07020e0c75f8ab100da221429582e91f762a4a174c145083214c4517825d05d22bfc30948759ea2383421089c290db139c0388e0c90d70e8412e807f043e1b840fa48638a6220ca42ec46b08e62ada42dc4fb08951e762c8821e819305d47a183a10fa609241ae808b07020e0c06481230322149c5ba8545094e12a4255833f04d20b0c0dc877b0106365c42d844b0df2031c31785b30c76095c4d282470f3a1dbc47689e31b922522188cf43062a0c44161885b0ef519be42e8c5b085a355a091c17507420e0c1c08269024504d629d84ad088a144a091c17507420e040a283830206032403f87d30a7619bc0918863026a270c0418513095e074c1614135828a040c29d813102aa0c94040877b058612bc7f4813490c705d41d0838107060324091866f02060c4406e87a090bb10a42158c64909300ac57847a19e8604c442d89c2824719bc08181751e8612a409182c30ef6365c188885a8cdf0514081817509fa05640ab832501021b843bd8b6d0261181e040809a88bb051437a8ac3068e378419240c9874205d43d0407f82ea0e84064866f03aa01fc29383810706151425484ab04d207a4161407f82ea0e8403f84fb08ba0e0203fc1750742064403f8607070101fe3e98175019219945818081074201fc27e8159101f17841c043cd88320546298843a81930e8412e8355074205d41c083cd02a2055c1d081e904ba07540ba87d30a760e0c42e819f01020c5c18982050136032402a82c31092203a42ec17510ba0f343e9886302a2055c1d0886b0a121782435c3a103c2097410f85890a76144c225852b16060fb400f814890c705d41d081510a1a1782424c1e9109121761d081e104ba16ac3c5c63b1bbe1e2a1e6c175074207a41c083cd0705216e00a801f004236b2428c5131b8a1bd41c048498b161a8a421c6b9070520be2f3823900f22d346dd8196901f1aec6ed480b8a4e3bf228dc68f0a352016010801b0136114a3f3c1ad20351f1e5ac80228f7726bc444824f10c51d1e44b89e88c9714bc325432f806a0cba394c4d51df11b8604086e089e3063427843b986ea0ee22f9cf0d2061177e01085de82ef17ac0bb452b878e14aa02dc10d00b5011637e804488a7114c01144238a0e17ca042c08508450f361b983cc8e2f03d483846bf84aa4132354c2bd1b7d034e28280d28d4f0cfc81e464b96962c3a263c4c719ed190e00687ba8c73133c53a462588f620ba2efc01f1ec914ae4478022892b03a43534435899e3ada034c35b0929016e034890a80b33f0c0e5805900b50f963968e22873304f428c832b101d0dee2bd80311fe5018e0898062867714c429683e4865f161c7a4407b844a01ec197417b8a7a144c258817a814b32cc052864b0c9e332a052ccb10c8e32ba04ec36113d502562ef88bc812706b46ce4023812622b4011845f1181008e39487df10d6025429f811b10d6059c04a86c10e5215bc2b380a50abe180c355818d10161afc29c802309be22b41cc855f031a149c1e183c70ad63c7c49586250869024e052886b02ce025436088ad0ade00842af801b06760dec44688870c061aac441868f013a024c650873503b6116c43e437b86760294394886b02ce02541bd804502361aa4450445d8c0e06421bdc33b014a21ac04a811b1e1221ac0b38729012a1b0405286030a4e14e4456856f0ace21841bd86bf0046137c38b839988b6224a1bdc56f0d82157c355826906f621440788fa310c90dee16486a28677025436080a50a7e21ac0b388ad0042006c036809d01261cdc63440a58e5221ac0b38095115a008400d80a507320dec19d8887113a01b404e8b2e86771c9c19d845d10ba3eec5c4889c88bb1c9c30c8ac2868b149437a83451d0d0e661c3845d0e5102962b585670c72029439488ad113a2d545c3437b926a1ca2052c37b0dfa1ca4460853901490dee435806d012907f635980f50fcd05e65be84d901f711bc44d4095812a03ec42b4095812a2244466872f112902564668895012a22b423088c71195025604a886c814b2274467409590ca006c2b381cb004203ec0528367070e22b42b5809502f20dec1068c7318ee08e43218c9482f322b404a8367070e006c2b381cb004203ec0528895115a15ac3218383192a31cc5a9822d047226a44658c8118ee095c6c340fb90b623040c2852b10b6233407d8e0f03fa21ec47188cf029605e442882cb01ea149c4d386ed0e8e09441cc87c70f92382c7328e5f11363b7c455851f1fad07f627081fd0a9114ae466852b10b6221c0c1885b01f621d4010801b1009)) (q (ReplayFast.packedGroup 6 0x11f425684a30d0e048c4f286ab0656165c14a827f174218f45b98b97064a00d44d981351375048e5d586fd0e26039c5d286550c0218142aa85c108c6277205fc049174615ec5cd800117320bbc4df81a70f121fac3a587850ec61dfc3d18bab1656193c2cf823d0b7e0b7417a81230d0e0a5413f8b73172e00c405f8135817a27941958e3301a21fb41fa8e2c82472e6c5cc850b0a1211e427c8ba902462794195868f136a2eb4192412389a22cac284847508f213e437e871b01ce048c47489d314b6275c07a8d671db21fcc1fb81fc82470fc423c861707ba0fe45d040bf8dfa1c4c3f78ba480932eac0008b990dbe01245c781ed05de2cc401480bf174e08b45a6878d0f02069205fc6630e6a1cec37e80e6809300040ec8b988003000c05f813500922e6c28384ad00020e245bb8b9d00fe1132000c001171e048c5d381d3166216cc0ce82c908fa11ec25684af094605642f585730b1216442c98ba317521b9c5d0840d0d860ff454541598092068c10f89be826b2eac09184a5174d048e0008b8f03aa2e8c0e9859f0c9a2cc401481ab0f121fac2bd80ed87fe170205fc13516ed012600182c9095e12c42518b41005a012459880bf174606ac3c287b502b22dcc0988113014e2d945bb807f173a03b41418ba90dce1b0c16c82d706ca23da076cb9d059212bc2588b9705820aac48240bf800600040ea8b8e8093000c00081d3171d00263368baa80072e5405b8b408003000423c80030b0e15ec5d08ba3202202fc5a0400380062d02003c58b1ddd000e0018007174200d43c387850f6a1dfc3d1878f0002068c0c980ed00120ca40918ba902e20aa45bb8049065211e416a82d30d8604445d1800b03d6085a0b8c0ed0326000400187870efe1e3c3d18785000e2e8401a80090592068c091847f08fa05c45cb827705fe2ea43e084af09460cb41988387071e1bf437f8b9517562e9433681eb0dce1cd2091c1a30002000c3bf878f0f461e1c0038ba1006a03b40c9800902e22e5c194850b09f23e3a024c387071e2e5403f8b6500922ee409181c3174e087c2ce86611b8105c6156817116e60ca4285847909f2058406e8177042e2e541c7800a82ef01fc5b2804903d63b945d141718652142c27c8f7280132e6c5bb83bd0fae0e6c0aa8b7300120a0c5d4842b07a500260dc82c9095e12c41618b97055a002405e87ed0e8a0bfc0248deb16c903b605f8000800f1e243f58001168203b405f847d08f240445d185a3000e0fc42e085c30ca61b043618bab174a2ea43899076800f141c23c84f9000d05660aa8b7681db000401d80bf9662029c0598b6516ee01fc5ca400790660f7a000c0010f1a1e04001cdd7168100065ce82af08f2000c3d1877f00023b940e18ba30a9e358401a802917424044598400188f200040238d6103562cc42c38ba320222e82001cb9d055e000c0df8229172a03b45bb400382b22e6c5ce8dcf174e0abc25782c9096206e41628b2b0a161424283847509f2153c2ab85a30b52169c5d18171172e09946e88003000e02fc05e8d61037a1e14114836106de1ed45ca82d505a6199426a87db1af605dc1d4817b12b905de23c8a3d218e3bd451f41718b462e8c5ce8dcf174e0abc25782c9096206e4162847d08fe09dc1408283066a0d0419e8b73175205dc7448ba50f0e1f5c0b881bd04522e54332825c82e311e40238b3120222e845a0842f07a503b60ac8b9b07522e746e78ba7055e12bc16484b103720b1423e847f037e070c0038171172e09dc19e80ed04b905c65ce82af095e0b2425881b9058a07fc1b08a4082b32e7415784af059212c40dc82c50a16142423e847f06520c8c13b8b97060207fc13180071f8104d61d88baa824709740f58ba30af62ee45d380ed8cce2eaa064c6ad0e9d02ee4248a9a80ff032403f87d3074209240ba835d0116056409a83f107ce048c21284191ade39fc436862f0cce064412e820b1ea60e041c185431c5e1b044218de905d61c8402f86e11386074c0ef82ff028a0d0c1548d890876031c34380750f1609a41e485fd0bc2167416186ed01da05c412382e90cb6080405d875b048a1d72174c937164e132427b42479022204c122c0a31af605bc245851d1341080610085c30ffe200417487a30f021d540d380891bba3372100c5510aa615ec123878d048a022400081c319ba336c131881b040109163ab87530f4e1e4c1224247887e36e4122c2630402337a0b8ca1d13222c440b787790ebe1e6c40a80bb048e091432d82e90b86154410087970f321d043ac817085d31ffc400878f0eaa05c677280010111048e3e9813507ce0564064807f02ea14ec1d0812303223cd42a1840710ea01340f381df088e199c0b8825d070238bc1a182e921063f2423c885085770d1c325420b84ba39c439a4135874205d41c180c902ea184c1d087d310d6051417682bb067e0c443368667026a143418b90151606007c0a4887b137e0c3c4f14135819205141888667067e05640ba87d3074204d42f0844b04ae082a188c0c907421cd416e86f508b90c3e6d58948857705d47a1818b1e5203242a1807f07421cac421825d05d635dc373830f0576203a187c3a104ba051422e834302ea184c3e98317062a140c16183ed039a1e740a442ed90d603240ba83a10322223c39c87370cce210c27482ed01ba) (ReplayFast.packedGroup 6 0xcdc7b645918d7609cc769458b84b21cb41da457f84b22dba2bac99d130e11944be45579f2626621e8c63f043907ce0d6825703e506be0d783d08193351c0648c928aab1acc16686cc87eb09a41fa45539806029c63f452984a2092c513433d867a1bc412b81ad040608621cccfb3064504961b1839881a70494069450185da2e0a01ac6a100690f861aa83e083b315d40ec428786b60a1a217c0290355070e21781c284f31bdc13c44f9802a177a211c501084513de4818ace89a70bbc35f43bb81020eea093c2f71c95034e09380d283fb13540fe40e39d060a3c07144a58d7a1292268ceb5129112fe488836311b512e65168361150d129625c86bb1e31128e0548bf6864f345c0548c9685d314ec35e8cba84670c9c11985d105d105ae1b1816a858704340e282c2891706b43ca448392ba0d944a8447b86fe225c69f44758dae35da22ec71f1f05111e0a48efe88831ae417086e6887f0b7484743f387e60a820e4c205040615cc01286bd0391109e1258a2087eb0cf41fa440d86ca0e521fec25707790d5e1ab869487eb06b435183f38ff60a7a1f5c10d104a053c36743df838e07c21edc61f20750f4e1e5897887a315642e8901a871b34fc1c68d30868b148c76b429b84ae0a6a121c243034d0ad6165876d1cd50a6e30a85d10cf1091637e834501cd06ee12584d505a20d9407a86b309a60e5c12284270f8a1f243d687dd1cca0ad45e78e6b037615dc14d87050f550f1619e8a6485831aec16043bd8bb21f9a1d6c351210d0cd67ed8b1085e31434287832085570cd4178837305550eae7a18f2886df0dbc68883a11a7d0dbe1d2836e87530d841ca43a789fa143421b43a384b22d821cdc3af19850dbe1d88d0e869b37dc73b43498b1e1664373434386921a6a145c34d05b61c8c34f8e47068508ce0fb81f3051608ca1a1c2db0e461ae434f86e3076a075416243418312331218ac0b518250c4609e8e00830f0d245a7412d89c6061c07f812c861f133c7604307894e12a42dc42ed878a0f1c225802285d3171c2b942d98c3241947ef42d7a0c62662169c25507650ab60a2832285572ebc08185e2850f42bc141c51109fe3f82140c5651ba509e6138868484cf151c2a584e10e69099614d81950565094e77088ee848f03fc0c0812c848b092c1b28eae847b399438b80c70e5108b66978d0b071634d210dc8970e8e086c1b5837112bd086e1ed895484170dd419a83b684030bec25b86e283ff13a417c8ec883b3191c12941c38afe00bc1e7409f8102027a0deca0b06d225f20d1c7571b4a06aa0c9cac907962c120bdc621017d05de632865318c105c626d83e282b3136c25f41358a523b5a091cda11f8e130c264892e822734fc693830719f903b609e88f481a313342618b128193396c67740bd874618a2031c441137900d617b85d280130bfc6ca40038efe0692000c00300122cc40008b8b006a0a745b98027039a07740f08b8f17322e8c02385a3017a2e841fe80630e9e1e3c0e182ad050e2e5a05ec04700022e2c14e8b73004e11e43b283f1050e018c0648b96806b00240008b8b08f212b42518ba9006a07340ee81e1171e2e645d185770d8602f42078764817b2e8c2d18b31008e00045c58ba107fa170c3ff878f03860ab41428b96806b00045c5803503ba2e6201ac00916622dcc0138001171611e408981cd03c22e3c5d180470b4615dc36183d117421d941f883ea801300040ef8b8a800300045cc803503ce02f45b9800117320a3400481a3042d02f605e8ba9001200045cc81a301a200045cc81e7006903461478216817f00ec65140bd806202fc5d1857b1ac200d40008b99017a2e840688b8f03ce02fc5d1803500761e243f58009034611e45ca80ed07c60fc432c80cc81db164c10d40d1806a00040eb8b98819b15ec2d185c0817b002401880bf174615ec6b087850ec600d40008b990346120c0f380d1017a2e5c13c8216817f00d400081ed173100d659880b5168100260048585006a00045cc8123166200a40f48ba3019a35843c487eb01da00d405f825c81db19140764123806a00040f38b98819b168c0e88b8e817f00d400080cd1731002605f803500122ea40008b99017e11e45d586db0e2634e2066c3ab16ed02fe5d28ba9006a09240008b990a16142427c8bab0db60eb44df828f052a09fc5cd8b73172e0c9401882670efe1e143d187630f8202fc073832b1ef61fb471984d51cee3cb441581850f9a0fcc49f40bf8a12142c5cc8ba9051e09fc1928b97052a2dcc5cd8bab075a26fc36d8479017e0cac7bd89b70fda26d47c68e32817f09245cc8bab075a26fc5d4828f052a09fc5cb8b73017a2e6c36d8479019a044447280d106620c041cb87c90f961f747248d6713b2109c73b86af04c9012628584f902c500d60008b99172a00d4024828f175101265ca8049006a0d644f24049806a01242c280011732069c3bf87850f461d8c1468b73006202fc13c8b96817f2e641468b7317560e9c4df8329017a0a6c74b8e3301a23aac73d868f128e27640c28b768093000417b8b98806b00045cc82f7173600045cc82ef1756142427c80bf174e00d45d480490dfa1c6c073865f0e7501265d589e50e6a1bfc32f8ba4806b2e6c23c8001173201245d182ef137e15ec0d387890fd61d2c3c287630efe1e8c595850b0a12))))) (q (q (q (ReplayFast.packedGroup 6 0x344202ec659049e1952021c0470a4e384409d80470c02029c662804304ba04ac12e82a901fa10fc70386a70bea0172021c60104ba2e44293804280bb07540e985f880872ad403f8043192605141f080730c09010e1548043021a07141f78cef00ba07ac0ef8d430e86339a053c047014e13d41c18d3f13de25ca053c4f5070e0e0c69f89e70905011e05380c902760384023412b8552051417f82691c6e349c1908211041e35146738c57204216040168d610efe1e1c3d187d704c6070c33d8d410bea3522070c3791d4e1a6c0a28f1504ae344416e838c808f029c064813b008e096c1dc40479556029c06480471c620bdc698812b01c226b2095c5d91a861b0432283fd035a167467380db8af6090a023c0a7019204ec0a280471a62089c07f81811c2a35fc0958d4104460b341a0404785ea191406d804710f23442023c2c917822f1412481e703ba07a40e88c0d19ce350c6778047005215ec2d181ab0efe1e243c787eb1dca06542df85c106ca0fdc1c887c503fa239a06dc25721523442053c0c9027608bc0538aab076e3a9c04c809706f2240c08582a906de42ac68880fd01b61ae47b582c503aa074c6a18c0d07fe06fc56440fd83ce07740f481d1181a339c6a18cef0af6168c59640db86f205146db810705ba1a9c21f80e501d216440cc86aa814f04ec06481450462029c85586c11a220bec17380ff030238542748b810266036c07e42fb83ce07740f481d1181a339c6a18cef085e15ec2d187890fd60ffc2e142e7814e08c417b8d3114b203861658932814f08c4855814501c2029c1138d30814f0dbc0d68ce71a22079c0f481d1181a350c677842f0b4615ec3bf8b2d0f1e06541b28d3f198a01fc64980a718ad038607f81811c2a03847ce80fc84632aac117c36f04aa0ee2113c901125e0b2c52a41939bc2324a064c13b0192064a111ca4720ce290a064c5571a2203242e9822704460eec23d824b0451088e4a7824b12d903262ab80c904460dcc1da82e70b31088e2ab80c9044634fc1da82fb0b1a0dc4114ca0f02362882111c557019233140c48d1106ba0e741cd82290bb228941118cfd0122324c3708679010207e4109811e845334442c685a9059e28840488223192633f44ec86e1091503267d0894f1a220ef469f822f045208c406443bd929e34441118cfd12b2250c1ae8313198a06241ce839b11b20b3c4ca83bd035a0f142ec87c301ca139479c455784b6089c662807f19262664048899904b6174c1138a0f023628841ddc8431e95089603f8cc4832704ec11281931a2242ac553824f1405064e1128227198a01fc0c98c92844f34fc2ab8aaa8327064c0488a1f08d6283a0c9ccc5044a264c327896c81fb03f46a081bf03262b8a112c36f198a169c6888225044e0bec1da83730c4e324c512822319fa1b843ca82130775189e0588d108b4f09541b7cbc3178e189c2d3413b827613d41b746318cb6324a1b7c13b0c8e0dbc42c863086df0dbc34dc377155518c669f8175198918164d58c568bf338946a144f5830a33121bec5f91bd906fe27a81be86df0dbc1be44f588ca21721bec37d06d634fa25ccafb0c6228921dbc3b715c6115c57b43b788d612e21b7c18319890dae53e8a5906d6289209dc13b06de0edc30288c7076e181434d86ad070234fc27a8369023628aa356c8c70a4e384434a8a9708ce2a2a34dc52712e60e0469f89871c22119c0de465b8152315a2cfc0f5059623441c9459995d2046c58f458d948e046c52a447b9526046c554436f82760dbc23d872f05ae34fc1c28fa505ce33140c483a10b32176426d8d430b1a35042cf8a0f156e024471283ab1925167e58583cb159911ee397897f05ae34fc1c28fa508ce25d21b7c601133233142cf8b1e86832b9458383cb159504ee09d834106de174c32d847b0d361b941bf8b471a7d1a6e4b9847b8dca11ea32dc34106de196c34d86a30d5a2c940788251150a05ae09e816a8d5b24e4351c11b10911a6e558869582362a6a32dc973133e11ec46d82d105ba34c21e9c98307a6263232ccaad152919564ff811b1409193e1288d110c9701fc323cc930156315a2d4c5a9123918f6478811b11ed184e4c38991079625f22cfcfbb15d1089e113811b0b3d089e571824f141d08964c9824f129d088e1118225044e03221a0cb9106820eda09dc36f02762e441db45a78c52169c6a244b988c22b620dfc471156d04ee1b781bf1a22184c30b8251037e344425c86130c2e315c4a684f5156604ec28f87071062028c5338915027a03c4669454f82362c920dfc4b91a8a18a45a29039195a33f462b807919ce00b41c086050f1634fc1548d470476179c0cb87971b4a1d046b0854f0af606fc6a181d519dd12e625c86130c2f267441f8aae89730e0469f86170c7a12e44b8463d8bfe261a30bc4f50bfe12e455944f589ea2a6a309c3811a7d18161c0821b1a7d0dbe1b78601831a33121b7c3b7198a0dbc2f1cd11016e315a2efc55d1b950dbe124836e8777315c10e82211a2202a40598c93181a078c1dd45a78b4e27922e9c191198916a608d892e8b4f275c2ff89c8876f0e042d3436f85ae0dba1d2cd6313490e6e1cd83a4873f12341db439b87360e7c83543a5997234c41d28d2c8b4f0b5c69f459f9632093c510439b873634fa1ccc149073116663968d6a8b2f) (q (ReplayFast.packedGroup 6 0x2f429f86a3025a086c4a48527017a061400c8cc117fa0a3c0308cd90d1e2b1a10dc52713422b5c0c280191b3504b629f805d0d460d5405e84df0a92252202ec0bd17220d2c1dd823f00ba02f45ba405d825a11c402e412d843602f476e832906b20d5419f812d06aa02f476e89408437017405e818504a219141aa88a8825b04b44e28b5f136504b656990bb14d1017602e8d2907350176096805d06520d5419f825d155d01763198243067e02f46b684ab0952209c76e826704360174157828d00c208fc1e2845b15e90abe18a8c5884cf090c19f80bd104e3b74133828d00c208fc1e2899114f62d7c58a426784ce3162146c33f151e243c4be405d8a4601743308ed6843707640f381d313860b1410d8c9701563162133c0b71a2d04b60c2812d017a0d541db8bfc80a7014c6b941538a3a0a3205ec0bd025f0d2c11f412d8a4e061476f8018817b34cc1a5812d06b202f42938266817b090c1a5812d06b21cd4249833f0652061405e851d162229ec4968341132102f60a98185048604b41ac833f06aa149c194812f017a0abc4a48917137a1bbc3838831014638fc47642af923e0e44577412f865225244de813d06c6273c85b89e0825b1cac096818b06aa04bc07382af13c504b6395812d067e04bc1aa894905ce23b45af89bc878b0d5417388ed077a26f2096c72b0e4a0ca4594893b067e2a1c85d812d134104ce28984af0dcd04b60c28527025a3cc400cc13f0032006c804412f827e0614293812d0a720d6419f86251e62006427180ff025d006609f900903b2003400c804d02650ef626a82d10096208c41c849f1edd0ee646d811b123d08c61188ab0825b0d2c096823e873b1acc74a424d849a37cc320425d928a277c85d89b8825b090c37e8387025a1cd41aa825d073a0ef40c5818507710dbe1b08950817b14e420c8ed7017a17ac1b78dc2877b138476843bb86aa23b21dcc8ed06aa0ca412883b902d625221dcc355067e26f21dbc0611149097619f8355048604b4194839d04ba062c0c288ed08d60e461288a6f02d6261a12ec3551e760e4437e8629123e17fc1c3825104b90e461aa88a5070e09440308390873b04b41cdc35513c1097612e8cb0872309745fc436f895a3a121a0c25102d50c6e4cd811b15d905ae078816a85f7197c176412d86aa04b439889be825b04b439582e786aa278a12dc35513c904b612d82e7025a0b9c09f825b04860d5419f82fb11da0b444ea89bd1046012c24f88390ede397c45242fb8a4e0576074815c85cf096c1aa80e7055f01144a4428d8a3e2b8212dcd33030a0d5412d4263816202dc5e9425b91da42744a4424386aa039a120c0b5184508fe1aa89be84631a544b9412d89c604b41468f3e845f149c0c28a710956151a113c527030a3bb42a3422588a2113c25384fb0a8d088e05780b5185907f605a80af1841078622b8469153907760ee80b703c107760ee8c2683c302ac63f41dd8162311a0ecc0151f350736299813b8276056a0e2c18302b5070e09f8b6a838311ac574413b82c604fc0c84047808e04ea027c04f105906fe02981348347065438c419989fa20720cac4fd1e55064e27f8f4e82ff04d46f7415988f2056209dc553188d04d629e9004826704146c6411f820a05fa07ec1f10b66406a064c31b0d0609da03bc7910329017674284a71ad9011e0238bdd01522fba023c0ad0166309a017c793038100162f180fd19ce178c017842500ba30340028cfd18ae00b409587571b4a35842bd81eb1a85001600285e31bc2191a002c00501fa178a002cce7005e178c6a280471a86315c01684251c9a1dfc3c3878f0eb202240028077192602d46068cc503a601fc67781e71a7e3b941578d30808f178c02381e119cd011e01785e3008e315c2d586651a8a109472687870eb204ac67e8d8b026a10e405a90111819011e2f180fd19ce00bc21280c91a8615ec0238cfd18ae029e0958fd12031011e67380c9014e011c6738d43005e109408f8c5700ea00b40d180888193178c0648cfd1a8e07ac0ea8c0d19de20bc62b40c98bc607ac02385e31bc2181464940a7808e351c2f1802f084a084462b8cfd0192179c09587570ea636943c981971f3e07543758d42808f35142f180471a86029c09981df181904ce0538d47005e10940ec8809100604cc6f88cee826707342f140a7814e351a095c02d1b4d029e017842503b220246d28ce71c9a315a023c5e303c2178c6a2804703d63032023cce70b02351c053804719dd029e2f1901d0efe1e3c5a68241047e324c1128d3e808f07542f1404388d2220a017cc57014e04ec673802f1a82029c6668d4318ae011c021812b0af6315c01680c902663eb43ab413388d20222023c02f1a82011c1f88c571a8a029c666842d026604ee0ef812a8267350c6a2865318ae339c0998cef03a6088433c89ca826703347f78e4c805f178c01780fd83be029a017cc570256315c02381331a8a0324673858707e210ac01780fc8267339c2c3802f07e23d8c0e1412b816e344207ec7d5079d011e0538c57008e1b2c02140e18a6639a45b540c980f201dc0c98cfc814f303402ec0b518ad011e216842b1a8a1a746a04043808e010c2f1825704b626fc12b84f5198a192c2688d3e8087011c021805d031a366202ec0431a22011c05384f516ea01744b940a78a52) (ReplayFast.packedGroup 6 0x31401380ed1c6224ea076c0c501da2682062c0c503060d3c17780270afe3944234847315dd09d60c1834f06ea02f2062c02701da03141378385068509be239899c818b40ac46d80f50189082e6bd82b0818b215442b902b092626442618519069e0bbc85087f50fee09540d68d7b1cca0a8c137820b130e118c4be85dd1666190c03780c50049082e1378271035a095442a88572056236c1a785311256284c10580c70512081418987d1040209d44be420b885e395a076c167004e03b4105838506864302105c0ed08f6082a158c1ad05a503b610580ed0a32082c0138493069e0bbc15882590686133c7fa87f30fea028c6bd8d93035a2874169cfdd05450ac600885190416133c01381672056124c0d482ef1fea1fcc3fa80a31af6364c50a8477144e287415182550bfe09bc2318a0b09ca177407e901b0c862d140878bb307e509d612a82ef09ca17740f883af2036190c20885b500de043c28184f68417059c0138275070a0d0c1054275804e00441a782ef041615fc0c48520841740ac27f40ed8a32133c0768478817b0bbc16940ad991602f405680b3185d009e1058d83004e2c7c8158027165224e452e84cf07464282013c20b1b06009c52c8027133209d401382ef06e2289213ac027047b40ac4994027804e08f44ae41bfa0562412013c20b0a5a120413a8027037e11bc4bd863501df11a44c2402781ea0b3c359834f05de01b4660873304b20ecc1ae8339096a18e45e488290f62031c0138bcd1ad20ac40af8577026e1df40774275899a40ac1cc423d84160d3c03686c4837f13340df420b84ea2c7c13a902b047a29641a78183041624cc590836b059e3ee41778b0b1fa6053406388210f5a0cfc0dc8255035a024c0f8420b85de0dd4216820a847b09d452c82ef04ea40ac49985bf133213bc07a8309047913be1b88a22847b08f43bb848d8fd216ec0b7430982360c240638a13141e0dc61b885d31b250c2616786b31f623a7c394427585de09d40c1830884eb09d4815812314ba173c2a083a38fe6028c3b3899e86b311a45784309869e0c2213ac27503060d3c1778309861209641d183b306ea0e740d6835902da3bbc1aa430985de1ccc1844275a056048c24684ef00da257417781bf04ea263a0dfd0a10fee1f7473281be89df12348158123069e0bbc27786890e6609641d98a5f06ba42843f980a312ba412c3f844ef85de0e7c1ae823d0eee1fdc86585411ace13bc765898e891b40ac482902b02460e6649d85190a821fcc0518398873f0bbc1cf442d891a0eca1ccd05d11b50c2612a8b6084eb359c12a8308837f2f348368bc8829f177c10641498292053c012832104ea0e6202cc5dd0b961b7436b86d307fa0a9c1508355109a15bc02c81ef03b209ac21681be8ba708f43bb45c3854e030c15043098d661fdc7cb83088b2f0bbc2cb45bf9b6226622ddc9f7012225921cfc39f076516ce6be833e8b53145c28a8ae08b4f3efc4c045919f7e2bba2c3c11b15e51606486806d11a915a623981c08acb3efc5764561932e046c573455b88e225ea2abcf471a550ee61dc89388aa7345c60980b318b1122626484888a9316644cc4529932e2b9c08d8b1c866f22d446d428f83060cdc0e2c375051e071223dc01108f510d67bf843488f7133c23d851715e51486234891e8a3f257408d8a4a8023004449544ff88e624da27bc9030d4913d626780f10ee23fd2251c4cf01e222cc7fa41ff96761a7c0ff86b506aa391c0f28f4089170cdc2c5447b9d52150223cc5410fe6028c3d4442f850a085a16dc12504d20dcc16d8e071f220a8a216c039006e0a9a215c37912050ff60d0819b05410eb639383ac87ef06842b0819b0ae21aac15043f38d6e3b6a1e7cbfd196a02cc61843af875e3ba2152c1ad05490f1617b81ad0d3e0d5c1aa86811bcd0eee17b82a6876f0de40a581251e2d0b0613682c0873b04941cdc55b036e18545a742658f4e1d0413243598aca15a480d8669169d0c263fb87dd059e2f342dd830886ab049449e434b824a3c1a19fc2cf07390ca60928a62862b049471b42a5824a0a92153c125054d0a8609282a0853f049414f430b824a2202184c12513a107260cf81c8847b049411e4093824a024a173c1250bc10a8e09283f281c7038c151428f867e13da12dc12513b505b60718b7e825f1884813412586b2038e071825a81ff2a0c036896881c70174071831481ef03ac54240e3867e038c1aa89bc81c703dc09780e306aa0b9a071c34b01fe04940c080e2824b03dc194835513c62754266868f051d03de1cd812f06520d54249894913aa01ee1b18125027a1bbc28c84c31ace3b8c13387f30fea1a2c05187b71c1638240b6830b06121c1c07b879f00f50e6e718834b86aa0d2c4df88ed099e42843fe87cd06520ea44d2406380c626921c8c45f15210d4e2d9867686831cb47b0431586aa2772173c94901d6278a157c35f06c227b2147c26713c9051e0cf8f99028d099e28c8266851b1a5c78e42678fb23fda071c52d01c509760518d9313f5090e08d8922847f3ab47fe421b9eb23764371412d9bb20f7433c40bd89462f9202ec0bd16ea0d2c05e8b91047e0b9c096852700ba02f429f802b0236236c2a48185027e135c26f8353151a3322096c359017a04b4290818506aa017429f86a3129104b61aa82d100ba))) (q (q (ReplayFast.packedGroup 6 0x349476f90af1fd6143c074886280270bbc1a7804700b215fc0c48012808f02f40138377008e266205ec047004e0ddc1374059808e01640138377133d004e0138fa504b20d3c17785d9068206b43e784d303e21a5c7da8013038e1bc2023c0471642009c1bb80d301da011c05e80f105de0d3c0c3858b06ba12343bb8e651f4a1cb42498111159a289458580610fa2024406380fd15d2086c1e58c990756305207ec259069e186c07e84f907a1061e0238b1b04aa034c023802706ee03b416b8a25017a11c456680f1091a1dd46bd84931616132428e8091069e0bbc0c381ad0bba41541514187849e32040d68fce81fb1cb412c861b0bb219c2069c04700b22c7a05ec23d008f02f402380d301da133c1a782ef030e241c2bf90c081a701640238b28817b01640238027165203b41a7838712760b940698b170986061a023c0fd008e03b405e8519037e3fd207ec04701da124c1a782ef070e40ac27f857f02d223ec48f892d1222130c2f440ed804e0bbc1b982bd01f902f61a78387040e03b405e420782d242ba069c6b902d242bc0ad80d3040d03f6013810706ee0bbc1b981450916386c7d38315100a04341f08f20808f146402c80fd040a03f428c8059004e0ddc154834f05de0e1c17f83730d4e381c18a839f018e2b1417184a300be0b543d987bd065a00141d88046840b3fd43f980a3150a416c51540fd80b2009c102825901fa24e40c480dd0e9a13048508daf0fe508160138377069e1ccc062820881fb009c1bb82ef1ce603160c48336817b0d3c48380bc80b3031459080c500b2009c1bb806d1341031601380fd06ee03140b2c6c10a9103f60628027099a146485087f51c16059437780fd208217ba07ec20502ca009c02c80c500da03f4105825905de1b04036802706ee0d3c4c888eb018e06b41cd816c84171bbc26690a10fea382c28c83770b4e17fc380868f1321081602c80c500da009c1bb898682cb016403680fd004e0ddc4b540fd80b201b4013837705de0dcc0a282bd020e3e9c70386a7062a0f8406380e9040623ac4299068818b03f40748ff9018a08146fd8164840b2c6c2388acc82cb2bec22d8acc81fb031401383771332031402c81890d82009c1bb834f02ca1b040919063126603c42468775161629f437780fc82cb009c0838531069e0bbc1b98145062a09a41f0820504060c8417886f702ca09642f2859b0d5105961a7802706e6051413483210dee0c5410182050a620f84083837705de1ccc40285970d520844107819505420f5c7a640fd8d1e14742988d7b1c1603f2062c165018a186c81340c580b201b401383771e4a03120b2c25b00b201b40138377069e0594377820b1321096e360802706e637f4813861b0e65082e26690a10fea382c6bd85190a621a3c07ec0fd218d0596266805921421fd46bd806d0a320624360802706ee0bbc2c089630d1e12240d69027018e096a07ec4850e02031c1e485fd0b410166013837705de03f402c81650ac213342b282591ce626840c3caf30cfa28b20b2c059004e1b041bb854902ca0164013834f05de1b041bb839f06ba0dcc1058e9d030e11bc4be420b841626444be84cb130d082e26690a1037f1fcc05184691d49059602c80270d820ddc2a4802706ee03f402c834f0d820e7c1b9859105de09641ae81650d8a061c360899111d60e7406381ad02d9061e26690a10fe6028c72c8ffa80b30d3c36090af0a1e14c4856805882cb0f6401340fd869e191436080598e660822013c027069e149c0b2802700b21cbc52e805914be009c02c80fd030e06341a7815b018e257452280f10fa21dac6bd862d218e294a0c3c02700b2063429f8edf0a3d03f60df8059869e009c293816500b2009c3978b2901fa0164177802709e2063429f834f030e082c18d89a10236375455d420b89aa0b3c49590af02b604dc063820b0ab6266a105ce4106da2a1a0c3c18d0a7e3b7c2c389a081fb0164815893a80b3009c02c80fd05de13c4397818703532bc42358b24830f0164167802701fa14fc0c3818d20fd061e0638fd301d22b8408d899081fb0d3c0c6815b018e24ac76f872f01fa03d44cf8a8515aa3cf418f87d081fb0d3c0c6815b018e0b3c7e98edf05de13c4062837101d22872062c99d08e225f202cc02700b21cbc29f83b9014b03741a7901680b3009c1a7818d02b63b7c17784f10e5e40ac0638919127224dc2de86b301d224b428e868f098d009e02c8a59069e02940c1805905de009c2bf80c4814b01640528a5881db0d742be40a580b2009c4ae80a5018b11cc52d40a5869e0bbc1c3857f02d211a45254059814a2c840768183069e0bbc013857f1ca2031408880a511820a3c07e8255041206b402c901b0ac62d140c340fd83060d3c05e40ed818a029401380ed069e0bbc2c5825909260e1407e8153070a26645128b0b1b261324105877481fb0514177834f0b161cb412c8493035214c430d85e514260ae41f28221043a1d9414e81b7050a081418b843d0dc6398434285070b8a111a076c027018a0294402849301ea04441a782ef133222fc58d8a251616364c26487771cca11c45668255035a17743218b3300be01bc08b8d8108d6031c7c08ae8818b08f4052c34f05de009c07681830afe39441588111018a2c9c13a80bd041209540d6805901fa406c5a280a48563) (ReplayFast.packedGroup 6 0x4642b7855f0d5607340c38d22839b03ec39b41c581f6008408c856f0abe1aac39b8d5c8353228407d88bb0042025445e81190ade157c355856b1172188c39e8e62804314ac005835b002614cc6ba87c70dfa0f0c2b5856702d6070c81081a9038a1864388802110ca18ec22987bb02ea073410a82011a02354c6a68d5519d208e467881d103a6075469b8c131a9e1b0c3484201878608046218d0319fa341c6708dd70b061e1419987c106c20cc2100c0fb047608d46af8d4719e60c0c0e881d51a7621da0e6ccf51a4208ec68b40218f8e15ac010820c838b15ac0108715053a083406941a9802603ec2b580210e761c3410682970cce0bb20b5c13f030a05aa07dc0fb1182202c0d440fb83522cf407d41a98352149c02e80230a76201409f81851df63ffc31241bf87f230420d4c1a9117211a40c688a2835311cc460418d87860f1c298843683130cac1d441878cc20bb20afc12502bd060e0928b5682d70174799416986b6002a0afc21d00150466009800a81a7087c00540a593fa25ac1b48a6680c70d8c1b7400b824a002c0528063027e034c4f288ed030238544ea81191bfe203208cc68f1c62278a076c4cd069a432a069c063027e002c476818116d5018e00588ed00c602946b3846908de27544e690c5138d018e4a487f30146018c1d289bc80c71fcc051800b11da2524052814500c63a044f280d313c603ac4df82ab1469034e00588ed00c61fcc051894916ce28d2031c0a51292018c4ea87f51af61fcc051800b11da01b44f18a3505f213a405284c30a2a0374081826908261ae430882a280c702940c18eba8017029429f811101a6018c00580ed13aa0edc80340ed937e0edc0528d670fe6028c4a480f109a23e52005c06301a602942678111070e04644ea800b0a2a03b46b3411980c63aec06983771292060c052406381a604644df8377129226f4052815f13ca018c7ec415f814a05a4069837712921fcc0518eea823304644de815f13ca21e40b587fd0f9a034c052839705a2278c34f8de91f1505ae05281699ace11bc4ea8f0d138d057e05284cf0a320cac43c860a82b71fe48504119937a0d844d241178e7e359a069c1171362029472a89bf0596029407a846f138e056c4f184cf022214fc298813b018e046473287f71ace428406989d482b726fc05284cf022214fc0ad89d51ace3e343fb89e51cca39ac06381cc82b7029423789c70c6a11a4015411782be061c08b89b1137a05a40ad89d482d302946b38f8d0fe61fdc4f280a31cca3cf43948f551291045e4d880f502d6061c05284cf13c625246c189d50a2a359c3fa87f71af639941798dff090e203408b83c90d0e017c0b4416b82be26c40c4816b13a9062605281891acd061e7b380a5120e061a0c4c7f301463cf46c989a2830f3954052415f82be3d9c0af8861038a25220c1c06d02d7124c4f1415f814a133c0af89e5149a42820b4cde500c2271a0afc11117620e1c052800b00da13b44f1415d8a5a05720adc1250d8903f60928cc481db03b43fa40e7824a3fb2052c9dd014a26fc0c6852701ce41f44f040e793ba02944df818d08e2229205ec5dd1f51029605289e3017a23b40738e311291039e4ee80bd11da26940738f690fbe26f205ec9dd01ce02f44de832b014a278c07e8f5b01e60b2c12889b1118e278207ec11113ba149c02e89490ea222941f8806100322fea05ec9dd0a4e017405e87511ffd02f605289e301fa059c0a280a513c6277429380e700ba1474264909705920b2c4d888c709a209a44d289e101221fc43ba8d7b054611c44e38de9053a058a052c0a505a2056c4de909d028a277405e852701ce01744a487511e0a057c7bc89b082b7029416889dd017a149c073805d1eb6012c4a48751107204fc3f290c902bd029605289dd0a4e0174476818b1ffd02964ee80e7017a1a3c36080a502b6229447684e31da221244de851b1d9e3cda0adc1850d9102964ee80a501cd04be092815a80ef01dc2e040fd89262752079c32b02d503b66bd82da81a7123c4f240bd817a2752062c0df02b502f605e87510c5902f66d5856d137d0296022818b11c23da44d24059816202dc6124047883610ea013c4fb1095004e00980470e46009c1a882ef014a14cc05e83a10d3e0a2c5bc821500b102f60138183008e004c391835105de0ed405e869f15462de434c83fd100a183410040bd804e060c1c280a580263e14023c027031a029405e8b1f017a267c02380131eea009c1778387018a05a410285f30b5102f600980bd025e152205ec255002614cc02383511eea06b416c8013025e009c03684730b4d02960c1802680b339b41aa4047808e06340134047804e060c02c89990026009c02c81830a6609bc393804680b3029402c8027031a2962052c0a500b2009c0c68b1e814b0164052802705de0634512837112650166013806d070e05a41ac404785de12740798384804f004c17780590026011c013835103862662023c01306a2011c3918208804f004c1a882ef075a11cc29f8026808f004c177804700b3095465f404780260d4417783ad008e009e7df802715dd011e009847306a21664013c621032642ba009c2ef002613c4013818d06ee016402385271e5e15d202cc013031a0bbc278872f008e06a4293853f02362bbc2388f2f1579011e009818d069e)) (q (ReplayFast.packedGroup 6 0x1960328024809304940244163824a058a1bacc7b0c9a31e21b9c4cf0e7e1b1a1b5c68707a90d5e1af859e811f023c42742b9a19638a415c42ab9fe20e5a0e1cf1b038505a61fe82aa81c305a4070401b8e42006a1a6c257069906be12b81ae86a7172c1b54241815e0902167c169059d05260cf81488413068433f82088633049438a42f385ba0cf213ac01f04e9061e0c382168477021418c422781320dc20f7c13f030a05720c3c66d01a5017602e81c504ae0dd2096c5b106a5016602c8c45015631f2011c04d004501560cb82630259004e293823b0aba004c0408e5700ba095c1138ac5138614340c384230bf6143c1c3819f00aa19d410982f3168607ba02ac05d004e026c02a8f43138611140c384230a0e0e1c29c854302fe0dcc1c182e905061aec12c835704410dce02e850d0a1e0bc43408232847b0dcc515423b80260204113870904ae004c293805d033e17dc819814504760b5c1bf412d84822fb2009c12d07de129c02e819f0a4e151400986670479004e09684a70a4e15141f7805d033e004c32f823d889e143c210837102c5004e09684a70a4e15141f683ef044e0e1c02e819f047a198c22784210aba0ddc2e885010026041c1c1423d87da0fbc33984430bee017411e81ad19a108f60cf805d06ee08642938539047a0dfe0db8220825b0174226845109f604b42a286670cbe0dd21bbc1b504410dd60d6822086e71a8c4a8412d889a13ec2ae805d025a150c7ff412d889a13ec77e8d73044e04b429f84e306e6137c1ba8a1108ce28221bac38712a20afc05d43738c7a234a096c44d044e35cc27d8efd09c614fc1dc805d044e35cc226845109f63bf426f84d70a1e0e1c096866102c61dcc33780ba825b135c26f812d06e641d412586131a350dce168837304963d5a1b9c3d30496346a113c22702de02641b74197815e065a1b8c0e501ae00921b7c0d701ca008a1abc59506ad0db6228844f094e217a131c0b904c505262d58148851f09a41474053809a014a1b5c2eb07bd0d6e1fc8d1a848302c40558bda832f02e41204079805a01e409587570ea636943c98d610aa2065a1acc46908d62c6a103c20715c10d5e2c7867286ab16e4104435187920d3e70287e08693051411d4161824a05821a3c13f215d02561b48091012a0e5218ac3490d420a82158c315040608d214bc2d50689070e67f84930e75062e08c8aaf052e062c6fc81c30562059c3ef8e9114b60dfc5ae8b24852f070c005873a83872e440e14005824a00120ffc12515bd070e0ff8b1b052e070c5928e7d00da267214bcb251f0e267430b806d082d07fe29a80dd1d7a0be40ff41c3868e06040e1400b852e002a147c28f0015004e009800a869b0e6c00541af835e002a1a1cfcf00150a96152800a86830e74005433f878a002a0f9c1f300150cf61fa800a86530ca4005427584ea002a0e4c1c9001509be137800a866f10fc005426784ce002a199c35700150a6e14d800a865b0f840054287850e002a0bdc17b0015024e049800a84b30964005431f969e002a18dcf4500150c361e0800a86131254005406980d2002a17dce7900150bce67d800a85df349400542ed9f96002a172cd9f00150b8e307800a842b085400541b5836a002a109c2130015083e107800a8423084400541ad835a002a16dc6090015095e12b800a8443088400542d98c3e002a16bc615001506de0db800a842f085c00542038406002a16ac62100150b4e0d0819b01ba0be414f40778b4601da167c30d00150ae61b2886685630e1c4ce8f8702d61ce2155c25b0dcd0a5e06e869f065100be3c7802e851f06b416e829e829317dc104401380260522145c0130941051e009814682ff004c0bf4135802604d208fc013023d0a0e00984a484eb004c19e4233802608ca0e4c013039109be00983da84cf004c1f5425b8026398212cc0130de1049e0098126820b004c08242558026249211ec0131b9908ee0098e1e846b004c412421f802612da10ec0131c71036600980d88437004c6d6421980263602105c0131b0908260098572804b004c01242079316046c583415989b62ce4248840102b1081610282018402115c22f8ae2840b1184235847315b1080657b846915b5076e30c800a8023004400541cd8506002a0aac1550319072e36d8736831b0ae400541798432002a0b7c52700ba06147f140fb8ab20efa04ac7c50f96028c724849902dd008e009819f1f31006e00987151d46149427085ac8027004c301801b118100861958266803705e4009401982321cda009c095031a004c17d8013012a157c010856b0f72188a009c013070e008407d873500160bb43318023012a14ac2af8b631f52008429d85670036149c6998185027e00643128f05039607ca009c0210026046444640138232004c07d865711150636349852a8027025400987b90319071630d800a831b046443f40138abe0084212856b0026188c04a856f01f61aac01183c3023222240c685ff08123ea43dd81eb1a3d063643e84651111004e04a80130e622242009c18d084a15bc07d855f00421aac1e1856b1ab210a46ae862b002627020c6c1db012b063404a88aa835306040c1409588d2063404a41879bf6002a04ac0fb0042046445d8095110e15bc2af86ab114206a4432824b030e071439b83c3085235620c3c0fb0042) (ReplayFast.packedGroup 6 0x1084013855d02c6150c0fc8119065a0dc406b827d07de14040bf828307bd00e602e82db05ae00e44138fa9035a01cc0ec8257031a19dc10b86370c7e09648408527006e151479c84a9052a09e2039c4e309661514094812109f60a9c14f9015041100e616b805d0cda197c0c68193007234cc29380731ae23ea47a8804d0842036410d407380e63ca41f78450832719b432f821703260894026816b0c0d064e33682170cbe0b6c0c9800f006e4204106422f82322a6a0c9c193009a1b841178606832735c422883ef1a6601ca0b8c1c504ae08820a5c4e502e104f66f4801081e706b416e82a681cf102c008409989f614345bd407180e20042048c14b06f209a4190402188323d44008c11901222b440088acd1a66017448c8abd0042026415f8ad481330244568801110162b32010c0f300230044535826114160084195809915ad00860108261002229ac1888a0a813300840088a6b013224640488ad11132095456a84cd00da17a40c98abc813300445358021027a0984487877d1c7e2b5c05187f31ace11a45638309157900864be80211232098404c8ad505a204fc0088a6b1416092c1b083970f9639246b38469158e0e1455e409984c2008448c84cf002229ac0738ad70656026485040e78122117456840998ffa1f341d48a0a804323fc5638515098615043fa8e0b004238c456a402184c223fc563801114d6012c7c38ad68023098412283170022008404c80e712f1026618b8acd04ce0984008809906d21b1c3f980a3037a0c5c13080110042039c504436984c200840738ad280230c5c5668245012225dc008846915710c5e0488ad1062e202c56a4317848a017429f897d02362af2133c39104cd039e0738260848b02441308ad102d60912133c26101222b44122c02101ce2b520dec369206902461308473159a34cc48c8267012229141659075141503ce18b8acc8123091420d8ad701e629ac6998f05123225f41308e8f158e282c0de80910fe21dd46bd8416883703cc535841b083a05be08c8a170dca05ba20ec41b12fa03cc535826115aa282c83d849b1231106e0798b9314d503ce122826104a20c5c699891901e62b5c13080f90dca2b5218bc16b12f903ce079826792fa05ac122c473159903ce130825108e603cc1c88acc81330984122809883930ac413482e1062e0a3413381c885630ac470d441789921474179401b8d3e0ff400d43e5818e175215dc1c504db06b4110426182322a3a073c099159a124c0738ad7158e146426185410fea35ec17940e789262b340738919158e291416580f51db2017c0b3c5d905ee06b413640e79c6225f413084691579026601085331d662b52010c6c1057600843228f8712320bfc5c98a450376282a010c6c10576059c5668ad70042026452282b9141502660a283e51d4e3b1404b809901ce2b1c29680d902c50ae612582b882cf1b040b382bb95aa2b344be814501d62b5c234884905762982208c50d072905be0c88bb0804325f40b78acd158205bc01080e7158e07be08c852d01d204ea073c4cd0a3224643638f8d0fea29146bd8e0b00960bcc535402191fe1d840738ec5159a2b1c347802114d5039e56688ff148a2b1c16681811fa6031c22a80e7005505be0f7839112fa0b440b780c708223f4c5634411958e05bc06390c7148a1f8c7828837009629aa1c8cd33123107be0f7897c84ef1ad436a86d104ee0a82105c1450415078608c81e108d20e421ddc1ad07750d46343835080f70cac03d43f582322aca1d5c3ab1b823b1a0c9c3e105aa064a1b1c369144a0d8c1b489fd028a0da41b3835d145627c40758db714590f563ba8d7b07a9049e17b812683a307540e886e882c313f42888160834702043844125824a068a1f9c12516d10e660928398818b04940624387824a0e1a1f6c1251b650fae0928e16830f04940c341cd824a0732156c12505590bb609282ec8637049418d401b824a006a09dc12502750f96092842a831b04940c64027824a009a1a6c12506990d0e092834284cf049413342f1824a0bc21c6c125071908b6092822c8227049408943e1824a42ba1efc125167d0f6e092902087b304947c043d5824a34f21e9c12512050ade09282b6863f049418f43d1824a13e210dc1250435082e092820a879704946734179824a05e21e3c12519490f160928bbe878704945e14323824a0c8a190c12506410f060928bdc877f049462343b7824a300a192c12506490c76092831c876b04946a443b3824a349a19dc1251a7d0b1625782c5109906ce51b806d12a506c609281b103660cec6da80e904350ec609286311a210ebe25c8b1a875b107477343ab88321c0a10bc125042d021e0a18086868f04941a3407d824a3542032c07d00c90886092822081a7049406941dd824a07721aac4af06a9013e080804f02610e560928394853727d45008a1b11e627ac73d8a1884db095c0fc41498cf219d414d8148843b0b8410e826d054106fe0df8c0f07fe352a0dfc3fb037d0e9668a83f91a250e8e7de868f1f990d56256847d06a907860f08a928743049462b439f835a024e04981f8873b1a1c194439b8bda1bea11ec0a504f60d8411e430b81ba0c2a1ccd0a50a250e56299871a870f40846d94385824a03a47c0437f824a33f21bbc1251a210866285804f0431049e34f83fd024d)))) (q (q (q (ReplayFast.packedGroup 6 0x6720e1c3f109d506fe1f883e28023103c008418b880e00420bfc401002105be2ed801082c3175c008406f80de004209dc5cd0021049e1eb8010824b172400841078806004207cc4050021019e033801081ef136400840bd87d2004202dc4e50021010e07b803880571b1c26780f505961dc200dc05b01b2010c69989370056149c00d8b27133a02f44648fc50596296c5138f6915020b0c19b40bd964e2c945af82d11c060f94540405b808614fc4ce8aef0a9e036407c805f00b6296c4ce8367008634cc49b82cb00c2004417b85dd1e6a23740bf80a1191d016e0218d33126e03e4030801109be017c01584810a4e006c16e80bd035a0a3c19b85f50812028402d810707ee0dc4842820301a5041e13482dd0d72177418a82dd1aee05140d6832d03ea071c08340bd80362c9c0218d33126e03e4030801101b200ac240899d15de2a045af8457164a02f457e40f981b200ac0218d33126e006c07c82cb14b62c9c4ce851d01e204945408f69144d02f627086b9006a02f2092c28f057e0cda07cc0d9008634cc49b802b09922674078811d0ed2028c0de8a26805703644ce8b11008634cc49b853f003600ac2498e6f044a1a1c5408e3f0eea382c07c8edd002201841b040f991be2bac79b8b228057010c0a284930a7e2c9408d83850055010e06c80f90086267458d80eb164903e600d8b26808726742498b111636359c3f980a3082a010c14a82e10d72036400d821304120cec6638d37032206fc1c784e903a2345a021c2e11636359c3fa8d7b0986145419e401b81b226740c589370036296c1658fc48037006c0c58937133a289c83a82d102de2c9200dc99d031624dc00d80430a7e1c845408b2501f2237c12480e1835a0722021c18b003608340c8869f041a0b9c58d80431bd20cfa00dc1250a66390c1ed812501c22c6c4ce831905aa031c46f81c3024e0b2400d8b24824f2674092831905aa062c49b80e111be397414a812714fe2c3426487ae81c304940c5853f03220382092c1250a7e062c0c8813b126e267407885330d0e05840978bb116f6031c2fa8295101a332419c86390fa207fc5a88215194d04ee0c88286824b267458d81250d3e2c92092c5330d82046c05d8edd05aa0734092813b065a3d321c0c36309050db62ee801080cb095c0d680650406085a1b5c4bd09561b9c38986e8821b043410d42838a7e02ec1dc896b05062a120dfc1bf03210da6205801106d20fe41ff8c0486d3102c0088c0707f634621b0ca81164a26745e880d88693302c68480b318a50c7e12b81ad063d0c960db8220853f295c58e89310b6639aa13dc4e7002106fe1048cbc814b0bdc14f406b837e039a031c06304f60292031c06301490196035806486471454779431785aa084a09dcf1b01d237d409d43118dea084a186c30d017202d41df430d876e02dc1e0430980320fca183c70d04250b9e387830c84173c3400841c985aa0882027c0dd0baa0f641e8834b0a1606d40278024820f041c13481c9041508d61d38439173e10dc146826f046a141c2d742c7818e058a161c269028a147435081070d0e175419680c7053a0724244832501a61f8c37685fd1eb90afe063836a853711d41fe4231871a0dda0d2c1ad08b106761708f10823f0f9c008403187960f1c1d980311c661d8c3c281a4804f137c00840159c220042006c19d001a005402b811e8027009c0098231101604b2118c16b00ba14fc360823082f31b0405d4027835a009c12b81788233046414d41cb8232072a0e1c119038509ee08c827a814b0464052413b823204ea15bc11911f90a9e08c88408463046411842958232185a05dc11901750a0e08c82be84f304641634273823222120c8c119032109ae08c8a4084cf0464548426182322a4a12ac1191539091608c8aa4847b046439e423382322a62112c1190e69084e08c8738841b046439d420982320e020ecc1191405068e08c895e832704644b9417f82320e0a096c1191561048608c8a0681b30464557407382322aaa01cc11914cd009e08c8073004e19a432e803906da05d41c1838104d2036422584fb0a1a143c2a28325095209a416e828f05860dba06cc0270cd2129c5a440738a4e009c334865d201a0db42c48545094e138c20f80d9009a07b413585c703ca01ca06cc0270cba19a42a284a708961084287850d083e0db4335816b0136015c06c8ded07da09c411940d98232009c32e86690a8a129c225850d055a05ac2718efd201a004406c8061024212fc48a4121804e19a432e900d0022017441383dd07f6353206cc11902d6017429f823d182501ce1538209053d00e62a6854b094e216a013c0730a1e14340138b7502d6017401c8f35104e0f74008853f01b20adc09082ad05e2084433b863704e20962090c1190a7e017401c8f350022009c41383dd02d62dd406c80730a1e14341c1812d0242084c1088458825b01cc286850f0a7e017401c8f350022009c41383dd02d62dd406c82b70a4e15140948259042218dc096830682530464173412182320c941918273070501ce01385270a8a129c20f8b7502d6017401c8f35104e0f74008853f0896113433088f900e6085c2ca834901b304641c0823d037d01ce81982d70691009e01c866d0cbe05ac0d6821705ae009c0d1844e804f05ac10b8527031a14e4283850d0a1e) (ReplayFast.packedGroup 6 0x2ff43ab81eb1b4a06ac667407d835a085a033c6f5003101760b7801a8073149c0138546806b40cc2254033863a002a018c1610035005609280bc8017002c00d808d00ba00cc27082eb0d72019c2498035002a0ff4172813d0dce06fc53784e10a4e14e411a40158066124c343807d007227f40b58031002a29ec4b584c90a3a0f540de407d80ce29ba005c25700ce0aec12b800b006628c443881cc80cf07ec0058a3b0066231c235801a80bb002c51d40158066002c54386e51475002e01c805d0066002c293872b0026005422d8a7280bb019c02e896b02d6002a033c05d0036068c239816b14f9017600d808d003600c413b8038808707140cc4033807200c40218a7d150a00cc543816b12d603c4088828300ba006c168829714e609344fe404380622a14021896b027e019c23480ba80cf00cc543853302c6031c08b808e80870b44267853f01e20d8c40b8339072e02e46f140338126019c01c807d14fa2a1401882d10d8e1fdc3ee86fd003200cc53d868f11d6010c0a684970d620dec16e81ad19c900ce0e58032812700e403e800b1475023e0478a7a806701f40198a7c811f14b4080407d80ce006c018811102d60174141406780ce1bf4322822500fa0614046c47314f901f601881110322149c036c471002901a607b8da880cf019c37e8645044a2a144b5813f068e05740bc90cf14f5019e01c80451509010e26790a10fee39943ee82d1029a1a3c6bc849f0af2125a020c419041100c648880311a6629f2018c911006211bc0384033808625aa018c53f122200e40058031006628dc0208a3901d6432c04689530fea23fc6bd8a3301ba146c03340418a7e00e400580331f0e06cc780403381ba00cc0208cb700d206046b387fd0f9a040c01c846304f604c4164896b00da023a034c18101ba024c16a806906a201f2049ca6d00da2582020ccb7006606046fa8040811f3a844fc404194ee01b44b14033807200cc0208cb714f2060453b80eb12c500ce06e841305be09ec019846d003500ce24081ad04ae024a018c911006614fc0188038811b254c15f8a30806713a429f8e3100660374209406784f6091a027c1670035010626e8d908067068c0058952806329f401880dd09d2002c20985368063037416984e900660f6409783db02061ae4209828d0a1602340ff82e9007609bc03e400b806202540208e31009e002c4b4404f812a01040058a7d0082124c53c8d6704ba1fca020c09514fa010426e871d11fe03fc0624041812a037453e804f06ce0104299806714ee3b8c09b816280cf025453e806d0305010604a80dd008229f2027c09501ba29f4027804194f22a0c0688040809f025406e8a7d1f0e259c4b184cd0083359c3fb87dd073a39da018c09505520374018853107b2087409b8033009e0bd4020404f94fa013c1b3822b1dc629da027c6fd12ce27cc06f403381ba0f640a0853104f2124c16984e905f2013c1a584bd0d6a1adc0da81b71e8209bc10d807d037e019a018c031012a044453e82010dfe03b42498e3103f621cc4378ae112c2359c406834f06ce1fcc0198ee3014604e4047892681db29f401882010dfe03b42348a6c8403025453e81fb040229b411582b901da258434788ff13e908060fd809501ba29f428c84931c622b844b08d6706ce1fd47718e0b09e620f419441fb88d229f204ac911012a29f4100802b00be059c53e8095059603d4267846f005608043228373018e1b1c3f987ad0fee1f743fe87cd103227e403bc6b301da1554343868d054a097c03b82b2812b2a1c53e820100620cc43df891108ba191453e82cb01ea133c237820b14f6359c76c80950fe61fdc54287ad0fba1acc0dd8264822f20340e4868707920c6a04ac4c3022d00c60188095039714b409f810181d2058a018c96b0062094c53e874903f6243206fc96701da25a2018c09501be37d47138101052609fc08881cb0061040604a804194fa0c2c06f84dd0a5a0aa40b181410696010410d810105fa11bc03342538926025616382cb012a0b0c1ae836504a50b0e04a82c7059a0b2c16181a912190b0e53e8095058e0b2c718890909861454851860a812b29f416382e705860b3453b800b14f2258c04a89f485cf29f46b387fd0f9a10344fe42c794f629f4715836513f90b0e53e89090e92258a15fc181068d07360d68353042e08842f881cd04b10ac612b801a817b02f40c5429580be207a13bc36704a20b2c1cb87c501461fc43d2813704ee02bc15542778a4e0b1a100c4730037006c13b8b1b08d2117c57782fb15f9067602d80d9823e004200dcb270402006c0ce8181126e0a5452d82771636036436387fd0f9a289c0c4828f15010a5613b8b1b01b21b1c3fe87cd1032289a100c0e9033a031c00d8181126e09dc58d8b270d8e1ff43e6820115022c4400d80d904ee2c6c1b98a5b1c3a23ac592420181b20624513419d803604fc1f0801b027e057413b80d9163616a41008295126e133c2a087f71cca04bc06380e501ae39ac52d810b1b1a0a2c458819d118a23ac46142958352006a100c27704010a1e34380f284cb15541328e7684ef05ac00d421d827e06041f5421988c6016c1b686e68413047c22641b1833606c20a4c257029107fe282821883eb1ae413b41d187a60ac20e6c571043907262618322838f14c41d6419d8d72)) (q (ReplayFast.packedGroup 6 0x5c0b5820480470034258813f002e021429e817d02ae144c060810b019205ac107825700461c2c109402382d6083425e84ab1e4e1b7c1504017801a042408580c1096214f400b81a1068e05cc1b881c70192021a00bc017000a003400b834702e604fc2988023010e00940168033060200d6101800a80670c9c62c402d991a34240548c52804b003400b834702e604fc2988023010e08440124023815612c429e8105007e00dc0568005004601d40194023829e08440ca8320802f003425e84bb096212ac09f853d002e05f40118155006a00fc09a81c70086005c09f817d030a00b201acb9f027e005c0be802302aa06140068105007a08840e283168047005c09f817d030a008c016c317004b14c400684bd097612c4255813f0a7a10e40cc803f038e0c8409a814f0336034a011c531001a12f425d84b1095604fc29e866d008610e40e38321007e053c09a819b030d005e0068173068d0036006801703ce393c006801703c601340474017804a008c00b40259c9e00340268ee1006e0a640168a710129008e727800d009a073c0e9808e802f06b4727800d1dc207c412b80e914e2031c00b802301ae006c01b828b08c211cc490402387fa211c41a8844802f031c538800d00be393c01b81f10492013412b801b08e6019c00b80d7051600945cf8204802f095c00d8473018e29c46b2800d00be09240338e4f02ae00b401b804d1dc20a6412b80e9027e00d400b802300ad00d601b853d012e00d4145406787a60af4139800b10d20b2c1af82aa806b05fc23f80c3006a015e069817b042500d605883210069003604882571c9e3594048802d02ae29c409f853d02aa019c02b818702be0a4414e866903b607dc006801906e2020c6cb813280af019c0728e4f01ae35940aa828b012200b40ab813f0a7a02041b7805704da197c33482d7038a17c440383550731019e0728e4f01ae35940aa828b012200b40748a7100d60df40b3806680d7057c334830d0086328c1b4806b07160782048c02d1aca055c0488a711c9e04fc29e80b3035a034c53883068167142404080b08123393c538802d01ca035c04880b3042600b453883950d3e0832059c21501660a2c06e823d05ee0a6a06ec1a10e260ccc17b820c8167378410982cf040902460168d6502ae29c4727813f016606b410b8081100e0c84048827d0f2902ce110829d1e16084a01ac55d006902c6188814e811330dc05a8bfe80f311c4073407581ba155a016c0e51c9e35940ab802f00ea01e4044802d1dae005c011861d18ce02d460d402d80f2393c6b2813f02ae00bc016800b00ea10ec17882710291022603c813f1c9e29c46b2815701d200bc016800b00ea031c044820f08723b5c1e48171066a07241d7408984420a140cc832080f3393c53880ab005e01d40408211038a006c03c80890c5e3864238847301a212e40838e848113094411382a680f300bc0e2801b1c9e29c403a82110156001403c8c5118b20e2c127847303b101e60e282110102089c00b861d004634840598c1a80eb00bc09f8ee11c9e29c46b2815701d200b40058425015614f418e82ad01860a1428486f70df20a2c069826f038a187403c807518ce356c6828ceb0af6029a03ac01b08e60eba016c53d05fe00b41e1807507421094089837f05120a141da80b1079500b617f8425005a31640448d01060a34ac14482851aaa33a4058c585014d02265e5853d00eb02040a7402d85fe14f4016808100ea02c40a74075810214f4061814704fa015c162814e805b0c0418184250156310c67c828901860a146838ce10b0a00b46b087870eb2022403a8025009a02d460040ab8342067c1e9800b022602ac06ec303060233e2055c1a1033e0f4c0058557022500be6b28a711c9e00bc06b828b02aa095c05540b1977a0c045e540ab80360d64239889e80f3087c09d81c30b5d00be6b281571c9e04fc29e8079015602c414280dd004600bc5ad8b350166095c5db40dd84ae085a058c07904ae393c6b280ab02ae29c409f853d01620c74011855303c203441c5830c81a3314405a8c08816301f400580810046053c2a9834906020f0a055c0171c9d01e65388204805f020411d814e8053009c26b81be8027004c00d4003803611c4235800301a200a405880ab005e1924326807918ba07ac626407980f2312c07c81e518920cbc619407983a608440f58c39187e169455f402f815602c400d8c4f03a6077c0f58c3b186a317c329823718c6084462040298036000c068846b005230b405b8c8903be07ac6378c9d0ca615ec64f80a704220dd2014c01b0006034432886490c9a00a464d81eb190d00a600d864d0ca211c400180d108d600a464280f903ca320c1978c6a8053006c0e981df042207ac1ba8c6d185201e463a4003803602d40578197044619243268c2b1852084410a81d503fa307460f8029005e000a068c01b01ba192432680df015609045f08bdf042208540ea80d117aa08dc5eb40df80361934324826308d62fb45e98bf317e2084410a81d501a22f9c5f48079847201e206ecbe301562fd2068cbd901562faa062c2ff068502f625584bb031502560b7836d041902360468cb5016e30c2049c46708de0982047c36f042d0236158808d19aa194c6678c31016a07ac5fe408d88d608541088c31194e32a405a802d0256) (ReplayFast.packedGroup 6 0x2c02f82d1006a031c0118009164200de00582d1018e045473287c9004a001c1ae8e93008d00d601b80350d82004c0d682b100760b7406e816c8077002c02f803b05a20ef426a8009149e02740ad403b847e2f2201bc0091642000400582d109aa16a42a087f70fba017c7328de31e461a1c5e480f314bd00d6000805f00160b4426a86c1001200d429485a90a8213d43fb898f0fba399476c8bc91e460a1c4ad403580160444004819100be0b4402280350d8e00ac3fb87dd1cca378c24f8f23029a1a1c0798956806b00040048164804b0004360800b0012008c70182068047000400585a9061d004e01188291c92002c00480250d8e004c51281bb14b10096011882b0f9a002c1688025072e092c5164025804620a47248013001200946b38b20804700d40d682b1042e008c74c812f079e01341b74023802600f401b82b1035a00d401d8c3718a2008c2bd824b18b2069c0ba877f015a30bc3c781d7206e30f201dc037035a0ac41108035007500f600582d1179e0e8c24b4017802e31c40ba8ce88077000415881ad016a02dc6718c091bae075c0f680bf0f1233b468e80430fd6033201bc03500160b443608009056e315401b81ad0562037c686816d01520154648403780ce021c0238055020500d636080090031003602e80fe8017002c0d4800c80530ac40d680f88027011c003810080170034014803b006a004c169800a8027004c01b80091ed2289201dc0010012152201bc009133100d60008009005a02cc2a4402d80122c82005c00b009d00a60148469000202ea014c001001a00d401680290026124c2348ae100f6045c525403588d200ce00080bb01662bca016c02908d200040168493017500b60008ae10f06359a014c00108d2261a010c279009216dc05e81cf0562088200fc0010012163200ec001001208a200dc00900e5004e004807308d2000411740118002146428b8232801b002449984690002247a004c00908ae0004293808f017500260b580131312149c04780131602000400680130a7e046c0048266801b0004293808f1a6605ac009853f11ae090c48d4009a0f62832002c1f903e2014414c400381020c92000c09f000200140018037014100160008471004100060198001005a02342388005000201c40c880370082408a002c01b084a06b40068089000a2f9460b80b70af6194c0688c190422029c60040058036003403c8009000a02e405a80af011a03440bb8c2f042210cc03f8c4318b20c0c04a400980360024073803f0002408c00d80e7024e00cc020811f006e004413d81910079002600d80e9001201e2006c00100f9002601f81bf0b260f3407d4001a046148c20c8345086e0b640d6806d007600a42a3800d0012031403f80008013148c20c84370076014c0208d33053100062918419086e01b401d834505b200a402981ad001a03140f380090a8a05ac04d83d102860b8c16c9025003600cc060805700c604140b4843105120002006c523083210dc1a282d900da00ec01485470a8a014c0d682e3006604242248d3302d601d404d801d003e00d40068217012e015c03f85030226043a036c4710036009c06c4037827e0d1c02a83d88037006c238836d006e00cc02b801a806f006c230847300da02640198005006e09541958af8806f00dc00d84710276371c010406d8a6201b400d407d806600b200dc099003601f40d680d30122054204cc099013f06b40924099813216ac01b8dc6813311c401080030142027c058805582ea001a019c0e105620b542978ed700aa408c01940558a5e0b5421d84110d3e015404c401b8576006a01ec645007900ce3228032801b19140064065839a006a001c6450005002e0058065003504ae17f831f003504a617f8806824b05c400d411985fe07d208bca170015044e0e8800a821319141d5410785fe0462031c2ff00c5041617f839a81f7191407d4103870e002a080c28f001503fe0f9801a81f30bb400d40f783b6006a076c01b05fe0d3206fc1af0035037600d82ff0681035e179800a8193002c13a801a81873d8400d40c18c8a0a0205ec259003502ce22e801a8163418400540ab9dee002a04fc5d50015025e094800a812b395c005409185fe1572047cefd0035021e753800a810b0b6c00d40838bb2006a040c2d7003501f6335801a80eb0514005406b8626002a033c2690015015e322822480ab1914106404786f2002a000c3c500020c145dd403d829600f2021c35b1a39005602d8014807b08f40464033803611c401940378a620b8c023403382d600840508002805b1914109402594360d94528402387420e2c628401799c60e2c1e5400d84b60892003c0170016001c0cf800d097a12ec25884ab01ca00ca00bc007001a04241b782ff002e003425d80070aba1132003c16b001a039400b8bb5020a066c069818d0ae20684011802503d207ac150829b0e26001a012c00d01ca005c5da81050336034c01181870426083417b836a8047005c006810901562ed41b84017802e095c012401780fa0034084809f02d6005c042800d0216030425e84bb096212ac09f853d02fa055c28980c9004600b412b82048067080c09a402d833e0ec4056802d006600dc18080350269008e0128023001a005c0848ee1007a00dc14c816f017a06c411080e9017d00f60118054804b))) (q (q (ReplayFast.packedGroup 5 0x16002800314bd001e001802c800b000c0048b210002001400580f50596133c2d485410fee3994003811c800b00040058003001a04440048b1d024616a42a087fd0f9a20645144003801a00240028b1f000a0034001800b0d8e1ff43e6881914550016001800b000a00ac003c05f009d0016001800b01ea0b2c004802509922894125804f06ca0a52001c00d000e000404182f7056206b402787cf03e201440018697001604440048221042e02f405f859d002a001400780e505de04a4052819100d6007c25586d91c9e08c4045801701b608b41c78d1c803f0ac40d6808305ee1f3c02781f100a2085c11080030d2e002c0888015000a003c09480e5014a01ac00482ef032200840b981dd00b20e3c1c483a4802b020c17b82b10f9e06b402781f100a2000c34b8221002a02f2001c00b02220b9414c805b000608840428168803b013c04182f7056206b40f880510f9e0eec06185c304320dc435b86b502320322003c007001a2972003c00b02220024003832b05ba004c08082b10612064402a8086800f004c0068007003a0ac4004801906ed00760048426800f0004009800d000e092c2348a10800f00040a9800b0012044400981230c16001c0c8801901f9001e1ae800b0d8e1ff43e682dd0026003408580070582038c03381891455004e04182e105621f3c032400d806e00d4360801d00161b1c3fe87cd05a20024006824b03120e5c0098380801b00dc01a801d00161b1c3fa8e0b02220024006804b020d00360068035006e007400f80eb0026252a00fc00b0d8e1fdc3ee87f30f5a0b4426a80f508de0ae403b802a803b008c01b86c10016002400f803b03760074009894e80771acc00580f505a20cac494835f06ae1f1402e87ad1fce03fa00fc037006a002c16886c10012007c527895900260cac025883b0f9a0abc1c9403780122c84234800102f100d63608023001a0ac416e839e804b0024585400d8046002c0068025006e018402e82b10349009600080c700160b4400480250ac216a421a80ee804b000400582d109aa001c1ae802d0b5215043fe80cf1459003600080c70046002c16884d50d8204440048025006a001c1ae803b15ce2c2452b829f1cd606e43b58d7b098a003201dc001001616a40c78469149100d6000800b001215842d4818f086a256a012c001018e002c16886c10222002470180250322081c022837312ad009600580c705a2380c26a8009000e0d74009832b02b60ad4527402380160b44004805f006a031c08a80231cca1f2401d803d004a380c5278ffd002500f601d800b00be0b4401a80c7022a39943e480230012295c40c8a228077) (ReplayFast.packedGroup 4 0x2e00086b905d6368c2fa800d021a0562004c003000211ac45340078002000c2358007171a02ea003c003000215a2002c003000211cc23880390381000e004800b022207bc00182450016001c0028687022200240078191101a031c097400f8002003c0028493000e000c343822f048a118c1a783c90029003e00780071ace1fdc3ee8011000a1a1c001800b025a35a413540118016001c0078d670fea35ec28a84cf01ae001c0028687001e0b74008880d018e12040d680ed02d9004600380050d0e003c09f880d018e40b2007c00b0006044400481ef0489003600080ca800b0024002800300e5001600080050012000c04940058002002c2678003000a00442a087f301460024090822f001e358c0c98069048a0034135801700b600c4220400f8006003c0348244801f002c2678003000a00442a087f51af6003406b826a801b0004001800507ea002c26780110a8208bc3fb87dd1c26007409640078006006a002c0f7072a1bcc299812b0155000e0148009001604440f78001000e002c26785a90a821fcc0518003000a06f45164005800a000c4d04005800600cc0028003001a003c0098b12801f001c0028009001e005e00c800105ba042c00584cf0b5215043fa8d7b056206b406b80dd08c60a8c0b6805d01ca4154017400f8026)) (q (ReplayFast.packedGroup 1 0xc000846b045e000c00080070a4e11c4013854500ae34cc00281850a720024230846b123e2b744c3811f01e20db40ce818b00de002c52582cb01a9) (ReplayFast.packedGroup 0 0xc00084730382))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25773 : (runProg 6 (evenMask 217) (s25773,get4 s25773 0) p25773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h70 h78 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1067 u22 22),(R Z5545 u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1867,(R Z6817 u64 64),Z1867,Z1867⟩,(R Z2756 u22 22)⟩,⟨⟨(R u65 Z232 65),Z4566,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1339 90),(R (R Z5749 u63 63) u127 127),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2155,Z7110,Z2155,Z2155⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z547 107),Z4997,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,(R (R Z5851 u63 63) u127 127),Z1467,Z1467⟩,⟨(R u109 Z2319 109),(R Z7611 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z804 78),Z5288,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6268 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u49 Z2529 49),Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u70 70),(R Z5578 u87 87),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 Z1931 109),(R Z6888 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2780⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4632,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1355 90),Z5775,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2225 43),(R Z7172 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2987 90)⟩,⟨⟨Z602,Z5037,Z602,Z602⟩,⟨Z1515,(R (R Z5868 u63 63) u127 127),Z1515,Z1515⟩,⟨(R u109 Z2356 109),(R Z7686 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3302⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5312 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z6422,Z1659,Z1659⟩,(R u49 Z2578 49),Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R (R Z5671 u63 63) u127 127),Z1167,Z1167⟩,⟨(R u40 Z2006 40),(R Z6968 u70 70),(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4708 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R (R Z5801 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2242,(R (R Z7361 u16 16) u64 64),Z2242,Z2242⟩,Z3052⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5213 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1552 90),(R Z6050 u70 70),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7781 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3322⟩,⟨⟨(R Z959 u20 20),(R Z5473 u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6597 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2651 u20 20),Z3602⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1275 u26 26),Z5708,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R (R Z7030 u64 64) u70 70),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,Z2870⟩,⟨⟨(R u90 Z499 90),(R Z4955 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1443 90),(R (R Z5827 u63 63) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2274 107),(R Z7422 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3099⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z5260,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1574,Z6112,Z1574,Z1574⟩,(R u113 Z2510 113),Z3412⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z5505 u22 22) u63 63) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1780,(R Z6727 u70 70),Z1780,Z1780⟩,(R u49 Z2682 49),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1090 u87 87),(R Z5556 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1885 u104 104),(R Z6828 u64 64),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2764⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4576,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1343 90),Z5755,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2178,Z7115,Z2178,Z2178⟩,Z2947⟩,⟨⟨(R u107 Z556 107),Z5006,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1489,Z5855,Z1489,Z1489⟩,⟨(R u109 Z2323 109),(R Z7642 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u78 Z815 78),(R (R Z5297 u63 63) u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1626,(R (R Z6292 u16 16) u64 64),Z1626,Z1626⟩,(R u113 Z2549 113),Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1153,(R Z5584 u87 87),Z1153,Z1153⟩,⟨(R u40 Z1955 40),(R Z6896 u70 70),(R u40 Z1955 40),(R u40 Z1955 40)⟩,Z2784⟩,⟨⟨(R u8 Z356 8),(R (R Z4647 u63 63) u127 127),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1360,Z5780,Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z608,Z5043,Z608,Z608⟩,⟨Z1519,(R (R Z5872 u63 63) u127 127),Z1519,Z1519⟩,⟨(R u109 Z2360 109),Z7708,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3306⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5445 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1665,Z6442,Z1665,Z1665⟩,(R u49 Z2591 49),Z3560⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5685,Z1201,Z1201⟩,⟨Z2041,(R Z6975 u70 70),Z2041,Z2041⟩,(R u40 Z2843 40)⟩,⟨⟨Z463,(R (R Z4718 u63 63) u127 127),Z463,Z463⟩,⟨Z1413,Z5807,Z1413,Z1413⟩,⟨(R u43 Z2246 43),(R (R Z7382 u16 16) u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5221 u22 22) u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u90 Z1556 90),(R Z6064 u70 70),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨Z2484,(R Z7796 u64 64),Z2484,Z2484⟩,Z3327⟩,⟨⟨Z982,(R Z5483 u22 22),Z982,Z982⟩,⟨Z1731,Z6620,Z1731,Z1731⟩,Z2662,Z3616⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4494,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1281 90),Z5723,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u40 (R u8 Z2064 8) 40),(R (R Z7067 u16 16) u64 64),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,Z2877⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4962 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u84 Z1447 84),(R (R Z5831 u63 63) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2278 107),(R Z7467 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3103⟩,⟨⟨(R Z746 u16 16),Z5266,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1580,Z6132,Z1580,Z1580⟩,(R u113 Z2515 113),Z3432⟩,⟨⟨(R u84 Z1033 84),(R Z5522 u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u107 Z1818 107),Z6734,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2700 49),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R Z5563 u87 87),Z1125,Z1125⟩,⟨(R Z1889 u104 104),Z6858,(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2771⟩,⟨⟨(R u8 Z308 8),(R (R Z4588 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1347 90),Z5761,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,(R Z7136 u64 64),Z2203,Z2203⟩,(R Z2968 u26 26)⟩,⟨⟨Z565,(R (R Z5011 u63 63) u127 127),Z565,Z565⟩,⟨Z1496,(R (R Z5859 u63 63) u127 127),Z1496,Z1496⟩,⟨(R u109 Z2327 109),(R Z7659 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3189⟩,⟨⟨(R Z828 u72 72),(R (R Z5302 u63 63) u127 127),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1647 u64 64),Z6356,(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2553 113),Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1157,Z5655,Z1157,Z1157⟩,⟨Z1975,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1975,Z1975⟩,Z2797⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4678,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1383,(R (R Z5787 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u107 Z2234 107),(R Z7339 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3007 43)⟩,⟨⟨Z615,Z5049,Z615,Z615⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5978,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7740 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3310⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5453 u22 22) u63 63) u127 127),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1671,Z6464,Z1671,Z1671⟩,(R u113 Z2605 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4120 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),Z5696,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2047 u104 104),(R (R Z6981 u64 64) u70 70),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u40 Z2850 40)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4922 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1432,(R (R Z5813 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u43 Z2250 43),(R Z7392 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3079⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1560,(R Z6076 u70 70),Z1560,Z1560⟩,⟨(R u49 Z2491 49),(R Z7814 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3357⟩,⟨⟨(R u84 Z1020 84),(R Z5494 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,Z6690,Z1755,Z1755⟩,(R u84 Z2667 84),Z3632⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4522,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1287 90),Z5732,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z7081 u64 64),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,Z2888⟩,⟨⟨(R u43 Z519 43),(R Z4971 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1451 90),(R (R Z5836 u63 63) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2308 45),(R Z7545 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z752,Z5275,Z752,Z752⟩,⟨Z1589,(R Z6168 u64 64),Z1589,Z1589⟩,(R u113 Z2519 113),Z3439⟩,⟨⟨(R u84 Z1037 84),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1837,Z6743,Z1837,Z1837⟩,(R u113 Z2714 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3845,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R Z5572 u87 87),Z1143,Z1143⟩,⟨(R u109 Z1918 109),(R Z6880 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2775⟩,⟨⟨Z344,(R (R Z4618 u63 63) u127 127),Z344,Z344⟩,⟨(R u90 Z1351 90),Z5766,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2214 43),(R Z7157 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R Z588 u16 16),(R (R Z5028 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1509,Z5863,Z1509,Z1509⟩,⟨(R u45 Z2332 45),Z7668,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3208⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5306 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6410,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2557 113),Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,Z5661,Z1161,Z1161⟩,⟨(R (R Z1992 u70 70) u104 104),(R Z6954 u70 70),(R (R Z1992 u70 70) u104 104),(R (R Z1992 u70 70) u104 104)⟩,(R Z2834 u127 127)⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4696,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1397,Z5792,Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z7353 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u45 Z631 45),(R (R Z5055 u63 63) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u78 Z1548 78),(R Z6036 u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7765 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3314 u127 127)⟩,⟨⟨Z936,(R Z5460 u22 22),Z936,Z936⟩,⟨Z1675,(R Z6492 u64 64),Z1675,Z1675⟩,Z2626,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4322 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,(R (R Z5701 u63 63) u127 127),Z1242,Z1242⟩,⟨(R u40 Z2054 40),(R (R Z7015 u64 64) u70 70),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u40 Z2859 40)⟩,⟨⟨(R u78 Z492 78),Z4932,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5818,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2270 107),(R (R Z7397 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3090⟩,⟨⟨(R u78 Z713 78),Z5253,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z6096 u70 70),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u113 Z2506 113),(R Z7832 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3378⟩,⟨⟨(R u84 Z1024 84),(R Z5500 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1772,(R Z6718 u70 70),Z1772,Z1772⟩,(R u84 Z2672 84),Z3641⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4550 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1334 90),Z5741,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7102,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2892 u104 104)⟩,⟨⟨(R u43 Z530 43),(R Z4977 u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1455 90),Z5845,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2314 109),(R Z7587 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z772,Z5282,Z772,Z772⟩,⟨Z1610,(R Z6248 u16 16),Z1610,Z1610⟩,(R u49 Z2525 49),Z3464⟩,⟨⟨(R u84 Z1041 84),(R Z5539 u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u40 Z1849 40),(R Z6767 u16 16),(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u113 Z2725 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5546 u87 87),Z1076,Z1076⟩,⟨Z1873,Z6820,Z1873,Z1873⟩,(R Z2757 u22 22)⟩,⟨⟨(R u65 Z233 65),Z4568,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1340 90),Z5750,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2175,Z7111,Z2175,Z2175⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z548 107),Z5000,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,(R (R Z5852 u63 63) u127 127),Z1468,Z1468⟩,⟨(R u109 Z2320 109),(R Z7617 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z806 78),Z5289,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6276 u16 16),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u49 Z2530 49),Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1149,(R Z5579 u87 87),Z1149,Z1149⟩,⟨Z1939,(R Z6889 u70 70),Z1939,Z1939⟩,Z2781⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4636,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1356 90),Z5777,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2226 107),(R (R Z7187 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z604,Z5039,Z604,Z604⟩,⟨Z1516,Z5869,Z1516,Z1516⟩,⟨(R u109 Z2357 109),(R Z7687 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3303⟩,⟨⟨Z883,(R (R Z5420 u22 22) u87 87),Z883,Z883⟩,⟨Z1660,Z6430,Z1660,Z1660⟩,(R u49 Z2579 49),Z3553⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,⟨Z1168,Z5675,Z1168,Z1168⟩,⟨Z2034,(R (R Z6970 u64 64) u70 70),Z2034,Z2034⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u65 Z440 65),Z4710,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5802,Z1410,Z1410⟩,⟨(R u43 Z2243 43),(R Z7362 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3067⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5217 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1553 78),(R Z6052 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2480,(R Z7790 u64 64),Z2480,Z2480⟩,Z3323⟩,⟨⟨(R Z960 u20 20),(R Z5477 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6598 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2652 u20 20),Z3613⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4384 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1276 u26 26),Z5712,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u40 Z2060 40),(R Z7031 u70 70),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z2871⟩,⟨⟨(R u90 Z501 90),(R Z4958 u22 22),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u84 Z1444 84),Z5828,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2275 107),(R Z7433 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3100⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5262,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1575,Z6116,Z1575,Z1575⟩,(R u113 Z2511 113),Z3417⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z5507 u22 22) u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1781,(R Z6728 u70 70),Z1781,Z1781⟩,(R u49 Z2687 49),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z5558 u63 63) u87 87) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1886 u104 104),(R Z6838 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2768⟩,⟨⟨Z300,Z4580,Z300,Z300⟩,⟨(R u90 Z1344 90),Z5758,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2180,(R Z7117 u64 64),Z2180,Z2180⟩,Z2952⟩,⟨⟨(R u107 Z557 107),Z5007,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1490,(R (R Z5856 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u109 Z2324 109),Z7647,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3185⟩,⟨⟨(R u78 Z816 78),Z5298,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1627,Z6298,Z1627,Z1627⟩,(R u113 Z2550 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1154,Z1154⟩,⟨(R u40 Z1956 40),(R Z6897 u70 70),(R u40 Z1956 40),(R u40 Z1956 40)⟩,Z2785⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z4648 u63 63) u127 127),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1361,(R (R Z5782 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u107 Z2230 107),(R Z7335 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2993⟩,⟨⟨Z612,Z5044,Z612,Z612⟩,⟨Z1523,Z5903,Z1523,Z1523⟩,⟨(R u109 Z2361 109),(R Z7711 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3307⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5446 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1668,(R Z6446 u64 64),Z1668,Z1668⟩,(R u113 Z2602 113),Z3561⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4117 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1209 8),(R (R Z5686 u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2043 u104 104),(R Z6977 u70 70),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2844⟩,⟨⟨Z474,(R (R Z4720 u63 63) u127 127),Z474,Z474⟩,⟨Z1419,Z5808,Z1419,Z1419⟩,⟨(R u43 Z2247 43),(R Z7388 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z660 109),(R Z5223 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z6068 u70 70),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R Z2485 u104 104),Z7798,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3328⟩,⟨⟨(R Z988 u87 87),(R Z5484 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,(R Z6626 u64 64),Z1742,Z1742⟩,(R u84 Z2663 84),Z3618⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4508,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1283 90),(R (R Z5724 u63 63) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u40 (R u8 Z2065 8) 40),Z7070,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,Z2879⟩,⟨⟨(R u90 Z505 90),(R Z4963 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u84 Z1448 84),Z5832,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2294,(R Z7487 u64 64),Z2294,Z2294⟩,Z3104⟩,⟨⟨(R Z747 u16 16),(R (R Z5267 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1583,Z6140,Z1583,Z1583⟩,(R u113 Z2516 113),Z3433⟩,⟨⟨(R u84 Z1034 84),(R Z5526 u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z1819 107),Z6735,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2708 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R Z5564 u87 87),Z1128,Z1128⟩,⟨Z1890,(R Z6862 u64 64),Z1890,Z1890⟩,Z2772⟩,⟨⟨(R u8 Z309 8),Z4592,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1348 90),Z5763,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,(R Z7144 u64 64),Z2204,Z2204⟩,(R Z2970 u26 26)⟩,⟨⟨Z579,Z5018,Z579,Z579⟩,⟨Z1503,Z5860,Z1503,Z1503⟩,⟨(R u109 Z2328 109),Z7660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5303,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6372,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2554 113),Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,Z5657,Z1158,Z1158⟩,⟨Z1986,(R Z6934 u70 70),Z1986,Z1986⟩,Z2810⟩,⟨⟨(R u8 Z365 8),Z4682,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1384,(R (R Z5788 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u107 Z2235 107),(R Z7340 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z616,(R (R Z5050 u63 63) u127 127),Z616,Z616⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6000,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7741,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3311 u127 127)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5455 u22 22),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1672,Z6478,Z1672,Z1672⟩,(R u113 Z2614 113),Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4232,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1223 u20 20) u22 22),(R (R Z5697 u63 63) u127 127),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2048,(R (R Z6991 u64 64) u70 70),Z2048,Z2048⟩,(R u40 Z2852 40)⟩,⟨⟨(R u78 Z486 78),(R Z4923 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5814,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2251 43),(R Z7393 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3083⟩,⟨⟨(R u78 Z700 78),Z5247,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1561 78),(R Z6084 u70 70),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u49 Z2492 49),(R Z7816 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3372⟩,⟨⟨(R u84 Z1021 84),(R Z5495 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,(R Z6713 u70 70),Z1756,Z1756⟩,(R u84 Z2669 84),Z3633⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4523,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1293,(R (R Z5737 u63 63) u127 127),Z1293,Z1293⟩,⟨(R u40 (R u8 Z2069 8) 40),Z7087,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R Z2889 u104 104)⟩,⟨⟨(R u43 Z521 43),(R Z4973 u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1452 90),(R (R Z5837 u63 63) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2311 45),(R Z7565 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z755,(R (R Z5276 u63 63) u127 127),Z755,Z755⟩,⟨Z1599,Z6182,Z1599,Z1599⟩,(R u113 Z2521 113),Z3460⟩,⟨⟨(R u84 Z1038 84),(R Z5532 u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1840,Z6744,Z1840,Z1840⟩,(R u113 Z2718 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1144 u70 70),(R Z5575 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u109 Z1924 109),(R Z6882 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2776⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4620 u63 63) u127 127),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1352 90),(R (R Z5767 u63 63) u127 127),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2217 43),Z7163,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u90 Z2982 90)⟩,⟨⟨Z589,Z5029,Z589,Z589⟩,⟨Z1510,(R (R Z5865 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R Z7672 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3209⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5308,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,Z6414,Z1654,Z1654⟩,(R u113 Z2558 113),Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1163,(R (R Z5662 u63 63) u127 127),Z1163,Z1163⟩,⟨(R (R Z1993 u70 70) u104 104),(R Z6956 u70 70),(R (R Z1993 u70 70) u104 104),(R (R Z1993 u70 70) u104 104)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4700,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1403,Z5794,Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z7354 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u45 Z633 45),(R (R Z5056 u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1549,(R (R Z6040 u16 16) u70 70),Z1549,Z1549⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7767 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3315 u127 127)⟩,⟨⟨Z954,(R Z5461 u22 22),Z954,Z954⟩,⟨Z1677,Z6502,Z1677,Z1677⟩,Z2628,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4324 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1245 84),(R (R Z5704 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 (R u8 Z2056 8) 40),(R (R Z7021 u64 64) u70 70),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u78 Z496 78),(R (R Z4936 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1440 90),Z5819,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2271 107),Z7398,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3091⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z5256,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u78 Z1565 78),(R (R Z6098 u64 64) u70 70),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u113 Z2507 113),(R Z7847 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩,⟨⟨(R u84 Z1025 84),(R Z5501 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1774,(R Z6719 u70 70),Z1774,Z1774⟩,(R u84 Z2673 84),Z3668⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4552 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1335 90),(R (R Z5742 u63 63) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7104,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1457 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2315 109),Z7601,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3153 u127 127)⟩,⟨⟨Z773,Z5283,Z773,Z773⟩,⟨(R Z1619 u87 87),(R Z6256 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2526 49),Z3465⟩,⟨⟨Z1042,(R Z5540 u87 87),Z1042,Z1042⟩,⟨(R u40 Z1850 40),(R Z6770 u16 16),(R u40 Z1850 40),(R u40 Z1850 40)⟩,(R u113 Z2726 113),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1077,(R Z5548 u87 87),Z1077,Z1077⟩,⟨Z1879,Z6822,Z1879,Z1879⟩,(R Z2760 u22 22)⟩,⟨⟨(R u65 Z239 65),Z4570,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1341 90),(R (R Z5751 u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2176,Z7113,Z2176,Z2176⟩,Z2942⟩,⟨⟨(R u107 Z551 107),(R (R Z5001 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,Z5853,Z1471,Z1471⟩,⟨(R u109 Z2321 109),(R Z7631 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z807 78),Z5290,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6280 u16 16),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2531 49),Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1151,Z1151⟩,⟨Z1943,(R Z6891 u70 70),Z1943,Z1943⟩,Z2782⟩,⟨⟨(R Z352 u87 87),(R (R Z4645 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1358 90),(R (R Z5778 u63 63) u127 127),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2227 107),(R Z7264 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z605,(R (R Z5041 u63 63) u127 127),Z605,Z605⟩,⟨Z1517,(R (R Z5870 u63 63) u127 127),Z1517,Z1517⟩,⟨(R u109 Z2358 109),Z7701,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3304⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1661,Z6434,Z1661,Z1661⟩,(R u49 Z2588 49),Z3555⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4098,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,(R (R Z5679 u63 63) u127 127),Z1172,Z1172⟩,⟨Z2035,(R Z6972 u70 70),Z2035,Z2035⟩,Z2840⟩,⟨⟨Z455,Z4714,Z455,Z455⟩,⟨Z1411,Z5804,Z1411,Z1411⟩,⟨(R u43 Z2244 43),(R (R Z7369 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3068⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5218 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1554,(R Z6056 u70 70),Z1554,Z1554⟩,⟨(R Z2482 u104 104),(R Z7793 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3325⟩,⟨⟨(R u84 Z970 84),(R Z5478 u22 22),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6599 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2659,Z3614⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1278 u26 26),Z5715,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u40 Z2061 40),(R (R Z7033 u64 64) u70 70),(R u40 Z2061 40),(R u40 Z2061 40)⟩,Z2873⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4960 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1445,Z5829,Z1445,Z1445⟩,⟨(R u107 Z2276 107),(R Z7452 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3101⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z5263,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1577,Z6118,Z1577,Z1577⟩,(R u113 Z2512 113),Z3418⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z5508 u22 22) u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1782,(R (R Z6730 u64 64) u70 70),Z1782,Z1782⟩,(R u49 Z2688 49),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1094 u87 87),(R Z5559 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1887,(R Z6855 u64 64),Z1887,Z1887⟩,Z2769⟩,⟨⟨(R u8 Z302 8),Z4584,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1345 90),Z5759,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2201,(R Z7127 u64 64),Z2201,Z2201⟩,Z2957⟩,⟨⟨(R u107 Z558 107),Z5009,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1492,Z5857,Z1492,Z1492⟩,⟨(R u109 Z2325 109),(R Z7651 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3186⟩,⟨⟨(R u78 Z819 78),Z5300,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1630,Z6304,Z1630,Z1630⟩,(R u113 Z2551 113),Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1155,Z1155⟩,⟨(R u40 Z1959 40),(R Z6898 u70 70),(R u40 Z1959 40),(R u40 Z1959 40)⟩,Z2786⟩,⟨⟨(R u8 Z359 8),(R (R Z4672 u63 63) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1362,Z5783,Z1362,Z1362⟩,⟨(R u107 Z2232 107),(R Z7336 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2999⟩,⟨⟨Z613,(R (R Z5046 u63 63) u127 127),Z613,Z613⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5956 u70 70),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7733,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3308⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5449 u22 22),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1669,(R Z6448 u64 64),Z1669,Z1669⟩,(R u113 Z2603 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4118 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1210,(R (R Z5692 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2044 u104 104),(R Z6978 u70 70),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u40 Z2846 40)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4728 u63 63) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1420,(R (R Z5810 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u43 Z2248 43),(R Z7389 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 Z663 109),(R Z5225 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 Z1558 90),(R Z6070 u70 70),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R Z2486 u104 104),(R Z7802 u64 64),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3339⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5487 u22 22) u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1746,(R Z6628 u64 64),Z1746,Z1746⟩,(R u84 Z2664 84),Z3619⟩⟩,⟨⟨⟨Z182,(R (R Z4512 u63 63) u127 127),Z182,Z182⟩,⟨(R u90 Z1284 90),Z5729,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u40 Z2066 40),Z7077,(R u40 Z2066 40),(R u40 Z2066 40)⟩,Z2881⟩,⟨⟨Z512,(R (R (R Z4965 u22 22) u63 63) u127 127),Z512,Z512⟩,⟨Z1449,Z5833,Z1449,Z1449⟩,⟨(R u45 Z2300 45),(R Z7511 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3105⟩,⟨⟨(R Z748 u16 16),Z5272,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,Z6152,Z1584,Z1584⟩,(R u113 Z2517 113),Z3434⟩,⟨⟨(R u84 Z1035 84),(R Z5527 u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u107 Z1827 107),Z6736,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2712 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1134,Z1134⟩,⟨(R u45 Z1892 45),(R Z6868 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2773⟩,⟨⟨Z320,Z4596,Z320,Z320⟩,⟨(R u90 Z1349 90),Z5764,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2206,Z7149,Z2206,Z2206⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z586 u16 16),(R (R Z5020 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1505,(R (R Z5861 u63 63) u127 127),Z1505,Z1505⟩,⟨(R u45 Z2330 45),Z7662,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3206⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5304,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6402,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2555 113),Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1159,Z5658,Z1159,Z1159⟩,⟨(R Z1990 u104 104),(R Z6943 u70 70),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2816⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4686,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1385,Z5789,Z1385,Z1385⟩,⟨(R u107 Z2236 107),(R (R Z7342 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z617,Z5051,Z617,Z617⟩,⟨(R u90 Z1546 90),(R Z6026 u64 64),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7743,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3312 u127 127)⟩,⟨⟨(R u90 Z926 90),(R Z5458 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1673,Z6484,Z1673,Z1673⟩,(R u113 Z2616 113),Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4250 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1238 84),Z5699,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 Z2051 40),(R (R Z7000 u64 64) u70 70),(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2853⟩,⟨⟨(R u90 Z488 90),Z4926,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z5815 u63 63) u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2252 43),(R (R Z7394 u16 16) u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3085⟩,⟨⟨(R u78 Z709 78),Z5248,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z6088 u70 70),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u49 Z2495 49),(R Z7817 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3373⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z5498 u22 22) u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1768,(R Z6716 u70 70),Z1768,Z1768⟩,(R u84 Z2670 84),Z3635⟩⟩,⟨⟨⟨Z194,Z4536,Z194,Z194⟩,⟨Z1299,Z5738,Z1299,Z1299⟩,⟨Z2102,Z7090,Z2102,Z2102⟩,(R Z2890 u104 104)⟩,⟨⟨(R u43 Z522 43),(R Z4974 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z5842 u63 63) u127 127),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2312 45),(R Z7577 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z758,Z5280,Z758,Z758⟩,⟨Z1601,(R Z6236 u16 16),Z1601,Z1601⟩,(R u49 Z2523 49),Z3462⟩,⟨⟨(R u84 Z1039 84),(R Z5536 u87 87),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1841,Z6745,Z1841,Z1841⟩,(R u113 Z2719 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u70 70),(R (R (R Z5576 u63 63) u87 87) u127 127),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u109 Z1925 109),(R Z6886 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2777⟩,⟨⟨(R Z348 u72 72),Z4624,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1353 90),Z5769,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2218 43),Z7164,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2984⟩,⟨⟨(R Z590 u16 16),Z5031,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1513,Z5866,Z1513,Z1513⟩,⟨(R u45 Z2335 45),(R Z7681 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3210⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5309 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1657,Z6418,Z1657,Z1657⟩,Z2575,Z3542⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1164,Z5666,Z1164,Z1164⟩,⟨(R Z1994 u70 70),(R (R Z6958 u64 64) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u1 Z414 1),Z4704,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R (R Z5795 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u107 Z2240 107),(R Z7358 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u45 Z634 45),(R Z5210 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1550 90),(R Z6044 u70 70),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7772,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3316⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5463 u22 22) u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6530 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2645,Z3599⟩⟩,⟨⟨⟨Z139,(R Z4340 u22 22),Z139,Z139⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5706 u63 63) u127 127),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u40 Z2057 40),(R Z7027 u70 70),(R u40 Z2057 40),(R u40 Z2057 40)⟩,Z2867⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4952 u22 22) u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z5822 u63 63) u127 127),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2272 107),Z7400,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3095⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z5257 u63 63) u127 127),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1572,(R (R Z6100 u64 64) u70 70),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z7851 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3393⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1778,(R Z6722 u70 70),Z1778,Z1778⟩,(R u84 Z2674 84),Z3670⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4556,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1336 90),(R (R Z5746 u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7108,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z542 107),Z4991,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1459 84),(R (R Z5849 u63 63) u127 127),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z2316 109),(R Z7604 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨Z774,(R (R Z5284 u63 63) u127 127),Z774,Z774⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6260 u16 16),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u49 Z2527 49),Z3467⟩,⟨⟨(R Z1064 u22 22),(R (R (R Z5541 u63 63) u87 87) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1853,(R (R Z6778 u16 16) u64 64),Z1853,Z1853⟩,Z2734,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1089 u87 87),(R (R (R Z5550 u63 63) u87 87) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1884 u104 104),Z6824,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2763⟩,⟨⟨(R Z244 u70 70),Z4572,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1342 90),(R (R Z5752 u63 63) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2177,Z7114,Z2177,Z2177⟩,Z2946⟩,⟨⟨(R u107 Z554 107),Z5005,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,Z5854,Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z7632 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z810,(R (R Z5291 u63 63) u127 127),Z810,Z810⟩,⟨Z1625,(R Z6284 u16 16),Z1625,Z1625⟩,(R u49 Z2532 49),Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1152,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1152,Z1152⟩,⟨Z1949,(R Z6892 u70 70),Z1949,Z1949⟩,Z2783⟩,⟨⟨(R u8 Z354 8),(R (R Z4646 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1359 90),Z5779,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2228 107),(R (R Z7306 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z606,Z5042,Z606,Z606⟩,⟨Z1518,(R (R Z5871 u63 63) u127 127),Z1518,Z1518⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7704 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3305⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5443 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1664,Z6438,Z1664,Z1664⟩,(R u49 Z2590 49),Z3557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1173,Z5682,Z1173,Z1173⟩,⟨Z2038,(R Z6973 u70 70),Z2038,Z2038⟩,Z2841⟩,⟨⟨Z459,(R (R Z4717 u63 63) u127 127),Z459,Z459⟩,⟨Z1412,(R (R Z5806 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u43 Z2245 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z5219 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1555 78),(R Z6060 u70 70),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R Z2483 u104 104),(R Z7795 u64 64),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3326⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5480 u22 22) u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u84 Z2661 84),Z3615⟩⟩,⟨⟨⟨Z176,Z4484,Z176,Z176⟩,⟨(R Z1279 u26 26),(R (R Z5716 u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u40 (R u8 Z2062 8) 40),(R (R Z7035 u64 64) u70 70),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,Z2875⟩,⟨⟨(R u78 Z503 78),(R Z4961 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1446,Z5830,Z1446,Z1446⟩,⟨(R u107 Z2277 107),(R Z7460 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3102⟩,⟨⟨Z724,Z5265,Z724,Z724⟩,⟨Z1578,Z6124,Z1578,Z1578⟩,(R u113 Z2513 113),Z3420⟩,⟨⟨(R u84 Z1032 84),(R Z5521 u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u107 Z1815 107),Z6733,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2694 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R Z5561 u87 87),Z1122,Z1122⟩,⟨(R Z1888 u104 104),Z6856,(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2770⟩,⟨⟨(R u8 Z305 8),(R (R Z4586 u63 63) u127 127),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1346 90),(R (R Z5760 u63 63) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2202,Z7129,Z2202,Z2202⟩,Z2958⟩,⟨⟨Z559,Z5010,Z559,Z559⟩,⟨Z1493,Z5858,Z1493,Z1493⟩,⟨(R u109 Z2326 109),Z7652,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3188⟩,⟨⟨Z822,Z5301,Z822,Z822⟩,⟨Z1636,Z6350,Z1636,Z1636⟩,(R u113 Z2552 113),Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1156,Z5653,Z1156,Z1156⟩,⟨Z1962,(R (R Z6900 u64 64) u70 70),Z1962,Z1962⟩,Z2787⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4676,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1365,(R (R Z5785 u63 63) u127 127),Z1365,Z1365⟩,⟨(R u107 Z2233 107),(R Z7338 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3002 43)⟩,⟨⟨Z614,Z5048,Z614,Z614⟩,⟨(R (R Z1541 u22 22) u26 26),Z5960,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2363 109),Z7736,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3309⟩,⟨⟨(R u84 Z922 84),(R Z5451 u22 22),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1670,Z6456,Z1670,Z1670⟩,(R u113 Z2604 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4119 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1211 8),Z5693,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2046 u104 104),(R Z6979 u70 70),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2847⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4732 u63 63) u127 127),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1423,Z5811,Z1423,Z1423⟩,⟨(R u43 Z2249 43),(R (R Z7391 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 Z664 109),(R Z5230 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1559 78),(R Z6072 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2490 49),(R Z7811 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1754,Z6674,Z1754,Z1754⟩,Z2665,Z3620⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4521,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1286 90),(R (R Z5731 u63 63) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z7079,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,Z2884⟩,⟨⟨(R u43 Z516 43),(R Z4968 u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5834 u63 63) u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2301 45),(R Z7538 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z749 u16 16),Z5274,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1586,Z6160,Z1586,Z1586⟩,(R u113 Z2518 113),Z3437⟩,⟨⟨(R u84 Z1036 84),(R Z5530 u87 87),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u107 Z1828 107),Z6739,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2713 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u70 70),(R (R (R Z5571 u63 63) u87 87) u127 127),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1913,(R Z6877 u64 64),Z1913,Z1913⟩,Z2774⟩,⟨⟨Z341,Z4610,Z341,Z341⟩,⟨(R u90 Z1350 90),Z5765,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2213 43),(R Z7151 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R Z587 u16 16),Z5023,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R (R Z5862 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R Z7666 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3207⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5305,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6406,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2556 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,Z5660,Z1160,Z1160⟩,⟨(R (R Z1991 u70 70) u104 104),(R (R Z6945 u64 64) u70 70),(R (R Z1991 u70 70) u104 104),(R (R Z1991 u70 70) u104 104)⟩,Z2819⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z4692 u63 63) u127 127),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1391,Z5791,Z1391,Z1391⟩,⟨(R u107 Z2237 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z618,(R (R Z5053 u63 63) u127 127),Z618,Z618⟩,⟨Z1547,(R Z6032 u70 70),Z1547,Z1547⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7747 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3313 u127 127)⟩,⟨⟨(R u90 Z927 90),(R Z5459 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1674,(R Z6490 u64 64),Z1674,Z1674⟩,(R u113 Z2617 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4252 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1240 84),Z5700,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 (R u8 Z2053 8) 40),(R (R Z7008 u64 64) u70 70),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,(R u40 Z2856 40)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4930,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R Z5816 u63 63) u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2269 107),(R Z7395 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3089⟩,⟨⟨(R u78 Z710 78),Z5252,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u90 Z1563 90),(R Z6092 u70 70),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2496 49),(R Z7829 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3375⟩,⟨⟨(R u84 Z1023 84),(R Z5499 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1769,(R Z6717 u70 70),Z1769,Z1769⟩,Z2671,Z3639⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4544,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1306,Z5740,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7099,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2891 u104 104)⟩,⟨⟨(R u43 Z525 43),(R Z4976 u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5843,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 Z2313 109),Z7584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z764,Z5281,Z764,Z764⟩,⟨Z1604,(R Z6242 u16 16),Z1604,Z1604⟩,(R u49 Z2524 49),Z3463⟩,⟨⟨(R u84 Z1040 84),(R Z5537 u87 87),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1847,(R Z6747 u64 64),Z1847,Z1847⟩,(R u113 Z2720 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1146 u70 70),(R Z5577 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1930 109),(R Z6887 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2779⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4630,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1354 90),(R (R Z5773 u63 63) u127 127),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2224 43),Z7167,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R Z591 u16 16),(R (R Z5035 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1514,(R (R Z5867 u63 63) u127 127),Z1514,Z1514⟩,⟨(R u45 Z2337 45),Z7683,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3301⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5311 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1658,Z6420,Z1658,Z1658⟩,(R u49 Z2576 49),Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1166,Z5670,Z1166,Z1166⟩,⟨(R (R Z1995 u70 70) u104 104),(R Z6966 u70 70),(R (R Z1995 u70 70) u104 104),(R (R Z1995 u70 70) u104 104)⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R u1 Z420 1),(R (R Z4706 u63 63) u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1408,Z5798,Z1408,Z1408⟩,⟨(R u107 Z2241 107),(R Z7360 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5211 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z6048 u70 70),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨Z2435,(R Z7775 u64 64),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5472 u22 22) u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6570,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2650 u20 20),Z3601⟩⟩,⟨⟨⟨Z141,(R (R (R Z4365 u22 22) u63 63) u127 127),Z141,Z141⟩,⟨Z1254,(R (R Z5707 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z7028 u70 70),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,Z2868⟩,⟨⟨(R u78 Z498 78),(R Z4954 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1442 90),Z5823,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2273 107),Z7412,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3096⟩,⟨⟨(R u78 Z720 78),Z5258,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1573,(R Z6108 u16 16),Z1573,Z1573⟩,⟨(R u113 Z2509 113),(R Z7852 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3395⟩,⟨⟨(R u84 Z1027 84),(R Z5503 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1779,(R Z6726 u70 70),Z1779,Z1779⟩,Z2675,Z3707⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4560,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1337 90),Z5747,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7109,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z545 107),Z4996,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,Z5850,Z1466,Z1466⟩,⟨(R u109 Z2317 109),Z7608,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3176⟩,⟨⟨Z776,Z5287,Z776,Z776⟩,⟨(R Z1621 u127 127),(R Z6264 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u49 Z2528 49),Z3488⟩,⟨⟨(R Z1065 u22 22),(R Z5543 u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u40 Z1856 40),(R Z6792 u64 64),(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2748,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25773 ok25773)
