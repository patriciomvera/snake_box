import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s22778 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12215148598) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 1117015860944044076) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 7231754255613330292744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641205973) (lf 1062952873400696888) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2885804043) (lf 1116976278524985368) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 900822184887844922) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 1098966279404814348) (lf 1630359) (lf 1630359)) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 819754091852234780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738221912093) (lf 139654620758136) (lf 35738221912093) (lf 35738221912093)) (node (lf 2089183) (lf 6936777493816350752788) (lf 2089183) (lf 2089183)) (lf 3244349)) (node (node (lf 15100813471) (lf 927828389891932190) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 1004393987374891044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 1062977066146562152) (lf 15503777959) (lf 15503777959)) (lf 3219847))) (node (node (node (lf 1335443) (lf 1597504) (lf 1335443) (lf 1335443)) (node (lf 100617462112403) (lf 116553870213166) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101206735) (lf 6936714436824497684488) (lf 15101206735) (lf 15101206735)) (node (lf 17114783987) (lf 8781532987974186729532) (lf 17114783987) (lf 17114783987))) (node (node (lf 43433863667727) (lf 819738699360550936) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772813337) (lf 927851479636181056) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885013) (lf 8707628891700623392780) (lf 16711885013) (lf 16711885013)) (lf 3178773)) (node (node (lf 6715326495144419672198) (lf 1144016568389681180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 1071979315988381704) (lf 69823350956091) (lf 69823350956091)) (node (lf 942147) (lf 882795697656070180) (lf 942147) (lf 942147)) (lf 3408201)) (node (node (lf 125356406513826) (lf 123151745138728) (lf 125356406513826) (lf 125356406513826)) (node (lf 40136939708425) (lf 116009885696042) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 7010609514903689986084) (lf 7449976939) (lf 7449976939)) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299827) (lf 102266661453876) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990867) (lf 1062924286098341896) (lf 1990867) (lf 1990867)) (lf 136905708339416)) (node (node (lf 1319053) (lf 7527172385566955733016) (lf 1319053) (lf 1319053)) (node (lf 66524279021593) (lf 1117015860944044096) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827037) (lf 738678309348737038) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 1946378259) (lf 15033171996) (lf 1946378259) (lf 1946378259)) (node (lf 69823216607263) (lf 1062965519932293132) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852597349) (lf 882798996190953514) (lf 7852597349) (lf 7852597349)) (lf 3424599)) (node (node (lf 31338833174565) (lf 524328) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 1062965522482430002) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 1044926379994841126) (lf 15906726093) (lf 15906726093)) (lf 900827138461597726))) (node (node (node (lf 11208417415) (lf 83567178907672) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460787) (lf 918834384642506806) (lf 134702859460787) (lf 134702859460787)) (node (lf 679959) (lf 6051171644292049518604) (lf 679959) (lf 679959)) (lf 140204310388927)) (node (node (lf 46731190509587) (lf 10603446300) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001528610987) (lf 123158993305676) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 8781496933888400261134) (lf 6510321749) (lf 6510321749)) (lf 3162419)) (node (node (lf 10478164998020038557708) (lf 6715425577628246376478) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 565315) (lf 1062965520469164052) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 129753110380600) (lf 16443547845) (lf 16443547845)) (lf 3211625)) (node (node (lf 102266058326154) (lf 16643981352) (lf 102266058326154) (lf 102266058326154)) (node (lf 121509793800333) (lf 1062965523153518652) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941737) (lf 7674692304856976687146) (lf 1941737) (lf 1941737)) (lf 1597484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841538850160698) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61027123585063) (lf 17046683692) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 7674485120582419595272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498612) (lf 936853181466918968) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476787339) (lf 10200907800) (lf 11476787339) (lf 11476787339)) (node (lf 93696104703966975552176150) (lf 1116994970222854202) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 6936714439023520940044) (lf 6510288981) (lf 6510288981)) (lf 3326211)) (node (node (lf 1677910035) (lf 1144013269854748700) (lf 1677910035) (lf 1677910035)) (node (lf 11658630518499585720348) (lf 122606285029384) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123709890961569) (lf 1098959680723943444) (lf 123709890961569) (lf 123709890961569)) (lf 3440961)) (node (node (lf 319523) (lf 1144001175226941470) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 1004406082002976804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 7010510435711887654948) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473791))) (node (node (node (lf 872488965) (lf 13423370312) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 139646432968750) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432137) (lf 8707601867903835865096) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363702) (lf 8781695117560772362300) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671480967) (lf 8264961083723387158552) (lf 10671480967) (lf 10671480967)) (node (lf 66524816023607) (lf 13422362688) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272217) (lf 936825693676175372) (lf 15101272217) (lf 15101272217)) (lf 3408153)) (node (node (lf 10330573011789929414664) (lf 524316) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356146207) (lf 1004392886252634124) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990885) (lf 1071946882005975076) (lf 1990885) (lf 1990885)) (lf 3440975)) (node (node (lf 1368103) (lf 12080021544) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1004407181917274154) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 8707709969688055742500) (lf 7181262891) (lf 7181262891)) (lf 10939269148))) (node (node (node (lf 11074183301) (lf 16644333688) (lf 11074183301) (lf 11074183301)) (node (lf 33538930286629) (lf 116560312827956) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 8707709954294892953608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833403)) (node (node (lf 1712265) (lf 113259898847256) (lf 1712265) (lf 1712265)) (node (lf 34638710399019) (lf 1144050653250650176) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 1098966279539032078) (lf 1810587) (lf 1810587)) (lf 3260709)) (node (node (lf 10671579283) (lf 86865713889310) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833759) (lf 122606285078542) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 1098971778305130538) (lf 7315693637) (lf 7315693637)) (lf 3440987)) (node (node (lf 57728185999399) (lf 1008916274136809512) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 116011630624824) (lf 15772278987) (lf 15772278987)) (node (lf 69826438324303) (lf 7674692302657953431590) (lf 69826438324303) (lf 69826438324303)) (lf 1008895937332641822))) (node (node (node (lf 40134926082057) (lf 1116976278524887064) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915996881045) (lf 12214337590) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777875) (lf 6936642381429482881036) (lf 1777875) (lf 1777875)) (lf 1148553160883421374)) (node (node (lf 46732801155093) (lf 327708) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 801728704534691860) (lf 6241820701) (lf 6241820701)) (lf 3326259)) (node (node (lf 10551960982613777399822) (lf 7379517371482252951582) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 116009886548010) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 936852087324147772) (lf 7449944167) (lf 7449944167)) (lf 3195245)) (node (node (lf 1053944578863022218) (lf 112155286683692) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707800064226900869260) (lf 1062972120357503038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1990771) (lf 8707718980185845383210) (lf 1990771) (lf 1990771)) (lf 112163272884270)))) (node (node (node (node (lf 1335429) (lf 112161125400640) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 100059853537326) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412361) (lf 765699906710355976) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117027413064843444) (lf 1062957271447273528) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1155085) (lf 6715425574329711493144) (lf 1155085) (lf 1155085)) (node (lf 855784546461073558) (lf 112162668904506) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 8707601870102859120652) (lf 6510288969) (lf 6510288969)) (lf 3211529)) (node (node (lf 10268893331) (lf 918834384642424860) (lf 10268893331) (lf 10268893331)) (node (lf 12685099188) (lf 950357387037261832) (lf 12685099188) (lf 12685099188)) (node (lf 1013431976714764448) (lf 9002857866071852417044) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178821)) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 1071979317867429924) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757233557544) (lf 8707628904894762926116) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 83567178965016))) (node (node (node (lf 1409392645) (lf 1144026468625399884) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 1144030862041055278) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712333) (lf 8707610875103090622472) (lf 1712333) (lf 1712333)) (node (lf 8121131065) (lf 8560172060188781084734) (lf 8121131065) (lf 8121131065))) (node (node (lf 1171597) (lf 8264979098121896673304) (lf 1171597) (lf 1171597)) (node (lf 35737953542185) (lf 1144026463994478656) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 7674692288364302270476) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 88520954912905) (lf 1144024264971190300) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 116007872430092) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 846768000148668454) (lf 1892547) (lf 1892547)) (lf 3244369)) (node (node (lf 88859811084653856798556166) (lf 12214255656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 1062965521945559082) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 8707718976887310499876) (lf 16846282987) (lf 16846282987)) (lf 116561319460892))) (node (node (node (lf 1105927) (lf 1144050657881211000) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 139650057355316) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 8560145008904202862600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315707)) (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 9371864833728054919240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728715) (lf 6936741461720796839950) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 12550627467) (lf 918821190502809630) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044446) (lf 1004407180038225934) (lf 139650796044446) (lf 139650796044446)) (node (lf 6778560549) (lf 882803394237464626) (lf 6778560549) (lf 6778560549)) (lf 3440993)) (node (node (lf 57727112224777) (lf 1117004865827602472) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 127558314950712) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 8560145025396877279270) (lf 16040943823) (lf 16040943823)) (lf 98966985670696))) (node (node (node (lf 79791760605869319544422404) (lf 711652308303462424) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 846776247694688404) (lf 112162400469046) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777815) (lf 801728703997820940) (lf 1777815) (lf 1777815)) (lf 8523620417)) (node (node (lf 99516071190675) (lf 360476) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738222026805) (lf 123159530176596) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832804045) (lf 1044923084413141012) (lf 14832804045) (lf 14832804045)) (lf 3506487)) (node (node (lf 105014166282383) (lf 9371765731446508404766) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 122608164274236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1098981673909780540) (lf 6912794663) (lf 6912794663)) (lf 3178869)) (node (node (lf 33538124898317) (lf 12482723884) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 1062977069569114216) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1098976173398360114) (lf 2007157) (lf 2007157)) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 123156241842240) (lf 1335431) (lf 1335431)) (node (lf 92487031319406406334308386) (lf 1008908577555300398) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14027448525) (lf 936836692550746120) (lf 14027448525) (lf 14027448525)) (node (lf 16712130803) (lf 8707718990081450033212) (lf 16712130803) (lf 16712130803))) (node (node (lf 13758472331) (lf 8264952076524132401176) (lf 13758472331) (lf 13758472331)) (node (lf 1107989974220062870) (lf 136351925076026) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 6936741460621285212172) (lf 5973286937) (lf 5973286937)) (lf 3195149)) (node (node (lf 10671546515) (lf 1144014369366392860) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1004406080123928584) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 801730904363253796) (lf 827459) (lf 827459)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 4295327784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 1044957720237375526) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 846766893926121508) (lf 15638241481) (lf 15638241481)) (lf 900809545872900120))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 17046683694) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843409) (lf 7674647250169005228040) (lf 1843409) (lf 1843409)) (lf 1121531563521933528)) (node (node (lf 14027071631) (lf 927825091357048856) (lf 14027071631) (lf 14027071631)) (node (lf 66524279119897) (lf 1008922871206674496) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007699) (lf 8707718963693170966540) (lf 1007699) (lf 1007699)) (lf 3359007)) (node (node (lf 972861642219094152) (lf 13825064988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705567) (lf 1004407179904008204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 801734202898137130) (lf 1990819) (lf 1990819)) (lf 3424597)) (node (node (lf 126456052375714) (lf 112155286831144) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560226109437932765320) (lf 1098994318964588586) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 6936741474914936373286) (lf 15772246187) (lf 15772246187)) (lf 139651063988252))) (node (node (node (lf 4765048839) (lf 83565970948120) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299797) (lf 8264979114614571089974) (lf 64325524299797) (lf 64325524299797)) (node (lf 729159) (lf 8707800026287440527368) (lf 729159) (lf 729159)) (lf 115457101795695841518534718)) (node (node (lf 12013707411) (lf 810734797835190300) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 9372062992111659581512) (lf 105016045559979) (lf 105016045559979)) (node (lf 1663131) (lf 7010609502809062080526) (lf 1663131) (lf 1663131)) (lf 3244331)) (node (node (lf 10478164980977407000588) (lf 86865713938462) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592317) (lf 116008409301012) (lf 4362592317) (lf 4362592317)) (node (lf 15638241445) (lf 104464342564920) (lf 15638241445) (lf 15638241445)) (lf 3162467)) (node (node (lf 25841543503883) (lf 14227767336) (lf 25841543503883) (lf 25841543503883)) (node (lf 100344237589254090412032012) (lf 1004407183125233724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983758) (lf 1044928579018096682) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1335336))) (node (node (node (lf 13490135177) (lf 83567179005976) (lf 13490135177) (lf 13490135177)) (node (lf 1098981675319459988) (lf 9371954895824997842998) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827015) (lf 936836692819181580) (lf 1827015) (lf 1827015)) (lf 3187075)) (node (node (lf 117110136316053) (lf 113254932529180) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064504349) (lf 139652204838996) (lf 33539064504349) (lf 33539064504349)) (node (lf 1040479) (lf 738671706507608084) (lf 1040479) (lf 1040479)) (lf 3440955)) (node (node (lf 8191210140627843072142) (lf 102265185058846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 127558315409512) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1062957274937262148) (lf 15638257831) (lf 15638257831)) (lf 3309941)) (node (node (lf 59927477723173) (lf 13690830892) (lf 59927477723173) (lf 59927477723173)) (node (lf 100948774286038799349235726) (lf 1099008065611399276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724904574675183108148) (lf 9002857882564526833714) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 878304194132918326))))) (node (node (node (node (node (lf 90119) (lf 13087719478) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 15033172012) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 7674476113383164837896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641205941) (lf 1071960072789655608) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403029131) (lf 10200875032) (lf 10403029131) (lf 10403029131)) (node (lf 93694038668630720082395158) (lf 918836583665762362) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023575) (lf 6125057699778824273932) (lf 2023575) (lf 2023575)) (lf 3285391)) (node (node (lf 954862087049461892) (lf 98960341893148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661785629) (lf 950336496316022792) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826975) (lf 9002812830075578630164) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 15100813465) (lf 954849988058808350) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 950352990869733412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 1099005863165591656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479))) (node (node (node (lf 1597587) (lf 139651063988288) (lf 1597587) (lf 1597587)) (node (lf 133602945179827) (lf 123151745286190) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101206735) (lf 7010501413119470108680) (lf 15101206735) (lf 15101206735)) (node (lf 16577880247) (lf 8560226102284798001212) (lf 16577880247) (lf 16577880247))) (node (node (lf 9961593105863866925062) (lf 7379517368183718068248) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 66524279136309) (lf 954873077803057216) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564368537) (lf 846753699786588172) (lf 14564368537) (lf 14564368537)) (lf 3277077)) (node (node (lf 1253401) (lf 112155286831132) (lf 1253401) (lf 1253401)) (node (lf 35738356211759) (lf 950340894631034892) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 936838893184614436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424585)) (node (node (lf 125355399856260) (lf 376872) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874309) (lf 950362886877184042) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 7231970443788607258660) (lf 7315742763) (lf 7315742763)) (lf 1144021517937393688))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 12080119860) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 7231970428395444469768) (lf 1728659) (lf 1728659)) (lf 136905574121688)) (node (node (lf 1712269) (lf 8265042148516679974936) (lf 1712269) (lf 1712269)) (node (lf 94300641436780481776877608) (lf 15033172032) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1810643) (lf 765699907113009166) (lf 1810643) (lf 1810643)) (lf 3522847)) (node (node (lf 1946378251) (lf 16643981340) (lf 1946378251) (lf 1946378251)) (node (lf 105015911309471) (lf 1062972117002059788) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258181) (lf 936842191719497770) (lf 7047258181) (lf 7047258181)) (lf 3473751)) (node (node (lf 22542605918217) (lf 139646432968744) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 116011093688376) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 1062940778772758566) (lf 15906676941) (lf 15906676941)) (lf 918823944785068062))) (node (node (node (lf 13356032135) (lf 918817891967795224) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 954863182198341686) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 6936615359831718608908) (lf 581655) (lf 581655)) (lf 1148555360443678942)) (node (node (lf 29139004497941) (lf 1144001175226662940) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 136353133035596) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 738678309751390228) (lf 6510321741) (lf 6510321741)) (lf 3227955)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 1098994317488193556) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 134151156957240) (lf 16443547813) (lf 16443547813)) (lf 3228009)) (node (node (lf 128655344099490) (lf 1144050653250650152) (lf 128655344099490) (lf 128655344099490)) (node (lf 130305886822541) (lf 1062972120223285308) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941713) (lf 8560136020396645777450) (lf 1941713) (lf 1941713)) (lf 107214597963822)))) (node (node (node (node (lf 1106053) (lf 12483584058) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 1008905279020367918) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 720657313366704136) (lf 1712209) (lf 1712209)) (node (lf 1117027414004367540) (lf 1044939574134423608) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 11476885643) (lf 810731499300438040) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 12482773050) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 7010501415318493364236) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 2080579607) (lf 837769590141796380) (lf 2080579607) (lf 2080579607)) (node (lf 11658617006051033448476) (lf 1004392885984198664) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709622460577) (lf 7231970434992514236436) (lf 123709622460577) (lf 123709622460577)) (lf 3506497)) (node (node (lf 352291) (lf 109961766567966) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1044957720103157796) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 8707610890496253411364) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244417))) (node (node (node (lf 1409359877) (lf 1144024269602144328) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273753084066) (lf 927851479636181038) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027432137) (lf 6936723444023752441864) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 8781713131959281877052) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 100065759117336) (lf 13892706439) (lf 13892706439)) (node (lf 31339772715033) (lf 1008918473160097856) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 1062926485121597452) (lf 16711885001) (lf 16711885001)) (lf 3424537)) (node (node (lf 10330573028832560988180) (lf 139646432968732) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956079) (lf 950350790235832332) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876163) (lf 1098968479770247204) (lf 1876163) (lf 1876163)) (lf 3457359)) (node (node (lf 30239724216359) (lf 100059853537320) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 950367284923760682) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 8781496945983028166692) (lf 16846266603) (lf 16846266603)) (lf 109962102112284))) (node (node (node (lf 13221666949) (lf 16643981379) (lf 13221666949) (lf 13221666949)) (node (lf 33538930286613) (lf 123157382692916) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 8781496930589865377800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 1712289) (lf 116558433779736) (lf 1712289) (lf 1712289)) (node (lf 33539064487979) (lf 17046683712) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827019) (lf 6936714440123032567822) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 10671579275) (lf 1008893184392364062) (lf 10671579275) (lf 10671579275)) (node (lf 105015844192414) (lf 950352989393338382) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315693605) (lf 97867272749106) (lf 7315693605) (lf 7315693605)) (lf 3318163)) (node (node (lf 57727112241161) (lf 1117002666804314152) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 122608700391480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 8560136018197622521894) (lf 69826438094895) (lf 69826438094895)) (lf 10940039198))) (node (node (node (lf 9740061028098481635332) (lf 10200776728) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 134702859460773) (lf 1144014369366474806) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827033) (lf 738678309214519308) (lf 1827033) (lf 1827033)) (lf 9408965512754617893054)) (node (node (lf 46732801187861) (lf 139646432772124) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 136353267253326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 87970862792724) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 10551960982613777367054) (lf 7527091324072197799966) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 122606956314666) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1044938478381236284) (lf 7047274535) (lf 7047274535)) (lf 3285391)) (node (node (lf 33538124898341) (lf 376876) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 950373883738456132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679219) (lf 8707800044979138199594) (lf 7852679219) (lf 7852679219)) (lf 1335342)))) (node (node (node (node (lf 1597573) (lf 112163272884288) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 1116992771199516718) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 87970057486344) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 1062963868517138488) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 7379508360984463310872) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220161190) (lf 113262180548666) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 6936723446222775697420) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 10671562903) (lf 954863182198259740) (lf 10671562903) (lf 10671562903)) (node (lf 1548474) (lf 116007603994632) (lf 1548474) (lf 1548474)) (node (lf 1013431976714698912) (lf 7674728321559367811092) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195205)) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 950352991003951142) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 801730897383931940) (lf 16712016103) (lf 16712016103)) (lf 89620398735384))) (node (node (node (lf 2483134469) (lf 13826023502) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 15033172014) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 6936741458422261956616) (lf 15101206729) (lf 15101206729)) (node (lf 66528306077753) (lf 8560226103384309628990) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805698697) (lf 102264782405656) (lf 10805698697) (lf 10805698697)) (node (lf 35737953542169) (lf 1008919572671742016) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 8560136003903971360780) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 720660063086346376) (lf 13690830876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 122604942196748) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990891) (lf 855775199403425830) (lf 1990891) (lf 1990891)) (lf 3342673)) (node (node (lf 88859811120682653817520134) (lf 102258876825640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 1062972119015325738) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 8707800041680603316260) (lf 16040943819) (lf 16040943819)) (lf 123156241842204))) (node (node (node (lf 1006706695) (lf 17046986878) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864341) (lf 837769590544482358) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 7674728314962298044424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846250171)) (node (node (lf 3422773267) (lf 9372062965723380514840) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 116561655005256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056403) (lf 6936777490517815869454) (lf 2056403) (lf 2056403)) (lf 3260711)) (node (node (lf 837756402512576650) (lf 10603560990) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796011678) (lf 1062965520066510862) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906709733) (lf 1044932980823097394) (lf 15906709733) (lf 15906709733)) (lf 3473761)) (node (node (lf 57728185999369) (lf 1008919572671741992) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 129756532932664) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 8707718977986822127654) (lf 17114718439) (lf 17114718439)) (lf 102265520603176))) (node (node (node (lf 10268778631) (lf 86871619387416) (lf 10268778631) (lf 10268778631)) (node (lf 1098981675319574692) (lf 113261912113206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728711) (lf 87970325921804) (lf 1728711) (lf 1728711)) (lf 8120967233)) (node (node (lf 117108257235091) (lf 98959536537628) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738222026797) (lf 9371954912317672259668) (lf 35738222026797) (lf 35738222026797)) (node (lf 123160135106764) (lf 1062937482922655764) (lf 123160135106764) (lf 123160135106764)) (lf 3178809)) (node (node (lf 8191075032088930599054) (lf 837756396404949022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 122608298491966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1062953976402378814) (lf 16040927463) (lf 16040927463)) (lf 3195253)) (node (node (lf 59927477723179) (lf 524332) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139599) (lf 1071984269629177960) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528305913909) (lf 7010609522600271380530) (lf 66528305913909) (lf 66528305913909)) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 123158389325888) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 12482723886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 1044923083607834632) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114800375) (lf 7674728343549600366652) (lf 17114800375) (lf 17114800375))) (node (node (lf 13758472325) (lf 9150395792063801491480) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 9372062984415078187066) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 7010528436916257636364) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 12282159251) (lf 102258876825628) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1004417075240370184) (lf 35738356244535) (lf 35738356244535)) (node (lf 827427) (lf 90170691354660) (lf 827427) (lf 827427)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 112155286667304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 1062965521677123622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 855774093315080228) (lf 16712016073) (lf 16712016073)) (lf 918823944382414872))) (node (node (node (lf 4630814725) (lf 1144030866671910996) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 7822239241346715402292) (lf 64325255864371) (lf 64325255864371)) (node (lf 696403) (lf 846751500763332616) (lf 696403) (lf 696403)) (lf 136905708437736)) (node (node (lf 1712271) (lf 954846689523925016) (lf 1712271) (lf 1712271)) (node (lf 35737953443865) (lf 1117009263874179136) (lf 35737953443865) (lf 35737953443865)) (node (lf 614427) (lf 8707800028486463782924) (lf 614427) (lf 614427)) (lf 3408159)) (node (node (lf 972865490711134344) (lf 1144027563506122780) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638307647519) (lf 950367282910494732) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 93469226237994) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473749)) (node (node (lf 126455045701766) (lf 113254932676648) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262138234951729288) (lf 950362887414054962) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 6936777503711955402790) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 89620801191966))) (node (node (node (lf 9597689991) (lf 810731499300290584) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 102266795671606) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 8781587002582412951560) (lf 974937) (lf 974937)) (lf 140204578889967)) (node (node (lf 7748434236364146507923) (lf 819741997224149020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 139651399532616) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 7231970431693979353102) (lf 2056347) (lf 2056347)) (lf 3260715)) (node (node (lf 10478164998020038606868) (lf 1008893184392413214) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592313) (lf 950362885400789012) (lf 4362592313) (lf 4362592313)) (node (lf 16443613413) (lf 107762877497400) (lf 16443613413) (lf 16443613413)) (lf 3309923)) (node (node (lf 90067113590792198824411146) (lf 1144030862041055272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 950367286131720252) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958125) (lf 1062942977796014122) (lf 1958125) (lf 1958125)) (lf 1597480))) (node (node (node (lf 900803497552822404) (lf 900803493189976088) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1044923083876270092) (lf 2023647) (lf 2023647)) (lf 3195139)) (node (node (lf 810731505810817156) (lf 116553870065692) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064438813) (lf 136354475212896) (lf 33539064438813) (lf 33539064438813)) (node (lf 778271) (lf 6936714443421567451156) (lf 778271) (lf 778271)) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 9371783745845017919518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 129756533358700) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 1098986071956291652) (lf 16040911047) (lf 16040911047)) (lf 3252619)) (node (node (lf 59926403915789) (lf 1144026463994478636) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 720652915320127496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087123332661300) (lf 855787287454646328) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 100066497396790))))) (node (node (node (node (node (lf 155655) (lf 1144021519950659638) (lf 155655) (lf 155655)) (node (lf 61026049810447) (lf 16643981356) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 8707493781512778776584) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 1098981670956531768) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11476770955) (lf 1143997876691861528) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 954865381221597242) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002143725928598) (lf 6272631652368769122316) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293443)) (node (node (lf 954862087250813060) (lf 927840484519739420) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 95507501207548606221221916) (lf 1004379691844468744) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 846758097833099284) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 123156108132504) (lf 1116979577060065310) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412634141899923931268) (lf 122606552809508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1099008062188847212) (lf 1908841) (lf 1908841)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 918844288233209928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816485367955) (lf 136347495432238) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712335) (lf 7231862342004387381256) (lf 1712335) (lf 1712335)) (node (lf 17114783975) (lf 8707800054874742849596) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671480971) (lf 7527091320773662916632) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558569) (lf 1008916274136809536) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272265) (lf 855760899175546892) (lf 15101272265) (lf 15101272265)) (lf 3293461)) (node (node (lf 31337759285257) (lf 113254932676636) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356211743) (lf 122606285062156) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 1044925284241702948) (lf 1892581) (lf 1892581)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 139646432821288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1004406082405629994) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 7674692301558441803812) (lf 7449960523) (lf 7449960523)) (lf 10939072540))) (node (node (node (lf 11074117765) (lf 1144037463741677664) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 8265069185507607035956) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 7674692286165279014920) (lf 1744981) (lf 1744981)) (lf 2056315)) (node (node (lf 1319049) (lf 109961363914776) (lf 1319049) (lf 1319049)) (node (lf 1531963) (lf 1144037459110920256) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 87970460139534) (lf 1810635) (lf 1810635)) (lf 3178789)) (node (node (lf 3959660571) (lf 17046683676) (lf 3959660571) (lf 3959660571)) (node (lf 140200551866551) (lf 1071979316256817164) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258149) (lf 1044928582776586282) (lf 7047258149) (lf 7047258149)) (lf 3539287)) (node (node (lf 57727112241189) (lf 918844280247222312) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 122608163455032) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 7010609516003201613862) (lf 130307833233612) (lf 130307833233612)) (lf 918841536971112478))) (node (node (node (lf 7305658333200028598407) (lf 927825091356753944) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573477) (lf 1008906378532094006) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 8707502790911056789516) (lf 974871) (lf 974871)) (lf 1148555360443547838)) (node (node (lf 46731190542357) (lf 100059182333980) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 139651667968076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321693) (lf 747685509006147604) (lf 6510321693) (lf 6510321693)) (lf 3277107)) (node (node (lf 10551960965571011592206) (lf 6863008537417445982238) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 116009483894820) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 855787294031331388) (lf 15369543845) (lf 15369543845)) (lf 3309929)) (node (node (lf 128654337392778) (lf 17046683688) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132676) (lf 1071979319478042684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908945) (lf 8707709972986590625834) (lf 1908945) (lf 1908945)) (lf 102265520603182)))) (node (node (node (node (lf 1138821) (lf 13087752250) (lf 1138821) (lf 1138821)) (node (lf 61027123585039) (lf 12080021550) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523156041) (lf 7674512142180183867400) (lf 44535523156041) (lf 44535523156041)) (node (lf 9150688575524852891828) (lf 1062953972912341048) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 13624500363) (lf 1008889885857529880) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 1144016568389730362) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120901717) (lf 7674584201973245181964) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 3691192343) (lf 100059853537308) (lf 3691192343) (lf 3691192343)) (node (lf 11658630518499183001628) (lf 1004393985495842824) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1013431976714764496) (lf 7674692292762348781588) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522881)) (node (node (lf 417827) (lf 112160789856286) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 1062965521542905892) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 765702100364902436) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 89620398440472))) (node (node (node (lf 2483101701) (lf 927853686511222860) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 13422362670) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 7010510420318724866056) (lf 15101206733) (lf 15101206733)) (node (lf 8121147509) (lf 9003074060844199149628) (lf 8121147509) (lf 8121147509))) (node (node (lf 13892837519) (lf 837753097870065688) (lf 13892837519) (lf 13892837519)) (node (lf 66524279136297) (lf 1117004865827602496) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564270233) (lf 7010609501709550452748) (lf 14564270233) (lf 14564270233)) (lf 3490073)) (node (node (lf 10330573028832560988168) (lf 918844280247222300) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 950352989259120652) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 765703206855852070) (lf 1876131) (lf 1876131)) (lf 3539279)) (node (node (lf 56628540203047) (lf 1008906378532012072) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485861384) (lf 950373881993625642) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 9002857874867945439268) (lf 15906726091) (lf 15906726091)) (lf 113260637044764))) (node (node (node (lf 13221798021) (lf 16644595832) (lf 13221798021) (lf 13221798021)) (node (lf 64325524332597) (lf 9371954894725486215220) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632852) (lf 7231979435594699227144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 936836692953890952) (lf 9371900836136794882072) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 34638576115755) (lf 8265060189303468556360) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 8707601871202370748430) (lf 2056415) (lf 2056415)) (lf 3326245)) (node (node (lf 12550660251) (lf 10603528222) (lf 12550660251) (lf 12550660251)) (node (lf 139650796044470) (lf 122605076414478) (lf 139650796044470) (lf 139650796044470)) (node (lf 7852564549) (lf 846774597218435122) (lf 7852564549) (lf 7852564549)) (lf 3375457)) (node (node (lf 31338833158153) (lf 13422362664) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 122609505796152) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 8707709970787567370278) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13087522846))) (node (node (node (lf 9740205143286557491204) (lf 6641539518842936737816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702859460757) (lf 7527172402059630149686) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777863) (lf 747685508469276684) (lf 1777863) (lf 1777863)) (lf 8523817057)) (node (node (lf 83418980840614172431630340) (lf 3087368220) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 139651802185806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305045) (lf 846764700808478740) (lf 15101305045) (lf 15101305045)) (lf 3408183)) (node (node (lf 86441664369572064459407374) (lf 8264961087021922041886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 14966587448) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1062952876890751036) (lf 7449927751) (lf 7449927751)) (lf 3342703)) (node (node (lf 24741897609229) (lf 918833285130780716) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1062965523690389572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 8707908131370195288106) (lf 16443662515) (lf 16443662515)) (lf 1597486)))) (node (node (node (node (lf 1138823) (lf 113260637044800) (lf 1138823) (lf 1138823)) (node (lf 32439284441139) (lf 12214255662) (lf 32439284441139) (lf 32439284441139)) (node (lf 1513254010252525640) (lf 846764700003172360) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523800679) (lf 1099008059235991608) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887797112474035109892) (lf 7600869289869380583448) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1107989974220161174) (lf 116560715481146) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 7010510422517748121612) (lf 6510288921) (lf 6510288921)) (lf 3326217)) (node (node (lf 10268893319) (lf 1116992771199516700) (lf 10268893319) (lf 10268893319)) (node (lf 12685099188) (lf 122604673761288) (lf 12685099188) (lf 12685099188)) (node (lf 1013431976446263456) (lf 747687708834709540) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227973)) (node (node (lf 1466531) (lf 136350046027806) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 950362886608748582) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 6936777502612443775012) (lf 15638257865) (lf 15638257865)) (lf 83567380529176))) (node (node (node (lf 4630618117) (lf 1117009268907638868) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 1144037459110920238) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101206729) (lf 7231889363602151653384) (lf 15101206729) (lf 15101206729)) (lf 8121032761)) (node (node (lf 1171593) (lf 900803493190172696) (lf 1171593) (lf 1171593)) (node (lf 66524816023605) (lf 1117005965339246656) (lf 66524816023605) (lf 66524816023605)) (node (lf 761883) (lf 8707709956493916209164) (lf 761883) (lf 761883)) (lf 3440925)) (node (node (lf 7969714099905612644488) (lf 1144026463994478620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576082975) (lf 950362884863918092) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925315) (lf 936839992696242214) (lf 1925315) (lf 1925315)) (lf 3375445)) (node (node (lf 88859811120685952352403462) (lf 12482723880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443769540) (lf 1071972721200316458) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 8707908128071660404772) (lf 16040943787) (lf 16040943787)) (lf 1335324))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (node (lf 33538661720085) (lf 7379535399074901999670) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406036) (lf 8707745983091911983112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 123158724870216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 846754799298215950) (lf 1728667) (lf 1728667)) (lf 3326247)) (node (node (lf 33537050976269) (lf 819741997224280094) (lf 33537050976269) (lf 33537050976269)) (node (lf 1144019321196298398) (lf 950350790772703252) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443580645) (lf 1098976176351641650) (lf 16443580645) (lf 16443580645)) (lf 3490145)) (node (node (lf 1400875) (lf 1144027563506122792) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 130856849883192) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 6936777505910978658346) (lf 16040911055) (lf 16040911055)) (lf 109964249595944))) (node (node (node (lf 13490004103) (lf 810731499300388888) (lf 13490004103) (lf 13490004103)) (node (lf 1098981675319574676) (lf 116560447045686) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023635) (lf 846764700271607820) (lf 2023635) (lf 2023635)) (lf 211114689232960)) (node (node (lf 117110136283283) (lf 102258474074140) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 1098966279941685268) (lf 794719) (lf 794719)) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 7822257243650597011486) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 114359947386960) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 936856485370658884) (lf 16577798375) (lf 16577798375)) (lf 3228021)) (node (node (lf 59926403964941) (lf 13422362668) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 1071986467847127148) (lf 61028331806735) (lf 61028331806735)) (node (lf 13724918087124272316468) (lf 8707709977384637136946) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1144021519816441908)))) (node (node (node (node (lf 1204363) (lf 136352529055808) (lf 1204363) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 1144016568389681198) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027448521) (lf 1062937482117349384) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 8560172059089269456956) (lf 16712130791) (lf 16712130791))) (node (node (lf 112159649513604) (lf 98966247473176) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953558581) (lf 139650460008506) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272277) (lf 7674611223571009454092) (lf 15101272277) (lf 15101272277)) (lf 3293455)) (node (node (lf 10671546503) (lf 1008908577555300380) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244527) (lf 1044957718224109576) (lf 35738356244527) (lf 35738356244527)) (node (lf 942183) (lf 846766900637040676) (lf 942183) (lf 942183)) (lf 3342663)) (node (node (lf 125906229436549) (lf 360488) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1062972118746890278) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1062939679261130788) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 927831143637172248))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (node (lf 33538661834789) (lf 8264961099116549947444) (lf 33538661834789) (lf 33538661834789)) (node (lf 1745107) (lf 855758700152291336) (lf 1745107) (lf 1745107)) (lf 136905708437720)) (node (node (lf 10805682313) (lf 1116976278525181976) (lf 10805682313) (lf 10805682313)) (node (lf 66524816023593) (lf 14227767360) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 8707908114877520871436) (lf 1007643) (lf 1007643)) (lf 3440927)) (node (node (lf 972865490711117960) (lf 1117009263874179100) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216672815) (lf 950373879980359692) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 846770199171924010) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 1035927981061849222) (lf 116553870213160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 950367285460631602) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 846767993437749286) (lf 1941613) (lf 1941613)) (lf 89620801388574))) (node (node (node (lf 11208302727) (lf 819738698689249304) (lf 11208302727) (lf 11208302727)) (node (lf 103915996995749) (lf 9371783759039157452854) (lf 103915996995749) (lf 103915996995749)) (node (lf 729111) (lf 9002947931467330224136) (lf 729111) (lf 729111)) (lf 140204578889919)) (node (node (lf 1220629) (lf 900806791724777500) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 116561923440716) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 8560136005003482988558) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309867)) (node (node (lf 10478164998020038606860) (lf 10603577374) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575929) (lf 950367283447365652) (lf 4362575929) (lf 4362575929)) (node (lf 15906676933) (lf 114359947362360) (lf 15906676933) (lf 15906676933)) (lf 3342691)) (node (node (lf 90068884532266470469812234) (lf 15033172008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713566560397) (lf 1044938474622967868) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958121) (lf 7010609518202224869418) (lf 1958121) (lf 1958121)) (lf 112161125400620))) (node (node (node (lf 1006739467) (lf 954846689523728408) (lf 1006739467) (lf 1006739467)) (node (lf 34638441930803) (lf 9372062982216054931510) (lf 34638441930803) (lf 34638441930803)) (node (lf 1826967) (lf 1062937482385784844) (lf 1826967) (lf 1826967)) (lf 3219847)) (node (node (lf 954846693886673028) (lf 376860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738221977645) (lf 9372063005305799114848) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843423) (lf 9002749779680795328532) (lf 1843423) (lf 1843423)) (lf 3178813)) (node (node (lf 10805829785) (lf 900806791725056030) (lf 10805829785) (lf 10805829785)) (node (lf 117111478853765) (lf 129757338665068) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1044949473497514064) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 59927477723149) (lf 13825065004) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929432590) (lf 6051162634893771505672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320661) (lf 936852081955274808) (lf 136905641320661) (lf 136905641320661)) (lf 900827140072210486))))) (node (node (node (node (node (lf 155659) (lf 900827140340645946) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 1144050653250650156) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 6936615357632695353352) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117027414004498644) (lf 882809985133166648) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13624254603) (lf 927825091356885016) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1008908577555349562) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 738667308461096972) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 1237015) (lf 12080021532) (lf 1237015) (lf 1237015)) (node (lf 11658630518499585720364) (lf 950340894362599432) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 12986944728738600517712) (lf 855765297222058004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193)) (node (node (lf 303139) (lf 10603724830) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 6936723459416915230756) (lf 66527500509225) (lf 66527500509225)) (lf 3383707))) (node (node (node (lf 1089541) (lf 927851487487967304) (lf 1089541) (lf 1089541)) (node (lf 133603213615283) (lf 524334) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556937) (lf 7674584199774221926408) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783927) (lf 8707908141265799938108) (lf 17114783927) (lf 17114783927))) (node (node (lf 13892706443) (lf 7822239225953552613400) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 1117002666804314176) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711950553) (lf 882782497342423052) (lf 16711950553) (lf 16711950553)) (lf 3375385)) (node (node (lf 10330428896601853558792) (lf 116553870213148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956087) (lf 950349690724188172) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 1062939682751217700) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 1026919682161262724) (lf 1008905279020367912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 950363986388828202) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 8560136017098110894116) (lf 7449960491) (lf 7449960491)) (lf 107214597963804))) (node (node (node (lf 13221601413) (lf 16643981347) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 113261777895476) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 8560136001704948105224) (lf 64327135043605) (lf 64327135043605)) (lf 8523833451)) (node (node (lf 14027071625) (lf 112160387203096) (lf 14027071625) (lf 14027071625)) (node (lf 34638710399027) (lf 16643981376) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 936836692953399310) (lf 2056413) (lf 2056413)) (lf 3195173)) (node (node (lf 3959676955) (lf 819741997224230942) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866527) (lf 1098994316951322636) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 1062942981286101034) (lf 7852630117) (lf 7852630117)) (lf 3359067)) (node (node (lf 31338833174537) (lf 927851479636181032) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 122608297689144) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7231970444888118886438) (lf 1957999) (lf 1957999)) (lf 954870333990141982))) (node (node (node (lf 1122313) (lf 954846689523630104) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 1116992771199598646) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 720657313635139596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1148555359906676926)) (node (node (lf 46730922074117) (lf 136347495235612) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227824150620029098) (lf 116562057658446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 765699907515662356) (lf 6241820749) (lf 6241820749)) (lf 3309875)) (node (node (lf 10551960982613777399830) (lf 819741997895434270) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 122606553661476) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 882808891795603516) (lf 1892455) (lf 1892455)) (lf 3342697)) (node (node (lf 1053944578863022218) (lf 4295344172) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8117504253868195217548) (lf 1098994320172548156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723298000) (lf 8781496949281563050026) (lf 130857723298000) (lf 130857723298000)) (lf 10939269166)))) (node (node (node (node (lf 1204357) (lf 109962102112320) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 837769590141796398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412365) (lf 738678308946083848) (lf 53331750412365) (lf 53331750412365)) (node (lf 1103514964915290292) (lf 936856480001851448) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7453250302387237781643) (lf 10200924184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642841255) (lf 109963645616186) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 8560027917512914272268) (lf 5973385241) (lf 5973385241)) (lf 3178761)) (node (node (lf 3691241495) (lf 900819985864507420) (lf 3691241495) (lf 3691241495)) (node (lf 12685099188) (lf 950352988990685192) (lf 12685099188) (lf 12685099188)) (node (lf 8302034753247350751392) (lf 8707709960891962720276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3547567)) (node (node (lf 1351843) (lf 113260301500446) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1062972118612672548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 6936741473815424745508) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 878301993096364056))) (node (node (node (lf 4630585349) (lf 13691805772) (lf 4630585349) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 14227767342) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101206733) (lf 7674593206973476683784) (lf 15101206733) (lf 15101206733)) (node (lf 8121131113) (lf 7674728344649111994430) (lf 8121131113) (lf 8121131113))) (node (node (lf 927828394254614662) (lf 7379535382582227583000) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136281) (lf 13690830912) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 7231970430594467725324) (lf 16711884953) (lf 16711884953)) (lf 3522841)) (node (node (lf 10330573028832560971784) (lf 13422362652) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576148527) (lf 950357387305697292) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 91270202982438) (lf 1925351) (lf 1925351)) (lf 3211601)) (node (node (lf 88859811120685952419553314) (lf 1116992771199516712) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035269) (lf 1044951123436044330) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 8560145024297365651492) (lf 15906726059) (lf 15906726059)) (lf 116559171977244))) (node (node (node (lf 7231862348606289805445) (lf 1144050655733727352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 7674701293364533772296) (lf 134704470204565) (lf 134704470204565)) (lf 17114816699)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 112163608428616) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826971) (lf 6936723447322287325198) (lf 1826971) (lf 1826971)) (lf 3162407)) (node (node (lf 12550627475) (lf 1144001175226744862) (lf 12550627475) (lf 12550627475)) (node (lf 1144019321196298398) (lf 1004406080526581774) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564517) (lf 855781796473192498) (lf 7852564517) (lf 7852564517)) (lf 3408225)) (node (node (lf 57728185999397) (lf 954875276826345512) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921869) (lf 127557509644344) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718443) (lf 8781496947082539794470) (lf 17114718443) (lf 17114718443)) (lf 1144021518340046878))) (node (node (node (lf 9740205152082650513412) (lf 6715326495137909162008) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322458773) (lf 109963377180726) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 765699906978791436) (lf 2023641) (lf 2023641)) (lf 8523817025)) (node (node (lf 83418980840616371454885892) (lf 112155286667292) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 9150593983432754987092) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 882793497827508244) (lf 15101305037) (lf 15101305037)) (lf 3424567)) (node (node (lf 105014166282391) (lf 100066161770526) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412128261) (lf 116011094507580) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 1071960076145508412) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 59926403964965) (lf 12080021548) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 1062965524495695952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 846774590507515954) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139651063988270)))) (node (node (node (node (lf 1204359) (lf 116559171977280) (lf 1204359) (lf 1204359)) (node (lf 92484965266054652776169490) (lf 102258876825646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1513262256791060552) (lf 882793497022201864) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8523800631) (lf 7674701321951836094524) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017453136196747268) (lf 7822230218754297856024) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107986125593821334) (lf 123157785346106) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 765688906225369100) (lf 8120901705) (lf 8120901705)) (lf 3178765)) (node (node (lf 12282175639) (lf 12214255644) (lf 12282175639) (lf 12282175639)) (node (lf 1548468) (lf 950362884595482632) (lf 1548468) (lf 1548468)) (node (lf 843877) (lf 765702107344224292) (lf 843877) (lf 843877)) (lf 3260741)) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1004406082137194534) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 9002812838871671652388) (lf 16712016101) (lf 16712016101)) (lf 107212584779800))) (node (node (node (lf 2483200005) (lf 14228414548) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 16643981358) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712329) (lf 7674611221371986198536) (lf 1712329) (lf 1712329)) (lf 136905641238745)) (node (node (lf 1319055) (lf 918817891968090136) (lf 1319055) (lf 1319055)) (node (lf 31339638497305) (lf 13825065024) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007711) (lf 8781496932788888633356) (lf 1007711) (lf 1007711)) (lf 3522845)) (node (node (lf 972865490711134356) (lf 954876376337989660) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705583) (lf 1004406080392364044) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 1098969579281874982) (lf 1990851) (lf 1990851)) (lf 3391829)) (node (node (lf 100066766635142) (lf 109955995140136) (lf 100066766635142) (lf 100066766635142)) (node (lf 7969930299079227113608) (lf 1071979318270083114) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 9003074047650059616292) (lf 16846250155) (lf 16846250155)) (lf 1597468))) (node (node (node (lf 2617368583) (lf 83565836730392) (lf 2617368583) (lf 2617368583)) (node (lf 64325524299813) (lf 7600896327959819272246) (lf 64325524299813) (lf 64325524299813)) (node (lf 9002984002601856041108) (lf 8560226073697495678984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800639)) (node (node (lf 10403094675) (lf 86864505847836) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559987) (lf 136352864600136) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056395) (lf 1044913185855307790) (lf 2056395) (lf 2056395)) (lf 3162411)) (node (node (lf 10478020865789331144716) (lf 837756396002197534) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356260921) (lf 950352989795991572) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 103364830920760) (lf 15638241477) (lf 15638241477)) (lf 3514795)) (node (node (lf 32438747504683) (lf 1117009263874179112) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551661581) (lf 134154579509304) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718415) (lf 846770192461004842) (lf 17114718415) (lf 17114718415)) (lf 123158389325864))) (node (node (node (lf 10268778629) (lf 819738698689347608) (lf 10268778629) (lf 10268778629)) (node (lf 1098977826827436180) (lf 123157516910646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728663) (lf 882793497290637324) (lf 1728663) (lf 1728663)) (lf 3162371)) (node (node (lf 117108257235077) (lf 4295344156) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064504365) (lf 9372062998708729348180) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 6567779561946705330196) (lf 778319) (lf 778319)) (lf 3391803)) (node (node (lf 8191210140627843104910) (lf 9150422816960100646942) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 122609506451536) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1044942876427747396) (lf 15638257863) (lf 15638257863)) (lf 3277173)) (node (node (lf 33538124849165) (lf 927853678659469356) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 1071986468652433516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434528969722038816768052) (lf 8781496953679609561138) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 837769597188259894)))) (node (node (node (node (lf 1597579) (lf 1335360) (lf 1597579) (lf 1597579)) (node (lf 102816619602099) (lf 113254932676654) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 1098966279136378888) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 8707746011679214305340) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 9371756720948718764056) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 918844280247222336) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368585) (lf 8560054939110678544396) (lf 14564368585) (lf 14564368585)) (lf 3326223)) (node (node (lf 12282224791) (lf 12482723868) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 1062965519663857672) (lf 35738356244511) (lf 35738356244511)) (node (lf 942187) (lf 855774099891798052) (lf 942187) (lf 942187)) (lf 3375433)) (node (node (lf 98967120789636) (lf 4295344168) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535120453701) (lf 950357389318963242) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1098968476816965668) (lf 1925227) (lf 1925227)) (lf 10939990040))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (node (lf 33538661834773) (lf 100067638165556) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728707) (lf 936823494652919816) (lf 1728707) (lf 1728707)) (lf 1121531563521933528)) (node (node (lf 1155209) (lf 10201071640) (lf 1155209) (lf 1155209)) (node (lf 66524816023577) (lf 1144030862041055296) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 720657313769357326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473695)) (node (node (lf 2080612379) (lf 14227767324) (lf 2080612379) (lf 2080612379)) (node (lf 69823216672799) (lf 1044951121422778380) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 855777398426681386) (lf 7315726437) (lf 7315726437)) (lf 3359063)) (node (node (lf 1035927981061849222) (lf 136347495432232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443753096) (lf 1044951123972915250) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639370194860933196) (lf 855775192826708006) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 900809546275553310))) (node (node (node (lf 11208351879) (lf 837753097467166744) (lf 11208351879) (lf 11208351879)) (node (lf 103915996995733) (lf 900819985864589366) (lf 103915996995733) (lf 103915996995733)) (node (lf 680007) (lf 720654015100207116) (lf 680007) (lf 680007)) (lf 140204578824383)) (node (node (lf 46730922074131) (lf 954849988058529820) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911211163) (lf 9150593979034708475980) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 8707709957593427836942) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 85837127663780156267462668) (lf 1144001175226794014) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 1044951121959649300) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 127554087092280) (lf 15906676901) (lf 15906676901)) (lf 3178857)) (node (node (lf 90068884532267569981440010) (lf 1144037459110920232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306960629957) (lf 1044951124644003900) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958097) (lf 7231970447087142141994) (lf 1958097) (lf 1958097)) (lf 1335340))) (node (node (node (lf 2885787659) (lf 1008889885857480728) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 139650191573046) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 1071944681640542220) (lf 2023623) (lf 2023623)) (lf 3227907)) (node (node (lf 954862087250813074) (lf 139646432821276) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738221977629) (lf 139653010145376) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 801722101290909716) (lf 1827023) (lf 1827023)) (lf 3195197)) (node (node (lf 123705863954585) (lf 918821190502973470) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 130856850292846) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1062963872007028816) (lf 16577781927) (lf 16577781927)) (lf 3187075)) (node (node (lf 34637770743847) (lf 14227767340) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644899552838074382) (lf 6936606350433440595976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641320629) (lf 1044938474622779448) (lf 136905641320629) (lf 136905641320629)) (lf 918841538581725238))))))
set_option maxRecDepth 524288 in
private def p22778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f41df819d058e313c14783568d2f063c18281a30a4a149c73643bf833a063c0c5818d186e30e418281a30a4a149c0dc821f03c50c16005800d037614bc0f242cd833a063c16282c9186e078c0f085270dad0b2616482cd060906764a88c53031e06840ce819e860b30e412e8c44858f0c141634357987217ac0ed830d8bee1b84184c77f0ee10c160608c18858f151c04b8951187e063c163827b04fa30e412e8c4511de157c0d1800b036d0b1e6018547181a254462982c718ba111c2a68c3f01de0974622835711de055418487010d021dd42fd86330bc2315a077cc0d18ba111c2a6803906c230fc61c80d10bd6076c37086790d421c443b880ef01da0dd42fb809305820afc4cc42c78a8e303461f818f0ac6068c0d0800d008a09941358c03187231140aa80d1058e09f41ab82170dc219e437e830503fa07c462c8c37040f16bc0f24097831e0c3462e8563012e0efa0edc0d1042d025e617809703b630dc2a38c0d0d2e300c0aa8207061a31742b186e5831e1b5e00681a28d371a0c3724207831e313c10381e50b5e31640fe88ec840f08241038e668d2f0c3462e867d8ac607fe0c7867c83b730fc04b8c4f06ae30bc1868c5d0ac606242a38c0d031e07fc16481db180619f602281a283b7055403f81f1060a076c161c6d70df9025e1868c5d185e06242a38c0d187e0b0c62c867d188a1bcc61b81f30ed2009c022804d1806314c1f4815500fe15241eb89ed0d36025c61c869701a209fc16586790dc2085a3b4c30d18ba158c37fc18f03451bce1868c5d058619f46228563185e063c0d18c59031e0034022804d03ca300c62983e90b6a0f5c0fe87dd18b519f662c8563031e09ac0d3800d008a01346018c5307d20f5c4f681f5186e0b640f042c3861a31742b1818f05860efe622826b03410b0e1df82ef185e151c6068c3f031e17842ed8c571cc2316c0e48635058630dc2d781e5011202146048c0302aa082c47b42c3861a31742b18c2f0312151c6068c3f031e07c46018045034e099461c80d104fe0b2c10b82c30dc21dfc37943bf85de30bc73085db18b60efc61b820313cd0efe2ed8c5b031e16bc0f280891812082c4f3430d985e151c61f818f1cde30e41df827b0502313c33e8c45061a315c2ac8951034601142f088ee8cfb063c12e8e64861b30fc3198541039215ac186858a8bd30d940268565070916fe222844718a6147e1b2804d0aca0e1a186cc3f0c6615047378c390a8e30340c787610cfa1bfc3b487730bf617d422284470a3e17a46298365009a15941c481a7079a097418685bf18b10c36622827b07c6300c0aa8e6106120c3416281f1046230dc00e85af03cd0efe1df8c2e8d4b128422b43bf987e2544629854d1ce2315c319856b039227a461f81c903120efc02b89f718111a1e34386a49ce3151c60689511cde30e40c7855903460684022825d180631140aa8e7091df300c606815511de314a36bc77f0dad39c66228c0318a61784477cc5907d20f5c0fe88ee9cdf06242a38c0d187e03442f5827f04361b8433c877112a2314c2a68447133718c42fb4547831e01242a38c590abe068a2a3c049187e063c4cd8c031cd608cc134826304de311461c8c5d031a17ac2a381a30a4a149c2ac8c570c6617d43b886790d9e1b840028c2f1cde086416282cb186e02140f34e6f84f606e2002c18d039209fc00249e98d9e19e43af858a933701240c7819f13d230dc0248269188a07f44a8899a800b0efc002821a933702442de818f18a60fa41eb81a3187e063c29285270ab2315c4cd81c9185e39b60dd801503c927a603f81f51cd627a41348c449cd701241f7c18f033d0fa61f784c507d139a61e383ea963705541ae892893d308cc2d1818b04c609bc61f8c3918ba0b2c2a385eb03ba1b5c36c86790d021bf43b886e3060e17d415482188d3700d41b0826304ca303462e8155088e025c1ba869b0e2b1dec38a43158bda08ba0cec049181a01146018027001a0d840c785270a7a157c2b1819d18b231741eb844706ea1c4438a86790d021b5c34d81e5186e062c2d1807f03ea077404b82c502aa0c546224951831e01342b281a28fbb27a43ee8203041630dc6048951011207824a8c5b50b7227a44fb895093f7017c0dd49f7816e30624a8cc5b16363024202820d13ee313c2e580a113f60d1c4a84e679812316c04485b503c9399616b82290456003c29481a69cc713b424e850e9c2f1e1c35c474188ce1af43be87409c130af415482bf10ed228615682c1114137f670b8e0906b237f270bc35b06ba385a730cc4506ba30fa0d8c0550ad606c2285c4fd0a16198c26b8400886b13f425284350a1d397e00d800b0ac20e1a72ec4fd094e1442724c4ff1c91396e16e82310a6607a272cc5b703c9395e17686538ca6194429d4e55829600921dfc56b03650ee61df846d077116ce2d985b109b9394e25681389ca312b409d45918f061cda2c7c5910a2e163a727c4e908960564726c7390efa1ad2725c6b30f061d3a724c391080d391e3278666884f13f421384ef0a1939162da81e89c8704b4720c6b90f0e1a9a71fc4af027504f60a282f905a504ce09e8471026538f61d28371082e0b9e38987810e5d0b9617384db05c938ee08c814902f538e627d813f1c6938de0a681749c6b0c94043c10f02cd020e041808709b9) (q (ReplayFast.packedGroup 6 0x18f432085ff18713c3e05280a900493c360898e369e173a4c0934ec581f23b12784c4fb0216059a753c4e901ca3a52721c18f1d4d1df624c80691c851c8e3be8722889710ec0728e951c9a112a783c0690576281a74ccef906bd1c3e27b8e988d6f1c3c35b4a0789d203940938e911d291ae635c87870e0a0d7a500ca0714013a660508e989dbb0a9476e46e38ef61b8a62bc4e90916315a782c61f0c813ac627e81811d613c0e28085d70cc6199c313834a9d3b140c1c8841f1d391dae28183490ed53c0628185d7015a198c23f8eac8137026c0124eff8876112a77ec4fd0872143277dc0e518b93be635987069d333a641af4ef789d2315a77ac4af0c793bce0c782729de303ac62b4eef8c3618f2776c0eb02b5068e13981a304e93bae35e86ef05151a16004874b0d093b5e1a28ed69dd3042c095408789f60cfc04347758a021dd20d1c04903451c9e27d833b010d081e3c38726825f064c1034127825e1174093433d867a3b4a75dc4fd02fe3aea773c6391d3e30e2772c6eb0e093b8e25e84b302b53b8635587089dbf117422d828a88a310f422847dd887a1f7276ec32306bd281e3388a069db711c4241863c9db318742c986389daf087c6064eb3891e3aca76acdcd07aa324a078c1130a0605f40b9813b026e029407887829da706ac1454e49883a392236fc76f0dbd3b46072815a9d9f3a440954ecd8a06047c0a6817a9d97051417c80e302b53b260798024852703ac27485f318ad0a46148848305253b1e27480e502163172762c1171d87128c09b4e658a063992760c4fd1d7539de26484c11ced3afe03c8e508f0701dc03980248ddb0a1c16986ed0def1e0c37b4ebd88760db422446eb8f0e1baa75dc4a90a211cfe3c3873f08cd3ae631086250a753ade27e8433094a143275ac23d1a351c36387870c8f131e24395c76f0e553ace072812a9d6310e42894eaf842a04f271bc503068e38da756c425080d3aae30f863c9d5313bc216850c9d4f15640d046c38e1e1b0a752cd571ae2094468e46ef8efa1bba3a8c7510d571df43554ea38c3a186429d4e799cf21ae2750c64d0c9614ea00ec01d01393a7e220864b0bdd1a9621e86a49d3b02b42014455887a13c422a4e9b887a1152228c37708a13a6638586c102d11d5e21e84508eab1d5c3aa4e9781b208a274ac14505ea056a749c15b1d231acc3544c03827e042c60181669d1f39040954e8d8216398261cc59718713a2e2ff86030a753a260728c578876315a743c501094e145430d8511098e177c3314e85842a37ca741c21f05d13a062e78e7f8ba614ea73ec4af026d39ee15082869cf31e1c3a64e77823e05d261bc4af186d39d60a580a502e51cde159873698bb123c21d8c5c9ce71d543ab870a8e6f10ec247810b01d204ac35386a90f0e1e0c35c873702ce12d42264e718c3e39be2558e6d8b3619023c2c7870f09399e30f811f043e0a52732c343023e38da3bac3450ee9398e1c883bc9cc313ec18f814702cd1c8639b87830e411ce63be873898bb11340958c5b8e6e1e0c3544c598e6e1e0c35d4c57889a30fe39c877d0d6a056a61cc61b0a02164c29d864d0b9e198a61bc117026d16ce21e86010b6614ea360c7570d811ace3c186b2985f1ae43c38704981b045c3138294981304fc71c8c0382b627de35c87870d6127b60898e3693d313f473149e78c36266630288ef894218f2476c4950a0d066601d81988fbb13c41bb84528eef0afc24d812c8d9f01bc367877f0d1d15fe2c0857f09091dd6327876b8c4e19923b4c5410c5e162a0dec1910b0206f23b1c04301391ab63ab86ac8ebb158422786108e3312ac31e41af850215bc0d747118c6a162a380c08b09b91bf625781388de716bc0f14209832a0822370c5610c111b5e2bc89fa8a1711b4237850a841303641338314835f061c0e08209035d1abe04481e486eb0d841eb83748d471d2c38c46a187260ef21cac39500490dce1b0844706e51a6624f84848c87012c2278102837b018c0de463b8c7611bc321468d8ef61d8a0a7c151029e0092345c7810d3119de33b80088d07053c1744219831209fc10c467b8cf60022340c7730f021d821c4c36507c60e2233cc3610a9a111c1ba41a7831e012413481a687bf18cc2c743db87be0f6c26e45bf8efe1b822d6c12d0b4f1a34357454789ae0faa29ec6870ef10efe1b2838886af018c242430d8e2e0c263b58776859303442f5818d0e221c5c33c86830dc21a8c3bb82c904350b3615785f6859317dc15780ec833f063c022819e83d306dc0dc80150a5e07a2163c77f0d9d0676291868b0eb903be2d585ad09b9025e04b82330339025e2a38c0d187e063c04b895118a606741df8697186e0b1c62782c90346002c0dd81b70af209ec1478c571872150c06880ef059631141358c5d088e18cc2f5830d043503be04b8697186e0b1c627818f0592068c00581bb0afa316c2d381b7051e30e40228c0300fe09ec1df819d12a2314c2a38c0d01de076c13586e3188a1a040f886d903b90b1e04b83bf033a0b3416342c98a8e30342b18c5d012e25442ac83b90b7e30fc62b86330a7a149434b8c37077e0674629803906c2063c0dc81bb00a2017c604808106ae0b24627828f187203442f580090bee0c2433b435784f6151c606856318ba025c4a88559077216fc61f8c570c66) (ReplayFast.packedGroup 6 0x78a7f0c1ef19e53f7e14f81ab1a5d3f660868fd1892a3f420b0c01100263ae20afc4eb0126057a0abc157096a058279cc3fb096312c4283453980920134229452d8a5a004429c80fb0c123a6a144c189031a0a220acc1590d751f763ab8e9b009603ea24fc49f0fb93c3e24f83bc9cab010c023845288cf172c1c683c11e7219620bbcfd902ed05e6395846682ef3c3c7ec817902ee047472a4fdd9d7219a27edc47109020eea055c3990156100a7ecc149023205d27c2cf8506e1036e0a480da9faf16347eac06f1fa71a4c3b24fd181c61394767cecf1d953cde08e8f369d1f0394247813f1d1d3f3e086810b11b51c8e391862f07553eee2778fba9df713a40868efa9f9b04fc7844fcb8d821bc21fec0a107fa05b2747c10f1d1e3caa7e4c0491f8f158c0d24fc582163a3c7844fc380960efa461c489091e122c4614fc1815a05ca1aac5030a020d52095c10d02553efe1b68efe9f7b10842894fbb885a144a7cfc0e31f3d041673c8f9081ff041400780fe9f7301a40a28f0a9f6f12ac2cd83b49e47186c3328f230cd10de61bc85c307c93ed661c863a9f6717c47d8c4a71d553ebe38186b09f5b059c62c844c9f571c6c0044fa98b6a07927d3c5e30a190ff67a383fc9f4b13142864fa38bda18327d0c0e91f3f0a840954f9d810a07927cdc6eb0d4d3e6620c84049f2f178431d4f9580820efa7c9c0a102c93e4627085069f1f175c2004f8d86da386a7c5c5731d413e2633286691dde1904326864b0ae6155429d4f879d42198a7a6c1471e993e1638d86cc9f0715741c24f8189523aa2361c6630cca171c18c86c307f93dfe09f80869efb04fc0b3472d87361212361c72d0d8605a238fc71f07553dee2b083809ef3193c3354f7788fe0ef27bac0cb08093dce1c884009ee339d44504f6f827e056a7b6c3c10e053dae30c85ee9ed313641f54f678ac20e1a7b2c38d1e053d8e1c3855d07d53d8673c85069ebf186c3314f5d88da120409c4f5b8aca0efa3a9c72b0ea53d66089813a9eaf11342c88f558e9e141a7a9c331028e3caa288c49d0a213d4625284330a29056635981589e9f0d240ba4f4d86723c22796cf2d08993d2e1a38f498c9e19927a3c72b0d7d31760748c5c8c47316c09342238c46088c2f74f458a763d0e1e485d108013d060a6817a875b0eb4390c72108910f1e1e383e69e7f0f1426e4f3d894e143279dc46d0a193ce63c483f69e6f0464012461187861002305c6110a52182a79ac4a70a293cce1e083f881b7046406d4f318e7e1cd2797c4eb01ca3acc1b68e888e871a143a14f2d98b604a278ec4ed093a143278bc04d0aca0692781c3c107ed3c062728f289d5b3ab43ab4ef188fe1902756c04b07093a2662d8efe9cb713bc2864e4f8aae0e02288c4ed0a2123b615588ec9c7b00f4020845298070dfc3ab45b38bfa16ca450c4a31e2d1e1e1b08e3c8f0312bc788477f9e023c0a3bdc4e91de11dce27d8c028edf13a474442c984760b223b6c43b1c9d0cf630b833c8e6f13ec39b4767832a396a3adc2591e391d6627f8eac833315440cc46f383221bca0f4c19303d11d2e0c986f286eb15241ba4749857a22820edc18d03b506c60e581b0860b064c182416989f605a210dc18d043508760c6821c842f063410b41b5831206d20eec18b03b9077e0c581de86e30d841b843f989ee0fe2226c43b0899112621d844882db13ec0b6416589f605920b5c4fb02d5196627c865887ff13dc1ff43fd89ee0ff21fbc4f707ed0fee27b83fa8337061c0cd467f8ef619fa33dc7810cf51c963c087728e271e0438946c78f021b1a38ec76f0e491c0e3c3871c8deb1e1c37a438f8e060e3a3a3c7030ed91d1638187668e671c0c399471b8e061c6a34ec74b0d391a4e3a586928a471dfc29146778efe19da291c7590a451d0e3ad8522897f1d2425f471d8e8e12fa233c74308cd1a263a28466871f1c741c740098d12002233fc67f001106ce0c481b29e57043c0b3c4fb02cd3ca624a850789ea141a228c49f09e21142793c11302e938d627d8e349e4b12bc7824e97832a3a5a4f6c50313d919e601c86788d5f064c35749fb832227ea18ac195062939660c98e589c8f14047234e45832639120d2c18f03490e061b28380870f0d941c345ef888217ba06dc44301b506860c781a0837f06440df41e183260782289c4fd0a25144627e85108a1f13f4287450d89fa14320ddc191037506e60c881b8836f06440db4453887a114a22bc43d08ad0f2e1b483ca87070d941c1438586ca0e12201c4ff0805145627e851487370d9c1cd41e38326078a0f3c19303cd07960c981e4880b13fc202440189fe1002203c4ff080d102627f84088cd7140433546638a02198a333c5010ccd309e04b8c26845f06541174231832a08c2116c195045908a60ca8228845706541154e3f822e38fa0bcc50302f105ce281817282eb140c0ba41778a0605da332c5010cc919a628086689d9b0d0c7664e9f8c423a7a36bc1910dad109e25284269c77140c71d4f238c9a192c2e98c391d1618ea0bdc50302f5107e1c8841f077923b6086849509ea04b43a888ec9e43166c31c4e77869239da2bac5750b393c7e2768eb69e3b094c12d8d989e3718f43208f198bfa30e278bc137027603cc3c14e758a0639d278ac61b0c813aa627e8ea89e27045c09c4f118c36))) (q (ReplayFast.packedGroup 6 0xe26023855d07110cde55f8ab90cda2aea106c4cf099a0834260831905d60cda260c4c1041a27245a880b716e513064af820d099613044e9820514391306265895f041a176c26086f3143b27245d446f3840228740f98b970de62e2250ec5db173a1bcc5c749d3976e2f940f881eb03e62d145c88b1517ed132e10689d305b21334265847b08d6287431e86410b2615542ff85e10b761fae3f587ed0a75287628084fd1445274e23d846b0bba1904546495f85b227ca4acc5790ab21bfc00581ba8de713fc280857d037617640058a1088f316d4357420d92be1bcc23c8d9101620b645b98b7f169208344ac44798de60b644f9895f099e133450e82e9044e2c942d781e5003e176c2f0847913a52ce65648b378b962ad223cc5af032611e423d86970abe160c29d4b298d2e160a592c2d913e611ec235888704ca2de250ec2d913e60cdc0f18b3917b216bc0fe8be88de7030416c89f312be2c9450e8697110e1bcc2d78e8303ca00540db4b2589fe140428180b7137625244e1899f01420d045a84a1d85b227cc4af84cf099a03040628a1d16160ba41318bc6961707840f1800d1421287644385e11615257e592900b0d2e0b644af89c1143a2e42443c887166e2ca40fc8b42934b26944f24b258a02140c1a8902b20410b6616c8b2520452d3e042812e963b2dc45be81f916cd2c260ca819305d913062608ba503de2f8a260c1eb03f22eca16cc2d901820b6480b8b6d04d62d9c26081cd017e2c2258cc5bb0a7506c60c481b0961b2c645c481c3172d2c2e5868b811716072c5854b0d969e2c340e28b1c969f070c0e88b98969b087c1a94b338a5e0792592c0c105b12c560228fee9423149c37f4a01810a07820ffc55903fd11f602e80cc85b32c5480982d914222c545a48b7308f6140423e850320360d4c10f82970dae280258acb7705b202dc5a6835d169d284616c8b6b016e0d6c5a649d3964a2d9c0fb8b70934315e40dc499d8bd608724a7ca030ce22822260c501203219c44f242d985b2130427f84fd0a06253c338894b13a602844d044c1962a11ec2358b77018a032c5e384c104de2de2260c99d206a2ccc26784cd08f611ac508863d0c0a1554133901b05da064c8108579098217847e18bcb179a221c4fc503586ba2c640e68b8896ef031423d84fd08fa140c2358a1116ee18f2803c1471e11130626584c107d60f9c2e083651d152f462ac8b84978f13f423e850308d6401a5c2c03f0dfd221e44381fb03ee2f8a4ced035133a2e125e2cbc50d952c5627e847d0a0611ac0629007162a11ec235826d16f12f16349806a96ef09b48034b15962a2f641ae8bc6962b0d641ad8bc4933b2c540e88bd0910f2e240fe8b8e85b32c945b6835d06b62dc45b982d914022db41ae8b7108fa11ac80b826d026e13fc2f285dd133a2ddc5bf82bb07ea221a80bc47b08d62de631e8a1094032de423d850109fa11ac5b686410c6a2802809cb2520460b645b98b6b86b62db216cc47b08d6406c16c8b6b142207b45b3826b0c79403e1558e8e97e7260c1b6897c979b2ccc1e98bcc97ab405c4c44a538672294a514c05d037d288e5118a290cda2892508c50109fa28448078b010ce22bea508c50109fa2b2c561866d158d257e27f8501144e2b2c2e58ab6866f1404281895f14220cdc4ac4b218afa06e2546c50109fa28e4519866d146d28765ea81cf039a2fcc8178b20942f017c0db4a119422257e809895e94231404281895912e60d0454649598a02140c5148a171d0628444ac832712a92846196833f1421257e280850312be2874196895692bf1404281831f0642257a741c4cf099a3a0a81ad03503a607345c55035963a073c585503380ba06ea818c05d036d40be02e89d58af206ea4d2c9e10cda27724a7c4ff0a02140c4a789d501422692816c05300d540ae280850305ba0d42814c4911545409e3028abca04b0cb4193832112c9408e5b8835d16d9408626784cd08f6140423e850305d20a5c1a9501f8ce2277280ec33f066625ca50bc5010a06285c4ac83391451406e280850306a1406627e89dca02f0cc45464337866a0cdc4c450158afa06ea809c5010a060cac194831d12f5404602a81b2a01f140427e866f201b19cc57f50038ad216324e4c5010a060d4c8018350938f27244e3840f1389402e27f85010b6a15f42ec500981123912803c1390309400e26784cd20054016320863d0b263a2a7c8c4891f21400e10f82eca0030f444e24fff8b1a1d1436a4ffd8afa27ea7fdc4af0c810a16125824f1b590a0e142846505053fe62d786ae9fef01bc38d869499ff3fdc67f82551b253fde11f823d19f13fd61c6841107f139e62ea839708010dfe27883c30832170c1bf83e487670ecc2ab8041070d116622c84630a0e39e40b34135894601dc07b8134843317ac10c4ff38082155c1d983849fcf011404e4d918b6a3e72650c27901b208c264ccca11b2232640f78c889b2307d47f34ca1996a36a40f68de4992332440f881f71b21324665081eb19213fc60fa8e249bd3002c00b80fc99373fc464d8de903e232e264dc1f303fa326a7f8ce191bba07d4656415382a613720b0c55f02c21bfa7f7c55f0dfd3d5e2448f56820b12240824fed85f21dea7f5c56303413fa663781eb18d53f9e0fd8d8e9fcb1aa435981569eab1acc7aa4fe38b6a) (q (ReplayFast.packedGroup 6 0x127c215804f076e03cc1ca8099078d14f606884470bd603b429e85f8a10313ac57040898112079a7aac49309ca3d541c74435830210d283fc347029a3d24723848308f205ea83ec03f0ab2069283dc08903c141e6221843d02053816029802900dd37c60c08f508b6f16dc0f34d9f9b3e365c6fc82491be1367e6cf8dad046e38126cfc235047a367a83bce0104fe37d2108c1ab042141d600a81baa0e715fc39650718c2e0a2a7b6c5b703c53b4e0718772976713dc2718f6c8f1310f4220860e897b184c1568ed288cb02b45d98181098a13242018463890205ca0b6c4bd09721d040b643ff82d605a42318465097612f41ff87890cb141be3278662a0db0e9c1b84cf99a0a342412b8cf89fdb05147f6506b88723cd2078c0f102921e0a2dcc5b903c941a60728fc48b6315542d8506781ca1dca832c147063e05a25fbc10709022fda5e3c1170c3e2f1a831c29d06bd300e55e867115f125ee30084a118051c864bd8720976706045d94449891211225d4c48b175114b6010852c88cf103423343ad89160eb2797c48f1e5d3cb62478f2c8f0f00bc3c35061878a16ea82fc2650bdb17b43074ef188da3bc2509c3250652284a82ec64f1ebd416e2cb863ea0b30ecc02083870ac218fa82bc0a107f54156554867115b5414e15982a114d141465638fbd8ce22c027ccc443088208b2291c5230be90cf6155833c88ab128422a48ed80d223b279cc5970c7539e6085816a8b2b16642ca853a97d30ca450d44198bae1062395c19517d11c4e53a85f3147d1126270844888330f0c7cc437f887a13fc1e184191cf20dfa25ac47f00c912c6389876087f31afc70b872b0e9a12c41fc43fb8cc619942e383191e7205a425a84bb0a0e1d4c1fd437f86fe3ef279cc6bf1c2e1cac3a68f389f1f0f0c20c8f8ea09f10947c74397872e1d62826c2fb13e5412e072844ca093020c04e46218c421992823c55d077d41160f78d3c85a3012c16850438be61cda29cc3250a7124461b6891081ef01a43bb404f895a03dc027429b832a064414d497b865a25ea820c13f01c63f1281fce171cc140f60ca819305c940ee1808e3c9da7043c19d8ed2a07315742ad87569dd7043c19d872703563baa81bc04301f940d67488ee8a0570d2c33250259df20572811c02d03353e7e49f892f06da24ca7b1ca8f1f3e2a42781cf6307cd148e29187709c7b13ac049815c942301140428a1103c9283e21883e88a730ca4507437d86da3c0c7b2404f86fa38f472a8539009d408628585d7084213142638401203b11fc3314f65881a3d9280dc3770771406615f8fc4a02f037477b501386520c9450a500b85fe247a370c4530dc23a6a803c4390a293cce2078f329fb70af415a89a8868b175c1a24a53867e294a781cf031fb53fd61b68fdb891a139c2244fc9857a0aa44d643458c4e0d147bc4fc38aba0e027dfc4211e390f2e2dc83ca9f7b194c26e4fb79c360f5c6584fad88ea198a1cac36707293e7e1b68a949afb35d47278d7c8a17175c2108fbd0a1614327c6c6270cc53e26196832514f13dbe13c855b17012d361768b4d05d53c0e395873a88bf0f04103870308be3c0a7adc5d71c812866194831f14313d5e034812c9e9f381412a8d9e99ff33fc6cc8def048634127a3c52b0a6e1822314c5310a6e18a45e64f01809a3d6a650cca104e53a7e06c822e9d071dd454b4cf3836e06e4030857e983b30746b046078a4e14cc3034c1d99e6049460e4e6385220a6408d822e9c97189c3344e41884a101234cc4ff07221a6270ac335200d0e4e1c985829b6f135c3314bf782ca027c2044be9831e09c217bc2f714bb075c16a497b864a0c7c52e4721a04a1c844bd441b894a106c7314be59e8e0fe23bbc31f0216401c720877697b3290c2f98abc979b0d9c21f84849797149c297859c978f06540c8829692e311d4220822f052d1c8618f897087571c841d54bb78f961f34012491986420c6c48c4bb38846143c2368471080613640b94ba989ce3efa4b8c31b064225c25d2c10d1f3d2e76193901c843308ec10c4b9989c23d5a142c25305090e3e2728f6e86c70d8c1c74b778a022dda168c56105a12e5e0428fe6972300fc1f74b8f894e3bba5c5c11f1e9d06660c3819886eb00d41ba476f893a1dba5c4c26f1f9118961138e9e8c4318943108ea11d02199a34cc43d0d310fde208838d07ed2e0613c82710bda181a5bfc14d02e51e0e0be8113027639d43c14b7d87823fd25bcc8210ce621325bbc43f06ce12bc30d848496e72dcc5bb824d04ae36725bbce011c5a09446d44b739c2a36dc1248e2c96e31274276875696db186c7fd48358916125c41a4b51886e2d425b5cfdb1ca12c960cb8c9903f2324216fc2df09b9288e2748a22905b189c5924827905a103c2098826905b20b4208882496a30d941b38079095a0eda428c42516a1207640e86730ce2214240ec81d0cda208a5b3c40d1f192d461b483671f1d2d261b283671f6d2d162508452968712bc21f83670c3e2c9608b848495730be40a2815a951b3c047258eca8f6303a407187b0820b04140b34a2381d604fc7d64a1d85fe03ac2748c0893a73a6475349c9906220ac1b6883a92bf02140f3476f89da114a168c44f070d0b3e16884bd059d1bce247876e8b6315cc2d8853a8997129c30d8f888983270c4a4833f1355) (ReplayFast.packedGroup 6 0xee4227c1d320010dce1e6800501ae07d463580b1198202fc607802f00a6086c38d869500de074c68d42cd83960b32186c0bf181d0b3602a8fd50a9216320d8c56b074e15247ff81b0859316f406b90d32192011400281f307de07fc33e8d6b059233b46ab8d71046618cc1668039807215241b9830d0d4614743b28588859307cc33e8d71008a1bfc29281ff1ad60fbc11982631aae353416482cd874e02fc60a42c98bd618cc0f9827d182a0b242c781c9206634c2164c5eb0c6615243b087250be909f6319854903a617d4340858e800b34ec2278d410a9209f41ce80d71a2e16f429f8d49000a0b241f781a1009200fc2ac8ce718222dac6a2825303a6049443a40058b7a035c68b827d073a113c6a085490a7e35248648d3d008a07fc12686ff07de35142928633059a339c1318d390bd617d43b88779058e16fc35180051a5a17ec1b88001005e1b74608827b145117ee2de844f1a8243241e890da859b07fc6a28039059914fe7f5856305921bfc02290c886e700e41b942c9859209a401c8ce6889f035c4a88d16859309a41358ce71a920b241b9427d84fa304406b8d170b7a25446a08549005e113c6a285591c8607fc37f90c918de012413583d719ce35241648678889f09f460880d71a2e25446a083a71a76074c4e6437580aa15ac0e581b2859309ac6a4844705910b364a88d410a92011433e83ef1a9208cc22383730e2e0c2486585fa8593097469c82c91a7509f606b8d1717a2351429f85bd17222e142b185651a92350405f90c918de0974134837481af07bc0fd8c6f01ae02fc60840d783de07ec637854b0b7a065c01680d7208a435c0e680c31a860e9405880c31986350c0298ff71b2d035e2de81ef21be361406b8fe1024a34ea088c0d11339035e2de8d4703de07ec63790df1b0a011c01680670a96065c227819b0d8a1b2418490d701ae3524136811081af16fc09182cd04be34e42f5899b088a03f406780d701aa1b7410e909b04f609f4162834b1a7d266e2f5899a859b048c07f80fb088a033c06c8d390bd60b3436e4d8583de07ec637802d00ce152c2de90d919ce4374227c233022236141288d3a8223011c22782d1020603fc0888e50a1b307bc0fd8c6f0a96438411990d8a1c300b486ed0dd0335437e0e68d3aa1bb1b2c349806b00a602c466150d9832e436286dc0c31a85436686b8125049e073406e8067026621d2822d0451a41435e68d81ef1a75435638d869500e143268648c7518de07cc63e50d39a2e349c0f98d1c9b0b35240f78d84a08b35e40f78d409fc33f846734d479a8e07e48224d479a8e07ac6b645f7888a17da1bacce71a7234ec223803505920dd2868d0d11a2e07dc69e50d183e207b468e50cf9e9e3c52866cd4503e235aa865c6331a7543268648d4703e235b2864c1fd03ea34f2863d0c71ac618d46c150c78c6218bc6af50c58abe1712258c4b10b1d430e1358fc6a183060473250bf9dc20d7a52ec2f314b942d685a8ba8a17b2e2c26d876a9d1f0c941538e8ea17713a4072831f05ea1dca85cc4d31ebd3b9e30d8ee6a16f0c041af4eff81ca3bfa85ac735040e3d92859c61b1e9142c6274904a88ab181422a50af8c363d2a7d7c4f909d210ec0a28ea70c923eba856ce171ef942ae089817d16fd42a625780f0a14f060c681506d83ae34f24b2c5570c71255e23f83b685d712ac1de4291832a0644148421b8a8641b2003c14d0c9e0d1c1754003800e000c13f821b0a3a06ca4aad08f0bcd17b62098f908a73187c2578f250c7a15542f6442b85760394034842a8a670c647a48538846314cc11845398a72255c4b2831d12a9255e18d832312ad429638d869500d920b6280882c8a730c7c29c4bd997b22b1a811c54f2045428e2eb8f5e9ccf0d0c73350a18c3e266284fc43b1d4e1adc344509d8eea3db47f1866288cf3d9424884e308cd426e06080b102e5288e247810b027e03ac7698fc5049a288a7a7c5dd211d052e0a5817299f307340e38d868eb733e43ad8f4e9b27095c6c950998482367a122c245047609446ca42459b3209146f7503f88ba40fc3584eed89d23bb2786c17d1e19302617f84e518110b6e16d822ea12f30dc71f803d020537160d58dc4a12b184c77543fd871a0ff23a9c14505f62972233c7530a0d05b627d838d014205b423350939e7e14ea848c0630375188e191835f185e188a847cc390c963d7a846c6eb05053b3e07182b31d9d3cae14e86b91e55422e23b84690271154e2a9863a861f193c187504d85ea4132844c61b0cd1421e3398671140a3d7c5044b19887e110426884d3163137e66fc8ced1ae2094c6ab4df99bf233ac1268cf49bf3092c12c8d629b5b155c1c34d9787a20e941b84d0389521452186c44706e60c342fb4c9987ea1052638cb791085096e51b8a330ce6289a121cc670a7a31c211ecc990486096c12b823d1a05326664c8d971b5a091c6ca4d97847e09646cb4c9999ee33ec1208cfc84b7090c68082451a21090e12d8255048637e2648c2f513e1321664c8c9103fa07cc64246dd8bd6086a34ec0a30d3a1b72842c5450335420e0e0819a97cb0cb43b9412b854e04aa311c0a1021e05aa2fcc1831d81119602583e688b305240b9442b8c462ea21e3c42308c90e56050832902d211645f24377822a05f40548172809f01e425684f106ee)))) (q (q (ReplayFast.packedGroup 6 0x254e281811f1799253e26984cd090923c62728a8c8b4316848288afc8b43403456540a38b42028a134c04904d20fba44dc2512045225e2b1905e9113012437f487b81f23b0a0d1cef3034506260c4856f0339148e8588eff0a9a148a1f2c4d907c921d608682151cf51f8607c84568e5303e422a401d8086007407e41118e520442371c439214d04463718a0502221f7e0c0906a8dc728144a989f30fbe2224371811103b223c43b289fe8fbf0f7c0884779856603a477446ed894e3adc219859b1cde13b431d847f0dd91d9627480e5065a2f941ae837e8e5304444f98439214e222478e89eb057e23c44ff876112a63ac40c08df109de1ca23b0c32906fd1d7e1a48e4a8e53044428889f913e60afc39489ff06da27d23a3c73f0e6a3fd2394cd5b1ef60e042ab90c68e4b108c85347239b82335c1008dd88e3713a4768471786fe0d7412946e38dc62822376c3b505d615847ca46e788fe18647a246e38222129c3f087df219d1b6e1ab90728db3129c30d8e6c8757122c1b6840d071a0eaa364c2a71df51b0609f86f282cf04fc1c789f702cd1a7e30c8ef48d3b131c2dd41118222253c4f946878c3a164c320426b84d63faa340ce9102510cf6086833c8bf70a847ec430f9a963ad46ab411193e6044418787df0fc23d3c31d430f93e604443ef87e11e9e280c2fd89f302220c3c18c861b1ff62224343868113e11a1e2f8861b0fbe1f848378f4b0ba6173c4a98e8b0e6e27ba340c9f30c363fec444864108da17c473789f50fbe1f8424486810bfe180c740908709ae413c4fe841117320394478468193de3fb4478430f8c3627cc3ef87e11e46199485989eb13de192c18789f1063a30e41788ffb1bf60acc44445fb93e627fc3ef87e10222186c2508f1a8bef139409f8f610e4d173615385888b7b1c8c3944589821a14fe7538e911d65086e017821a8a7b0abc1bf445388a6148630280fa8a3b1284320450b99f230aa23ec61b21123e2c332444f8c36423c7fd441d86be30bc71c43fd8a022c8485c8cf287bf060c835437f827e123c8344373892a2e92186c4f106fd0c2637886ad1d650b363608f52859310747b9427d8d7205a212fc4e501c6051417c8f0a84bb10b478e425389d2419a121c31b1d09085e748812a83bf04fc7e241d988723c720d8c35f1ce63e420c5ce991dd904465018673140903b622d86ec81af18042fe8e80819f142c2eb84c71ebd02063a8812a80db138c2834039827e0ff2015c0e31811001602983a700de3f4c2c740018b7a035c06790d3062e035c00281f5019e31ac01c8d21008e435c2de90d30186348c05f80b1181e33040d380530b4601b4695818b010234a40768233000200ac671825f133a3462040c081040a0fd434e81de81db044407685dd00de349434a86330e8a163a0c5c0810b461ba434d87450db6077c1028d29022203b42ee83df1a4903b61d480ec8223074c076c5dd1a4901b604080530466062c130826d1a32338c06881250056044436c81df040a08046948d1503621b9c349868700d601b407681d3073a11146d68d248363085c13d8b2082231b8c33f85210439033e01c800503ea033c4a88c770222030c6ba411183ea31dc12181f518ee07fc6bb8045218635ec6ad8cef04a6067c12e8d51022202fc60b411183a618cc1d4858f0ebe16fc08881a7858a0c4a067c039000a07cc4a88d66814715bc1fa80a30b9a1d1c34f403983b200e406b81a721ae34940678ce3024a09f468a86d7198206c4029802f0a920e948528d9684fb338c092802f0a9201540e385e51a460e9486a8d968363179469140cf81ae069c86b800503b20b2418b825f04da34ac11981f518d602c46608053019e34642f58043005e15240618d23074a365c38b871b06121a54036806f02460b042fb80fc819f00bc2a483610316033c05880c31982348c04080531f56365a0d3c1d900720b2400281f5034e31ec0d8824384d2067a0d8c0452186360c6af802f00ce0dac6788133024a094c22382431aa6097486381b08487152429e41a783b200bc1648549000a07d42ac81a703fe31cc6338e43024a08cc135825d048632020ecc039000a07d40ec827d17f607fc60d427d97a202fc63d41d981ae00140fa830d18d506c644d86a5112d00e601c83a3074e00140fa81b117f6032463c41b1817e030c60c4039859200141b981f503b200e413e83ef172206840058bfb0a4a06ec63681cb036109f6119826904d6319c640844f18e500e62c2854906d60d840c5819f0cfa08cc134825d017e02c4061813308fa0ee401c8081182635746758d4b005e014c13e41d986d616f41668a0f008a067c33e86ff046609a412e852503b216142a4836b06c2062c05f80b101860ee4099847d040214740dd80510072304c6ae8ceb1a9600bc13ecd9701a23eaa01cc03919ea307c09281d310f500e63198039181633a42f5827c8a3b34bc672844f1a6d11f66648cbf198a113e3198038859b07d428e844f18da15ac1008c5f016a2fec01782cc889f113c62f820518fe15f42ef847d0375113e2c2836b016a02ec5fd83b918f2113c639451d808a1bfc292819f04d216141b580bf0162030c09983b9013a00540dd851d07a227144608a9f0576304c0e58d2e8a3b34d41008cc686e716141b5800503ea035c6358373017e030c86b8c0f1a46) (q (ReplayFast.packedGroup 6 0x110c098c13101f91c4636687450e2120264038b8d03e62e0a403c1f903d62ec2402c43d088640da20acb5b024a2c5a1b8c1c3005a093c0928bc521050b9e1b882e708291c561e8871490070f5c5f547ff8ab61e223fec3d517d9168631585a10fd219b456147f989163af23fac7e9158d198623f866108011fbe26284008fdb2b6c3378ad68fd316843d1c6710cde2bea3adcca90fd232aa142c75b0f460a1467d82511a211fae554836d15791f8e3378944848b1f8c1228d9e8fd30f4465347e3a13228223d1c75b050a09241268cfc83330f5c0cc42e18c3e186c1a942df85c20b7a051c05701451c563d183a50e2a1cc464c40a3841601f405147d7996e36ac0fd8e2a8f9b0e047bd89648f8313a45114199807606623dcc02920590eae27383aa8f63123c77f47a78c4e42723d1c5491b2d1e3e1808c9086af110c1ab4777839a226a3b7c48f21610f2e2729080811b02341e545b9811a16e23b2c4f112f51d86428801a8e8f27ec29786ae88bf13dc22f435788ee25c21aac32d14a506fe1aa81bf00c20d5a307c61d0af23fea29bc51d0c1d14d627289fe8a6717c480b4531913e0394484452b824a01c20ccc5511f0a0662290c05d20291236023838907c63c3c7c140ed9226229c51d80ff01c60bfc682408185f208541988147021e0a8476981df096603b200dc01b0c562de4040445781420ca40b44081803602043db813f0a6a14dc298852b08ae210c41087a1057e123441c87610fd512363d0849b06ca14d429b85310a561dbc06e901906521faa22bc6e3108505be246843b09ee0e343a340818fda05bc040884282df006c3e6845702de11c4803446789063d2a0b7c48302de20847a48b9888af1f3422b81811c6d115e4108b99003504a6309810d0e7d04161b28013004603ec7a384568103006c3158b7880370204094801b104100e624784e90d7616444f8904a8037213400d803909fa2d0c502843913ea3c743db87a110521f6c21588388073213400d8081020a20cc23387f913fa28143ff87fd081a1484402861b0a6641bc4e685c70fc6041c01c87a68a430f7c3b2878e89c704fc0b44467803621343db83df0a421e847478838810321343ef801b8036210a00fc4ef0302397200dc84d10660d9400980230fae1f0428187e9081e200c3f6880713f242bc00d8e65133a399c7668b4309421fd407d80b90f4627243d88d128037138c20790af13f220ac2488531003620140df801f02fa141c3d180810f71007e85784e3081e27e441584910fde14d400f84670a0e1d341038b7d040a082c0f28d2c81031ddc04048078fda42bc41148038caa1f1a3f4c10510121fa485788308fd319c440947c580f2394a3e0c105109a1f5c40189f9104e041441985c7100e1fa43e284670f811fa64fc883b104a124441388330a6a14c43f486550bb11fa6418861b0c9e1fa241dc9f9104e20cc2e3846713f220a2403c809100e20be2488f65101b081c57e4803901a41743e347d78fae21323f6c10510191f5e082880d0f8e1f5c40185050c36193c7af8185095e266a3ebc01f1006006c057883308621f5c3e68cc701421fb2401d0af0f8d1f3e072812a8f8f208433888548eef038c4f587f4895b042c09f8f92886b13947684105820a20bc41086730f6e10d45a887a1095a20e478f8842895b0afc29f810d100510d6256867306ca0d9c3db84350a02189c21b8843094a3adc5e68953076e13b408380670f420afc29f87770f8d10d621a866f108910d621b836506ce12941db87a100ce0afc3378a070eee20ec3e784ed086912b621f8367095a20b45cc483582fa044c75f4105820a2132417c821020a2dc441487b708723c7485388350f4220e485d882f16d61f3241acf1d106a429c3d08f1d107213ac5dbc36d08952e66337885496ef0c7452e4b71820a31c25b5c4ef1d612d2621c818113d12c963b78b8916e11fa682b87e893d70d9406e80e513d620ea1fcc38d08220fe257ec74d00d92a3620885f6945304445928c8488f711ec31e4a099b3e28246c982449413367c126824493ff3d847be41298026008c00f801b176d04164108129020a0f7c3d049f593fa20ba082c10510852666152835e820b26643e6899913ea0c7c0a386710fae04144ff8854820b04140838b7710a927fe5bb810706ce10fc257882d0c360c7c1628365205620e42638b450f6e037417a816693eb04a43d049998ce2215409487a10fab044c5bb412993fe1f7c42189ff02521edc08386710faa3a9c359874f1f221f5e419841108162d2441447d58a06215430d8bcd094220e2094c7b7025227fc3ef8843092a19c427288551d9e20e430d89990fe504a64ff87df091e27d44ce84ab0f6e3a9c07284e90a7e1ad4359844b05761aac3a781290fae1f541d28f90940b10cc5a4445386ca004c01184a109e2114c3ab4a038c363bf4263899b1ebd27fe09187cd13fe14843db90bb107127fe7468e170e9a0c7c085883310861254036882f0f6e0bd485d84e502ce20e476980dd08aa1fca036c40f00d91d9609189ff0a421edc3b2883893ff19c442149fd894e3aa24fcc437169127d640187b7054e14fa4f8c5f1171d14861b2801300461dbc2908b7093df128430f8bcc93d7128430284568fc3181425187e0939b13f42538bcc938b351c869499d8c3e254a4cdc5dd0c81) (ReplayFast.packedGroup 6 0x42fc1b94243943617ec4474171842a05c46fb422f845e05f4455422f845e060453b422f8566193c52d84e51d323b2a044c64f0c9608ac0cd8311045e0224327819b048622ac1598dfb063a2852044c64f0c9608ac121864d09b6044c0bd8a1501120c741668ddc845f193c52d829d03360c446fd8323143503b6327819b0622136c5c580ed14b60a746ab40ed8c9e192c26d8b8b045602e40cd83110c9a03b46a68215045e05cc50a80891a7a0b360eb8110845f041c08988ab05663f42076c0b9028a193c32584db171608ac0cd8311098e353410a8a771cba29ec15a8a7b1d82144445580ed0e261bca0d7c20b0406334c0448dd48173193c0cd83110c96247c05c822b122e0c6c10a8df30cbe37dc0d788e111fa35340b8c31b042a37cc0b88cd3040a418c16781db8dea1c120d7c64f123e085418d819b0c8a051c1698169859a1bea05cc7b50f6e193c0cd8311098e23f4117894305a205a42538e5d0a1a06bc32f844f10d60acc05c842303b624e20d7c7b50f6e132a0b4c64f123e23840a3831d033619140d7809f02d21aec37b82d304260bc432f8d65181a0612178c64f123e0c744708147033606bc04f87b50f6e113c43582b304f906be470864f0336247c18e87b50f6e06bc32f844f10d60acc35c8e14835f193c48f831d09b6135c0d78f5b12710b461a484db023e09460bd80b7171508be327891f11fa0c74263867312823ac447085f910d60764821893e83b7193c48f831d09b606bc1a488e1014233520d7ccd90142238408f817a835307446c3419b85e2402a0ccc4af1d55064610a8dee80d701ac4018bee81a303445f8418796c22fe42238bec81a32fe43198bd2818f064c220843f0b5e157c29d406b87a61ff201bc4d31f59000e01b8b0f00062e0c26a84d308ee11a40358b8916ae09ac33e8feb17462cb4132815505da2e8409c812510ae217c179886080d700dc5dc806b00062e0c0248bb9161e11cc23a846912a21bfc5d58ba10ab22ebc31f83bb0c66074c020406b974200dc5ab847708d204e401b8b0f024a000c5c1818f087a25445d5844710fa071c0e98b93175e15642bc806a806f2e840018b8309aa134c23a8469006e2e245dc8b9117a209a41318baf0c7e2e8c1768633153204441798ac6806f2d5c5d08003170600fc21e847508d22e145e889510ac62ebc5d58bb90c7e111c31989d7039200dc5c9408f8a8a07142b5858c80d717842ee8b1880bb17942864037887e110c0c8805d004a135426880bf016a023a019c5a10fe9009e26184691f4d000e5d08003176a009c5d185db100e0442001c0330b8e000c5c984d308ea11a43318037206615e45d78641039e18d44f14037804e2e8c1ae85c709a611d43318b0f039a270a019c0271746000c5c9835d006600dc2bc9033161e07344cf85cb137500de23a8469175e190431a8b37144900ce2e384d108e61b44204402796d203040138b2d006600dc58781cd00d62ebc84286cb0d26204c5d78b0f100a10f42218e050f720e9c0918bab009603f2035c037161e07345968033062e009c0018b93087a15e436b8b4b00a601f403587b9024604945ab8de9037501ae0c3868f0d221b1c0cd90230a322ee433b826104da2e7c0688b56806f000c5c9805d006e073c4ea8bae806f000c5c98521165a0644268843d09862da40988b57006e2ebc2bc83b30bc22c645d583ed176215541eb806b139d00de0018b930a422ed401980270a8a00da035c447177101061d389ca806f42142b48710804f08cc1278251046e2d5c5dc8b9f004e2ebc0e7803b165a110c32180c7175600dc587403b808641e201bc7ff1762009c5d783a703f60662013c5550f11000e0d48037000608cc124823710460d5c5d182d7173d000e0e0843d004e1b2c34980030aa2152c2a7854517562ec45dc8baf07120ecc5968b0f00660154037806b073a04941688b5680071b440018b2d007602f45b4403b804e01045d5803b1696015c0018b2d0d961a4c58781c106e2162c0354003838200dc01386c5058e16fc3658041175600ec0d78187000607dc1ae89f2818f10f4221803d04ce040a001cba316d20d84351813116ae000c11780c71771000e0d4847508ee0a5c5cf827f000603440ed8685058a015c5a58171069508be220844305ae098411740c78cf20f4c0638bac826310f4221803d026106be0138041175600ec365869303822c3c02a806f16d22c3c1d280cb175901c6268843d098614aa020c6cb0d2601c459680410d9a1d140e0843d035e209458783b307622ebc7b3856b0ed22ee2412c033038210f4221805506e201ac5ab812301f901060e0804100962c3c409cb57024a1ee4402cb4b0da302dc5b441af80e22cb401981c1035e01040258b0f16ae01541b841af8d9a1d14365869309a210f426181af175e15ac2c6839d0a573c0c1c141af887a0ecc6d68b0f073a015403740718d9a1d143658693038210f402381af175e0ecc6d68b0f073a00b402a80710a56162e091880516ad06be21e80470ad616342c5839d0c663d9c5dc4027835e009a01bc037035f152c2a28bb10bc22eba01bc1af0da21b1c23a847703520a644118027a106009c0168037161e2d5c4098b68904708cc11b8f99173d06be0d7882316d106be2b58baf174e06bc2ee8bb490472e9c14081c1202203145874813887a))) (q (ReplayFast.packedGroup 6 0x82412a41a5834a08fe11f82411a9a095c124824d1a322e246aa4241846e08ec11a82391ae234745c48cec847f355c6a5830f047e09046758b891ac5095e6a58d4d049633a212ac2551aae34741278cec84ab095c68d825519d5095e124824b19c508be752822f04ae093468d422f9ac6092469541a5834a37e418a800f02e906960248e9f0a520692100c61b002619920dfc2270bdd06be36d8296835340941af415183ca16e40f1815109b9064647282bd1229020e041876282ff12ac30d8f2082f70bfc0758eed1c9a2ea20bac2651f8d05c60b888791c1222020b8c17113560abc4df4171854e38244d741698bba177c1de416783da07c45c34165953e2b343388ad0827b12841c341058942121207dc64b0c9a0bc2044c6b108ba42b2040c1a91855008e15c80e90be63422009c013011224a2009c3650112193c54582f90622020401181130026192c326864509a614043af822b14d208546fb80fb0632197409e8a27035e1be46dd86ef037e0a0c25782a3158d03ee1b280890c9e2a2c00980230ebe29a410a864b04560be41889089158e0a8c6f74023804602240408ac3098e17e2011c089130e04fc27284f50102004c1b280890c96193c26b8645098e2a2c40f882105f203ec18c844f158e124c1498abd004603741c78f5502ce1ac420584611c2e1c0c27183f3013e101455b40fb811219141b2864f151603ec53480131c95020600983650112193c082816501021394545898705f217ec76982cf14d102060b28365020a004c0448ac3130e131c0408171158d02063278a8b01c60204534849b05720b3c0ef4165820a004c1b280890c9e0c4454582f90ebe193c545864b045629a48298190820b022445f40fb866205a475740d58bba2db200bc5d715cd004e009865f0112136c45f8017130e05f4793401786ca02243278a8b05f2004c45f80d515860c4432f864b002e08bc327864b0cbe2a2c17c8017028a131c563849305262af40bf802281ab004c32d865f06ca0224325864f098e0c4454588bf05f23aec4c38017045e08040118abd01d605d200bca8b045629a410a83311be5004e044864f1516059400980891585004e044829100263c742118ab68027131c148849d0246004c32582cd020a40e4292817b0cb6171c1b280890c8a14041f882b70eba0dc4557849d09ae134c263842707da395407d801701aa1cb21b8c14509d6117c3588eca856f149426984c70fba1d5c00b80d506f61cb2082c4c70a5a041432d864b0c123a843ee857b01aa253a009c2910246131c5c7860100260224325881f1d010a4632783650cbe048c07f82f901c6022440f8821099605d20bdc40b06ca0be40b280e30246022432784c715863cf478e80ff02eb182c1888bd91a21059632f83650112192c32784db09ae191426384e502ea175c00d8165020e1184085817b0f96263c4bc8e811d96051447886b11766102c208898d06f2262a0b2c0890bae2adc1b284e501120dc476586b11c2e3f4415c88f10cb610440b28e15145a39bc51b416581120d940ba865506e23f4415c84e51d9619d43c5868d056e23c4208858f0bae006c32f85fb0522192c358814505f213d4326864f0c8a05941f9870306222aa42ca8bdc82cb197c26d816502f6261a0bac09f02ea059608384e506e23b2c0a285fb0d62385c0b28a69023e261a148c29110010dc63278a8a82eb193c54584e51d961ac470b865f09b6289c70a8987016e05d21b2c089148508a623f86688113193c1888089120e0dc4525822906ca197c3278a4112c60c7c0a287f10fe619143398a4f089e22745068f090d761bdc52e811086cb02243278a410622241c1b88a4b0452258c18f82f51aca06143398a4f045e12bc51f89a907fa371450642298ce6293c30d864f14820bd43f887f30c9630e4114865f069228fc1b28d5702fa2274086853f0a3a29221b2c7f10fe60d92114c64f1482283418e87f30fe2051417a84db098e14046b2908902fa174c44e80b702f638ec238811f04523b9c2f885b30de629221b8c4c71d6202243278a41120e0bd44b1831f12c6241c371889d03b2094c5244365854e113c44e41bf8afe06fa1abc5631d410bc673f8fdc85a314045e38b43089d06a60d48dca859f0c6472542cd893a1b82121c57b073508be327864b0c4e080408b84d30a0212bc73181390afe40ca100c1171d3e0a520bfce9f1819008e25186e08027008c009836501f62d120b8c4a71df902e6194831d12f1022604480b90c9e066c188864502e225e44ae894d028a0c741588dfb0cbe380c18e8d5706be02dc382820119a905c6327864509a6140409f817f063e05c44d182b11bf619741a5835f0e0a1c1c70b86f50d663a34730813d1dda223c0838213145e0a5c251857f212220b20b8c17f0c9608bc15882b302e21f6c3ec88830c3612bc3208ef50b62113a117c31f0c8a37ec13e835f0cbe1c1470182018dea081416a417f8c9e135c50d89b506520ac413e8d571bf6027c050865f1eea2a4a076c201040a373a044c4db01da022408f8349016e05ea0b8c2b11fb62782044c0ed0172193c0cd83110c96191411580890632197c117824302e2286c5198eaf02fe1be444786ab0dde2e9422d887482e305c40c08a968487193c0cd80b901da022418c865f045e0a74325822b062205f412181711166) (q (ReplayFast.packedGroup 6 0xd240c2865d10e6111407f80e50a3104ae0ca812a836305140bd412b844642bc32e812b0cba0c440d8889d053a22aa0d8c44501fe3414075889c82570394857861b1cde230c0098f5f0bae171c27481b10be2113477b87350e7a12ec0a282070b4e04ac52b8a5907ee29520d8c61b1cde18ec85780131ebe175c00d844501fe0c4423e81b1047a0fcc3e84223888a03fc0c2822310de21b4075829d19d5088e0728ceb05660a9c4b04195888a1a140ca87750ec2088c2f882f105ea18244da82bb1d8d0bc622281950ec2088c2ff86030be2186c73788c3027e1b04178879f111e23147888e8108da3d7c26b904f11920fe605083f908ad0bc63b084450eea22342bd88b0832b06542f882f10f1e1b043b0816306961e7c791427784ee22a2178c5f1088a41742e785d30ec23a2c17882ef0d821e7a0cac1630c361114312902b0ec2192c0ca4625888a18943b08195832a3ed2342c4450d0a1a4c3518761044617c433b86c48447065431d85930b2e30e475082228d8b21cc379814512f11a8e342834b0f961d8479146938d0a14fc3c786928a7f186c08f834905361d7c24e85d7003506c63b0861b02fe230c31a853f11661e7c44788c508fa0c7431c81b108da104420988c91f1e231a349c61b1cde230c34287610d26180c2ff86350a7e22cc3cf888f1156220c4628e811e220c741528f5f08da06c426b8411209e2322349c61b1cde1a14222863b032a11f62cb88c3211e11f42eb83190c6a14fc4558883119223141528411036114fe29f89b114b63c1c537453f81ca0a9c095810d0d5614fc3848a1b1dba26d231ac635119d09de152887e832b06540088021031e03f413b468d82563b8476e4685a0ba175c00d861b1e96174c2e786830c761f2c74546838bba41722c7c58f10e5022609f8eed01121dea168c61b0cd20b441a546799d423d7a33bc2f512f119d6009876a8cbf0a9414e89a68cbb0bfc22d417389aa05ca32dc13f09d2056c81f8ef68c9b03241f4464585ea2a5a265c4a70c36047c1a4899d0536132a321ca93151e42d45484635952e173453b462187520dca304c2f5116517ce17f89628b630bfc525458f92f217344b7451d85fe22720bccaf51196147455e81790b6228bc2c78775057e264453a813f0c263bac4ec458f945e17cc2c79021057e16844c8870f15cd17ce18e832912e917be0c0846682f305e457a45d58a522bba0bcc8cb157a14742d89021093610e40c08eb11f7637c480384c71cee2b7423786630b8e2b9c53a8ad309ee0434309838d081a3d945ba81788b670acc82045b18cde2be228ec52915e10cde19b85b10cde147457945b195de19c457b45a185ea2a520abcef902ad1656180811082db0d040b6458f827e05144ba45698c2e3baa2a5c8cb0a9629d2156c2ad1dd503ee07d8620889f3db47af41db83b62972197c503178e2d0c854402b80560cbc2278c02805700ac197856914ea300c2948839157a0c6c41b89d9145e1e041528edd0356292438282152119162e26384d707cd15464a882790ac22e02227c5290a022f1c5a18f250bba113a197c32f005614a451785051806154441c85690af70b14189857b05e206141a48f228af70b1418981110af31e9c836456985ea2af22a8c8cb058a141407f801314921dac17c80e3030a14661888cec865f00ac56e852914ea300c46585fb149228bc41c82c5062604448268431065e146437b8707157a153e15390b68a33075c162854f0c8a20dc7af85d30b9e3f8c00b8e8b0a3237822a7c32f0ea5152e2fd8a48805700ac49f453582fa399227ac0131ebd00ae54a802b0a52300c8578990853f15642b1863e805700ac294829f180612bc82e85d70ba6173c777801b106e3a2a14fc4f5053d14b617f8a48853f0c5c2578c0321660ff45248319027e14b414f8f2b14e90a7e5318a21137a0a7c0d58dbc8a5b0bfc55e44098812006a015c02b1529147629686710a3914b655d866d157d00ae01584f589ea1dd457c452b82160ca47be409b8132026a015c505005606146018a95215e14a2003d07f000d00ae0158c0308ce2a5228ecabf0ce62bda015c02b11962a5428e852995ea19cc55e451d9072300c82e90b30632173c2e98991106e24fc00b82091d161466208851182fe2b4a015c8cb157a264453a893f0056292227ac65518051276791820088cf119c71b449382fa0e221e4c3c90809118e2538f1088c311842318da703fa323a231c1f903f632ca230ccbd1b6a07dc713445f811a0b7a22ec80b0f6a0bd440f445b887e290a1cbc5d5072d08f60ca818f047910fe48382f5148100f6021803d0199109e4e08423a03e27921f8c2a505620fc2200c67114a10fce15283f1857622421dec3d50eb50ec63388673109d0e260568425080a1d6426c846286f70e9c1b943798016005404e437380aa15ac7eb4005805e0012187c369061d0dc61b383690802006a112c2250d050d961b3836900361094198c40108f216e4201431589ce1fe2187c3670572006a178c011004203f439542cf8ede31647e642cd882614d215cc42508050ade0568e408547078483d808b811605ca14cc61f1db60a62149c4af0be23aaa148cd811af20e8c6bf425784fe353a120c88f142a2574517900f11f908fe160837e845f355c60a81d31ad5082608584950a69069611f81a5045e) (ReplayFast.packedGroup 6 0x1bb41678f7b1e720e02167c32d11562314463888306da0a947034289865a13a4072867121763a3c5f282cf14b63ecc322422382f6002401c88d521762a720bdc03900ee265c06789fd0dda088a067c6711325002603b8039097e19c401c8077097e13a4004861f019e129c4fe86ed1dfa1a1c320863d098a16142f88223027e0cb416787a1118a1e7c46387f902f60eac39a889d1192385c745842109c61744120c09f0809088e439898b129a10ac4c640cf93260cb4467837f05762772004c03900ee12fc1628445044627f43768009027e0cb406788ab1106185c1528eeb0481033e747837f057626c2004c0cf10e600244c640cf819e21ba111c2890466088a25fc99708af235408ac0e50229088e111828907e3287453b428994ee056c46740eb8cbe26b41588a3c81a707ec63a40778fbe034c01c828907e203ac338844514a22a7442988551472052418e807714fd03ae2748aff152e292c19080eb00b20ac44ee43f187e219c40698843107e42a21f8c0d3095e00e4429885501e10dbe572867115c10a26069828921550d8e53c89df035628d21a1caff08222bb2144c17d095e02d47ac40098b9a002417f815a81a71f7c069428795221734538415b89f2123c21d86c9021a10641538617064e0fc435386a90d561cfc1b0854d0dd61e142c89071051212fc143414388ae29fa0a0c9fd0dd9016617a8e991571002624780e509f213a421d86c9021a10641538617064e0fcc1f886a70d52169c34483610a9a0dbc37587850d660a1c838828902b63b8c2f580590ae2050c0a0865900121d0c2e4836281a700e406983430ce200e406983430c8a132c4678a970c3e039424781451dee17c438c8ad51e0e27721a1c343153a235457f8a7f0c3e39bc82a8f0713c90d0e13d8343099719c431a4343953a173446a40d38072034c26585c30afe111407f80e50b1219c41a18a4b14660acc1958d068b8729fc2d2cecd016e3992265c0d30072132c19386710b62233c20c82a7217d132e22280ff11aa132c1538a5105fe0c5c68240d39cce00e42c48039046616943388a3301a6233a2d2c8d508321aac3848a390646153e2a7811081a7210441e80d28b1329fc3388a768aff19c44674551854e0a944424531815a42aa0d6c2ff06561064355870920c5034e195861708320a9c364810d0b9a1a9c35486ab07e21bac3c285910a9a41c414381ad01a506be14980888293044c28184af02fa1e0c0d781491f81147610e8296897f15c406941158e2e0d6409f84e902b61ad4355848f0ee60d6c7744073822a01cc09d421d890a15fc84840d38bd6123c27c84e90876148c2fa86470ee219642df85a5043a034c25f44cb81d614c2197c94d054a25ba0d7c113095e187c1978c37212e20d422180d9035d124e61f8ba888fb185c27c8f7f021e1d0222bcae511aa0fcc56d4419891e1f3a1f9c10d054e3cba1e0c873057625321cac21f0c3e045c0c5c2970dfa024630790328073162401c4077828a0a7417f818a807301dc00980390a3a0e544ca8a4f04b61dd409f82ff1dda1dfc3588e1701210e5603b8674848704440eb847c80ef0fcc31281170c4e01dc254850103063afc2fc87250276130c2638073090a090c33140b38782103c1ca407787e6189476b8039092601dc54c814504b6265457d8ae301661ac43598e170e9e419422b85ed013e2bac56b85d71c9102ce01c83f30c4a3b5c54c81452076044203bc03909260fcc3128ed7099604fc54c825b00ee1ac470b906508ae027c20c8aea80ef00e457d8489027e0fcc3128ed70af6045c274815b00ee03743e28ad707f22bac7c7841901663d72048c45715d501de274844502ba056c04880dd026601dc1898551141e170c37f8f6e8c4b14742c4c6e307e515ee17a8a988a3b00e453d80390926044418089951c72385c382825b0a333b744f044cb80722652249c3f31e1a044418083f3022600e454c8313146e075c0be847d854634f2226ca7b064628da1fdc18121790fce01c88d107e600e41fd8775132a42ec54c43fb807226547478a7a87e700e412883f311a109463138349023e199426d825087e70b4401c8a7b054e0fca1fbc2a714f50fce53d858915310fc62748eb318b61ec2178c6e503c90b4623380b7032908f61a38e46832b3d2c1a384831e8103562f28f3c8073035401c408b9c8a402404540d5832a004c06a8f5e832b186c7fd819502c608f42ee82d0847b186c3418ffa840f14045e38b430f01065609587610f961e02095c4af0d0e186c73787d50f020064095839b0bae124a095c1130c363fec257894f0bba3d7a01cc12b0072004c7af84a70bba3c52067c94712d210ac4b54039894e186c0ca8efd098e199418c80cf00723f320cac195019f033c00d89fd094e1bb45c78f151e2217c42c2879d0f360eac3cc4195840e132c0ca4207840e033c00d84a7171e3c442f8845d0ede1bcc39e81450e1a1f4c3f28edd0fed081e30d8f4b032b033c00d89fd094e1bb478887bf0f7610ac3e1412b832a04ac1038775088a03fc100831902c6061438b851d00263d7c2eb861b1cde230c11e80eb0a3108f644c888b112a224c050841107f5081e22280ff04020c640b181850e2e004c7af85d70c3639bc461820701d6287467583f110ed081e44c888b11222254546889282570654100812b0eea))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c10484131cde2b4a0adc1570eea022a0abc15715e200ac6018839069605720abcaf109ca300c015905d002f26445178017027e02ca084c5e50c75041e302872901f21f8437e8ff30c7503ce329909281b710a408440898c3a3a8c3298f3e803f1f7c00f800902ae041c06d86550a0602242bf811302fa39d4079812b0b1103ce0be865d0622195413d8327069a3592044c107011215fa06dc67101b616c404488ce81b7036c29a88ce81b70534250843d0caa140c467811302fa14c44f6813506ee33cc73a801b0b1220fc4ee8a33004a06ac07980db05ae34c20abc009003e055c0ad86710c89056e338815b152e292c0a2864906420acc519835f0e0a1bd417b811083430acc15d89a682b7041c850815a82af007c3388009003e06842d885a5020e19544218589054e0c9c0a68a4b01c606b45708157022106b6519883f064e185c32a830d15d2172c0d68edd084506b638287070f0a1acc77186588343007c2ca8e6702b719542c48a3313ba0cf47728edc82af024c0ab90b6820f1954045cc0315e1007e3ef808b003e00241e5815b03420a2457f87c710a62b9454e81b111aa12540d6840111e217ec767840f082616240838aed20aa187c34c41ad91aa128485086050b1215444f281ad147106c6089817d1ee10686250843d0a0606c457f840105fe088c0be853519e6279451c81a10b11088e57f8ae5094210f428188d5092a088c30f811f1d9a121404f80ad07162bb44068f3284472bfc46a84950362100407182ff0b1228e434689e48363128473385890c0a022446a855115fe2b944f28a390b2a06b624a810d1dba1a34384870b01ba1aac3aa8e9b025a01b4262806915da3a7482a415b98062bca095cbc716862282045c61b003e3d2c29f87610256279c00983111ebe056c0d6811302fa04d404585db02220fbc4e241ad89423bbc30081ac82b71d842508eef0c02056a095c0090a7e186c7a583cb15ba1684095801306223d7c2e38af1152a005c2a5840f105e05f456984371ad104ae004853f0c363d2c53a85a10256232c54a814506360a9c0d481af812604420aec837211203ec2e380170c0620bc288405981c60162044c11302fa03e473e4077854e0aec4d6401f80120f3400f808900ee10c400f815d051206c418881af08022a7411188d5022605f41218a3884470acc12f80670212415403489e483630a2422a86050e52428406e845111aa16241538aff09ca415454e8fb913c90576250843d003e140c0ae81af080228e417f85a50b1206c40be8cf313ca06860d581a0836328e42c482ff11aa038c24a868d084d06be00f8afe83430c5c698415d829a399c30287290b12114422988d515fe139482a885313ca0c341a188ec811342bc29f876101121d944f38013062219747af81a102ba06b60098f5f09423bbc2fe8e810fe2202c3cf85fb1001068600f89e70eca1d840ad415d822605f40d0808b1a3a04442ed8d4682b7004c7af84a11dde17f441f8e808113007c1e680888213166c80d40d585fe2942044c02b15e101de0158af2801301dc3718008807313a42494009807200240ad8994807301dc0048df103023eec04484390dc61454243803902122a6457181b115ad00e6004803909d22a6c4698ae5176e2b62044c07703023eec6f8816300124304371815d0112234451b81ad01a90576004803911a62b9456c83f314f904260048a9911a2211c425810882b7045446841098b9a3ebc1908649028a0bd475386b10dea0b542d486f305a617ac35a87390f0a13a4247844b0a9a13e42fa85230ee218542df86590dba15b4084909e81130024468808914f503564ca90c114f5033e09f814512ed02f62e883c8811317340ad407780721fa4004c00907be022403b8009017a033c338832d0b6203540d78a4a81ab0fc4525407980f210dc17540bd80120f7c0ae80090112090411186710c3e04fc16c8b43022e2f1c27c84af088a191454b864903323c9473790050be2161456a865b01ba30dc37e8067017a416406a829315c109060ae80890072088c2c48e391c2e19c4382864513ba3b74519422380ee033c044415d80120f7c004808900ee033c0ae85950ce2187c0cc85f1027e0e5473780dd18ae2b520aec08900ee16540678671065a29dc71c8e170e0a26644ee4089801201dc01c808907be088a044c00907be022206ac4e908760db43fc83ad0e6a1cf438186b7079e0572044c03900ee0024044828905b212bc274844501aa090430f8bc7022e2d0c57f81991e4a39bc8028a9d15b617c42c2865b01ba30dc09c8067017a41641498ae506da104c1d642938b82283a144c2f51539090604487210b1238e470b87051332279206ac03900ee265a044c4af088a022430f811701aa090427e8f25033214e42cb82970f120872120c0d5044702244cb813f15fe294424482ff05261dea06ac089022e187c25782d9043e0a5c1118f25043a130c06a42238112265c09f8aff0b2a12240cc8533072905ee75190048113265c53f83251c72385c38289e50b2a2662004c00909d205ec111832d05121824167861f06fe129c4fe86ed1dfa1a1c320863d098a10e42c285f10112227445987a10f3e23144638e8b0ff20eac39a88c91c2e1744120906486ff00240bd8223051215fa167c077001205ec1118289007211141a784cb13fa) (q (ReplayFast.packedGroup 6 0x240c4813f143228cc4ee82bd04fa027c0508ae91eb6175c6db401382b606b40c4813f002601640048a4b14660ad4194827d01422ba41a2877e835b062402c802114ed069602c8afe831301640c489928343425453b419b803602b41874189824204440ab815b022605f478680590602005c189825b04862a5a0aec37d0b7a3d920adc059002e1fa20abc059001219cc467414391460db4452411589d213ac56e402180120aa40104059801219bc02c40eb83121b5202cc6e301d6016408a815b0e2e03ac08a8457204201640ad813f0012182444788c90142220c15e827c822b01640758009022a050c1fd887312f219dc0ab895c8287045402c80eb0b1e06047dd8df1078e016407581d908723ac480384c708de198c2e3800902860394143864305ea05142e6803914dd050e46488c5118e0df41b6840d0c5e35f208ac05901d6265c46a8a9d0302039475386b50e7237c47dd8adb17522b9202cc6e3001203ac02c813f022a23543ba88ab111e184c1548eeb11050166075800902ba050c02c86310c5a17bc4ae887312de0c8c08684190d4e1bac14581ab1299050e0758997030237c47dd814282bb1dd4860899680b303ac00485ef10e625bc02c8efa82b70c7c5f44157863a0afc4e940eb83b2005c3718178813302640754137833610fa09ac02f0e2904a632881be824f13a43d841218ce6002200bc62b002d03e62eb823d056e135c3bf40cf8c3a1b9a05cc37112a902ce24d812880b30aa415f886e809f085c74a40098012005c57a81d9002e2bec090801700b22a6405c80b302fa044c43d801700b2013c05c80b302fa15ec251807706223a5c6a68a4f042a29ea059c137002e01642bd80cf009e096c53d8e351c2e1c1428c404f802e002429480b9022e013c0be813501661d843138349053605da059c0b9009e05f408b8e75002e20741d888a0809f005c4ca80b90946045c02780f91d8a031409c404f802e016405c843d0946049c416838b0c4e033c272801304b61dfc4248aeb0166028457186c3009e104456b4127802e3ef2090c009002e14a2075c4311cd1016600b80590eea00ca02cc059002e1e8a02cc0b90242005c0938137002e284c09f80eb00b2293c7958a7a826f005c4ca41278946140c089814d02fa3c3473a80770c520ddc09a884f1d9103ae00b80eb017226540198ed714f638e470b8705146e0ca42ca899913c1048600b80090ba903ae00b80eb0caa00ca075c01716023c3405cc0b9002e1fa206bc14503b642da05cc01711a2035c00b812701d61dd409081370172385c382835f0576278209bca991d1a2652093c25101d703ac00b844d132a234453d8fcd1c2e1c142a740eb81ae0b440908017153229ec07589e1062604440d581d71b7a07a46eb4121802e15ea075c3f711a1035e00b825a817b0d9c1b4840880ef044c0be813680b3005c17f8a4e803f380c6eb820519a9005e004801f002e0f7c4fe81d900b2129c77e84c9098e076403b80bd01ae038c4668a3113b60ca429582bb0d71038e2538a0281af0bbc29685a116122be441c86030bfe3a0482e40d5854e188a05ec4a703b23bbc57c407783b2264202cc991065a1bb446589d915a6042c7e682bb0ef90086192841c802f007c00b805900ee035c07580210ce20cb430f80db022e038c5e3813f094216c45258a3303321a1c4ee85fd0a760ac413e809f014202f457440218c3e01dc06d811701c62f1c09f802109420354090840103321a1c73789e514722b6c2fe853b05620ca4248827d07f2027c57680bd884a02f2090c02115fd03ae06b801f002e016401080eb027e0482075c671027e03ac4ee8a770ad228ca090c0d5024210042c483251e5504867c48a791e562932083c5bb20c213147568e9a81c7006c27f89ee81b71284300905a81af007c00b8021132619c400f899680ef008403b80d70ce2035c06a88d5092a100407182b3206a0e3a06bcaff119e0cb42d88fcd0d7a1aac0d08a4b01c63b4c2d981270796126403380db15a901de01081071325016600b90a1002e0164015c6050055016600b801f0042128402c80770ce216244f288d5064a043c71c8551092a1af470b81df0d561d3406e812d08aa019c0348ae520aa01b42cd841f15d901de010810680b3007c0c2801705b20084250843d132604fc7c483530b1233cc02c8d3306c6185c5198eeb13b9016603b827680431d844f3802100b22f1c0cc8f191e4901663ba865d0622080418c84f50bae061409084e500b204fc0d28a0d1352227406b8a4680b321cc4b1897907820162090c3110cba061418c8993027e069444c89a71416291406bc2bb0e1d00864f380210b2a04fc27a82010632175c09080d714e628544d880a1056209f206bc13f01ad04865238a3f141a26a405082a504f9035e18c8f2a80f3166c03c40218042279c100831909ea175c3b085f301ae13943e5896f12ba0cbc4a6898f1dba06ac382870b0dd61d5476f806d0a0e2634208804f1315035e250896d12961f244ad80eb1dba06ac38286eb0506084c06b8ee68043279c27a85d30bae1d8430d8501094210f477785fd0c023a0400c802102421214737839a820f19c44cb402b9db6041a00bc01f0012055c57884e50056300c00b84f482af007c004815715e2056c1038c0282b72bc4015815b02ae187c4c88a951196) (ReplayFast.packedGroup 6 0x149c12f81ba82cb0e9c0b283d719120744002c9a50c560012082c6970186032415b4063840602343a383210f4e044434b902f0bca275400a806300c20784766831d0686221c19787d70562033409a8185064a00cc2cd861f020a397c0cc4343818200cc21382230b3638fc004828b00d222fa18ec08d040640bc088869706ee0ada13bcb850a4a40ca101c31d011a09dc51489591c4e25441ca85210bbe312471283a904050c76046827714520e54290811112a225641b1831d06860e9c101c5df04060fa41dc8ace872b023413b8a29022225642f380cb01ad0dee1af842686ef030460a4367890612d2166c49105990d9633190611d71086e1d384b104350ce66f08ff119610c765ff81f518650ade61081fb17fd082626483e48173071c700409d894212ac28f4097898e151a046c09d012e02e415b8951141e1e9c046820903cd0236585864f06ca254428081930c360c6c7a790b30b6a075c2eb808c84130a1c10480091b9a324c6e383d7155d0ade15b82cf91d200244e042b78172025c0c9809d06ca1e9c08882cf04123d3c16c420984b606ac143800914d102e604e84270172254410440b9884e025c04e8209067216e4180811101720fac278831d02220b3c19c85e7056e0ecc05b837a81730b3c11182410172024c2ee836686d313247b443398bca0324040431d8bba020406280588173179c1018ff306ee3b5405c81c31b520f5464440b998920f545ff4097813a28a40c78951141e025c21389a303ce23a405c80090bbe080c4dc4097813a28a44a88a0f02220d0c0c782090ec20c747a783630a860ce405c85df06d2025a05cc0b9017603b219cc8fd0012289a18eca0f0222096c1438009063a177c1018aae863b03b405b90c88413283c08882230482024c1018c930bca0324104430f95622aac3368aac813b09dc6c881930162030c06080bf061e179c7ce81ff013a423c1bd8426813b16e4500808503ce00cc19c8b0d063a00dc02382df07c2027219ccbcb072a0ce418f439586f626921c0c2d903cd0b5616a825a86ff30cc62481f517fd0df620a8bc286ef0ddc622437b9a6230540e18d1c8457328411543498692142c6de43498692070c67c8d98869330840e08c3a85ff063c17f42d985b20d246ff81c11b4d0dde6d281c31b910d8e7138de303ea32ca06dc36f1c3a0ea46214097812e386c70e8caf1b8e310c17b8362812f0ee406d84270bae0ddc71180971b9232c42a1802906f50dde1b789c686d3031486440db8772036c567836f06d2388a1b7c3a3074a311a1b4c097039637221b3cc89038a32ca1b1c0290c4109de0608276849f08dc6ca823919f508de11b824f1a010d261a482d886bf0d7c6d38c2103a636621afc35f039a073c623435f9bfe074461d43579c52378c1028cdc869307240e28d98868b06e40db852500161bfa06dc2f70412036c6e642d581da062605b81888407080c71282d519690d0e70f8caf03ea377a104c2f70412072c71383d719650ce6237895685ff186c7af863b1de2160c1ab408185fe0202169c2d3038a38a41058cdc865f337c63181fb19950c9665781fb1b450c8e0fd8cac864306dc0dc801516650ade15b82d303f638ac1058cde863f198c8378f6c863b391c7b686668637417422742cf859e373217fc2ff038a072c610430d9866312c1028c068603289c519867114710bfe6d38c470386372a082c43d02090bde70e8c430396371a0c4c1891a610bd601b85011c9619a42378cf285b3372c6c381cf1b79022e1b6808a85af00cc12d87a7041626846e642d587a6387a169cdab0416332a167cc9303f6361a15bccb70416318a15ace25056336940fd8cb084073edc1ea83d1195d03b60768dcf1b72081466740ed856203b41018ce08563379c1058cd0852723a414988fc85371f8c4a142938356245a145d05515a90a2600a800d00f5036e1eb8c92811b158c06d863908d2364450784f30119056e2fe88ee811b023422f815a850f24a44a1867312810a0e4a189450cde24a213bc0d70221097e00a81e4848715cc2ac859c84830dbc55741e783ce270211ec5831f0d088e4948217928219c44a242159e020ebc78e420997fe31241eb8c4283db18ec7af861b0c9614da0f3c1e713c107a65f38bdb088e2d6a0f3c67313b9076e0c986530b6d075e2da82f0837f3f4c80141b18abe2e120d6c48f0ef106a62eb905c834b069448c8921064e242a0d2c91b12560ccc48641a183420c741958920834323d419088fe82c724d4498840d1275056e38081e682af0ce41968a8a824300242758aae81f32fcc4bf40d7800235b2069cca31b3207b46eb40599ada034c68e404f994636640fd8e00804336a411b8df4802f36ac65b81ed1bcd004e1a087c080131654090800900b2004c0918163030a044400b802114ee056c0ab8775062615e451940218042002609080591326016400b800904a200ca004c1a102220c0400486730026126c15f812300b2005c019825b152e29dc0a280d7063a184c08685cd01f212dc25984b9216e05e4574804f03521c1406e80930e7e2b841c6849f15a9068602c801705a200ca06bc31d01ad06266b782031a79055e741803280270484004866f034a004c0ab818900b2191476b85b08313062409f805900123f2451981a113b9004e009815b035a055c3138ed700b2))) (q (ReplayFast.packedGroup 6 0x9f20b6c05d002e0bbc3ba8943127223f449489170552188a02ec05d11c2005c233831280bb0604470401782da00245658317002e0f7c02e816d002e0a0c004832505de07640a088bf0012094c16c8aa314c6042c7bf84990d7a26f435582ab1ead094e00480e505660ae4086825305ae3cbc1558948857300244b382ff14bd0ace0048a6112fe094e19f8252854f270414ec2ab14d102460048aae80bb005c253861f0c7a0984136805d022e3c4c048829680bb005c0b6805d064a187c253863d04c217c432085852142002427e8efd1ce2130c262829d0f261e5c43888bb116e22d4802813f062a0eac39a88b91c2e17445fb851c853b4284253861f05de18f42f88009157a0024360898680bb005c30f84a70c7a098430f811f094e190427e851d0986017201cc03910b60a7442e416d928a05b449441cf855601a419e8f9b025905b6371886b0566005c253828303b2073c1928933122e0a9c0a08f9f125e05b43e683531c0d05b625389170c2e076449f848f11c23f3c77e84c520d611fc0b68939016e0ae20b6c16d11f90ace00b84a70566187c192828312660764435893f11c2241c1968737024217c4790892e8567005c19282831266187c253863d0be24284738886b127e123c49788e111d20c5408582bb00d216b439e42838fbe005a090c49906c500e615382b31201005e09082830012005c0ec8aba802f0a0c0048121064a2ab437188bd05de10e400b82d3154d005e072800900720f1c55a8017216900e601c813f13090b4e247843b02420a0c0048ac909f20c9455682ef1be212944c2813f04a6042c175871b0cae019c358873f02220b4c1b542ff827e00e2090c28300121b8c21c8f1d00c60c940908aaf05de22fc18782ff0fd627cc0728ba90e761c74004809306de12ec09f83d9130e10341e38ab6861f37c4187436f86da0dae07281271c9a057a1b1c4e701d20db4744877886bf24cc192cf81064a21ac1abc009117d0bde17b86c086ab05e449e43259d52129c192834b928600245634325885e3c7475484a7063a3eec0c082ef061e40847dd81811d52129c177842f1e3a0c74187834308de0c9418943459272002455b4343930e0c9e00488e0864b0bbc3ba8f490632094c4948939122e23f415f8622863b05e449f430f850600244c382770c621b02186c8d50cde234210dc72104350bfe3f68aa885d704fc08582ea85ef18c4117429b80120a6a17ac42f07d10bae247871b01ca1a0216cc9830012237a16bc97d0012237216ac09b07d10b4e1b5838b07420edc553428f82461d241558a668437086c5ea8a6a82af055c565428b930e0cfc534415782ae261a10dc3550435008e483802310d509de45f8987045f042c09f84e901ca3a4c759421b973a259a0f6c0e51fca3aca0e7c009065a0c9c46d41bd8166245a076c1451515036e3a48170815f0cb446b406382f2249a00bcb391449001600b80b500c6005c36b80af000a0d7c0f3400580c6005c00280b10bc6176c05786d7037a0dea057c063002e1b5c02f80050abe1bfc1a28ffd13f600342978581016e02ec2e28611015e1d7c1178426803f007c120408b81b60b52030c52504ed007e045828a802f001400b8b15017e2d3c2f085db00c2096c00f8357061a07440f34061800a176c0318017018602fc2f08b4f162a18ac0e782f520ba3d7c26d85ab00c23c1423680ed091a17141e6835f13460d5c10d830c80c306dc1a580612135073e00285db002e02fc2f08b4f162a0c0421381cf003d005e031800505a617842f1811105ae0b640de825b03ce005c12f80bc837b0bd401b85011ebe186c26384d70b5606f414780ed1cde07b44f385c51e06119413841bd837a06e481881b719e61494175800b09423c0c2e242d985a60b5c08880050bc2018c0198301084e005c190812f1e4a0d7c738828885af00142f18063068a254416c8f8d0b160b5a16cc00500c61a5c08885e10602005c21342d78abe0d142e285ab1f1909de29785c4839f0d5c0e8830c803f0b5c6d5401786ae007c0e981cf061a09dc00b82d7999608146c7421b8436388466d82051bbd085e004821682cf059c209840f15410ade15b87b285ab388c62283a71c35018e03182d38bb6001215bc0091031065e08c845880c7065c0028063017a157c15b40bd9ff202f42d781931d7241bc3a542b7800a018c0cb85e106360e0211ec30f15ca19bc3388ade832f018c00281970407157c2d782f0832f00140cb80631ff2109c180808105a6031469841978bc20012031c2d500c600140cb85e10bc60dc417f419780c600140d881970bc225442f183b90516109c17b836f184e0e9c7114189850e002440f4167954a103455941659d7208f2082c00302ce2cd2076c55b0aa502368688c7480c70234004806311d1023604680050bc202d40408189133d023607689a300c700142f082d8800b023410182b1011a080c34b80631b521d1c182832104be337c3d381051c4e179c0648437086231241c281d1000a387a082c08d04060c843d385b90e8e018c7158be117c640bc2f289d5189202ac00a8061068607840668ecd030a04142cd861f095e1b6a082c08d0406018c3a382d719bd018e04682030d2e1d1c088830506421e9c12f82b100c6179c0618437086204141978461070a059419242b18afa41d47d4425f8a4a) (q (ReplayFast.packedGroup 6 0xf9a156c2f3123d0aa62a183a700ed0a9e0858f2c8297052c01242158b6a08fa0b2c21502c90a9610a836483b708540ed42a3842a19e20bdc21502f5026e10a809a853f085424e4291842a3a8a07dc21501f5033e10a80ce851f085479b4283842a3d3a13ec215211d053e10a814e82ef08540bb4279842a1e0213bc2151d1509d610a8eb884e708543294271842a395a11fc2150a75009610a8024839b0d0411f41c783fa36746c581c7185107060fc81cd1882070461841cd839a070c6e1426d853e2222130c26103f230140e68caa84c32ff464181c7190d04ee2348477027505f615a817d03f207f46464253819202fc12983eb09e20eca129c0bf0c99094610a82d4849f0bf4494424983f207f464342379f5228a2116c46b08f508a650f800911f105f66d981f7197501660be8058844b207c00487b4825304a412742218746314210ac82100121eda106ca8515020db454141a7821a3e820cdc19b18c207f4666419b83f207dc632417d82fa07e40fb8c7c82fb31ac0fe8d2682e70004148408da1a23fa40464159827e05647e6411b8886046c110851c825333fc0d3824b046a33da073c60f0371037e07380df0cfd03c60c180d902d9021e30982ac80f308b41224067802e0892003c00700f23c340334079810e002454540678012207c2828033001203c45218505000e12bc089817d00f2109c0338a691fbe0c02078c007095e066c07840878a0a0b140948505002e41340024079822605f473a8503010e2d0c03c40678a06285c0b98cf2800f001c168820c800f00240038a430a0a22fc10a8301159612540048a69174a1a9c3758066842b1694106c0070a0a04a20e7c303000904a60048149000a116c079c2f9151502260048abc80db00245544067867a2702003c01700ce001c10640678a0a00cc10683571cce053428184950a0a00243e38301103e2b2c534810d042a300c30284a11db2109c1538089067a073c12086f120aa1d54356859b00da04b455b8067083d0226302843d09e21d94044812901e50856282800914d204345658427054e0c2419e420d801227cc00b8505000a081e00482fb1515008e83f802280bb103402e4201802e32820d1c017034507b615d828e834f092411b41a1801206820cfc2150bd1056e30c815a8323005c16d418b802e09d20c1c01704f105b600b827282bf005c138415d802e0c5a0a4c0170621051e00b87fe8077005c01d412b802e2e42083c017033d03b600b820c811311d404440dd8a4e041a06ac0171699021e08b812a80f32f1c0a4407783960dca00cc0090031005e008801702b9006e3248f4d028e1aec37b8b76802f005c00d802b959600244a2401b8ce2005c0088033125203744c3813f144e207c41080d50056006c55e8a6908761224043847d0bee1aec1c5840b0b2201e4554838d073e0d1422485f100ed037606e80d51042207c85440d58ce2035451388bf1252125400b8011006622fc534810d13820a9c19e81cf0de22aa4356859b1d66409c31d40d581aa0376336834a81ab044417780ed117e289c4948987027e03741a080d481db399c18940d593ee3c2203bcef50c76165c067401b822e006a01cc8e30012262200dc1990c3e09b4130818a802f006c00b800900721d843da8780807300e400d801700120bbc189905d0eea175c470886b11fa245c06a83448073006c85783128037006c00bc0ed0072004400b8ac11032206c3c0401781da00e400b8207158d005e076816d0c363bd40158e6f04da01dc3b087810ff61ef43f387a90676043c407815f0bee0b3420584111022005c40a4077895e01da0afc489205103b6076862700720bbc0d381830eea39bc8508251123622b44d98973150a057c54041838eea2a220afc06905d503b60088ac3117e05b430d82ef054e29a4494810d13ce2af413b815f1e9603b200bc3130786005a0b6c039158d037609f838f086a38f406e8abd08aa2aba01cc62b007105760ae8ac282bf3acc748843482bb00244a040398072006e004801a80730c4c1688987062600e476b8a69125204fc51387270d7a1bbc25e89c0807324a44c3813f062622fc3ba8a2714d2184c1578eeb1381008e7f182a309060c7a00dc011050d005e2eb80170cc241ba00bc5d704523e3a008c011001227cc18b83130022057401c80110012048c0ec801706aa205c00d4017802e00e401190210022002417780e502da060c09f86c102be17c43588b8f1c2e2ad42568a248307004400487bd003626120b6d0af069500e601c801102bb002407fc6e3117d00e618981230c56008c0088009002e0bbc0ec806301261dd40048a69021a0abc0f6401b802e408400d8462804700440048325155d0046008801705de0c443ba85ef204210e43718f1d0046129c1008f3d1dde0c6426f85f101fe0574470810f00720a8462e892711f6188c49b403990c2219401c885882bb240c46c890511e600e601c862281ff243446d890110ba1cdc48940239286182c07f8023127d01761b6848b071a0572008c01102da1b8c02e416d9d0e005a00cc191054a0aa4473401186be005c19290210036060c21c81d902da0174253861b1e221f3400c80110f561ebc3d687a50f1a01ec1b6840d00d2314a0b6c0170db2017602e801720420bbc0b6891f128624e447e892910d6051c19a80a1057e) (ReplayFast.packedGroup 6 0x2ef2159c43d0192147c5ae8b5f160e0f5c1d38a6c824b10f4064851f16762c8c07481428127422c23a8477052e135426984d109860aa4166830704fe024c1be81fd164604941594093887a032428f885d114a050c0498b3a860f2cc40fe8bc2859b2eec0fe8b2e85532e540fe8b2a8083063c26a84d3008a01040988307020e0bb434b808503a702c40854131808a063c26a84d3088611cc23b803b05da0aa434b80850a4e00945c280b100c9010608881ff087a032428f847508d20bfc00182cd00762e2431f80d103e62f0c5ed8bdf17ce18cc0e9813100822c5a098c03b0261074e0e980bf162d034623a846903fe18fc17f8003178203445f082cb15310b3617f800303fe011421e80c90a3e0c1c845830917da2f4c5b08bc1030e2fc458f90c3074e049416682cb115d0c26088810703e60b32183c67d03162e4217fc045031e1a5c042895f20f6149c5c2810a859b10f4064851f0cfa07a2154c4d509a63e741764089887a032428f808881932544064426f85fe2f840fa8b3484b30214012424d968e07f45fc41c9859a2aba098c13116dd032608880c9049a098c137847308d20c2c1dd81b108d20324126826f04c60c2c23a863f002e0aa4183825903fa07d45ed8be717862f7c00183d70c661a5c4e881c917290966064824d04de098c1858259002e2f8418482ff0d2e000a185c55903450c26064824d17a6098c5e08b9b04fe11d423b829704de11a431f80d117e20b6c4d7430781920934137801704b2098c154847508ee2d1c59a8b2f16622cec5a082ff00061a5c14b8b2b04fe29c438c83d114f62cf431985e5167d0bfe0f981f116810936126846908e60bfa126c24d0603158c5c2424d849a0966239846903fe02fc1dd424d88d211cc17f81b1049905565a08be102aa2d82126c0c9002e02260888089049a07a40c3825903fa2d1a126c43d127d0226126808904b307a40c381fd1646111c59d4089887a0222126cb63168e05545f3424b849a2d8c1258bd6849b093412c8b58848f2c8c5a38247165d0326239846901920bfe1dd85e5076d0326239846920fa03241da42a9885211cc23483b717a20ed210ac8bb0012219a0f5c21503e20aa2078c1eb164d036614280f101b209140ef428583060a140ef42bd857a35aa17dcb7b16ca07e45b74215842a328a17cc66b1ef23db217bcdb1197207dc70c42ef9c0207d465142eb80023072173cd431ad207ac69142db97a607245cd42819ac2355c0fe8c7284af0a0412b410b88ee11cc221810a85b3346c6b081f91aad0b5e65d81f11bd50b562af8888857b43346a28c7b03d62c5469242498492327c0fe8dec849307cc0f88cbc809f092402742a99b1a325c0fb8dd684eb2f845a081f7171909862dc82df041d09762d790c48493092465581f71b39093e0f98caa842b325c0f58c86841f16e47b6870103c1071e0e083488337066c19741c184c207040e341ed982207ac60741df85aa290a0acc09302b106b613a81718bb6198a096c35d000903ae07581b4824700bc15441218606093a01cc1930429006e37181230fbe0024435834311fa00e448f801b022100e621c8f1d001224fc3ef83430dc621ac07b893300720aec2538efd0992131c32a80d5120e0504090806c807304b432a87df00721b8c2538efd0992131c21c8f1d001204444358939127e23f400d80a10b960ffc48f86bd0d7e1aac36f81ad041e241c0ea80d4825b1f7c19341238caa0a6a07bc0f7025a0af409189fd05b2126c0b8892904ba018c0728a2706823f340ef86bb0b2218c43b7417189de04b4758898681ef03dc01540db838a30b200cc1710032036c0f688bc857b3e0407b89fd037b0c3445f406d80da24ba096c0f705ad042e032802481ef03dc49482d9085a3c744fe8ea9095203dc03184ef02223ac423788bf130e042c08c8f490eea0c6429e8a68821713bc75484a91d6210b478e80f713fa018c16c88bf05ee261a07bc00909de3ac475484a9090e10b478e8eb7204227f416c8327063a23a4435892f068a13ec08580f708760af4034838d025a247c353877503790b664fe834a85af27f414d42d58012241a0f7c80900062f840f78b8682b303940ac42d388da1452166c00912650aee16684210b720cc423680b70a2902be15e82bb10d100e60048039015e23fa166c2cd08da11fc81082d30bba190414d42d388420afa166c4210806131479e82cc80730ca41958038859b408414d42bf880e10142368fa4856b2f0411c8b6085672c0c58284dc842b15cc10a42af94ca001c48642ad92ce1dd44b94035874600d42a183d305cd09462808032834f3ca43a881a68413198c01942078bc23c920dbc0a10421065600b8a430012005c4834165861600241834161950e002448e411d800a046610382ac8137044421889510232026c84d8b150411026e04d89510862283c0d880cd0302047400482b4823b057400282ad032a0ae208cc9510862063c2388481023a046408f8251036e157c2e085e10bb6059472d82b8814b160c11f409b813602942e084ef098e176c0b040a98b6a176204dc09b001e3fbc052c43112a202c41f4409b814a02a4218818f004a026c157804d05660f141f485db1d62058615c81610cc50ae610b8223056b001c56142ad855a24a2157c18f004a026c15742b389ae131c02282af809a)))) (q (q (ReplayFast.packedGroup 6 0x36414280790d3e040200fc15d03de08b4142822502da007c77a806b0c320244115827320c2020a00fc15d01b240dc142400f82ba0a1406c8199206d001e0ae859b0b2e007c2f2800f0c3e3ec40038a29110e0a14477863d08d2098402583e909e5012e0258dac801f0574112801f0bba09f42c98597069a09cc0078a2905ba013a007c597001d013e0d18f6b00f1007e027801e8127374c0fe8c94809f05742cb861f000e28a414280d91db60a640cc88ef052a0c144ea8101043e00540f040078dfe390c024818b043e001a00fc01f02ba165c11280fb0b3602242f2804f145205f42ee83210b720d6c04981c7016a03142028f3502ce094c1204093884e1f7c260401f8b2e089407d800f8dfe012404985930b2e1bfc00681db12a21a9472180ed001e166c0c980010bca283c0f085b903163b6c10f876705c6036c26e801f0fbe13ca00fc15d141e1a9400f84a70c7a033c08480091bfa006c0b141098206041c4e0829d117d041e0ae8ca51bf607f4706401f820e109c0b28161003e0aac703410782ba041c081409382ba28a42ac80071c86062c113818f0b260a0c08485dd04e608fc2dd809109b23cf415c80d4800f05742ac818f0dfe002c006828303c227540038fb10fbe024a003c00705720d42003c15d0532326c0038092831b057486441878822069a0c1cd9b1b7e0714705417b851e2dfa0b2c8bf0afe23520b0c58914d1057e0c2825481e703cc494415588de3dda009c1df01c61f7c0ec83df068600ac00d8abd144e24a400988be82a7178c78e414986720b5c0fe81f31939001e0d28009000e0abc562833302c1051e859814901c642cc002845d053d050e00389288277180c07d41398262313c71783a71c6504c60988c4d075238c2098c3a5044103d627880f505be054a095c75b07a60ef47084129986a07d460040a588e61104052412580aa1b3c1ba41218272031473e40db8dfa2f440c140c781b6031a08ecd651ae607e468f410b8242077a01cc03902be077a02bc01900ad041e1ac800482070a2c565407981b201e40ef40eb88de11fc1db857481270d3c04940e181c203ac6ed81fd192d03ae0f8824e81c30bbc6eb40d38956034a06dc0db1ba2070c62840db83a2036a069c639072609da068c00901c60342063c0c71b5d034600d88ea818f36240e58c22812b03dc00240938436326a048c4c50d39022617b808903fa07e464540898646368203fc64f006501ae257817a80af07ac069404182da077a01dc0c10a2900e60948cfe806303047a840279a1634341e98c68802f0a0c78a401180621a2c04a800901c21e543c8867a8003009c05f80270182009c0888045002e10f4221813b002200ec0808b8904c604c406882ff0001004609d80270222005c008843d14220bac10a4027802e004421e80c90a3e10f426884c307da2b7401384d308ea11a42ef85e50cc6190419b843d157a006c57c402780d62cec5a083d11679005e2f0846908ea19042ed84d3004d0046269847508d200e40208011002e051c721863f0bb60822013c02704110106020811100ae130c234850d0239015e2f18038808300e42ed803908e611d402b80450082031c2f08b288083010401c81110abe10f4064851f09aa134c220847508d2000c176807f04ca1834721864080ff07a40f88b3b00fe2c8a02bcfef0071010616a8039887a110c01c8041007210f4064851f09a2130c044809304ca07a402b83ed01222cec5ae8b1b179102460368f9f06da024202bc089087a032428f8039012609940f48057031e011408881f300061a5c04280eb170a074a075c0850d2e01140c785270d5e02fc0854093887a032428f80890126225c01c409383d2092c0ef408980ae00e421e80c90a3e110422180170222041c0c8800303ea2cec5918feb00ff111c5a34057807210f4064851f00ae225c0c34057887a110c020c04904c6040a01cc07f17a62f0401c8195056a08ec5c48bf8807301fc5e08bd3087a032428f8bed09a2130c02083ed08ea11dc5f0808900061a5c14b8b9b04fe00e40aa8911121d00e634b8b9b00722f4c13f8111031a10f4064851f17da0d845c4824d0a9a17ac04982c504321ba434d86d3033a015c2cf86af16a500e6220856f0ad62fd45f885590071015e5cd8057019211d423481b50366082c16d8bf504da090c5f840938bd609fc7f1907b17ea2d4c2b7820b00ae03ac2cf81e281132f845e08bd3087a032428f8bed09a2130c1f684d509a6075416582ed06ba083203fc4d1098610f4064851f00820fb426a84d301121a5c001809305da09bc092807f0256168c5ed8bbd17920b2c11a81dd05860592095c3d70391049621e80c90a3e0492049c195022209a413581f5048d022621e84430112012404980170205024e0498110824b2cec59a8b2f05963d8a049c47508ee0a5c26884c3087a032428f804107da0aa4166830704fe024c0fe8bdb07ae29c2049c43d0192147c59d8a7106da29ba044c041012604ac18080888127010426884c3087a032428f83ed01260442074c863001222da049d08b08ea11dc14b843d0192147c0498017032a390c0928bc916622c4c5ac8bcf07ae0e9c07488c0824b0494150823902862cba11cc23904fe2d520a1c43d0192147c5de8b11177e0f5c1d388c0824b10f4064851f024a0acc07482390286) (q (ReplayFast.packedGroup 6 0x2e4019801f04b6079c3d3811906960a1c1688009130e29a409f8086800701fc4a880250006064c2dc806707d613c403885e71f5216d40068051013101c616785b912a2165c129859b070e0c140ba406781ee254403f806701da000c0c980250aba17042f085db025e0f6c148800d00e2029473883208007009407b800301720f6c00f80ed021501fe4a8802501ee131c26984cd012e03bc2ae80b3003e01fc08c864f0572042c112804d80d6013203fc0f700fe007a059c025012e176c2f0855d09a6133426380ef01ee064c09780bd001a00cc04cc2910c8212ac09e407f80fe0462012c3e107c6009404c8951018239640074025804a02cc21e80c90a3d02ce1f180c1033500961f183dd07c213740768f17004901ce0ec902101ee24a4071805d00da1b8c0bc843b01f626144bf898101f221c427b838d00e6049c0a2873501660ab207dc0f7027e2abc039c6e300e6039445f407386da122c0d7876c80bb046c07d902101ee01cc071806d158e2abc1a2849709ee0e345a48abd0fd601742e3875f14d2184c07f843b021a3cc4093411b925201ce07d800900e60fec48b4073801201cc07d86e310d640841a280f70c2604345a4806d071a13dc499840d092e24fc7cf843b02de1cfc317871e81f703d400480730c560a1a07ac143158501ce00480f500e6250a07ac00901ea250c00490af123d03d6282801f05e60442055c2f3003d0216055814e80f309e400b404181e60f5c0464017844a010400b40738012038c4a040418082038c0ef801f05fa0442020c4ab095e128424380e303be01043ba864f21462aa445f8ac3157a2adc53484e1030d019e085801e8083038c03c403d82fe174c2e782768073189c17c40258182048a00ec0c1001e007400f810b01da046406180c10072047405f80851b2207942dc8e590ec6179c01282dd008200f418d803701ea181a01ec01f021603b40198353034218dc1708e3f023640da012c08503ca149c0618d910bce39640c9801f0216046406080b1007a03ec0338033004a05740d0863700e640da08ec0c1009500e605f80c1026600e400e80c10096057c007817d03be364450082dd025a087c72381030239012e00f82b908ce046200ec0c101863eec8538f1d003a3cd402586071f3a003a0d1ce0f1c260f5c3ad407980f2007a0d0c605000d067e31d86410c3a09da0aec63b0bc2001a045c15d0115057e0ae815e833b05741bf40e182ba0382040c15d010100e60ae803880af057402b414982ba052208ec15d0239009e0ae8026825b0574096419b82ba0bea0cac15d033502260ae808883230574140417d82ba0b620bac15d038d05b60ae82bc82cf057411b416582ba05f20b1c15d069105860ae81ce81af057406b415b82ba11820a0c15d207904de0ae8b66824b0574443412382ba2c72084c15d04e104160ae8cb28203057465740f382ba310a078c15d1bbd037e0ae8dc681bb057462540d982ba32da068c15d1b55033e0ae8da28173057451440af82ba3082047c15d05d102360ae8bfe81070574622407d82ba30aa03bc15d182901be0ae82e480bf05746f1405582ba301a029c15d187501462b0863a809b061401640358182003a017c15d05cd000e0ae8003020a07c4078402d82ba0232014c1a102ad008600480ae8023057464981f51b7100160ae8083004200bc62480291c3e001406d8e25074a27541dc8011016232d41e98a9f001224b2008c15d0042001480a8e2b037614bc014802f01b627541dc8e271892387c71283a519be0e5c1fa8035145632d41028f9d1bc900160ae80d902ba00bc62480291c3e38941d2802100be337c02883610106001408086e30a0a37a41bc8d0f196a0f4c03e8add082e1e1c398872f0a36037c008402982ba00bc6248021010600a40268e2712a202c40618da919be389401681d10a8a014c1d4806f0d2a1d142c6856706f206ea026c0db010600a40238557009900a60ae80210106036c0148e270aae2754005804d82020efa014c15d004200a466f89510e8e28a2014c15d005e312471283a9196a00a4010805312a236a451481d10a8a0ac403781bf1c5500be0ae80ce804305746e68021019e3122010c15d017205740178021073a013470f80551c4e0ea406e40558106036c0808e4e809b05741d280dc805f0574017802d1c3e25446d4402182ba015403786950e8a00847138123011e01dc0928e1f1b5215040268e2d02ea41da010c15d00aa01bc34a87330106036c71280050a0a105c010819f1c3e0f4c0ff8cb48043057400286e301b6040402a806f0d221b1c34782c71b5238043bb8e2d0aaa00840688141136d00860ae8e011b52008484180190a2e03ca080c15d1e3a0012079c27b036500860ae82331c022dcc7d1802081bb036471240db82ba036621c8004819f03146b6409581ee0972048c5c10359020e0ae809480f3116c09b80f280cb02fc0ff8951077101660ae8058809f0b7411881e280970574142404382ba09d40fc81fd164d01060ae82450081001e003863a803f0574002400f82ba2712003c15d000e07fc142804301b208942cd85930b2e3b6c00784a111de056c23f861f052201e410082730bba02c405f81b901ba019412c400f82ba001c0ff82850086036411285930b2e1774007804b003e02140129037095e0304039404b82ba) (ReplayFast.packedGroup 6 0x2e0058181004a0442005c111001600342ed85e10bc60e240088017017e02c400182cf03da00bc00d81d102d9006e6608d291a2e0fd41028228802f0044005802d022100567a8906b009a01b2008c00d0bc63fe45a780cd001e0042006c1110016016400e8110801704444a8809b0016030c58a81ff172e01940b9806c801704440058b910216000a005c11100161f7c025400b801a0054011800a802b0634088400b802a002c05a80170266003405d809b12a241ec3578e65179600647a880350479005600580b5001a02b405d811112a2006c1dc852f00da017401480a90bcd0036088800b016a000c05d809b12a2063c2f08ff90abe0ee4036800d1f2e04640308265029a0422006c2cf0696161c0b6400b8016178c0d880cc8017005c088800b0a4e2e1406681330bca06345858ecd16fe11c4241864100320642005c1110016158c178818c8017005c0c781110316003437f855900160052006c111001a07940c64015832e05dc01e805108e2120c08f863f009e0064070400b822225440c7800b0029005e0888951031e39ac16a826300922e2437f830b0a4e006c00b8015802a07940bd81190006001406d807500aa014c0a483a300d9005e0cb804912a2063c01e805108e2120c07e826d002e2c94019401b817602d435783b9005201b2008c04b0221000e00d8011000607fc06180448037004400d801c8023004401080030036001401385e502b6007c219806d074e04040fd80ce804f004400d812501720014010800307d201140b285dd00ce007c00082cf1e3a429c020806d0b363d442cc8eb7094a03ac05b84c3076e0c7c0ca8481007204d410e820b01bd006e001801a8023000c008801b8bc6011a008c0030022036c0224011803e004458585e50006283c2ac86ff0092075c0108b2500020b3c371804100da166c6f880eb06960d0c83781bd0582009c5728add003608bc4914027804e0c7414d80e51251010603480e9042a04dc1a240118042000c0028053002200142a485e502920f4400f85050f0d004600280410022008402a81cb059d014e08081f501e1010634b804100a6032c06b405580be07d408240538006256402240418006256402040218042067400180770196011e2f08044804300842f08021000601062f180448043023400281fb015e1a5c03e80030082007c023855903ae0bd406e805308720b3c37180830042028c83580b700a9011e00f800308720112001c01f08723c740318003008e0b3c4a880b902c60c1412f83be808f10e402380c11ea227a41c1406781b207ec06840638bc6000c2f0806300ce3f0c823800b003e129435081ba80cf054c00f4063859e0114040801f01ee3c74780405b9ab2095c6994051822600f2026c587069501161dc808b00d900fe07282a6807b065c0a54017802e017201dc59b02fe186c25583fd007a180c069852f0545005e01f801702220d1c004891f1be202aa00bc03f001237c401d82b7002d00fe6f880f4807700ec0a14017802e0a1a01dc673028e0d2a00bc017027605fa007c00f018a10e479a8f511a0600ec2f382891796079201dc4391a063d44144812e801f031400740358256068a010c34b00420b0445b400f9ea2003a000c42100e2000401a803b0b720cc406282d2807702fc05c4035807e00ec7df8035000201c421080f71b221774088806d02ce056c0b2800d07520e8c1c180f3184a07dc600403f80760e442528168807710840334035800201c405c8035022100ae00d802a8003000416786e3098a0f1c01f804500da00ec07b84ed1e0201c481084210222013428480b7080a100c2ee847f00520aec320834b00c600ac1a18a271252073445f404d822200fc022806d007603dc00084ed1e0201c42108051019a177423c8028807f00042628421009a100c1cc803e809b016c01fc03f008a1b8c03d404581ee00042768f01098a10841c884a5059217741da403b816200042628421080611b401d40018222000407b80a71fce000403f8071084202d405b89510836143c036846d00523d0c35740298116052412483a3075204a462a40018222011421090210052013407b8eb70bd201b4000807f1e7a01c427e83c7010a003401f808b06960b3c2c382491f5216e42024085831e1bfc1f7852702a2035426c8084808b1084026800101ee13f40229048809b135c048402980fe108481080f71d6e01b42f48029078e02fc026402981ee3adc2f4806d000201fc2108071204213f4088820f0292144c1e380c506a200a4098407f88423cf475b807f0ab216741218577080d024679d840280ff108405b851280e310842ed8067857e02dc028c5150a2611b43f7404d81160d4409c835902ad00e6513801b1471003e37182891f51000e4a88003001e0072001c00f000610c41b4400f844a003c00180f707c615742e085e100723c5c019809d033d00e626784d509b613240a88033003e0ae4026810a801f003c0c78193007200d405c4039801e000c26d80f70bb63d7c0c4400f8006136c007855d0121003e00184db099e1354264800f06d2177c333826101721594152400f8182254400780470006136c26784d5099236441078261007202c405f814f0cca0c841b340378232007a012c01f05720b4408c40038862254401280f700fe000c02885db04a20f6c01b803280a3))) (q (ReplayFast.packedGroup 4 0x3bac37782ab051a057445f82130c0601ac073806f00b616bc06080928007000410b8001000a002c088801f001204640858941044a0a4c339834b20ba06a403c803b0bbe2c841a2818500da104469a4001800a0b3c00586e30002000c004802b01c60d2c1a18345122e21ac47e9013014212f47e58e78800710e427e8005059e002c088800d1e6a3cf400984a701c6031406084c3098e13241a9800319e6046408180d5011e003c04a8265000d003e04485e1018d003621c86e309fa0014167800b022200640068f510062129475b80c50986131c264800319e6003c00880e1038225441dc83b70bba11fc18f40118bc205540b8400f82160464167835301aa040c08385e10406060a006c6e3000a00641a5800b059e044403680730b0e003405f80b5001e40c401c805717a21c8a006c353059e01b400c88bf00d2040c61e40058016044400686e3000a076407b802b117e24a408a8acb130e289c5578abd06820562002c00d08720b3c08887750c4e1e9c08c8003018a02fc2898015098e3e340b885dd00aa0012006c111001a1dd401b400d8222088c00681170066187c1038199095e0484136801d024a007c0b0804303be099c28e400d84460b3c0058111003e0c0c0ef8033001239c4850806d02ba2af44c38ac3117e17c42708069007d) (q (ReplayFast.packedGroup 2 0xcec006816b06761af435f86ef0dbe12f4108834b0b8e4172006c09f014224942eb901d0eb1002608c813f144e29a4393808706761afc1a586df20ba06a42e381b70689001e000801f000a002c1a9800300020b3c08881190216040c0a082231596261c5618a2714d204fc7bf866d021e06ac30b86bd0696) (ReplayFast.packedGroup 0 0x8005059e002c0888003000e007c08c864f0686002447b890d021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22778 : (runProg 6 (evenMask 217) (s22778,get4 s22778 0) p22778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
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
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h62 h64 h72 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22778 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4506 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1160,(R Z5500 u86 86),Z1160,Z1160⟩,⟨Z2043,Z6724,Z2043,Z2043⟩,⟨Z2986,(R Z7737 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z206 1),(R Z4949 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,(R Z5708 u96 96),Z1365,Z1365⟩,⟨(R u107 Z2239 107),(R Z6930 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3322⟩,⟨⟨Z509,(R Z5115 u78 78),Z509,Z509⟩,⟨Z1533,(R (R Z5872 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7239,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3601⟩,⟨⟨(R u72 Z812 72),(R Z5270 u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1778,Z6296,Z1778,Z1778⟩,⟨(R u113 Z2617 113),(R Z7388 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1283,(R (R Z5545 u87 87) u96 96),Z1283,Z1283⟩,⟨(R u120 Z2083 120),Z6784,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3037 107),Z7779,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z320,(R Z4992 u96 96),Z320,Z320⟩,⟨Z1416,(R Z5754 u96 96),Z1416,Z1416⟩,⟨(R u107 Z2271 107),Z6967,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3412⟩,⟨⟨Z559,(R Z5147 u78 78),Z559,Z559⟩,⟨Z1576,Z6020,Z1576,Z1576⟩,⟨(R u49 Z2502 49),(R Z7300 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3653⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z5335 u84 84) u87 87),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1841,(R Z6410 u92 92),Z1841,Z1841⟩,⟨(R u49 Z2682 49),Z7453,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4703 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1314,(R (R Z5606 u62 62) u126 126),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6844 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z5021,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1433,(R Z5780 u96 96),Z1433,Z1433⟩,⟨(R u109 Z2313 109),(R Z7053 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1592,Z6086,Z1592,Z1592⟩,⟨(R u49 Z2524 49),(R Z7325 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719⟩,⟨⟨Z991,(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),Z991,Z991⟩,⟨(R u45 Z1892 45),Z6518,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2763 120),(R Z7526 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4911 u78 78) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1340,(R Z5664 u96 96),Z1340,Z1340⟩,⟨(R u43 Z2218 43),Z6886,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3255⟩,⟨⟨Z466,(R (R (R Z5071 u62 62) u78 78) u126 126),Z466,Z466⟩,⟨Z1507,(R (R Z5830 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2330 45),Z7142,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3553⟩,⟨⟨(R Z697 u16 16),Z5235,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6218,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (R (R Z5415 u62 62) u84 84) u126 126),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1987,Z6586,Z1987,Z1987⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7599,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,(R (R (R Z4364 u62 62) u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1166,(R (R (R Z5508 u62 62) u86 86) u126 126),Z1166,Z1166⟩,⟨Z2048,Z6742,Z2048,Z2048⟩,⟨(R Z2994 u126 126),(R Z7742 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4964 u62 62) u86 86) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1384,(R Z5714 u96 96),Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z6937,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3327⟩,⟨⟨(R u43 Z516 43),(R Z5126 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1542 u62 62),(R Z5968 u16 16),(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨Z2474,(R Z7255 u92 92),Z2474,Z2474⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5276 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,Z6316,Z1782,Z1782⟩,⟨(R Z2649 u56 56),Z7403,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4616 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1301,(R (R Z5550 u87 87) u96 96),Z1301,Z1301⟩,⟨(R u120 Z2087 120),Z6789,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3047,Z7788,Z3047,Z3047⟩⟩,⟨⟨(R u72 Z331 72),Z4997,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1420,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1420,Z1420⟩,⟨(R u107 Z2275 107),(R Z6995 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3433⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1580,Z6044,Z1580,Z1580⟩,⟨(R u113 Z2508 113),(R Z7304 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3683⟩,⟨⟨Z936,(R (R (R Z5350 u62 62) u84 84) u126 126),Z936,Z936⟩,⟨Z1856,Z6420,Z1856,Z1856⟩,⟨(R u49 Z2700 49),Z7457,(R u49 Z2700 49),(R u49 Z2700 49)⟩,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4722 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1318,(R (R Z5641 u62 62) u126 126),Z1318,Z1318⟩,⟨Z2176,Z6852,Z2176,Z2176⟩,(R u45 Z3121 45)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5040 u62 62) u126 126),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1468,(R Z5787 u96 96),Z1468,Z1468⟩,⟨(R u109 Z2317 109),(R Z7066 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3493⟩,⟨⟨(R u109 Z657 109),(R (R Z5198 u84 84) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1617,(R Z6108 u16 16),Z1617,Z1617⟩,⟨(R u49 Z2528 49),(R Z7330 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3737⟩,⟨⟨Z998,(R Z5385 u84 84),Z998,Z998⟩,⟨(R u109 Z1930 109),(R Z6542 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2801,Z7533,Z2801,Z2801⟩,Z4234⟩⟩,⟨⟨⟨Z161,(R Z4918 u78 78),Z161,Z161⟩,⟨Z1350,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1350,Z1350⟩,⟨(R u107 Z2226 107),Z6908,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z475,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z475,Z475⟩,⟨Z1515,(R (R Z5845 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2336 45),(R Z7177 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3561⟩,⟨⟨(R Z748 u16 16),Z5249,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6242 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7364 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3811⟩,⟨⟨(R Z1094 u87 87),(R (R Z5423 u86 86) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1992,Z6616,Z1992,Z1992⟩,⟨Z2893,Z7608,Z2893,Z2893⟩,(R Z4392 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4558 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),(R (R Z5522 u87 87) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2054,(R Z6766 u16 16),Z2054,Z2054⟩,⟨(R Z2998 u126 126),(R Z7750 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z247,Z4979,Z247,Z247⟩,⟨(R Z1407 u92 92),(R (R Z5730 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2247 43),Z6942,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3352⟩,⟨⟨(R u107 Z542 107),(R Z5130 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5986,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R Z2484 u128 128),Z7263,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5301 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z6340,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u56 56),Z7419,(R Z2654 u56 56),(R Z2654 u56 56)⟩,(R Z4081 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4648,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1306,(R Z5576 u87 87),Z1306,Z1306⟩,⟨(R u120 (R u72 Z2091 72) 120),Z6802,(R u120 (R u72 Z2091 72) 120),(R u120 (R u72 Z2091 72) 120)⟩,⟨(R u64 Z3065 64),Z7798,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5007,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1424,(R Z5767 u96 96),Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z7003,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨Z602,(R Z5164 u78 78),Z602,Z602⟩,⟨Z1584,(R Z6062 u92 92),Z1584,Z1584⟩,⟨(R u113 Z2513 113),(R Z7311 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩,⟨⟨Z959,(R (R (R Z5361 u62 62) u84 84) u126 126),Z959,Z959⟩,⟨Z1876,Z6434,Z1876,Z1876⟩,⟨(R u113 Z2718 113),Z7464,(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z88,Z4728,Z88,Z88⟩,⟨Z1322,(R (R Z5652 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2202,Z6858,Z2202,Z2202⟩,(R u109 Z3150 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5054 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1488,Z5795,Z1488,Z1488⟩,⟨(R u109 Z2322 109),Z7098,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨(R u109 Z664 109),(R Z5214 u86 86),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1622 u87 87) u96 96),Z6140,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2532 49),(R Z7346 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3760⟩,⟨⟨Z1005,(R Z5394 u84 84),Z1005,Z1005⟩,⟨Z1955,(R Z6552 u92 92),Z1955,Z1955⟩,⟨(R u120 Z2816 120),Z7541,(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨Z165,(R Z4927 u96 96),Z165,Z165⟩,⟨(R Z1354 u92 92),(R (R Z5685 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2230 107),(R Z6921 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z488,(R (R (R (R Z5100 u62 62) u78 78) u86 86) u126 126),Z488,Z488⟩,⟨Z1520,(R (R Z5855 u62 62) u126 126),Z1520,Z1520⟩,⟨(R u109 Z2360 109),(R Z7183 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩,⟨⟨Z758,Z5257,Z758,Z758⟩,⟨Z1754,(R Z6260 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z7368 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3842⟩,⟨⟨Z1103,(R (R (R Z5462 u62 62) u86 86) u126 126),Z1103,Z1103⟩,⟨Z1996,Z6674,Z1996,Z1996⟩,⟨Z2946,(R Z7695 u92 92),Z2946,Z2946⟩,(R (R Z4462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4570 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1276,(R Z5537 u87 87),Z1276,Z1276⟩,⟨(R u120 Z2078 120),(R Z6773 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u107 Z3028 107),Z7772,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z277 72),Z4986,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1411 u92 92),(R (R Z5750 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),Z6962,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3373⟩,⟨⟨(R u107 Z551 107),(R Z5137 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z5996,Z1572,Z1572⟩,⟨(R u49 Z2493 49),(R Z7296 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3639⟩,⟨⟨Z906,(R (R (R Z5317 u84 84) u86 86) u96 96),Z906,Z906⟩,⟨(R u107 Z1828 107),Z6384,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2666 120),(R Z7444 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4688 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1310,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1310,Z1310⟩,⟨(R u120 (R u72 Z2095 72) 120),Z6833,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u72 Z388 72),(R Z5014 u96 96),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1429,(R Z5774 u96 96),Z1429,Z1429⟩,⟨(R u45 Z2307 45),Z7012,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3460⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1588,Z6072,Z1588,Z1588⟩,⟨(R u113 Z2519 113),(R Z7321 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5374 u84 84) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1886,Z6442,Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z7492,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4907 u78 78) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1326,Z5658,Z1326,Z1326⟩,⟨(R u43 Z2212 43),Z6870,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3237⟩,⟨⟨(R u65 Z440 65),(R Z5060 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,Z5815,Z1494,Z1494⟩,⟨(R u109 Z2326 109),Z7137,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3521⟩,⟨⟨(R Z693 u16 16),(R (R Z5225 u87 87) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u64 Z1629 64),(R Z6194 u92 92),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2552 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩,⟨⟨Z1045,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1045,Z1045⟩,⟨Z1965,Z6572,Z1965,Z1965⟩,⟨(R Z2839 u87 87),(R Z7592 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R (R Z4306 u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4942 u84 84) u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1359 u92 92),Z5701,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2235 107),(R Z6926 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3318⟩,⟨⟨Z501,(R (R Z5108 u78 78) u87 87),Z501,Z501⟩,⟨Z1525,(R (R Z5862 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7192 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3593⟩,⟨⟨Z775,(R (R Z5266 u62 62) u126 126),Z775,Z775⟩,⟨Z1769,(R Z6276 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2605 113),(R Z7379 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3848⟩,⟨⟨Z1113,(R (R (R Z5486 u62 62) u86 86) u126 126),Z1113,Z1113⟩,⟨Z2018,Z6694,Z2018,Z2018⟩,⟨(R Z2971 u62 62),Z7703,(R Z2971 u62 62),(R Z2971 u62 62)⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4508 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1161,(R (R (R Z5501 u62 62) u86 86) u126 126),Z1161,Z1161⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,⟨Z2987,(R Z7738 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1381,(R Z5709 u96 96),Z1381,Z1381⟩,⟨(R u107 Z2240 107),Z6932,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3324⟩,⟨⟨(R Z510 u78 78),(R (R Z5117 u78 78) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1536,Z5954,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7246,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3613⟩,⟨⟨(R u72 Z821 72),(R Z5271 u96 96),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1779,Z6298,Z1779,Z1779⟩,⟨Z2626,(R Z7390 u16 16),Z2626,Z2626⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4588 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1284,(R (R Z5546 u87 87) u96 96),Z1284,Z1284⟩,⟨(R u72 Z2084 72),Z6785,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u107 Z3041 107),Z7782,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z323 u8 8),Z4993,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1417,(R Z5755 u96 96),Z1417,Z1417⟩,⟨(R u107 Z2272 107),(R Z6992 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3417⟩,⟨⟨Z565,(R (R Z5149 u78 78) u96 96),Z565,Z565⟩,⟨Z1577,Z6034,Z1577,Z1577⟩,⟨(R u49 Z2505 49),(R Z7301 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3654⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1849,Z6414,Z1849,Z1849⟩,⟨(R u49 Z2688 49),Z7454,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4704 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1315,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6849,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5024,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1435,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1435,Z1435⟩,⟨(R u109 Z2314 109),(R Z7055 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3467⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1610,Z6088,Z1610,Z1610⟩,⟨(R u49 Z2525 49),(R Z7326 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3721⟩,⟨⟨Z992,(R (R Z5381 u84 84) u96 96),Z992,Z992⟩,⟨(R u109 Z1918 109),(R Z6534 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2772 120),(R Z7527 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4913 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R Z5666 u96 96),Z1341,Z1341⟩,⟨(R u43 Z2223 43),Z6892,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z471,(R Z5072 u78 78),Z471,Z471⟩,⟨Z1509,(R (R Z5835 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u45 Z2331 45),(R Z7173 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3557⟩,⟨⟨Z724,(R (R Z5245 u62 62) u126 126),Z724,Z724⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6226,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3795⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R Z5416 u84 84),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1988,Z6588,Z1988,Z1988⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7600,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,(R Z4376 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4546 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5516 u87 87),Z1167,Z1167⟩,⟨Z2049,(R Z6748 u16 16),Z2049,Z2049⟩,⟨(R Z2995 u126 126),(R Z7743 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4966 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1385,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z6938,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3328⟩,⟨⟨(R u43 Z519 43),(R Z5127 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1544 u62 62),Z5972,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨Z2479,Z7258,Z2479,Z2479⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5283 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,Z6332,Z1784,Z1784⟩,⟨(R Z2650 u56 56),Z7407,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3889⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1302,(R Z5552 u87 87),Z1302,Z1302⟩,⟨(R u72 Z2088 72),Z6797,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z3052,Z7791,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z5000 u62 62) u126 126),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1421,(R Z5763 u96 96),Z1421,Z1421⟩,⟨(R u107 Z2276 107),(R Z6997 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3434⟩,⟨⟨(R Z588 u16 16),(R (R Z5156 u78 78) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1581,Z6046,Z1581,Z1581⟩,⟨(R u113 Z2509 113),(R Z7305 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩,⟨⟨Z941,(R (R Z5353 u84 84) u96 96),Z941,Z941⟩,⟨Z1858,Z6422,Z1858,Z1858⟩,⟨(R u113 Z2712 113),Z7458,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4723 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1319,(R (R Z5645 u62 62) u126 126),Z1319,Z1319⟩,⟨Z2177,Z6853,Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z5045 u62 62) u126 126),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1471,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1471,Z1471⟩,⟨(R u109 Z2319 109),Z7073,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨(R u109 Z659 109),(R Z5203 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1619 u87 87) u96 96),Z6118,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2529 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3756⟩,⟨⟨Z999,(R Z5387 u84 84),Z999,Z999⟩,⟨Z1939,(R Z6544 u92 92),Z1939,Z1939⟩,⟨Z2807,Z7534,Z2807,Z2807⟩,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1351,(R Z5671 u96 96),Z1351,Z1351⟩,⟨(R u107 Z2227 107),(R Z6917 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3263⟩,⟨⟨Z478,(R (R Z5087 u78 78) u84 84),Z478,Z478⟩,⟨Z1516,(R (R Z5850 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2338 45),(R (R Z7178 u16 16) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3572⟩,⟨⟨(R Z749 u16 16),Z5250,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R Z6244 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R Z7365 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3823⟩,⟨⟨Z1100,(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126),Z1100,Z1100⟩,⟨Z1993,Z6630,Z1993,Z1993⟩,⟨(R u49 Z2902 49),Z7619,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R (R Z4414 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4560 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,(R Z5529 u87 87),Z1254,Z1254⟩,⟨Z2060,(R (R Z6769 u16 16) u92 92),Z2060,Z2060⟩,⟨(R u43 Z3009 43),(R Z7755 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z267,Z4982,Z267,Z267⟩,⟨(R Z1408 u92 92),(R (R Z5736 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2248 43),Z6950,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3357⟩,⟨⟨(R u107 Z545 107),(R Z5132 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R Z5990 u92 92),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R Z2485 u128 128),Z7272,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5305 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z6350,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2659 120),(R Z7434 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(R Z4082 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4668 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1307,Z1307⟩,⟨(R u120 Z2092 120),Z6809,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3067,Z7803,Z3067,Z3067⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z5010 u62 62) u126 126),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1425,(R Z5769 u96 96),Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z7004,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨(R Z612 u92 92),(R (R (R Z5170 u62 62) u78 78) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,(R Z6064 u92 92),Z1585,Z1585⟩,⟨(R u113 Z2515 113),(R Z7312 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3696⟩,⟨⟨Z960,(R (R Z5363 u84 84) u96 96),Z960,Z960⟩,⟨Z1879,Z6436,Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z7475,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4730 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1323,(R Z5653 u96 96),Z1323,Z1323⟩,⟨Z2203,Z6863,Z2203,Z2203⟩,(R u109 Z3151 109)⟩,⟨⟨(R u1 Z423 1),Z5055,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1489,(R (R Z5805 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u109 Z2323 109),Z7119,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3503⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5220 u62 62) u86 86) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6154,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2549 113),(R Z7348 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3761⟩,⟨⟨Z1009,(R Z5398 u84 84),Z1009,Z1009⟩,⟨Z1956,(R Z6554 u92 92),Z1956,Z1956⟩,⟨(R u120 Z2818 120),Z7542,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4935 u62 62) u126 126),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1355 u92 92),(R (R Z5691 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z489,(R (R Z5102 u78 78) u87 87),Z489,Z489⟩,⟨Z1521,Z5856,Z1521,Z1521⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7184 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3581⟩,⟨⟨Z772,(R Z5258 u96 96),Z772,Z772⟩,⟨Z1755,(R Z6264 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z7373 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3843⟩,⟨⟨Z1104,(R (R (R (R Z5471 u62 62) u86 86) u96 96) u126 126),Z1104,Z1104⟩,⟨Z2000,Z6680,Z2000,Z2000⟩,⟨Z2962,Z7697,Z2962,Z2962⟩,(R (R Z4464 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4572 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1278,Z1278⟩,⟨Z2080,(R Z6774 u16 16),Z2080,Z2080⟩,⟨(R u107 Z3031 107),Z7776,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u72 Z286 72),Z4988,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1412,Z5751,Z1412,Z1412⟩,⟨(R u43 Z2252 43),Z6963,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3375⟩,⟨⟨(R u107 Z554 107),(R (R Z5138 u78 78) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,Z6008,Z1573,Z1573⟩,⟨(R u49 Z2494 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3641⟩,⟨⟨Z907,(R (R Z5319 u84 84) u86 86),Z907,Z907⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨(R u120 Z2671 120),(R Z7445 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z4090⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1311,Z5592,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6839 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5015 u96 96),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1430,(R Z5776 u96 96),Z1430,Z1430⟩,⟨(R u45 Z2310 45),Z7023,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3462⟩,⟨⟨(R Z616 u92 92),(R Z5177 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1589,Z6074,Z1589,Z1589⟩,⟨(R u113 Z2521 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3712⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5375 u84 84) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1887,Z6498,Z1887,Z1887⟩,⟨Z2731,Z7513,Z2731,Z2731⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4908 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,(R (R Z5661 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2213 43),Z6871,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3248⟩,⟨⟨Z455,(R Z5061 u78 78),Z455,Z455⟩,⟨Z1497,(R (R Z5816 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u109 Z2327 109),Z7138,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3522⟩,⟨⟨(R Z694 u16 16),(R Z5230 u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u64 Z1632 64),Z6198,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2553 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩,⟨⟨Z1063,(R Z5407 u84 84),Z1063,Z1063⟩,⟨Z1975,Z6574,Z1975,Z1975⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7593 u92 92),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R (R (R Z4308 u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4943 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1360,(R (R Z5705 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R Z6927 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3319⟩,⟨⟨(R Z506 u78 78),(R (R Z5109 u78 78) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1527,(R (R Z5866 u62 62) u126 126),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7193,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3595⟩,⟨⟨Z776,Z5267,Z776,Z776⟩,⟨Z1771,(R Z6278 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2613 113),(R Z7381 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩,⟨⟨Z1114,(R Z5487 u86 86),Z1114,Z1114⟩,⟨Z2020,(R Z6715 u16 16),Z2020,Z2020⟩,⟨(R Z2972 u62 62),(R Z7733 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩,(R Z4474 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1164,(R (R (R Z5506 u62 62) u86 86) u126 126),Z1164,Z1164⟩,⟨Z2046,Z6727,Z2046,Z2046⟩,⟨Z2988,(R Z7739 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z226 65),(R Z4951 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,(R Z5711 u96 96),Z1382,Z1382⟩,⟨(R u107 Z2241 107),Z6933,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3325⟩,⟨⟨(R Z511 u78 78),(R Z5120 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1540,Z5956,Z1540,Z1540⟩,⟨Z2435,(R Z7248 u92 92),Z2435,Z2435⟩,Z3614⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5274 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1780,(R Z6312 u92 92),Z1780,Z1780⟩,⟨Z2628,(R Z7393 u16 16),Z2628,Z2628⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4592,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1286,(R (R Z5548 u87 87) u96 96),Z1286,Z1286⟩,⟨(R u120 (R u72 Z2085 72) 120),Z6786,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u107 Z3042 107),Z7783,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z328 72),Z4994,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1418,(R Z5756 u96 96),Z1418,Z1418⟩,⟨(R u107 Z2273 107),(R Z6993 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3418⟩,⟨⟨Z579,(R (R Z5150 u78 78) u96 96),Z579,Z579⟩,⟨Z1578,(R Z6040 u16 16),Z1578,Z1578⟩,⟨(R u113 Z2506 113),(R Z7302 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩,⟨⟨(R Z933 u84 84),(R (R Z5339 u84 84) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,Z6416,Z1850,Z1850⟩,⟨(R u49 Z2693 49),Z7455,(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,Z5633,Z1316,Z1316⟩,⟨Z2155,Z6850,Z2155,Z2155⟩,Z3105⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z5027 u62 62) u126 126),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1466,(R Z5782 u96 96),Z1466,Z1466⟩,⟨(R u109 Z2315 109),(R (R Z7058 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1611,Z6092,Z1611,Z1611⟩,⟨(R u49 Z2526 49),(R Z7327 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3724⟩,⟨⟨Z993,(R Z5382 u84 84),Z993,Z993⟩,⟨(R u109 Z1924 109),(R Z6536 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2785 u86 86) u126 126),Z7531,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z4224⟩⟩,⟨⟨⟨Z139,(R Z4914 u78 78),Z139,Z139⟩,⟨Z1342,(R Z5667 u96 96),Z1342,Z1342⟩,⟨(R u43 Z2224 43),Z6897,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3260 u128 128)⟩,⟨⟨Z472,(R (R Z5076 u78 78) u84 84),Z472,Z472⟩,⟨Z1513,(R (R Z5837 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u45 Z2333 45),(R Z7174 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3559⟩,⟨⟨(R Z746 u16 16),Z5247,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7362 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5417 u62 62) u84 84) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1990,Z6592,Z1990,Z1990⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7601,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,(R Z4378 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4548 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1168,Z1168⟩,⟨Z2050,Z6758,Z2050,Z2050⟩,⟨Z2996,(R Z7744 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z239 65),(R Z4974 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1386,(R Z5716 u96 96),Z1386,Z1386⟩,⟨(R u43 Z2245 43),Z6940,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3339⟩,⟨⟨(R u43 Z522 43),(R (R Z5128 u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1545 u62 62),Z5976,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R Z2482 u128 128),Z7259,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5290 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),Z6334,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2651 u56 56),(R Z7413 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4624,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1304,Z1304⟩,⟨(R u120 Z2089 120),Z6798,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u64 Z3053 64),Z7792,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u72 Z335 72),(R Z5002 u96 96),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1422,(R Z5765 u96 96),Z1422,Z1422⟩,⟨(R u107 Z2277 107),Z7001,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3437⟩,⟨⟨(R Z590 u16 16),(R Z5157 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1582,Z6050,Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R Z7307 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩,⟨⟨Z954,(R Z5358 u84 84),Z954,Z954⟩,⟨Z1863,Z6426,Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z7459,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4724 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1320,Z5646,Z1320,Z1320⟩,⟨Z2178,Z6856,Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨(R u72 Z401 72),Z5046,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1477,Z5791,Z1477,Z1477⟩,⟨(R u109 Z2320 109),Z7078,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6132 u92 92),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2530 49),(R Z7344 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3758⟩,⟨⟨Z1003,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1003,Z1003⟩,⟨Z1943,(R Z6548 u92 92),Z1943,Z1943⟩,⟨(R Z2810 u56 56),Z7535,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4924,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1352,Z5672,Z1352,Z1352⟩,⟨(R u107 Z2228 107),(R Z6918 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z483,(R (R (R Z5088 u78 78) u86 86) u87 87),Z483,Z483⟩,⟨Z1517,(R (R Z5852 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2356 109),(R Z7179 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3574⟩,⟨⟨Z750,Z5253,Z750,Z750⟩,⟨Z1742,(R (R Z6256 u16 16) u92 92),Z1742,Z1742⟩,⟨(R u49 Z2587 49),(R Z7366 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3825⟩,⟨⟨Z1101,(R Z5435 u86 86),Z1101,Z1101⟩,⟨Z1994,Z6638,Z1994,Z1994⟩,⟨(R u113 Z2928 113),Z7623,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R (R Z4416 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4562 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1255,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1255,Z1255⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z6770 u16 16),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u43 Z3016 43),(R Z7764 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z269 u8 8),Z4984,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1409 u92 92),(R (R Z5741 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2249 43),Z6951,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3359⟩,⟨⟨(R u107 Z547 107),(R Z5135 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z5992 u92 92),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R Z2486 u128 128),(R Z7293 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5310 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z6366,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2660 120),Z7435,(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z4083 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1308,(R Z5580 u87 87),Z1308,Z1308⟩,⟨(R u72 Z2093 72),Z6811,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5012 u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1426,(R Z5771 u96 96),Z1426,Z1426⟩,⟨(R u45 Z2301 45),Z7005,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3454⟩,⟨⟨Z613,(R Z5171 u78 78),Z613,Z613⟩,⟨Z1586,Z6066,Z1586,Z1586⟩,⟨(R u113 Z2516 113),(R Z7314 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩,⟨⟨Z962,(R (R (R Z5371 u62 62) u84 84) u126 126),Z962,Z962⟩,⟨Z1884,Z6438,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z7479,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R (R Z4182 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4732 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1324,Z5654,Z1324,Z1324⟩,⟨Z2204,Z6865,Z2204,Z2204⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R (R Z5056 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R (R Z5809 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u109 Z2324 109),(R Z7128 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3506⟩,⟨⟨Z688,(R Z5223 u87 87),Z688,Z688⟩,⟨(R Z1624 u87 87),Z6178,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2550 113),(R Z7351 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3762⟩,⟨⟨Z1042,(R Z5402 u84 84),Z1042,Z1042⟩,⟨Z1959,(R Z6560 u92 92),Z1959,Z1959⟩,⟨(R u120 Z2819 120),Z7579,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4939 u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1356 u92 92),(R (R Z5696 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2233 107),(R Z6923 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩,⟨⟨Z495,(R (R Z5104 u78 78) u87 87),Z495,Z495⟩,⟨Z1522,(R (R Z5860 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3589⟩,⟨⟨Z773,Z5262,Z773,Z773⟩,⟨Z1756,(R Z6269 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7377 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3845⟩,⟨⟨Z1105,(R (R (R Z5479 u62 62) u86 86) u126 126),Z1105,Z1105⟩,⟨Z2006,Z6690,Z2006,Z2006⟩,⟨(R Z2968 u62 62),Z7701,(R Z2968 u62 62),(R Z2968 u62 62)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4580 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1279,(R Z5541 u87 87),Z1279,Z1279⟩,⟨(R u120 Z2081 120),(R Z6775 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3033 107),Z7777,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4989 u62 62) u126 126),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1414,(R (R Z5752 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u107 Z2269 107),Z6965,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3388⟩,⟨⟨(R u107 Z556 107),(R Z5143 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1574,Z6012,Z1574,Z1574⟩,⟨(R u49 Z2496 49),(R Z7298 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3651⟩,⟨⟨Z929,(R (R (R (R Z5325 u62 62) u84 84) u86 86) u126 126),Z929,Z929⟩,⟨Z1837,Z6388,Z1837,Z1837⟩,⟨(R Z2678 u84 84),(R Z7449 u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4701 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1312,Z5593,Z1312,Z1312⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6840 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u72 Z390 72),(R Z5018 u96 96),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1431,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1431,Z1431⟩,⟨(R u45 Z2311 45),Z7027,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3463⟩,⟨⟨(R Z617 u92 92),(R Z5180 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1590,Z6078,Z1590,Z1590⟩,⟨Z2522,(R Z7323 u16 16),Z2522,Z2522⟩,Z3715⟩,⟨⟨(R Z986 u84 84),(R (R Z5376 u84 84) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1888,Z6506,Z1888,Z1888⟩,⟨Z2734,(R Z7522 u92 92),Z2734,Z2734⟩,(R Z4214 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4909 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1338,Z5662,Z1338,Z1338⟩,⟨(R u43 Z2214 43),Z6872,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3250⟩,⟨⟨Z459,(R Z5064 u78 78),Z459,Z459⟩,⟨Z1503,(R (R Z5826 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2328 109),Z7140,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3524⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5233 u62 62) u87 87) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u64 Z1638 64),Z6206,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2554 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3774⟩,⟨⟨Z1067,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1067,Z1067⟩,⟨Z1976,Z6581,Z1976,Z1976⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7597,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,(R Z4338 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4946 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1361,Z5706,Z1361,Z1361⟩,⟨(R u107 Z2237 107),(R Z6928 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3320⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1530,Z5867,Z1530,Z1530⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7200,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3598⟩,⟨⟨(R u72 Z808 72),(R Z5268 u96 96),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1772,(R Z6280 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2614 113),(R Z7383 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3861⟩,⟨⟨Z1115,(R (R (R Z5492 u62 62) u86 86) u126 126),Z1115,Z1115⟩,⟨Z2021,Z6716,Z2021,Z2021⟩,⟨Z2975,(R Z7735 u92 92),Z2975,Z2975⟩,Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4520,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1165,(R Z5507 u86 86),Z1165,Z1165⟩,⟨Z2047,Z6739,Z2047,Z2047⟩,⟨(R Z2993 u126 126),(R Z7741 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4959 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,(R Z5712 u96 96),Z1383,Z1383⟩,⟨Z2242,(R Z6936 u92 92),Z2242,Z2242⟩,Z3326⟩,⟨⟨Z512,(R (R (R Z5125 u62 62) u78 78) u126 126),Z512,Z512⟩,⟨(R Z1541 u62 62),Z5962,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R Z2457 u16 16),(R Z7249 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5275 u62 62) u96 96) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨Z2648,Z7402,Z2648,Z2648⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4596,Z35,Z35⟩,⟨Z1287,(R (R (R (R Z5549 u62 62) u87 87) u96 96) u126 126),Z1287,Z1287⟩,⟨Z2086,Z6787,Z2086,Z2086⟩,⟨(R u107 Z3044 107),Z7787,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u72 Z330 72),Z4996,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1419,(R Z5758 u96 96),Z1419,Z1419⟩,⟨(R u107 Z2274 107),(R Z6994 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3432⟩,⟨⟨(R Z586 u16 16),(R (R Z5151 u78 78) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1579,Z6042,Z1579,Z1579⟩,⟨(R u113 Z2507 113),(R Z7303 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨(R Z934 u86 86),(R Z5347 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1853,Z6418,Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z7456,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4721 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,(R (R Z5636 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2175,Z6851,Z2175,Z2175⟩,(R u45 Z3119 45)⟩,⟨⟨(R u72 Z397 72),(R (R Z5034 u62 62) u126 126),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1467,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1467,Z1467⟩,⟨(R u109 Z2316 109),(R Z7062 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩,⟨⟨(R u45 Z634 45),(R Z5196 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1614,Z6094,Z1614,Z1614⟩,⟨(R u49 Z2527 49),(R Z7328 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩,⟨⟨Z997,(R Z5383 u84 84),Z997,Z997⟩,⟨(R u109 Z1925 109),(R Z6540 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z7532,Z2787,Z2787⟩,Z4232⟩⟩,⟨⟨⟨Z141,(R Z4915 u78 78),Z141,Z141⟩,⟨Z1343,(R Z5669 u96 96),Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R Z6901 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z474,(R (R Z5085 u78 78) u84 84),Z474,Z474⟩,⟨Z1514,(R (R Z5841 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 Z2334 45),(R Z7175 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3560⟩,⟨⟨(R Z747 u16 16),(R Z5248 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,(R Z7363 u16 16),Z2575,Z2575⟩,Z3800⟩,⟨⟨(R Z1093 u86 86),(R (R (R Z5421 u86 86) u87 87) u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1991,Z6594,Z1991,Z1991⟩,⟨(R (R u120 Z2887 120) u128 128),Z7602,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(R (R Z4382 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4554 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),(R Z5521 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2051,(R Z6764 u16 16),Z2051,Z2051⟩,⟨(R Z2997 u126 126),(R Z7748 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z244,(R (R (R Z4977 u62 62) u87 87) u126 126),Z244,Z244⟩,⟨Z1397,(R (R Z5723 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u43 Z2246 43),Z6941,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3351⟩,⟨⟨(R u43 Z531 43),(R Z5129 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1567 u86 86) u96 96) u126 126),Z5978,(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R (R Z1567 u86 86) u96 96) u126 126)⟩,⟨Z2483,Z7261,Z2483,Z2483⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5296 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,Z6336,Z1807,Z1807⟩,⟨(R Z2653 u56 56),Z7414,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4644 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1305,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1305,Z1305⟩,⟨(R u72 Z2090 72),Z6800,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u64 Z3063 64),Z7797,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z352 u87 87),Z5003,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1423,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1423,Z1423⟩,⟨(R u107 Z2278 107),Z7002,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3439⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5163 u62 62) u78 78) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1583,Z6058,Z1583,Z1583⟩,⟨(R u113 Z2511 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3690⟩,⟨⟨Z958,(R Z5360 u84 84),Z958,Z958⟩,⟨Z1875,Z6430,Z1875,Z1875⟩,⟨(R u113 Z2714 113),Z7463,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z87,Z4726,Z87,Z87⟩,⟨Z1321,(R (R Z5650 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2201,Z6857,Z2201,Z2201⟩,(R u109 Z3147 109)⟩,⟨⟨Z406,(R (R Z5049 u62 62) u126 126),Z406,Z406⟩,⟨Z1487,(R (R Z5794 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u109 Z2321 109),Z7086,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3498⟩,⟨⟨(R u109 Z663 109),(R Z5207 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1621 u96 96),Z6136,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2531 49),(R Z7345 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3759⟩,⟨⟨Z1004,(R Z5391 u84 84),Z1004,Z1004⟩,⟨Z1947,(R Z6550 u92 92),Z1947,Z1947⟩,⟨(R u120 Z2815 120),Z7536,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4252⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4925,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1353,(R (R Z5678 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u107 Z2229 107),(R Z6919 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z484,(R (R Z5094 u78 78) u86 86),Z484,Z484⟩,⟨Z1519,Z5854,Z1519,Z1519⟩,⟨(R u109 Z2357 109),(R Z7181 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3575⟩,⟨⟨Z756,(R (R Z5256 u62 62) u126 126),Z756,Z756⟩,⟨Z1749,(R Z6258 u16 16),Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R Z7367 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩,⟨⟨Z1102,(R (R (R Z5441 u62 62) u86 86) u126 126),Z1102,Z1102⟩,⟨Z1995,Z6658,Z1995,Z1995⟩,⟨Z2942,(R Z7688 u92 92),Z2942,Z2942⟩,(R Z4420 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4566 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1275,(R (R Z5532 u87 87) u96 96),Z1275,Z1275⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z6772 u16 16),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u43 Z3018 43),Z7770,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z272,Z4985,Z272,Z272⟩,⟨(R Z1410 u92 92),(R (R Z5745 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6961 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3372⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),Z5994,(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u49 Z2490 49),(R Z7294 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3637⟩,⟨⟨Z883,(R (R Z5312 u62 62) u126 126),Z883,Z883⟩,⟨(R u107 Z1827 107),Z6368,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2665 120),Z7442,(R u120 Z2665 120),(R u120 Z2665 120)⟩,(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4686 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1309,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1309,Z1309⟩,⟨(R u120 (R u72 Z2094 72) 120),Z6812,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,Z3092⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z5013 u96 96),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1427,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1427,Z1427⟩,⟨(R u45 Z2304 45),Z7006,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3458⟩,⟨⟨(R Z614 u92 92),(R Z5172 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1587,Z6068,Z1587,Z1587⟩,⟨(R u113 Z2518 113),(R Z7318 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5373 u84 84) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1885,Z6440,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7484,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R (R Z4184 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4906 u78 78) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1325,Z5656,Z1325,Z1325⟩,⟨Z2205,Z6869,Z2205,Z2205⟩,(R u64 Z3218 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5059 u78 78) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,(R (R Z5814 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u109 Z2325 109),(R Z7132 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3517⟩,⟨⟨(R Z692 u16 16),(R Z5224 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1626,Z6182,Z1626,Z1626⟩,⟨(R u113 Z2551 113),(R (R Z7353 u16 16) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3763⟩,⟨⟨Z1044,(R Z5405 u84 84),Z1044,Z1044⟩,⟨Z1962,(R Z6562 u92 92),Z1962,Z1962⟩,⟨(R u120 Z2821 120),(R Z7588 u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4940 u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1357 u92 92),(R (R Z5700 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2234 107),(R Z6925 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3317⟩,⟨⟨Z500,(R (R (R Z5105 u78 78) u87 87) u96 96),Z500,Z500⟩,⟨Z1524,Z5861,Z1524,Z1524⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7191,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3591⟩,⟨⟨Z774,Z5265,Z774,Z774⟩,⟨Z1768,(R Z6272 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2604 113),(R Z7378 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3847⟩,⟨⟨Z1112,(R Z5481 u86 86),Z1112,Z1112⟩,⟨Z2017,Z6692,Z2017,Z2017⟩,⟨Z2970,Z7702,Z2970,Z2970⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1281,(R (R Z5544 u87 87) u96 96),Z1281,Z1281⟩,⟨(R u72 Z2082 72),(R Z6777 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u107 Z3035 107),Z7778,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z300,Z4990,Z300,Z300⟩,⟨Z1415,(R Z5753 u96 96),Z1415,Z1415⟩,⟨(R u107 Z2270 107),Z6966,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3390⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,Z6014,Z1575,Z1575⟩,⟨(R u49 Z2499 49),(R Z7299 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3652⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R (R Z5330 u84 84) u87 87) u96 96),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1838,Z6406,Z1838,Z1838⟩,⟨Z2681,(R Z7451 u92 92),Z2681,Z2681⟩,(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4702 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1313,(R (R Z5596 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z5019 u62 62) u96 96) u126 126),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1432,(R Z5778 u96 96),Z1432,Z1432⟩,⟨(R u45 Z2312 45),(R Z7037 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3464⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1591,Z6082,Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R Z7324 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3716⟩,⟨⟨(R Z988 u87 87),(R (R Z5379 u84 84) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1889,Z6514,Z1889,Z1889⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7523 u92 92),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4910 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1339,(R Z5663 u96 96),Z1339,Z1339⟩,⟨(R u43 Z2216 43),(R Z6885 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3252⟩,⟨⟨Z463,(R Z5067 u78 78),Z463,Z463⟩,⟨Z1506,Z5829,Z1506,Z1506⟩,⟨Z2329,Z7141,Z2329,Z2329⟩,Z3540⟩,⟨⟨Z696,(R Z5234 u87 87),Z696,Z696⟩,⟨(R (R Z1646 u16 16) u24 24),Z6214,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2555 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩,⟨⟨Z1068,(R Z5411 u84 84),Z1068,Z1068⟩,⟨Z1986,Z6582,Z1986,Z1986⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7598,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,(R (R (R Z4362 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4947 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1362,(R (R Z5707 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2238 107),(R Z6929 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3321⟩,⟨⟨(R Z508 u78 78),(R (R Z5114 u78 78) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1531,(R (R Z5868 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7238 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3599⟩,⟨⟨Z810,(R Z5269 u96 96),Z810,Z810⟩,⟨Z1774,(R Z6284 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2616 113),(R Z7384 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3866⟩,⟨⟨Z1159,(R (R (R Z5497 u62 62) u86 86) u126 126),Z1159,Z1159⟩,⟨Z2022,Z6722,Z2022,Z2022⟩,⟨Z2976,(R Z7736 u92 92),Z2976,Z2976⟩,Z4484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22778 ok22778)
