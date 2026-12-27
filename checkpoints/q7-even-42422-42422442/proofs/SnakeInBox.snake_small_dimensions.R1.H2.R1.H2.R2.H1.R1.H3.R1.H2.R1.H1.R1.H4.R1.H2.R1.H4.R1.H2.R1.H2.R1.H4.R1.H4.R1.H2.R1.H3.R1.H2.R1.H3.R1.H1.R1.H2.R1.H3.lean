import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s16882 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 837756396404949022) (lf 1106053) (lf 1106053)) (node (lf 35738356146207) (lf 131949717749824) (lf 35738356146207) (lf 35738356146207)) (lf 7584161841) (lf 1080976073842098252)) (node (node (lf 9346855575561) (lf 113258019799080) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062963875027697804) (lf 6789032397843495747592) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523849841) (lf 774698309066784784)) (node (node (lf 1400995) (lf 954858784151830574) (lf 1400995) (lf 1400995)) (node (lf 2023641) (lf 9002812830075578630164) (lf 2023641) (lf 2023641)) (lf 3490133) (lf 711652307498156056)) (node (node (lf 31339638579237) (lf 1116992771199598646) (lf 31339638579237) (lf 31339638579237)) (lf 16443547845) (lf 954852741804097566) (lf 7527172385566955733016))) (node (node (node (lf 13221568645) (lf 8855337962174994251806) (lf 13221568645) (lf 13221568645)) (node (lf 860289795624386718) (lf 9150539933640156676168) (lf 860289795624386718) (lf 860289795624386718)) (lf 136905641320661) (lf 131952335093872)) (node (node (lf 2080579607) (lf 918828887084269612) (lf 2080579607) (lf 2080579607)) (node (lf 936862535504150670) (lf 8707601867903835865096) (lf 936862535504150670) (lf 936862535504150670)) (lf 3522833) (lf 1116971880478572560)) (node (node (lf 57728186064937) (lf 1116988373421981742) (lf 57728186064937) (lf 57728186064937)) (node (lf 1777865) (lf 9002839860469435924516) (lf 1777865) (lf 1777865)) (lf 3375485) (lf 918817891967893528)) (node (node (lf 105015777091735) (lf 954865381221597242) (lf 105015777091735) (lf 105015777091735)) (lf 136905372803273) (lf 94568939749420) (lf 9371873814539030609944))) (node (node (node (lf 40134926016521) (lf 954849990743326750) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412634141899923931268) (lf 9150666036628746534988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121131113) (lf 9150269686876188377104)) (node (node (lf 3959676955) (lf 8855337969871575646252) (lf 3959676955) (lf 3959676955)) (node (lf 14027432137) (lf 8781695088973470040072) (lf 14027432137) (lf 14027432137)) (lf 3359031) (lf 927820693310537744)) (node (node (lf 59926403915789) (lf 136347495432244) (lf 59926403915789) (lf 59926403915789)) (lf 2056403) (lf 954852740864573456) (lf 8855220865286147522584)) (node (node (lf 31339638497305) (lf 9371873833230728282170) (lf 31339638497305) (lf 31339638497305)) (lf 68726792233005) (lf 107214866481210) (lf 6420241643651337650206))) (node (node (node (lf 43431850270731) (lf 1080958476085461032) (lf 43431850270731) (lf 43431850270731)) (node (lf 114912455598217) (lf 9150666041026793046100) (lf 114912455598217) (lf 114912455598217)) (lf 16846315707) (lf 783705503087001616)) (node (node (lf 86441664369572064459407374) (lf 1080958476891324460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 102762974708232082422267924) (lf 6494001589552452780046) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3539273) (lf 7822347307946563190800)) (node (node (lf 62125695688721) (lf 1080977167783411764) (lf 62125695688721) (lf 62125695688721)) (lf 1704096) (lf 918841536568459288) (lf 837753097870065688)) (node (node (lf 11585104751532957843482) (lf 927853678659469376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 132507192058031) (lf 116561319460928) (lf 86865713987614)))) (node (node (node (node (lf 1597573) (lf 9371783745845017919518) (lf 1597573) (lf 1597573)) (node (lf 69823216705567) (lf 139646433460288) (lf 69823216705567) (lf 69823216705567)) (lf 132507191877809) (lf 1080977171206242382)) (node (node (lf 10035389090457605750792) (lf 6715398563727063498796) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100949364644900102929465414) (lf 6124958618387998687240) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523751489) (lf 7527055287578597376016)) (node (node (lf 30239724216359) (lf 7600959373956556062766) (lf 30239724216359) (lf 30239724216359)) (node (lf 2023575) (lf 1044936279357980728) (lf 2023575) (lf 2023575)) (lf 3473751) (lf 7600770210677578252312)) (node (node (lf 64324987412517) (lf 8855355989767643299894) (lf 64324987412517) (lf 64324987412517)) (lf 16040927463) (lf 89620801880094) (lf 900803496679899160))) (node (node (node (lf 13221798021) (lf 7600977379558972555294) (lf 13221798021) (lf 13221798021)) (node (lf 4362592305) (lf 1080973870054113352) (lf 4362592305) (lf 4362592305)) (lf 134706416615636) (lf 1144050657881211000)) (node (node (lf 12282175639) (lf 819749698503360556) (lf 12282175639) (lf 12282175639)) (node (lf 62127843434573) (lf 6789194527430081380360) (lf 62127843434573) (lf 62127843434573)) (lf 3473689) (lf 7822239221555506102288)) (node (node (lf 8633913991695816810658) (lf 100063880069172) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16711884953) (lf 7231916403891613597738) (lf 16711884953) (lf 16711884953)) (lf 3506557) (lf 1116976278524985368)) (node (node (lf 9076653868811560468630) (lf 1144016568389730362) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040960235) (lf 1144021519413788718) (lf 1080947481775046680))) (node (node (node (lf 900799099506311300) (lf 9372026940224896368670) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15503843527) (lf 9372062994310682837068) (lf 15503843527) (lf 15503843527)) (lf 136905775554793) (lf 6346391609265000529936)) (node (node (lf 10671579275) (lf 8855355984270085161004) (lf 10671579275) (lf 10671579275)) (node (lf 14027399313) (lf 6789140486433576091660) (lf 14027399313) (lf 14027399313)) (lf 3359035) (lf 79173159223312)) (node (node (lf 8707655931444491223180) (lf 927851479636181044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2056347) (lf 1116999919636250640) (lf 918817891967991832)) (node (node (lf 66524816023593) (lf 1080966173472718906) (lf 66524816023593) (lf 66524816023593)) (lf 1080994218402152652) (lf 1080966176089964602) (lf 9150359766565317345310))) (node (node (node (lf 43433863667727) (lf 1080959575597105192) (lf 43433863667727) (lf 43433863667727)) (node (lf 5302231115) (lf 9372062998708729348180) (lf 5302231115) (lf 5302231115)) (lf 14020088513050675347548) (lf 918813493921382416)) (node (node (lf 855771900802187406) (lf 1144008871808827436) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1098995421161226388) (lf 6567833601843698991118) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490125) (lf 8855391997673941401616)) (node (node (lf 62126769446953) (lf 1080980466318344244) (lf 62126769446953) (lf 62126769446953)) (lf 1876163) (lf 89620399226904) (lf 8855274908481676066840)) (node (node (lf 105015911211163) (lf 112158508154944) (lf 105015911211163) (lf 105015911211163)) (lf 140203773485263) (lf 13087244352) (lf 954849988058710046)))) (node (node (node (node (lf 1597575) (lf 954849988058808350) (lf 1597575) (lf 1597575)) (node (lf 105015911309471) (lf 918844283468480584) (lf 105015911309471) (lf 105015911309471)) (lf 16443662515) (lf 113262784905294)) (node (node (lf 97317584773263) (lf 7527055302971760164908) (lf 97317584773263) (lf 97317584773263)) (node (lf 100949364644899552838074382) (lf 7674485120582419595272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121098305) (lf 9150368766067990708240)) (node (node (lf 1035923583015338118) (lf 918829989817319470) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8120901717) (lf 6494019616045590200356) (lf 8120901717) (lf 8120901717)) (lf 3539291) (lf 711652312329994264)) (node (node (lf 64325255864341) (lf 927841587118587958) (lf 64325255864341) (lf 64325255864341)) (lf 1908841) (lf 107213926793256) (lf 8855355973274968883224))) (node (node (node (lf 13355786375) (lf 9371864810638310735902) (lf 13355786375) (lf 13355786375)) (node (lf 1630403) (lf 1144024264971616328) (lf 1630403) (lf 1630403)) (lf 17114800375) (lf 6420151563962208682000)) (node (node (lf 6715326495144419672198) (lf 900814488306450476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62127843434513) (lf 7231952413996934955016) (lf 62127843434513) (lf 62127843434513)) (lf 3440927) (lf 7379535378184181071888)) (node (node (lf 26941055131661) (lf 1116994970222805044) (lf 26941055131661) (lf 26941055131661)) (node (lf 761883) (lf 8707691961886615994416) (lf 761883) (lf 761883)) (lf 89619861766160) (lf 7379472332187444281368)) (node (node (lf 66524279136309) (lf 900822188377571386) (lf 66524279136309) (lf 66524279136309)) (lf 16040943819) (lf 13087244340) (lf 1143997876692549656))) (node (node (node (lf 11476787339) (lf 783720896249823272) (lf 11476787339) (lf 11476787339)) (node (lf 57729259986953) (lf 954876379022393422) (lf 57729259986953) (lf 57729259986953)) (lf 1121531562716496056) (lf 7379409277394614468624)) (node (node (lf 1319061) (lf 8855364991469339918380) (lf 1319061) (lf 1319061)) (node (lf 1745107) (lf 8707628891700623392780) (lf 1745107) (lf 1745107)) (lf 3473729) (lf 900799098633388048)) (node (node (lf 105015240155279) (lf 109959484866612) (lf 105015240155279) (lf 105015240155279)) (lf 8389369933) (lf 878288798956634136) (lf 1116976278525083672)) (node (node (lf 12416630936) (lf 1144016568390221882) (lf 12416630936) (lf 12416630936)) (lf 1080994217999302828) (lf 107214866972730) (lf 6862972508620426952734))) (node (node (node (lf 113811198828687) (lf 1080963973643681832) (lf 113811198828687) (lf 113811198828687)) (node (lf 100344827939109294114947140) (lf 1144046255204171888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 115457101795695841518534718) (lf 1143993478645350416)) (node (node (lf 10805829785) (lf 6863008546213539004462) (lf 10805829785) (lf 10805829785)) (node (lf 729111) (lf 8707664921597154050062) (lf 729111) (lf 729111)) (lf 3440975) (lf 9150666003643397701648)) (node (node (lf 97318457409680) (lf 1144046255204073524) (lf 97318457409680) (lf 97318457409680)) (lf 1925315) (lf 878297595452440606) (lf 900803493190172696)) (node (node (lf 1564735) (lf 1117005965339246656) (lf 1564735) (lf 1564735)) (lf 140203773255855) (lf 1080973872671359048) (lf 1144001175226843166)))) (node (node (node (node (lf 1597587) (lf 1144001175226941470) (lf 1597587) (lf 1597587)) (node (lf 105015642808479) (lf 9150512912042392404040) (lf 105015642808479) (lf 105015642808479)) (lf 68727597867093) (lf 116559172304980)) (node (node (lf 1220629) (lf 9150368781461153497132) (lf 1220629) (lf 1220629)) (node (lf 131405666967695) (lf 792721504474628104) (lf 131405666967695) (lf 131405666967695)) (lf 3408145) (lf 900799095143563280)) (node (node (lf 26940786663433) (lf 8855392014166615818286) (lf 26940786663433) (lf 26940786663433)) (node (lf 8120901657) (lf 8707655926492527198244) (lf 8120901657) (lf 8120901657)) (lf 3408249) (lf 819738698689347608)) (node (node (lf 93696104730989123407855654) (lf 9372026953419035902006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 136905372803303) (lf 13087244328) (lf 7822347312344609701912))) (node (node (node (lf 13356032135) (lf 927828392979054622) (lf 13356032135) (lf 13356032135)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (lf 17114783975) (lf 7379382255796850196496)) (node (node (lf 10330573028832560988180) (lf 1080958476085624876) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 14027448525) (lf 8560172030501967134728) (lf 14027448525) (lf 14027448525)) (lf 3211559) (lf 9150422809263519252496)) (node (node (lf 59926403964941) (lf 112155286831156) (lf 59926403964941) (lf 59926403964941)) (node (lf 614427) (lf 9002893914660080746552) (lf 614427) (lf 614427)) (lf 89619861864464) (lf 774702707113295896)) (node (node (lf 66524279136281) (lf 918836586887086138) (lf 66524279136281) (lf 66524279136281)) (lf 1941613) (lf 1080963977066709046) (lf 918821190502776862))) (node (node (node (lf 11610988683) (lf 900814488306286632) (lf 11610988683) (lf 11610988683)) (node (lf 99135754527527676485877768) (lf 9372026966613175435342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523833403) (lf 9150296708473952649232)) (node (node (lf 10551960965571011592206) (lf 8855392013067104190508) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1744981) (lf 8707745985290935238668) (lf 1744981) (lf 1744981)) (lf 3375433) (lf 8855355968876922372112)) (node (node (lf 35737416622121) (lf 1117004865827602484) (lf 35737416622121) (lf 35737416622121)) (lf 14564335777) (lf 878304192119652376) (lf 7822239225953552613400)) (node (node (lf 1531963) (lf 1080973869248479296) (lf 1531963) (lf 1531963)) (lf 69826438094895) (lf 112161125400640) (lf 7600842271570151194654))) (node (node (node (lf 7600842271574581174410) (lf 131948912050216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 100344827939109294114897932) (lf 1098979471933562936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204511707326) (lf 7379472327789397770256)) (node (node (lf 319523) (lf 837765196524503086) (lf 319523) (lf 319523)) (node (lf 581655) (lf 6567779561946705330196) (lf 581655) (lf 581655)) (lf 3375445) (lf 9372062961325334003728)) (node (node (lf 32439284441139) (lf 8855274924974350483510) (lf 32439284441139) (lf 32439284441139)) (lf 16443580645) (lf 107212987432990) (lf 1080947480969347096)) (node (node (lf 69823350956091) (lf 1117009263874179136) (lf 69823350956091) (lf 69823350956091)) (lf 7584211049) (lf 1144024269602144328) (lf 8855256897381701435422))))) (node (node (node (node (node (lf 1138821) (lf 7822257243650597011486) (lf 1138821) (lf 1138821)) (node (lf 69823350956063) (lf 1144046255204073536) (lf 69823350956063) (lf 69823350956063)) (lf 132507192107217) (lf 1117004870861127756)) (node (node (lf 44531361898509) (lf 1117024657037197352) (lf 44531361898509) (lf 44531361898509)) (node (lf 1062962225558880396) (lf 8707493781512778776584) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523849793) (lf 9371720687753653223440)) (node (node (lf 1466531) (lf 1080959575597252654) (lf 1466531) (lf 1466531)) (node (lf 1777815) (lf 9002839851673342902292) (lf 1777815) (lf 1777815)) (lf 3539285) (lf 711652308303462424)) (node (node (lf 31339638579221) (lf 100063880151094) (lf 31339638579221) (lf 31339638579221)) (lf 16443547813) (lf 1080953531370700830) (lf 7600959361861928157208))) (node (node (node (lf 13221601413) (lf 9150485867354883948574) (lf 13221601413) (lf 13221601413)) (node (lf 1144019321196232862) (lf 954873080487510088) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 136905641205973) (lf 131954482577520)) (node (node (lf 3691192343) (lf 1080958476085526572) (lf 3691192343) (lf 3691192343)) (node (lf 1071970524325265550) (lf 8781388844198808289288) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3375385) (lf 79173159125008)) (node (node (lf 57727649128457) (lf 100059853537332) (lf 57727649128457) (lf 57727649128457)) (node (lf 2040025) (lf 8781695104366632828964) (lf 2040025) (lf 2040025)) (lf 3391869) (lf 927825091356852248)) (node (node (lf 135802505339063) (lf 1080966172667019322) (lf 135802505339063) (lf 135802505339063)) (lf 1117024664621465828) (lf 107213927448620) (lf 8855392002071987912728))) (node (node (node (lf 40134926082057) (lf 9371900839435329765406) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412670170696942895236) (lf 1080976069077368908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121131065) (lf 684626316519211024)) (node (node (lf 1302683) (lf 9150485875051465343020) (lf 1302683) (lf 1302683)) (node (lf 16174948557) (lf 8781713103371979554824) (lf 16174948557) (lf 16174948557)) (lf 3408183) (lf 954842291477413904)) (node (node (lf 11879686309) (lf 8322023476) (lf 11879686309) (lf 11879686309)) (lf 1728667) (lf 954870333050617872) (lf 783709906368053272)) (node (node (lf 66524279119913) (lf 8855392020763685584954) (lf 66524279119913) (lf 66524279119913)) (lf 132507057873101) (lf 900827140340645946) (lf 774706001621647390))) (node (node (node (lf 25840603766799) (lf 1116987273641295912) (lf 25840603766799) (lf 25840603766799)) (node (lf 8560262142083443769540) (lf 1080980467123880020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144052310303654074) (lf 837748699420753936)) (node (node (lf 105014166282383) (lf 9372026947921477763116) (lf 105014166282383) (lf 105014166282383)) (node (lf 1098997070630109380) (lf 7010510423617259749390) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3375437) (lf 8855364976076177129488)) (node (node (lf 35737416605713) (lf 1117005965339246644) (lf 35737416605713) (lf 35737416605713)) (lf 14497218720) (lf 927848735823216664) (lf 7379535382582227583000)) (node (node (lf 12819325107) (lf 954875276826345536) (lf 12819325107) (lf 12819325107)) (lf 140203907735759) (lf 131954482479168) (lf 900806791724957726)))) (node (node (node (node (lf 1138823) (lf 900806791725056030) (lf 1138823) (lf 1138823)) (node (lf 34638307647519) (lf 7600977402648716738632) (lf 34638307647519) (lf 34638307647519)) (lf 132507057660081) (lf 1080977173353726030)) (node (node (lf 10035389090457605734408) (lf 6862972516317008347180) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 100948774286038799349235726) (lf 6493893499862860808200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389599345) (lf 7600842263873569800208)) (node (node (lf 88859811084653856798556166) (lf 8855337970971087274030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1108004269683425430) (lf 1098979474886524984) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3539287) (lf 7822131139562495524888)) (node (node (lf 64324987412501) (lf 9150503894947532996662) (lf 64324987412501) (lf 64324987412501)) (lf 16040911047) (lf 107212987924510) (lf 9371846792941266337816))) (node (node (node (lf 2617319431) (lf 7822338308443889827870) (lf 2617319431) (lf 2617319431)) (node (lf 4362543153) (lf 9372026963314640552008) (lf 4362543153) (lf 4362543153)) (lf 136355885383892) (lf 139651063988348)) (node (node (lf 10671546515) (lf 837764092986343468) (lf 10671546515) (lf 10671546515)) (node (lf 44535523155985) (lf 8560081958509419560968) (lf 44535523155985) (lf 44535523155985)) (lf 3522841) (lf 8855256889685120040976)) (node (node (lf 8633913991695749628042) (lf 1144014369366392884) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778333) (lf 8707655929791062081578) (lf 778333) (lf 778333)) (lf 3383707) (lf 83571205537816)) (node (node (lf 1515577) (lf 7822320309438543102010) (lf 1515577) (lf 1515577)) (lf 16846266603) (lf 113260637044788) (lf 9372026936926361485336))) (node (node (node (lf 900803497552822404) (lf 1116979577328959518) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8486430125394151096454) (lf 1144026463994871884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905641238713) (lf 6420178585559972954128)) (node (node (lf 12550660251) (lf 9150503889449974857772) (lf 12550660251) (lf 12550660251)) (node (lf 16174948497) (lf 8707601870102859120652) (lf 16174948497) (lf 16174948497)) (lf 3391803) (lf 1143993478645547024)) (node (node (lf 61026049810471) (lf 954873077803057204) (lf 61026049810471) (lf 61026049810471)) (lf 137453047988378) (lf 89619862355984) (lf 927825091356950552)) (node (node (lf 66524816023577) (lf 9372026955618059157562) (lf 66524816023577) (lf 66524816023577)) (lf 8855504637150434525356) (lf 1080971125435793466) (lf 774706005648179230))) (node (node (node (lf 96217938927759) (lf 95665833492520) (lf 96217938927759) (lf 96217938927759)) (node (lf 13893214411) (lf 1144030862041382996) (lf 13893214411) (lf 13893214411)) (lf 2089087) (lf 927820693310341136)) (node (node (lf 855771900802154638) (lf 918829986595897390) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 729171) (lf 7010555459613533536270) (lf 729171) (lf 729171)) (lf 3539277) (lf 9150539902853831098384)) (node (node (lf 62125695639569) (lf 116556554731572) (lf 62125695639569) (lf 62125695639569)) (lf 1990887) (lf 107212585271320) (lf 9150422813661565763608)) (node (node (lf 138001528610987) (lf 1144026463994478656) (lf 138001528610987) (lf 138001528610987)) (lf 140203773485231) (lf 139651063988288) (lf 1080950779504132126)))) (node (node (node (node (lf 1204363) (lf 1080950779504230430) (lf 1204363) (lf 1204363)) (node (lf 140200551866551) (lf 9371864833728054919240) (lf 140200551866551) (lf 140200551866551)) (lf 16846315699) (lf 1144027568137027662)) (node (node (lf 114909770817673) (lf 7600842279266732589100) (lf 114909770817673) (lf 114909770817673)) (node (lf 131405666967755) (lf 8559928836122088685576) (lf 131405666967755) (lf 131405666967755)) (lf 3514795) (lf 783705508321542160)) (node (node (lf 8486322024707295297670) (lf 7822347324439237607470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973385241) (lf 6789167521225479897124) (lf 5973385241) (lf 5973385241)) (lf 3514795) (lf 9371657641756916432920)) (node (node (lf 64324987297813) (lf 954863184882860086) (lf 64324987297813) (lf 64324987297813)) (lf 66528037642313) (lf 107214866432040) (lf 9150503878454858579992))) (node (node (node (lf 10134610055) (lf 7822347315643144585246) (lf 10134610055) (lf 10134610055)) (node (lf 1663171) (lf 7822347340931912024140) (lf 1663171) (lf 1663171)) (lf 16712130791) (lf 684626311687372816)) (node (node (lf 1253401) (lf 918828887084367916) (lf 1253401) (lf 1253401)) (node (lf 44535388905489) (lf 7674674271766769500168) (lf 44535388905489) (lf 44535388905489)) (lf 3473695) (lf 7600896307069098344464)) (node (node (lf 59926672416811) (lf 102262903357492) (lf 59926672416811) (lf 59926672416811)) (node (lf 680011) (lf 9002839867066505691184) (lf 680011) (lf 680011)) (lf 107212047810576) (lf 7600833261072361553944)) (node (node (lf 35737953558553) (lf 9371846811632964010042) (lf 35737953558553) (lf 35737953558553)) (lf 16040943787) (lf 878304194132918326) (lf 774706000279437342))) (node (node (node (lf 13624270987) (lf 94561490010152) (lf 13624270987) (lf 13624270987)) (node (lf 57729259970569) (lf 9371900865823608832078) (lf 57729259970569) (lf 57729259970569)) (lf 2056315) (lf 7526983229984559317008)) (node (node (lf 1319053) (lf 9150512896649229615148) (lf 1319053) (lf 1319053)) (node (lf 1728707) (lf 6789194529629104635916) (lf 1728707) (lf 1728707)) (lf 3506497) (lf 9371846788543219826704)) (node (node (lf 105015105904783) (lf 1144024264971190324) (lf 105015105904783) (lf 105015105904783)) (lf 778319) (lf 878297595049787416) (lf 83571205636120)) (node (node (lf 16644513974) (lf 918844280247222336) (lf 16644513974) (lf 16644513974)) (lf 1957999) (lf 1144021520219095098) (lf 783713200876404766))) (node (node (node (lf 6420178585566483398790) (lf 109955995140136) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 100344237589254090412032012) (lf 1144050653250683000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140204578824383) (lf 6420241635954756255760)) (node (node (lf 10805829777) (lf 8855256906177794457646) (lf 10805829777) (lf 10805829777)) (node (lf 680007) (lf 9002839848374808018958) (lf 680007) (lf 680007)) (lf 3457359) (lf 1080943083728535568)) (node (node (lf 1080961229026328720) (lf 136347764326452) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1990851) (lf 89620801290270) (lf 918817891968090136)) (node (node (lf 35738356244535) (lf 113258019799104) (lf 35738356244535) (lf 35738356244535)) (lf 8855513644349823500462) (lf 1080973874818842696) (lf 6863008537417445982238)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527172388865490616350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 140200551833775) (lf 927851482723237960) (lf 140200551833775) (lf 140200551833775)) (lf 68727597867061) (lf 116561319788628)) (node (node (lf 46732801155093) (lf 783720901484331052) (lf 46732801155093) (lf 46732801155093)) (node (lf 131405532717199) (lf 828750301493657608) (lf 131405532717199) (lf 131405532717199)) (lf 3440913) (lf 918813493921480720)) (node (node (lf 57727649128487) (lf 9150539919346505515054) (lf 57727649128487) (lf 57727649128487)) (node (lf 1777877) (lf 6789203550022498926628) (lf 1777877) (lf 1777877)) (lf 3449251) (lf 837753097467265048)) (node (node (lf 93696104730989123407855638) (lf 1116992771468492854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 136904835915977) (lf 139651063988264) (lf 8855364980474223640600))) (node (node (node (lf 1122313) (lf 9371873817837565493278) (lf 1122313) (lf 1122313)) (node (lf 125908377247941) (lf 9150539935839179931724) (lf 125908377247941) (lf 125908377247941)) (lf 17114783927) (lf 7526956208386795044880)) (node (node (lf 84628054252196339615170568) (lf 1116987273641459756) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 14027448521) (lf 8707745983091911983112) (lf 14027448521) (lf 14027448521)) (lf 3195179) (lf 837748703850086416)) (node (node (lf 26941055082509) (lf 113254932676660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1007643) (lf 8707800052675719594040) (lf 1007643) (lf 1007643)) (lf 107212047908880) (lf 9371720692151699734552)) (node (node (lf 35737953542185) (lf 7822347331036307374138) (lf 35737953542185) (lf 35737953542185)) (lf 68727060930637) (lf 1080971125167358006) (lf 1080950779504033822))) (node (node (node (lf 11610988677) (lf 918828887084204072) (lf 11610988677) (lf 11610988677)) (node (lf 99135754527527676485861384) (lf 1117005965608026190) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114816755) (lf 711647914283483152)) (node (node (lf 10551960982613777399830) (lf 9150539918246993887276) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102762974726248130400632900) (lf 6493920524759159963662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3408201) (lf 9150503874056812068880)) (node (node (lf 26941189333009) (lf 112158508154932) (lf 26941189333009) (lf 26941189333009)) (lf 1769680) (lf 89620398735384) (lf 8855256894083166552088)) (node (node (lf 11584834533905444192282) (lf 1117002666804314176) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 140203907735787) (lf 112163272884288) (lf 7822203200455068467230))) (node (node (node (lf 7600842271574581174406) (lf 918844280247222312) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 114912724082885) (lf 6051162634893771505672) (lf 114912724082885) (lf 114912724082885)) (lf 140204243271870) (lf 7600833256674315042832)) (node (node (lf 352291) (lf 900815587818078254) (lf 352291) (lf 352291)) (node (lf 974871) (lf 6789140490831622602772) (lf 974871) (lf 974871)) (lf 3391829) (lf 1143993478646038544)) (node (node (lf 837769598262853778) (lf 927841584031465526) (lf 837769598262853778) (lf 837769598262853778)) (lf 15638241477) (lf 900827138461597726) (lf 1116976278525181976)) (node (node (lf 35738356211759) (lf 116556554731584) (lf 35738356211759) (lf 35738356211759)) (lf 7584210993) (lf 954875282128011340) (lf 9150404802561591132190))))) (node (node (node (node (node (lf 1204357) (lf 8855274911780210950174) (lf 1204357) (lf 1204357)) (node (lf 34638576148511) (lf 136347764326464) (lf 34638576148511) (lf 34638576148511)) (lf 132507192107185) (lf 112163273277516)) (node (node (lf 44531361882121) (lf 131949717749800) (lf 44531361882121) (lf 44531361882121)) (node (lf 1062963875027648652) (lf 5460875831733246869512) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523817073) (lf 783705504295010320)) (node (node (lf 94569074278532) (lf 1116988373153087534) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728663) (lf 8707745989688981749780) (lf 1728663) (lf 1728663)) (lf 3359063) (lf 7379409281792660979736)) (node (node (lf 64325255864371) (lf 1144014369366474806) (lf 64325255864371) (lf 64325255864371)) (lf 15369543845) (lf 1080971123556745246) (lf 8855337958876459368472))) (node (node (node (lf 11074183301) (lf 900806795214782494) (lf 11074183301) (lf 11074183301)) (node (lf 1144019320927797406) (lf 9371900862525073948744) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 136355885498596) (lf 1144046259834699888)) (node (node (lf 3691241495) (lf 94566321913900) (lf 3691241495) (lf 3691241495)) (node (lf 1712209) (lf 6272640657369000624136) (lf 1712209) (lf 1712209)) (lf 3408153) (lf 1143993478645448720)) (node (node (lf 32438747504683) (lf 1080963973643681844) (lf 32438747504683) (lf 32438747504683)) (node (lf 1777817) (lf 8781695105466144456742) (lf 1777817) (lf 1777817)) (lf 3416479) (lf 954846689523728408)) (node (node (lf 101717107859607) (lf 1116994970222854202) (lf 101717107859607) (lf 101717107859607)) (lf 1117020816129425608) (lf 878304193596047406) (lf 954846692208443416))) (node (node (node (lf 684626317392527492) (lf 9150666011339979096094) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (lf 8121032761) (lf 9371630615761105649680)) (node (node (lf 1269907) (lf 900814491796176940) (lf 1269907) (lf 1269907)) (node (lf 14027432081) (lf 6272631652368769122316) (lf 14027432081) (lf 14027432081)) (lf 3424567) (lf 1080943082922835984)) (node (node (lf 15906250925) (lf 139646432968756) (lf 15906250925) (lf 15906250925)) (lf 2056395) (lf 1080953530431176720) (lf 83567179104280)) (node (node (lf 66524279119897) (lf 954865383906115642) (lf 66524279119897) (lf 66524279119897)) (lf 132507057823949) (lf 918841538850160698) (lf 7600833264370896437278))) (node (node (node (lf 43432789811215) (lf 94566321848360) (lf 43432789811215) (lf 43432789811215)) (node (lf 7969930299079227113608) (lf 9372026969911710318676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8389566573) (lf 79169132494864)) (node (node (lf 720663361889681550) (lf 1116987273910353964) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 972894631594852500) (lf 8560036925811680657422) (lf 972894631594852500) (lf 972894631594852500)) (lf 3391821) (lf 927820696397660176)) (node (node (lf 62125695672337) (lf 113258019799092) (lf 62125695672337) (lf 62125695672337)) (lf 1925349) (lf 1080971123154092056) (lf 7600896311467144855576)) (node (node (lf 12819325099) (lf 1080976068271767616) (lf 12819325099) (lf 12819325099)) (lf 140203907735727) (lf 136352529055808) (lf 918821190502875166)))) (node (node (node (node (lf 1204359) (lf 918821190502973470) (lf 1204359) (lf 1204359)) (node (lf 69823216672815) (lf 7822338331533634011208) (lf 69823216672815) (lf 69823216672815)) (lf 132506789224625) (lf 1117005970372755534)) (node (node (lf 114908697059469) (lf 783720897457799212) (lf 114908697059469) (lf 114908697059469)) (node (lf 100949364644900102929465358) (lf 6567680476157833232392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389599297) (lf 7822203192758487072784)) (node (node (lf 819750800901554310) (lf 7600977388355065577518) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1777753) (lf 1099005863165591656) (lf 1777753) (lf 1777753)) (lf 3359067) (lf 8855148807692109463576)) (node (node (lf 31339638464533) (lf 7822347328837284118582) (lf 31339638464533) (lf 31339638464533)) (lf 16577781927) (lf 1144021518340046878) (lf 7600977376260437671960))) (node (node (node (lf 9597689991) (lf 8855355976573503766558) (lf 9597689991) (lf 9597689991)) (node (lf 1441187619047669808) (lf 1117002667073142856) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 2023543) (lf 5829855753602429288464)) (node (node (lf 10671546503) (lf 9150422824656682041388) (lf 10671546503) (lf 10671546503)) (node (lf 62127843434569) (lf 6789203534629336137736) (lf 62127843434569) (lf 62127843434569)) (lf 3359007) (lf 819734305340571664)) (node (node (lf 1417261) (lf 900822184887795764) (lf 1417261) (lf 1417261)) (node (lf 761931) (lf 8707691958588081111082) (lf 761931) (lf 761931)) (lf 3539327) (lf 6420241640352802766872)) (node (node (lf 35737953558581) (lf 8855337977568157040698) (lf 35737953558581) (lf 35737953558581)) (lf 15906726091) (lf 131954482479156) (lf 1116976278794076184))) (node (node (node (lf 900803498022609030) (lf 9372062969021915398174) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57729259987013) (lf 8855392031758801862734) (lf 57729259987013) (lf 57729259987013)) (lf 1121531563521933528) (lf 711647909451644944)) (node (node (lf 10805797005) (lf 918828890305691692) (lf 10805797005) (lf 10805797005)) (node (lf 8855378520966094717072) (lf 6494019602851450667020) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3375425) (lf 7527172381168909221904)) (node (node (lf 61026049810447) (lf 1080973869248479284) (lf 61026049810447) (lf 61026049810447)) (lf 6241820749) (lf 107212048400400) (lf 954846689523826712)) (node (node (lf 66524279021593) (lf 1116994970491748410) (lf 66524279021593) (lf 66524279021593)) (lf 1080994218401956012) (lf 1116999922454822970) (lf 9371720695450234617886))) (node (node (node (lf 96217938911371) (lf 4295393320) (lf 96217938911371) (lf 96217938911371)) (node (lf 13758980235) (lf 1117024657305698416) (lf 13758980235) (lf 13758980235)) (lf 8523800687) (lf 1080943082922639376)) (node (node (lf 855771350710796430) (lf 1080959575597154350) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 778329) (lf 8707655914397899292686) (lf 778329) (lf 778329)) (lf 3359055) (lf 954842294161932304)) (node (node (lf 62126769446929) (lf 1117024657037197364) (lf 62126769446929) (lf 62126769446929)) (lf 1892547) (lf 1144021517937393688) (lf 837753101896597528)) (node (node (lf 1532077) (lf 954876376337989696) (lf 1532077) (lf 1532077)) (lf 140203773452495) (lf 918844288233209928) (lf 1116979577059967006)))) (node (node (node (node (lf 1335435) (lf 1116979577060065310) (lf 1335435) (lf 1335435)) (node (lf 140200551866543) (lf 7822347338732888768584) (lf 140200551866543) (lf 140200551866543)) (lf 9224480056519836713138) (lf 1080980471888609364)) (node (node (lf 12013707411) (lf 7822203208151649861676) (lf 12013707411) (lf 12013707411)) (node (lf 114912858300559) (lf 9002650693891923230728) (lf 114912858300559) (lf 114912858300559)) (lf 3547567) (lf 837748699420852240)) (node (node (lf 22542605918217) (lf 8855364992568851546158) (lf 22542605918217) (lf 22542605918217)) (node (lf 8120901705) (lf 8707628904894762926116) (lf 8120901705) (lf 8120901705)) (lf 3482023) (lf 774702701744554008)) (node (node (lf 11363716797751741530132) (lf 9150666024534118629430) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 62129453998121) (lf 13086752808) (lf 918817895189413912))) (node (node (node (lf 13355835527) (lf 8855364983772758523934) (lf 13355835527) (lf 13355835527)) (node (lf 1613893) (lf 927853681746493516) (lf 1613893) (lf 1613893)) (lf 16712130743) (lf 6862873421732043227152)) (node (node (lf 10330428896601853558792) (lf 927836086473326636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 62127843418129) (lf 8707691939896383438856) (lf 62127843418129) (lf 62127843418129)) (lf 3490079) (lf 7822257235954015617040)) (node (node (lf 24741897609229) (lf 1144016568389681204) (lf 24741897609229) (lf 24741897609229)) (node (lf 679963) (lf 8707746005082144538672) (lf 679963) (lf 679963)) (lf 878301992559493136) (lf 8855211858086892765208)) (node (node (lf 66524816023607) (lf 8855355991966666555450) (lf 66524816023607) (lf 66524816023607)) (lf 16846250155) (lf 900827140072210486) (lf 86865713889310))) (node (node (node (lf 13624500363) (lf 837764092583575592) (lf 13624500363) (lf 13624500363)) (node (lf 99135754527527676485877828) (lf 9150666037728258162766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8523849851) (lf 7822131135164449013776)) (node (node (lf 87971266199692) (lf 927836089560449068) (lf 87971266199692) (lf 87971266199692)) (node (lf 1990867) (lf 8707655913298387664908) (lf 1990867) (lf 1990867)) (lf 3522881) (lf 7600977371862391160848)) (node (node (lf 8781442908838841073806) (lf 927853678659469364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1040479) (lf 89620398637080) (lf 819738699360550936)) (node (node (lf 136351858475160) (lf 927851479636181056) (lf 136351858475160) (lf 136351858475160)) (lf 69826572574799) (lf 109962102112320) (lf 7379481342685233922078))) (node (node (node (lf 7600770206283894702214) (lf 112155286831144) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100344827885064449117683724) (lf 950356287525617672) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140204511772910) (lf 774698304234946576)) (node (node (lf 1319065) (lf 819750798014988334) (lf 1319065) (lf 1319065)) (node (lf 679959) (lf 8781505941087655018510) (lf 679959) (lf 679959)) (lf 3490127) (lf 9372026932528314974224)) (node (node (lf 131953275027600) (lf 1144050653250650164) (lf 131953275027600) (lf 131953275027600)) (lf 8929278100447367282850) (lf 878304192522305566) (lf 927825091357048856)) (node (node (lf 35738356244527) (lf 1144027563506122816) (lf 35738356244527) (lf 35738356244527)) (lf 9372022478413690945710) (lf 1117002671837872200) (lf 819741997895434270)))) (node (node (node (node (lf 9463472261) (lf 7600959365160463040542) (lf 9463472261) (lf 9463472261)) (node (lf 140200551833759) (lf 9371873840927309676616) (lf 140200551833759) (lf 140200551833759)) (lf 66528305913909) (lf 1144030866671910996)) (node (node (lf 954846693886673028) (lf 9371729710346070769708) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 131405532684431) (lf 882793497022201864) (lf 131405532684431) (lf 131405532684431)) (lf 3457297) (lf 927820693310439440)) (node (node (lf 57727112241161) (lf 9150666020136072118318) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564368585) (lf 9002812838871671652388) (lf 14564368585) (lf 14564368585)) (lf 3539321) (lf 83567179005976)) (node (node (lf 101717107957911) (lf 900822184887844922) (lf 101717107957911) (lf 101717107957911)) (lf 136905372803301) (lf 1080958479508570156) (lf 9150512885654113337368))) (node (node (node (lf 22541666230281) (lf 8855392005370522796062) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412670172896167502018) (lf 954875279510765644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2039929) (lf 7600743184681767469072)) (node (node (lf 10330573028832560988168) (lf 94566322012204) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16174948559) (lf 8560226073697495678984) (lf 16174948559) (lf 16174948559)) (lf 3375413) (lf 900799095143661584)) (node (node (lf 59926672416805) (lf 116553870213172) (lf 59926672416805) (lf 59926672416805)) (node (lf 104576584825608356753915930) (lf 9003074058645175894072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 918841536031588368) (lf 783709902341521432)) (node (node (lf 35737953542169) (lf 8855364999165921312826) (lf 35737953542169) (lf 35737953542169)) (lf 68727060930605) (lf 1144021519950659638) (lf 86869740421150))) (node (node (node (lf 13758734477) (lf 927836086473162792) (lf 13758734477) (lf 13758734477)) (node (lf 114912455614661) (lf 9372062995410194464846) (lf 114912455614661) (lf 114912455614661)) (lf 17114816747) (lf 9371657637358869921808)) (node (node (lf 10551960982613777399822) (lf 954857687324721196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 102762089264516544363790356) (lf 8707529813608332689422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3424585) (lf 918813497142902800)) (node (node (lf 35737416622097) (lf 1144026463994478644) (lf 35737416622097) (lf 35737416622097)) (lf 14497218720) (lf 107212584779800) (lf 9150404799263056248856)) (node (node (lf 11585104751532957909034) (lf 109959484866624) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 132507192090799) (lf 113260637044800) (lf 8855220868584682405918))) (node (node (node (lf 7600842271574514024582) (lf 927851479636181032) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130306155323589) (lf 6272523563778688778248) (lf 130306155323589) (lf 130306155323589)) (lf 1148555360443678910) (lf 8855211853688846254096)) (node (node (lf 1351843) (lf 918829986595995694) (lf 1351843) (lf 1351843)) (node (lf 103367511432038938879508502) (lf 9002749779680795328532) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3424597) (lf 711652306692849688)) (node (node (lf 1089971177395601554) (lf 954863182198341686) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 16443613413) (lf 918841536971112478) (lf 83571205734424)) (node (node (lf 35738356211743) (lf 1144030862041055296) (lf 35738356211743) (lf 35738356211743)) (lf 7584194665) (lf 954875284275494988) (lf 819742001921966110))))) (node (node (node (node (node (lf 1335429) (lf 837756400431480862) (lf 1335429) (lf 1335429)) (node (lf 34638576082975) (lf 1144050653250650176) (lf 34638576082975) (lf 34638576082975)) (lf 132507192074449) (lf 1144026468625399884)) (node (node (lf 10035389090457605750796) (lf 783720896652492844) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1695823) (lf 6051171642093026263048) (lf 1695823) (lf 1695823)) (lf 8523817025) (lf 7379481334988652527632)) (node (node (lf 125355869642914) (lf 95665833639982) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630359) (lf 882806692772347960) (lf 1630359) (lf 1630359)) (lf 3424599) (lf 7526983234382605828120)) (node (node (lf 29140480991253) (lf 8855337975369133785142) (lf 29140480991253) (lf 29140480991253)) (lf 7449927719) (lf 1116999920575774750) (lf 9150485864056349065240))) (node (node (node (lf 13221666949) (lf 9371846796239801221150) (lf 13221666949) (lf 13221666949)) (node (lf 4362592313) (lf 9150666034429723279432) (lf 4362592313) (lf 4362592313)) (lf 136355885498580) (lf 136352529088632)) (node (node (lf 10671562903) (lf 9150404810258172526636) (lf 10671562903) (lf 10671562903)) (node (lf 44535523156041) (lf 8781397851398063046664) (lf 44535523156041) (lf 44535523156041)) (lf 3424537) (lf 819734301314039824)) (node (node (lf 90068884478223274941366282) (lf 1116992771199516724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711885001) (lf 6789194546121779052586) (lf 16711885001) (lf 16711885001)) (lf 3441021) (lf 1080947480969150488)) (node (node (lf 135802102669479) (lf 102262903406650) (lf 135802102669479) (lf 135802102669479)) (lf 7449960491) (lf 107214061666350) (lf 9150666008041444212760))) (node (node (node (lf 7379382255801213173892) (lf 1080950780309930014) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 5302198343) (lf 1117004866096398412) (lf 5302198343) (lf 5302198343)) (lf 113643491687329514818043960) (lf 711647908646338576)) (node (node (lf 1532059) (lf 9371846803936382615596) (lf 1532059) (lf 1532059)) (node (lf 16174948553) (lf 6493992581253686394892) (lf 16174948553) (lf 16174948553)) (lf 3506487) (lf 1116971880478670864)) (node (node (lf 11611185293) (lf 918844280247222324) (lf 11611185293) (lf 11611185293)) (lf 1663131) (lf 1080971122617221136) (lf 900803493190074392)) (node (node (lf 35737953443865) (lf 9150666026733141884986) (lf 35737953443865) (lf 35737953443865)) (lf 132507057627309) (lf 927848738104918074) (lf 8855211861385427648542))) (node (node (node (lf 43433863553039) (lf 1144008871808172072) (lf 43433863553039) (lf 43433863553039)) (node (lf 1663051) (lf 1117009264142909524) (lf 1663051) (lf 1663051)) (lf 8389501021) (lf 900799095143464976)) (node (node (lf 855771900802187414) (lf 9372062976718496792620) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1098997070630109332) (lf 6494019603950962294798) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3457357) (lf 9371873810140984098832)) (node (node (lf 35737416572945) (lf 1144027563506122804) (lf 35737416572945) (lf 35737416572945)) (lf 1990885) (lf 1116999920173121560) (lf 7822257240352062128152)) (node (node (lf 16845856939) (lf 1117004865827602496) (lf 16845856939) (lf 16845856939)) (lf 132507191861423) (lf 10939760704) (lf 927828389891833886)))) (node (node (node (node (lf 1335431) (lf 927828389891932190) (lf 1335431) (lf 1335431)) (node (lf 69823216607263) (lf 9150503904843137646664) (lf 69823216607263) (lf 69823216607263)) (lf 1085498367919587504) (lf 113260637421646)) (node (node (lf 114908697059465) (lf 7379481350381815316524) (lf 114908697059465) (lf 114908697059465)) (node (lf 100949364644900102929432590) (lf 6789041405042750504968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389533761) (lf 8855220860888101011472)) (node (node (lf 1035927981531652258) (lf 8855355985369596788782) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973385289) (lf 8781397866791225835556) (lf 5973385289) (lf 5973385289)) (lf 3391835) (lf 9150296712871999160344)) (node (node (lf 64325255864357) (lf 8855364996966898057270) (lf 64325255864357) (lf 64325255864357)) (lf 15503777959) (lf 94568939094056) (lf 7822338305145354944536))) (node (node (node (lf 10134560903) (lf 918821193724297246) (lf 10134560903) (lf 10134560903)) (node (lf 1614019) (lf 9372062992111659581512) (lf 1614019) (lf 1614019)) (lf 8121147447) (lf 6346364587667236257808)) (node (node (lf 12282224791) (lf 837764097012875308) (lf 12282224791) (lf 12282224791)) (node (lf 44535523123217) (lf 8707664918298619166728) (lf 44535523123217) (lf 44535523123217)) (lf 3408159) (lf 837748699823554576)) (node (node (lf 26941055131685) (lf 1080966172666970164) (lf 26941055131685) (lf 26941055131685)) (node (lf 1007709) (lf 8707746001783609655338) (lf 1007709) (lf 1007709)) (lf 878288798419763216) (lf 774702703086764056)) (node (node (lf 31339772813337) (lf 9150485882748046737466) (lf 31339772813337) (lf 31339772813337)) (lf 16846282987) (lf 10939760692) (lf 9372062965723380514840))) (node (node (node (lf 900803498022609028) (lf 1144001175227432990) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 40136939708425) (lf 9150539936938691559502) (lf 40136939708425) (lf 40136939708425)) (lf 1121531563521802424) (lf 711647910256951312)) (node (node (lf 1319067) (lf 9371864818334892130348) (lf 1319067) (lf 1319067)) (node (lf 696403) (lf 6789167508031340363788) (lf 696403) (lf 696403)) (lf 3440961) (lf 9150485859658302554128)) (node (node (lf 61026049777679) (lf 1117002666804314164) (lf 61026049777679) (lf 61026049777679)) (lf 8389369941) (lf 1144021517400522768) (lf 1080947480969248792)) (node (node (lf 136901614297241) (lf 9372062984415078187066) (lf 136901614297241) (lf 136901614297241)) (lf 1067481769849749676) (lf 102265521143866) (lf 6715398556030482104350))) (node (node (node (lf 96217938911367) (lf 136347495333928) (lf 96217938911367) (lf 96217938911367)) (node (lf 8634004080183119200394) (lf 9372063014101892137072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523735103) (lf 79173159026704)) (node (node (lf 1319071) (lf 95665833541678) (lf 1319071) (lf 1319071)) (node (lf 974937) (lf 8781442890692871716878) (lf 974937) (lf 974937)) (lf 3408207) (lf 9371900831738748370960)) (node (node (lf 132503030849709) (lf 131949717749812) (lf 132503030849709) (lf 132503030849709)) (lf 1990891) (lf 107212987236382) (lf 9371783742546483036184)) (node (node (lf 1523884) (lf 1080977167783411776) (lf 1523884) (lf 1523884)) (lf 140203773452463) (lf 927851487487967304) (lf 86869740519454)))) (node (node (node (node (lf 1597579) (lf 86869740617758) (lf 1597579) (lf 1597579)) (node (lf 140200551866527) (lf 8855365006862502707272) (lf 140200551866527) (lf 140200551866527)) (lf 2007157) (lf 1117009268907638868)) (node (node (lf 12013723795) (lf 8855220876281263800364) (lf 12013723795) (lf 12013723795)) (node (lf 114912858267791) (lf 8707529810309797806088) (lf 114912858267791) (lf 114912858267791)) (lf 3375377) (lf 79169132593168)) (node (node (lf 57727112241189) (lf 927837189072076846) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973286937) (lf 6789194542823244169252) (lf 5973286937) (lf 5973286937)) (lf 3375481) (lf 83566373699608)) (node (node (lf 93694038668630720082395158) (lf 1080963974449463350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 66527500509225) (lf 113262784528424) (lf 9371864807339775852568))) (node (node (node (lf 11208417415) (lf 9150512888952648220702) (lf 11208417415) (lf 11208417415)) (node (lf 46734412161093) (lf 9371873843126332932172) (lf 46734412161093) (lf 46734412161093)) (lf 17114783987) (lf 684626312492679184)) (node (node (lf 10330573011789929414664) (lf 954857684640202796) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 62127843385361) (lf 7674728314962298044424) (lf 62127843385361) (lf 62127843385361)) (lf 3522847) (lf 8855274904083629555728)) (node (node (lf 59926403964965) (lf 109955995140148) (lf 59926403964965) (lf 59926403964965)) (node (lf 1007691) (lf 9002839868166017318962) (lf 1007691) (lf 1007691)) (lf 878304191582781456) (lf 9150359763266782461976)) (node (node (lf 31339772715033) (lf 9150503897146556252218) (lf 31339772715033) (lf 31339772715033)) (lf 15772246187) (lf 918841538581725238) (lf 900806791724859422))) (node (node (node (lf 42334217707533) (lf 94562295316520) (lf 42334217707533) (lf 42334217707533)) (node (lf 99135164195684672269221896) (lf 1080977168588996686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8389615675) (lf 8855148803294062952464)) (node (node (lf 1302559) (lf 9371873825534146887724) (lf 1302559) (lf 1302559)) (node (lf 1728659) (lf 8707691942095406694412) (lf 1728659) (lf 1728659)) (lf 3547567) (lf 7822338300747308433424)) (node (node (lf 1450033) (lf 1080976068271767604) (lf 1450033) (lf 1450033)) (lf 778271) (lf 878301993096364056) (lf 7600878297068635340824)) (node (node (lf 16644513944) (lf 954873077803057216) (lf 16644513944) (lf 16644513944)) (lf 62129856700463) (lf 109964249595968) (lf 7527055295275178770462))) (node (node (node (lf 7600842263877932630150) (lf 113254932676648) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100344827939109294114947084) (lf 950356287794053132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140204511772862) (lf 774698305040252944)) (node (node (lf 1319057) (lf 8855274920576303972398) (lf 1319057) (lf 1319057)) (node (lf 974919) (lf 7674728318260832927758) (lf 974919) (lf 974919)) (lf 3539279) (lf 1116971880747565072)) (node (node (lf 131953275011216) (lf 139646433460276) (lf 131953275011216) (lf 131953275011216)) (lf 15906709733) (lf 89620801388574) (lf 954846689523925016)) (node (node (lf 35738356244511) (lf 1080980466318344256) (lf 35738356244511) (lf 35738356244511)) (lf 1974385) (lf 109964250021960) (lf 7822239229252087496734)))) (node (node (node (node (lf 10000343173) (lf 7822320294045380313118) (lf 10000343173) (lf 10000343173)) (node (lf 140200551768223) (lf 8855392028460266979400) (lf 140200551768223) (lf 140200551768223)) (lf 68727329169461) (lf 1117024662070427760)) (node (node (lf 1237015) (lf 94562295382060) (lf 1237015) (lf 1237015)) (node (lf 1071971074416656582) (lf 1062937482117349384) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3490065) (lf 1080943082922737680)) (node (node (lf 57727112224777) (lf 1080959576402952238) (lf 57727112224777) (lf 57727112224777)) (node (lf 16711885013) (lf 8707691955289546227748) (lf 16711885013) (lf 16711885013)) (lf 3219847) (lf 900803493189976088)) (node (node (lf 105015777091751) (lf 927843783054721082) (lf 105015777091751) (lf 105015777091751)) (lf 136904835899593) (lf 1080971124496269356) (lf 927825094444171288))) (node (node (node (lf 40133852274697) (lf 9150539910550412492830) (lf 40133852274697) (lf 40133852274697)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121147497) (lf 8855121781696298680336)) (node (node (lf 10330573028832560971784) (lf 1144008871808335916) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 14027448465) (lf 9002947931467330224136) (lf 14027448465) (lf 14027448465)) (lf 3506485) (lf 918813493921579024)) (node (node (lf 59926672416781) (lf 131948912050228) (lf 59926672416781) (lf 59926672416781)) (lf 1728715) (lf 927848735286345744) (lf 7600842268271616311320)) (node (node (lf 66524816023605) (lf 927843786141843514) (lf 66524816023605) (lf 66524816023605)) (lf 62129722466349) (lf 102265520652346) (lf 1144001175226744862))) (node (node (node (lf 1171471) (lf 954857684640038952) (lf 1171471) (lf 1171471)) (node (lf 128107132035269) (lf 1144027563506499662) (lf 128107132035269) (lf 128107132035269)) (lf 17114816699) (lf 774698303698042896)) (node (node (lf 10551960982613777367054) (lf 9150666019036560490540) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102762974726248130400632852) (lf 8707601871202370748430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457353) (lf 9371864802941729341456)) (node (node (lf 62126769446959) (lf 954876376337989684) (lf 62126769446959) (lf 62126769446959)) (lf 1769632) (lf 900827138058944536) (lf 819738703387082776)) (node (node (lf 11585104751532957909018) (lf 1144024264971190336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140203907735783) (lf 113262784528448) (lf 783713204902936606))) (node (node (node (lf 1187857) (lf 109959484866600) (lf 1187857) (lf 1187857)) (node (lf 936861435992506508) (lf 6493884492663606050824) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523849849) (lf 9150359758868735950864)) (node (node (lf 1368227) (lf 927837185984954414) (lf 1368227) (lf 1368227)) (node (lf 1777863) (lf 6789203541226405904404) (lf 1777863) (lf 1777863)) (lf 3473749) (lf 6420178589958019465240)) (node (node (lf 1089973376418857106) (lf 1080963973643763766) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15906676933) (lf 927848736225869854) (lf 1143997876692058136)) (node (node (lf 69823350956087) (lf 1117024657037197376) (lf 69823350956087) (lf 69823350956087)) (lf 7584194609) (lf 1080976071694614604) (lf 9371765731446508404766))))))
set_option maxRecDepth 524288 in
private def p16882 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc5c123826900ca0a2c276852b09b2125c2518259011204845d742e38e5e073c44f81cf064605ec33b88b902d61cbc01e817706b60d7c07787c3014222ac0268a7511620e545558317054a2ebc33c84a70952112c28d85150936137c044825b00ca08d445a82e305722e52455c357054a2d2415d88b3116a09a40328089092e14ac25684ed01b2037c14680c103e20f4c23788ab169622fa5d7c0ef175e02f244fc1c1113d2ebe05087c2975b036419c828a9757003404e4ba984d60a02049c09300992e6e04d8b9a8a530b041ae44e98a52144c2744b81848e09cc12b8b8109c92e9e5c18254974b0d5c05080da971710cc05e44dd8a36137226bc22d16e602f225ac4b5171608b2255c4ab04ae135c2704ba3899a08b25d0c0f310b12e7e1cb8041046e096a0d3c21d034d2e7655484d885bb0b3c16e4b9b883a2dfa5ccc24704b12e5e5548496971f0a941ab8857057a0b0c44688b1116a22cc26c8065048e09a42958b8e911b215c15e88b1167e22d2227c431089d083e107888c972b22cc11b88b68173028405c45018a261402250c4d709412e4e05a8aa78866126a01ac03500ed2a8e5608aa3022e2a9a5c7c4ed05152aa629584ec8cf3073c0268aa90c5f00f40208730817f19e4021862e816b02fc17880b496e710cc267423985a208e259fc397062a010412382af04b1219e0508b7e89870a6403c419b8182066c0ef84c3099714942654865859e08dc16d44c18a561302431c32506bd0fae1f5885e8a0b14ac28282fc90bf10dc21c837490af0b1c190835a89ab135c26a44f38a2a13ca0e7c1cf10c6217c42b4861807e02f242fc48d10c9217621781b1167d216616583608197085c0654855813602da428c191016d1ece161835a896f135c25b44c58a361312219c51b094d073e42b81cf0866219a0e7c1cf10ad163e22e845b06e913ee22f821708f90b9e16882e6879f0b4417141cf89f610c41e78323089a163c23a81cf080e164607b83628b1f10c41e78323089a163c2c8845b16f613ea0bdc0f706bd025604a817a8cbf2d0c05c439d81422e120e7c1cf0f66197c21883cf0b1e16441ce852b09da13ec38a885110aa11d422d8b9490ab10c41e783d307c621741a98067064611341d08859055e091c1474715843e013e1f2847a809b0134000804e873b10c432f81cf0f661c541e7858f0b221334191844d089e06ac11681f108ee11ec22e845b071221941ba839d16e51c560ae8b8f10a2087c23d41cf8cbe10c41e7858f0b22073c38a80a110be117c22d885503ee2e14256852b099a2e4c0b68861172b0c8c2268b7b873a2dea42fc65f039e1c54050843108ee11d40f88b8f10be12b429584cd17270f3c11681ab0646113a0e7c1cf10c92e3e0b6815d10c20f94428485f86ae2e1406f885f10a9073e19480d708620f3c2c78591091e11342278861073a073c5bd82d508b6105423b847507ca078c110485f80c60194428885d042a0fc423e43cf879e2e3438a485b8722214e0d5845089f72dcc43243ef87d60fbc1ba43cf90ae2e3c433858f0b2202cc191886509f6217c210842306b62dcc191843117222dec16182cb08f611d4228845d03a20f3c10d8171081d13ee4298b93062621941a782cf0646105c16f84fb0a4a136c1ad82a505860b1c16582bd10b6216432f885d046e091c01f8256972721945b9885697230f6c1ef8374971f10cc42b4b8d81ea2d425c4c1bd17112dfe18982cf16fd2e2e28984d297130b3c18980a1013602e425184a50a56149425684fb01b60cc416f4211842202bc065443389062192109c21308652e1e060845706ae02940bc820503be132c29284af01b5148e292852290a7026c4294b8586ae07dc06080da970713ec5c0c52509b513f628d84fc96ff0b7c05c8b7d89f614942524b7b88620e641ba845d07b611d25bcc51309692dde256852b09992dce247886081930324073423984720b921c7c1cb063202f21c6c38f071a0c2a219c45f034f10ec23b403981fe10cc0d3830b071e00e2219c0ff021e074c2198b7296eb0df41e74b5b820605ea088c2ff06022d6a01cc03902212dce1c7830a8a3f02f424ac495095512ee01a830a870700e418541078706041a14ec231006a0a741c5824a89730f241d6c3ab075a0d2a1e8c4b90a3e12ea083c0fd020d0e161178029070a09021e6c22f00520e14121417f882205fa082c0fd02090d961e6836507a12dc6503848114092dbe24b8b6d8a5612b25b5c48b090a1244504407b93fe2d8c500407980f2002c03d4b69908a12344234b67891a1bca5b2c48b13b91c662478a2c836b07240da81cb0e312d8e245847f091a280a5b0c6a10dd6107c37b4b5f8d421d4401f894e96bb276c3c381bd129d0afe07b82bf06c12d6e1ac8475068a0a7a5acc51509bd2d5e19082c906b92d560b6815d0e812d4e168831b06152d46191835e85430ae413582a0969f030c07243b18192006a1d7c3b1075e0d2a37fc6ff00ce1c2227ac52509f509ce13482728927124c27a4b4d86420aec1ad4b4b88be11e25a4c2c106b5104e22f841302fd2d1e1d9812a968b02f45a1c4ad0a56128a065c0cb01cd2d060d681f3167f05e40cd432b82f20652176c2cf05da0cac16f4aaf8186039a493caaf124e26040d78940955f1dec3ae81ad0ea1249e0de81b3124d2a5e54b8187155d) (q (ReplayFast.packedGroup 6 0x1456187851484170294105444f8646113a272c0af168d11e618988b688970c6c172443981ea218a212c439086e163c5c8847885372db41ab8457170a030417a844a80a7014c14d43a381ee2d5a164c26906a21392131c03f17a5047e117837306d2109208ec22f04620db41b4832105920e8c1314115822a2a8c08e811f161d109621283ce88c7118c1a544bf861e0c5430b4181831a2c0c0c08afc822b2b045928115164507a60f4834a874308245cf429f846608c414f4329845e08c41d040a986520b4c118843501520c2a1e4c5db046e17821d5c6070bf208dc30e43a987520f241d5847483bb085444f41db83ba0cec0ed43e1864610c45df43dd87ba224c031867a87bb01a4032867287670f841ee8374870f02440a8807885f703045d24199902208dc40540f991fe0194342402b80560e1c07c419783320bec0cb43a987520f221bbc0f506c50ba618784be83270ddc1be844c83230ae41ad418f876604a20c6c193031a2c740c88af8831b063c0c68b0083272cdc57f81931635009601282e887630ec41de83bb11410ec64ad83bf11490cce25984f309620d5c032824702fa0ccc145431d87e22d2a11cc42507020b92074c31d047102b605580eb01d202b41d8465f90be11ea1f5c47707d611e2055c0ab155d131e134828c888f111c2638b888657026c195452981461fea288c0ad0a21149626c825685fb0d4c12382fc8a3b0b141b04447814a111a28cc09b179d0316062826f0695131e5bc84c68a2f2f4407044bf869a08dc2924447840a2172195c34f16fd0b7e1238be2832b0b7c25f819485db12fc195425186060d7a126c001175502760018013013902ee167824d09f2140c27a8505092a146405d8251088d0b86050865f1749093e1a682690a2a0ff4294424d859e0bb4170824f0176128c24a85050a3a0932127c24f04a6141428b844697c700fc53a4be1814a028c3874bdf869a0b7a16ec23705b92f7620e86a297b713f429384688ff702843fd4bcf869e2f3a280c2bd06c112fe28084be97b30b0c1b043a1864e0e841314bcf8146107c5e74bd78006011a5eac03d01112f4e0b0808897a31f0c1474bcf835e2dfa0efc4af0962132c21980b7816e02f40c181de979b2e4423a4bcb84660d2a5e4c3e5169509361268446978f01040444bc585b608d413f4bc3848e019c147429f87c60a7a5e0c16100c602221c4c3890b1d2efe23b847b089e114422e845b07120de41ba4bbd88b610a2105c20b00c6037a5ddc0c11773081c06e433980ca0ce41464aab80ca03621f6c0c115550486090832506be03d409043e987da0fa41ba4bb188ea11dc1e981f117620a3a5dbc24b06152ed6032852a8a4b0b6c292827884e70d34139852505b52ece22b844a976313dc25b80dc97172e2c06c4baf96da03725d6c38104792e9e19b82768047008c11f4b9f80ca0372121c2470a1101be121837f050101b6036806f00352e562188450971f10c423a4b8b85f20a2a5c4c2050182036a19cc33901b12d2618d835e968f08740734aab84122e9253ac0a100ca02dc45fc43309bd22f627084950ced0d8e16383629177091c03284df09ba0962286c09b0a1a22da45cc32106bd22de1a7809b083e0b7a45acb8b09bd22ce17c80bc91630d1414148ab842e227e22f84768a37031c22f851a911b117c42cc47708ea07c41e980df051a1f0e27984b28e5f026c5bf467996fa02d217ec2fd16b2096200fc01f008d096e12d8b8305b5137e25884f109bd0a6e1d7829b04dd19de05181af017914ae123828a8043008411f4529846e0b741388525899213fa28dc47505260d2a28ac34d046e2e9c16e4513864605ea288c0ab00350d8e190836284830e04120442b84d60a7a213c3d7051d0d9e2158367084d143e19c828a8a1b2df405b450b86360d6a284c2690511141e5be82dc89db0c8c1ad44e7803e0084172423b84760f3a272c2a9077609c41448aa909c5137e1a98bac824f0d5c5c4410b835a0caa06ec35701b903e607c810a81f703ec09342e1859e0b82145c35305150b7e16782de85b70b3c16d40e186ae038206cc35701b1037e1ab80de88e30d54238429186a60a42147c353051d0a261a98288851b0d4c146449f8a26127a264c51509cd127628a849c82fb146c0be44118a4a1042256c52509c9112e295844a894f14ac264433d8a220cf2225c50d06791046287833c85fb142417e419d8a160bf20bec50705f9036e052835701b5025e2088097033a05f204ac103012905fe081817e8827040c209441582022d1a11ec22f0479090e117824285ab0b5420a411381fe044a087c0ff021d043607f810c85d30b4417442e585a20b92137c23304dd08fe117823e848308bc120424b8462092a095c101025504a6080812882fb040c0be42e3864214a2107c321169104860e7872f024222ec171885711620e5433b820f06be0d8418182a5111a0af41618b8f09b222d445987c30a560d4c1238269169e13b402f828a841f0e5433b88571162010c18c81cd01de2ebc3e184a3095202845c7852b0a2a0d6c25684df05fe0c6c59f88b7116a083c45982b3173d083e1ab82a104d6017c14f80df07c60f9c10788be872b03dc42c42e3824222ec45c848b1179048639781cf064605ec1af835b0cee03bc152803d0f860d5c17188570f660af445888b3116a) (ReplayFast.packedGroup 6 0x4e4588415596c20d0c053410190ba28144fc841f128103fe07f810102a907860f08a6d12da107c530435d82962b9a137c3af052609ba1a1c41917b9063e1a1872d01ea063a1a1c18f0686226409084ed01ee03bc15287c101420d74444889b110e120c28c8b87113a2254445843108be0b44063834b0a36099c44983dd10b10d7644d8121110e06f40c780ef0f82028407b8673068622642768bf9113a084c4458b85091e12c444b8433058e05ac44743438242123444d42f3807e0e3a0c7c2f317b2063c5a4889511220bcc1b1888f113610645cd84ff16b22d2444a889105e60d8c447823710c61cb418983610a020b2c4498673007e2f4a179c89b16a22fdc44c418f96a22262094c2130252063c23a425b856608dc12d41a5880e2aba01cc0e3070d00de01b81a500710a461e083bb11b1029e05386c2819313a423440a7819219541ab80a701821bb422b8483091a123c37786eb0dd20c8c21487b307a60f941f186d70d1a1b841a8806904d22f9c25784b3082213cc1798290852f064c1e540a78dda2ddc35a86ed014e117c37680c90caa0c8c2188bfb03ba084c34686a9014a123c37487b307c61b5c370806904d2216415284ec819319e460086ea814f1234375403581e20c94057843b043a139405380c906860d7418582970069300624686ec96ef120c377424d843a093233cc3230a8703bc1af454183f608b45bb8678885310c42a1854117f62abc23d86ed0d6a07c4214832316a2044427682c3172a1b8436b81ab04d20d4411684cd053603bc32a44298a82150c5578157081e10c45c7845b064611340c98428955f2dec22d8b8e849b02bc557409d813a093403b446d8182036a0cec247062e02841ab84a3092a2db45548ba504860cd4236819c835b0c8c218844c81b706b425a80da878b0f141ba490389ce0cb2430c09b035e05a2347c45f03dd11ee218847a8cf301a405280de82d70c5c43041698cf20b72095c09b0cf211e2009c01302ce05ac48140138d1e05a4342400d801a004c03b405180a204aa5dbc2f105f2096257dc1bd06550ed657d818b16410e361c68bb6876706d44934129876a04a20b7c16f0766103a131c2b704c52ffe109843b02560ed423a4bfd81de0d8a053c0a701e203aa557c0ef155d2fee22f847497f3120c0904bf78916225a5f3c0c103ee03725e3c43b07e2086c23d4bbd835a08b21cdc39f0736163a551caa916da2f9a1a3c167178d0ce60328b6d15522fbc0f8847b07a60ce211dc423063e08ea154c2a91545014e1a3805285bb0c3c16e40bb862e02ea127c2ad049d0cce157833284b70c3c12d4b81854e2e021bec37d177911c622b8468851b0bdc23840d980ca03641464bf588be2e3a5f9c1bd035e260a5f8c3e5171d214642880bc85130f4c14441b7807a06da4a5c03f129506de0db80bc97df2aa45b680650a1f037c06e82f90a1d06e605080de836306e43a281b10ea92fb60ad808897d705b40ae88f697970b4c5e54281878e0a025c5c163010d0cde5548b6d06760cdc5c54be980d21b925f3c06506730ce417c828e977303040318bb891e3275c450c0a110db07144504425884a11da2dfc0c10b7d070e436871d03861d12436c1c5039a21b238bc1fd11e107260df81c903961c5a5f2c0a503fa037a5f1c1f7040626ca5e9c247054e095a1bfc37f06fa0f3a06cc4f7096e036228bc2ad048e01a428b4bd188ee11d41f28220979f13e416d4517840e0f5c28b4427848e109a5a2c0a1168a0362037c06f04fd247e48f815d02be1bca48fc69302da247a5e4c91700ca1a4a5e2c15d011123c610088f0874303041d04243854e090a5dfc76905ea1e6a5aacb550c62057c31f4bb584ce2f125d9c1cb05c123d610081fd11e901760f783c700ba0a0258dc3e516352ebe5d784cc9757028419544938926134a526c2f514992e9e1238b56973708dc5cd4b9f84d22d2a5cdc311069a0b6a5abc06504d22d5a28ac2bd0a150ad6123851484ef0ad402b8b2904ed2d5e06f87c316950ede1db826e85eb0194134835106ae03040fb845701ba2a9c25782f50821095611a825496970aac1454b47856609a45da4b3780ae0f7259ac3671615100e10a8bc885cf0c6c17341e1880607844b74b2f8566022a594c0871247128427541b9838a06e44914b25892e0222591c497010d2c76368816d14512c6e21d821b08f92c3e21d821b009d09de15a8057077e09da088c3e3057a1404088835a954f0d5c1348065055622dc06c82f3082212ba231c45508ae26a2201c1e1083a298a1b9c37306e208cc231410f880611d2086caa7011100de086810f006e0e32196c31b04830b9c120844a84f30efc0b2805715a909d613a832d04f12c060508aaa95ff10ec23d4afd84d2216230ec3570c3908e611c82e68b770d9c58145b98782015c13b401b8b7216ec00d41e18832106c4b44125824a078257cc16902da19ba560c1bf03961d1a551c3d7098d01ce000800300e522de134806501b21f0c145432f865e2e9a450c34d17350e3e0fb80a105f62d0c1c7485f8f9a235c032868290bb217420d8419127921764a1841d13f50b5e11882d30615031600982d701891fee3fd813f02622cba3fdcb3502722ca233dc2cf069a104230ec0c11765094612880ea843302bc10c8aae85bb0d3416e432b883e0caa286c3130a19))) (q (q (ReplayFast.packedGroup 6 0x8ac3e0843901de10345ec822681ff11ac00a81210eb6215c07f83e5031e04443e7806707a6230c12382af051e13dc25084390d521032115c12108d600543ad8857024211ac00a875b01fe0f940c781110f9e019c1e9822b091a2314157862f09ee12dc5f28bb91152084c457422b80ce230c12382af051e13dc25b8be51772229c10988ac81ff11ac00a81210eb604443e7885701fe0d841ad8301064a1034220838d080e230c157803f01de1f040328229067208ac592444188d600543e48120880f11ac00a81210eb6215c24688c501fe0d6c192840d03960d8408887cf045203bc3e540ff88d60054090875b10ae04443e782a505960b0c1c6840708820d6407f848d118a10e420681cb04521baa236c21d15fd03fe235801501fe11ac00a81210eb604443e788571186091c18b803f08da08d411b88db05ca026453a85430f8111b601f831708d60054090875b02221f3c123825709b22aa45a380ef0f811106235801502421d6c08887cf0586101c13482cb071a0a9442b8b4910c60d7c1808303061a2fec206822711ca236c46188ad046e091c01f82f504ae1f0426c8b4f1552017c5a542279692101c0908035091a072c113440d824211ac00a8737091a1ce2113c22711ba08dc4624407824211ac00a88cb091a23321c6c12108d6005433f848d0d01098e28284f9173508a603282af048e028445f816a844f2c1c5d6823d06f61102086c0a100c6098c07040ff88721cda06fc317007e22ea06bc42f17ca029419940bf80ce043200ac22702420c8c2a18015017e1f2c24787c6817f035c01a844f064610c422883790722048421c84ed02f6005405f80ff057608a424785a30e721a04462829d02da00fc0f880df031e077410d88a5115e11b4454422982420c8c0c8838d09da0aec0bd8439006a113c21884510722105c33e8735118200fc09488d905a2146c0f740ff81ae005405f8439064605ec27682a5086200d407f859f0cfa1cd446880a100ca0ce424b84a30d562304107832715fa232207fc439064605ec27682a50862123c39c868111aa05b40328339092e11cc04440bf8b42123c2ce4015864605ec2768439006a10c422882bd080e103405f8b0f093e0694007801500ea03fa113c121064613b421c817b0a861cec3e680a111d2123c47187b3058e0af438b822704510e36464848f11990e0e1c1838c865f0cbc234464989822d02131cb6f04c518be1e983e307ca23545e1889a893f004400c80b105ad0bb620f809b08f206bc1764473807a073a221c03f048e019c1578089172e0a3a1eec1b30713143c0b5432788620c9c1cd845086bb06f4095429d886211ec1c48476817f073c0c78159057a01e405f83dd0c92019c3e24035806a10e40e84035806a084c0f740ed853a03b212dc237170108fe10d81d0804f009c11f4035806a04820dbcb7d05b9067624f822c806b10e40db8489090600d419181ab11c21ce43d984ed0a86233415e87cb11aa080c050819c83a7028c0b54169813605a20dbc1b7006a0c8c0d588e9091e238c33c87cd087208a20dbc121036e120c244885711c106de42b88e3091e23a20cfc0a3036d00d601a81d282530d3412d4107975e08b201ac0350241041601e80c1168900960838025020900d6341843b0eb62c3c09481cf031e056401a819f043a1f043e4844302e2044403c83dd15c20d7457744438d0600d410e87c10f92073c3ad8b0f031e056421d847307c61f3c034844300f210e405fc1cf10ae0134545862f017d1f261ca875a806b073c3ad8683161e063c0ac8aff07c600d43e08201072a1f223e7c8d5091a234a3e4c07902e20f745754035961e2e8401a81d68d071f24241848711c908a639d80a10242231c06b87b306b605ec15282bd0d061c5c42f822902191f26473848d11d11f063e4848d0f951d6e3ad88e1092223923adc48d091e237a121c31304851cb601f8860833705e40cd47178d06231c4678ba711ad043601f810d02d5124e249822c8ddf00fc0b444d589aa08b2376c4cf04591bae2a187ca833b122447082cb058e1a04462819d02d5110e23a83e502e111062208b0b088a2c32220c44308822c22374c48d14951aa601f8bc48a1f2dcc116424383ee0304354401f89de12bc287401d803e011c00e80d48053090c16e40258052009206fc2b71782018c24b849b16da13745db80de8dc3015c1e082748daf091c157828e8b7309a42dc424389f22aa412146c38862227a35ac42108460fba355c03f02d608ac04446a9837a026c170468d932e21c434686b50d551a36346897912fe120c24686a91332265407780f509da10c40ee87f90eb60a9444f88f3014200f40f8806301be2dbc5e2468d8d1a249235ac0f70d5325fc2468b5113291a364bf848d132a10e427683230eb6150c0bd81bd0ff21aac06081f701422e94258843302d6261c10782bb13120bd44c7449f893e134a23ec37b08990e1e10180a116ad094e548825315ed0c1e10f807108fa0d141a482a3060e03b20fdc1f1009e227c0fd436386c60e1a339c7e3046e1fa232ac0c309c9140611b8b3889d31b1c4ff8161120910a648e815d0de10f2e311848d0c3d0ebe1b187ec870f0e1c3f7436386c6212c20f883e86c7106c20e884083f70d8c0fd87f303ea1f3a0fdc1f303f61f421c3c4190fd10d8e0fb87168687) (ReplayFast.packedGroup 6 0xc8c2b5810502f61532082c1b3091208a431182e10bed01f605f83230306120c21c856d00fa05ec2a7407d836608a42fc82e1020901de03b807d0b52120c2d3407d8076047c2d2407780220db40898017023a01f40fe803b030601a403b822115c604242c94077830601a40fe8077023f117c063407780220db40898017023a01f40c1837107ea089403b8ae30212166a08ec679017d0416194862481eb07741f940cd8862077205fc03b0b9a031c22f86290c4e120c2f2407787b2083457a404988a60a3a022c057002900ee02280cd00ee01240c1811f017e04740328be7096e121c06081f706a608bc1188321117203d424886250aca10ec18c838f01422ecc01d809904ca112c15282c10c2a1804167834d04d20cf42298858817f01140668077009202fc082411f808a0334024811d09221a3422385ac823b011403b811d0882161208ec04909220332082c491023a151a022c07706ee0e8c11780090462004419082c70089033605f804900ee033442b861e81e307dc0608065020d01de0248077017e0f2c066c48f0922189a03bc049017e060c00b801101e20e54066807700ea10e4162811f097e00240088439008e08bc08285490b0e074c157803f014201941618253117504160e5848d020901de00b801101de150c18083030e2a01da082c009002210e4023822f0a9a186c0c282290b1603bc5ec8a9d046e1812066c1d9045e08cc1698105058609fc5ec80cd06e5041605f810508720d542b34105817e060c09281d3039608641538104843314f4114857c820b0414123818d090e16320e9c2470c0615242c382a70319049618b80bf030603bc10c854306c22d2418182a5169e017c09286030a92101c30b4125848e074c14582690249074e0e584f10866121c2a781d30b790d56243856c858b159c246856a839b121c246862a824b121c3034105890e153a078c0bf0bea012424685f6816b07d40924049817e060c117800906da0da400885e50b2a0b1429d810508d6175c02483a5055e0e5c0208b3f157a2ae4270849506aa08bc16183c91692112c07880990aba073405a4355817e0d52235c10508830c842a14045808a0992082c579017e17942ca82c50a76060c032828d0632073408242c5817e17941ca82c50bc50ed6060851686ab178c16285e4823f0c6c08f42c5891617a2146c4390ab9063606080a1116d06260338bec830b15ac01f85f681c3019422c82b101c106060c0818d030a06241da40bf887202fc14686790af10a3605f8183058a0a32175c2a706a90b162f480c10aba115c1a8828f0a2614ea147c0a1154d0a3606080bf03060a3c03285db085a15742f180a105622aac25984f3093a083c146428f8bb60c8c162853a851b175c123803f051e0fec04440e1896e14b425984f307aa0824146828e817f02fc07084390ad50386191867905d602fc0c1843901c2127c21884830ad9038606081f701c10b16162835a81c30b5c04f848f090615942b6842d05c22c3c2b0855f0aa609a412382a700d20a2c3e180e086ab0d441678237061e187427184f904e2119416d43298912123c31542eb817e10e42a840bf8cf202fa10cc0af002e004410c807780ee2d3a170c2c7065102fe0c1846b08e6123c170858d0b0a10c40598323093e2c3c2b8856f02b2071c1aa809f09da05ec42b82a50a5e02fc2bd42e188e6060c1ce84b3093a12c421984af0182115c2478353064613b40bd82a505d609a433d82e085d70bac22084df0c02215c2f644df885a083c2f942eb8a7a10b42a342e1873a12bc06081f708ae0d4c117826906a20bd420880a705d6112c2998099037a0b82239c58b073a12cc24e84b10866060c19184ed02f60a942a68065088217dc42b86230b322be45ea446b8906162c1ce84b1096610cc24e848309120c8c276817b054a188c24188570bee1534220c0a100ca1aaa216c3230f65101e01f81ce818f031c5e542d7886a0d520c1c5df0306184c24186108307177c0c1860d091a18420c1c4390ac6177c191843105ae060c2a1817b013e171c2bf853f073a12c42198611091e182c42b85ef0b2e071c0b54183842622ac24f4181831a06040c1818716410d5619182d686830d0418543358dea21240328a5886672b24567813715ad0c960e2872e859307dc4e540df8142037a115c247046e0b22013cad3159204bc56740238046009c06a41cf848e08dc1348bd3173a0a2a0bec333171103fe01f8406806b00fc18a80a1117611141144015802a19e407f401581fe00d400a8bf90f9502060408bd2806b005419181cf006a1ecc0908483119900d600a81cf045610e400a8355064600d439a88c90142083c0c8835b1182234415282c5062e091c33e803f00ca22ec26f839108a210b4199817d066a2aaa0e7c1cf0649103620b8bce839f073c00a812109060e543404325802a0484241848911c1073e0e7801509da04842418489064a235415e88e0880f06f40b44325802a04842448483031e0c921c6c1bd013602e2192c8e110ae23120e7c015039e215c090848908721cd20e7c1cf08721cc20e7c1cf002a13b421c873302420af42448734839f0acc5a384f7094204840328347039d08ae2448120844f0c5c16f40ff81fe1a0c090418f848e0e1a07fc46b002a04843ad80ff072a0e3207fc0ff08d60054090875b10ae)) (q (ReplayFast.packedGroup 6 0x28221b6c81b0ca600fc3834369902621240fc880486c7080c10489a286b3082410189a68333066440643558eee10643bd435386a61ea41e0879086a70ef41df879486930d241de83bf13d10d2650083c113c90d0e49c8237126d0d064ec823713c90cfe19f866500861af219fc03f007a21ca19ec3bb0ee503ce0ae886880d703cc10f806b04a10c2e079801a807700ec034830b09650cce01f80410e35057e0af84e884df0cfc13742ab86660eba102c3df07b60f8c0048374833708140cd418d85560632199c43d06c5037e15780de86531234321419582da0652185c4f3054d0c262438a70860f12443d4408b807e0abc045430589061eb2153c269054d0bc64cd81fd1095089e11383ea81b707f406d42e183ee0b6216fc489109d0b665d281bd09690a9e153852a84b3096400a42d782da057448c413b82ba04ea169c48f0f55092e27682bd10ae11241cc824b16a50b2e168837f0971073e18782a7039d0b161f382ac85830f3414242b18ce61f92156c2b90855071e38881c70f79057e0af8428853f1194599415f82be05b434841518f5a123c3d340eb81e61952055c2d9083e16ea03bc2ad02a101c624787ac80db087c03880ab001201b2038c21f00ee01c418480ea85230c0418184770692039a146c58f171d06560ae87dc821705e40858195097a0bc417786488503123c386427785860a0210ec03f055e02220ffc22914a5069e05181b303fe135a076c48f14c102be32a821d015e10ec1608359034e11b41a480ed0681098628f84e084b30a441df8a6284a710c40c983a882fb0294217817c81c303841d0420d856e0c5c01f8065041a037a112c065048e0abc5d8420d87f20adc12386d709e213dc26e84a104b2100404441e9844a10920a8c069084d04e61e183c4819704e44f1401b8036032a0a0c0ef06c100d61578034827304e441580ef16a2083209cc5fd0bf6050451c813914760c8c1298151147e10c41ca84ed014e069442981e884a704e45c68a3a841b04e451d41e98f1e04445198229141a0b1c2764141891e28f209cc48d147904d6130871e80ab01541a5411b807e06f45c9808a818f046c06381bd03761ca2091c139165a0ccc09a8b1e8237031c3a8820d128104661a681e8815b02b45728123151102b608d8119152501b603680ac825f04bc129827702820d0a13bcac7026e2b32132c03f0f6d098e3368669077619ba130c721046e1c92129c12f16322cac09a8ad4849f123441b4139866604e40a08b12847b0c5c26e84331166095a119c6d3143a01944134231863e0c2a113c45b08ba0fbc32f422588b611745c8865e83530e0c0d4422389161de210cc31f0432108c2264221838a026c20e8b0284330dec1bc83ce8423081c08641a3863608e209fc42305cd04f610081f5100d04ee0b3886a8267086c1f0402184c20082098c487034504be097813b027e04c458a412f82662b2c0978ad0826704cc09e8ac482eb05d44f5420d838e21ba0f5c2d1069507a6187886483bb07645028a07090227fa0ecc1a314de123c53941a38906122453641a18342068c1a041d3837a06fc3d3419d891a289a0bac6e9149105c60b88975090625ca0b8c487091a25da0a8c4831479038e37b84830df102460ce8bc4807302440a8817103da038c0a8803902ea044411141cd88fe27a20e1c1c3039325b44b9848f1281070e0e18943091624fa0e1c491091a25ba0c2c1e1092204020bac151012205d20a5c96b046e254207dc93912b612344ac402b874e052c01583d101f5060e0f581e8804f009c0c18b1702622c4a0c1c13b026a2c9a0a2c14502e504965e4806317d1047e11e8bad08f9047620c8b9a81bb091c06e40a986a202a200bc317002d044e18d890280a70cfc029405580aa0eda084c29f001104160b2827681eb0aac45b40dd861e093a063c1c9038502fe1a5830501cd02a615585b880fb032c18484fa80ef0fc4183403b80d2080406e401986220b3c1a9824704c5005e15782de8013005c004803b0bd20064063403b802e0024063845f0399005e004803b002e1702025c0ef0421006e18488aa8033117c23f85ea802f12342e84009823a00ec0048575023e16342bc84830b15002600480170032047c2f54019817e0c8c0bd8009017e0c8c1ad82a5003617a40c180090a7601942f080bf003210b417085db0bae0c3c0e7803f0519006e00480bf0646060c117844b0bd2026421c817b0aba14ec00c82e1044e175a00cc4810bc5005e004803b0b81002605f803b0306005c16b80a9013e006400485590ba6006c2e5842d05c22c3c2e285c30b4a164c12382a7062e01a40e380431169006e05485590646006c0bd8536803710d403282b102da0ce424b8089007a164a004c019017e005c0c1800907ee03d41944009815208bc0048011042615b4312842d05c2181c2fc859b00960a9c0e380430452153c165850b07562ada00cc0bf002e060c24484830c4602a4191817b05c210b42a6856b0c0a063c2fb4017817e00ec0c180090032005c00880770b6601f400d80f5091216f207ac0bf06e20db421880f517f501f603e811f0b7901f621685b705c216d4082807d0a69041619182cb0b2101f612383870872155a03bc11d017e00ec03b807d0ba2120c2e9407d864610c421c849e80ef01dc05f80cd017e060c03e862b0872) (ReplayFast.packedGroup 6 0x2144de404d801213b41528431129a17c450b8339099a02144d6804d02060b9c0ae8b1d12162e1c35a81310d19067610784ed057200245a880d1019e0a94218832310421fac2c18835108e0c5c01f81bd06ba091c41e823b05ca08d413d823d04ae07ac24d84e10b1e12540b58677013e1a34118838b02621eec0c487dc827308a442d80de8213009c0d783ab041e0172081c94d104226b4063c0c105c101760e1805d16d2074c050816b094610cc5b684cf073a02144e4848d138d02160f68213002a1a340b181fd1779020e05081fd07b901760ce8a28809b110c4104027835e0eac107842d05862f643d981110a16034c180830d0106021401f80270f660c045ec80d30586142c088842d041e01740f7836702020d141e38bd1163611d418f80f9009a2a52013c2130362009a042c80b13b627544eb89370142107419281c501360cc405c8b431601020e3d9830117b2034c161850b035e10b41d5820f010a00fc07e805d03de0d141e38bd1163611d418f804d03ae031c0418ab281fb084c1d98026810b093c10783ab035e10b41618bd90f660c04069850b02220e1c013838700ba07bc133834504da0f1c5e88b1b08ee11d420a828503e20f340a48157039608b402681d7091a133404289af08ce0a6a013c10903da084c22f8bfb113e0d9c00a81d507be078c0f282d50206101409c80fd004d093e10783ab035e10b4161850b02220ab401f83670556093c157804d157d072e5168a1b1362072c078424f849e20e2156c823091a209210ec065055e0ce410e41af8756083c1bc84ed064610b415c843d13b224fc40989ef0452037c0d581af07220ab221ec43d0882212221ec4830879110e4a68a1f048626b2220ca2b12e204bc52c443d908e25bc514812f14ad0de61d5837900f5109606082d8861329b41848a0086f30de416282c30a16083c21e8429140e10944ef4429891a28bc01f8428887b120c23f89f9102a27c44ed89410136005a214ca6906ba25d21bcc2c5041e0de4211c42307f10de63d9830d0586142c107842906f2101c10783f886f30b0c285820f090e0de4215c171109604bc52d437986f226bc5108243129d10a60f683f9080e00540b8848702c606f44258a670406143c1c6421d892e0872213ca07084b206401a89f48847213c539803514bd101e50289f3006a205a1fcc9dd1462121c51643ab8282150c07782c306460fe4057868d03aa0c8c18d82c3028e06cc1d5419d833a27621fcc1410586150c191807a87eb2a8c2378bee87df05841eb844287d70ebc3bf43e781420f8e01f850c858b064417f82a10572142c1b0826b041e0b1403980d300dd07ce0d980a303e60e221edc48b0ef90246033809087a328142428a008787279c05489f0867b0d3c1ed432983da0482188c12103da269a171c31310a9096e07782e3001d03a618387ac806307b401887c6808f20fc1ae87ec8023139c0748011008d02fe05f87a8803b29cc5188a6b0df6297c00e801482a703bc5fe800e825f06f4114403185a2009402a812e805f24c435087ed12b20bd44b1402d90961bdc5168a4714b6054c533401d8622015c12d4011805e00c45a9400f8186003c008801c801f030c00e83d10002003c01683c285df122c40a41e783ce18da160c46313d620644d489f506a20946060828e8457250c5f9877c842f25140d78984836306c449341e78d2e0714363405b93f2276c48289f100b6279a0f0c33d0ef9076e32780a70c6e1a5c5d586c8810b2cec55a808515ad067e49b893b04521d120c0c6c7014e107434b414786ce0784585412382022cd2081c2c1024501b6411803f0cb1016e1eb822a80b30d9c54d8b0b16be055420c894a801b002406184e501aa016402d81470302040c5ad806d001a0f0a02ac1e700a9065e194864082f3289c4e38179155a010c44140bf891a1e9a030c1bd036624a2015c0a303e605e45a0819703b60bbc17b8677033e2e7c2848061005501f6243817480a7030c22f821700fa02fc029825084b70d3412d43e1904626bc50782f514310f6e1a880ca87b301043b8408383ae031c5408083151d045e08b8a92829f1b1c4ed82b313cd04de53d8a83026e29f20a6c14d029e2a9208bca89022e2a1a1e8c00b17ad0c7e03c84c3175100de168831f006e1142118c2d104610ede5218a41091a27921d7c3af090212243be415b876e038e071848d090e1bea079c49103b1004e079838f0026056c36240f38cda03cc43c43cf8d8a0f2e36584810d910f260508afa878b1b2434b86a70a3218da1e1c511169d0ede36586c908fe1b1a1d7c77909061ea2156c451086a1a3203ac2ad05fe0642019c075006612ea1d5c9f70ef2280428c893e875303dc28e419b8d8a1bd424186f2814b02940cd4295847e089a098c21b15fd01ee03d813103b2123453841838d8a2d9c378415380ca073a028c153052a060c02843a7814200fc42843a586260d3401f825a806700cc03a4399867e1c721cbc6710cca120c337438f82b2004a1c3cac116b90e0e27a811886ff099438280410df90de6413848710450dde34380430cc101a631880690c79099601e826486eb1bfc31640f986ea03e403180690d810dd6327880f00ce1f4a1b9c68900d21b521b8c7070e1608dc3824369867e18da1b1c80d0776205a164c36906c60b24501435986b2)))) (q (q (q (ReplayFast.packedGroup 6 0x120c52e8515085101365238a5b145a0af407f850b14cd012e00e8011091a1244243807b02e2006c3748a5f10ae0af41fc850b01fe29aa00ec04d03da0a1c008801d0036076400a885702c6012c2418175145e015c05489230115012e5398a2d062e00fc21581a70096266a00ec1ed050e01fc008801b091a121c03d86e910ae28c4211803f0a860c6c00e40118872004205cc9a5140e038440a40af891612145044077862a019406b401187520042039c77d08fe1dfa027c33909f211e200fca1b14460ce404d84a30171004e4a8803512c9004600880130c6e007c19185430c9e028410786bd09da0ae4360842d0d8a14ec29c86c9009e1abc1da868509021b2c2188697170e1a9c0738133043206ac0ed404f80260044027821308be0f1403980a6809f007c216801100260f3a00fc01100261b1c31b86c9003e056c3578077015e193c060835708ae083c35e831705862f643d9850b01a60c0405382cf069e106402782fb095e13d45da8410809f07c4103804f0d0902be0a082c300ef122c362401f8026004436486c7041e1af431b80af0d2e06041b381e7014e026c23f86cb04261a9c0ea80a3085e29e405d40138022007c21680130c86017e247863e8027007c191835f01a213b415c80090a860a942168011041e017c06f80e3091e195c34f86b70a8a01dc5c380c103ee029c34682d90476039c00940e38cb61b4435d86a30dca02243798317073a03040fb8247014e12c416c82e509ba100412a40df8646150c27682b9085a0334109845f00e6029c03080b5891e01da030c65b0dca1a4c48f80610a821ab203bc65707921a7a02fc01f085a0044013c19b0912123c37d401f8022065c02f801f002201dc06f80a70112123401340898cb61aec12186a280ef084c05781550766029c03b848d069e1a84294872e80ef196c35186ad03fa049a02fc141058600440c1848f09221bda013c6b90cb2090c350401f81c60046008801f0efa007c008802709da0ae43ba82a5041e1dc421683230a860d7c1f5870308620ce426c824700ca034406987790ab6157402f87610182089403b873d0e8a2e1c3aa80e70432064c3bb88b10e3a0c3c11a804104ad01de03b87c31775017e3ba870308620ce429080650ef2033436181ed08be1cf403c817303c604843a28bb102c22b6c57483bd06620cec0c58468804f004400f877b07b6083c008801f0ee21de41618bd90f66142c0a080d306021c0c1628775004e1df415783390a4213e43bb877b062a0d541a782db046a09fc14283450772089419d8468804f007c008877f0ef611fc3be401f803e0044107802709da0c8c15282b90a86017c218848f0f121e7c3888065067201d624b83470e5501c6066821311ea1d4c5de875e80bf122424787b0804f007c008849100e1007e0138011041e007c2768323085a10c415282b90a861e143cd870d0672019424b83470e4d007e10780bf05862f643d981110a160504069830101fa017c037801f0f3a0abc0328339092e0d1c394401f8f660c341808111091a1e7c3b682af00ca05f406081f7003e1d7c11284cb161e114c1a2874304ee02d400a406f8f1212343c3405f8e1e123438840278022006c21683af0f55006e00d87af091a1ec200dc4870609004600d805f004e004401f806f09da0ae400480750112028410685dd13e624ec28689ed047601cc22f899f01822e1c4bd80e7042223fa073c21b044d0226191835f01a213b415c8009056e00fc18b880f0aee205c12383ef0fa61f84044881104760b9411382350436095c45e87f4811315dc0958519035604cc3fa407580ea08344fa848113e501d640b8481103101be008801b00be009c03a806f080e122c40a820d13e101d6013805f00e9004600d805f004e083c40589dd091612044ed89df09da0c8c0378b5108620a944ea80d100ca0ce424b84f9126e11e44eb82e505ce004413e833f0bae17540448bc107fe0fec47d86b5158502be5a4807301a211840d1401b81ce00fc2a180ef06460c6c186814105720a9402f802700ea02bc00d80f3091627e44c089a505da2502079ca0513e627ec4c18393059e028c21782fc80eb0fdc03a8b630902281a073c5430646017c013820f16ca276a03ac3d11411017e013805f00ea13b419182b906be034c244848f01ce03cc247816d020608340418991042626fc06081f705b22592081c43100120c8c0b6858910720fbc3ef80cd100e07cc3fe821b08ee089c1a2819305060e041bd81ac81e7123c244884f041a297a073c16d041e28c421884ed05720a94107882514360ce42668951037a08b40f881f70d8626c2072c967125610d409c407580be009c1fb80750922123c0ec806f1096083452d40df969201cc068845b034501d6013820f00e901ce2858b490636033c06881eb04f60b9202fc02702da0fdc10781410a8603bc061825b054a0ae4181830d06460394073805f00e6087c03a803f09222a64044848f028a126c54f84dd14b60ff45cc407589221c62039c5430646009c026c3f701e5009e10783ab035e009c02689d9102601bc4f78229006a037c0d589ff07220c8c5ca406f841e01d415c826b03220fc41b0850b05fe034c150807300dd013601381af0756083c08484ed06462d4421882b901a20674050804d027225840de816b094610cc5b684cf073a) (ReplayFast.packedGroup 6 0xbd44e581ed002a015c0b18b29015101f6012801b0646150c27680b30142035c15d80fd14e228c44bb816d062e00fc0de80bd071212a40fb849d13a201f40f6804481fb0284244820312de28a40de816b0712128c0b18b6d002a0e740f689c881af006c1918543004a02cc1af80d109da0a9406b8a7114be25dc0b6826900ca03f4535844b046a021c00a81ed018e2742043c057077e021c491827481fb0d34121810513a203ce0f6801481af12241018a5712de2fbc0de84cd045a059c44240b385be211a012c01b06460d7c06884ed0a8602cc42b82bd004a035c32786bd0d82028434b80e7014e112c11a839706d2070404540c986a2032413840e78d2e1b2405983690a19035e012801b09da0af442b832306be03442a180e709061a9432e86d301ae1b9a073c01b0646150c42b84ed057a00941af80d10d46196c36886e501af06f4050807f014e112c11a808b00860e5a045c31704c22f4a03fc31700fd009600d84ed057a215c1918543004a022c40c89df13ea08a409c8435042d022e012801b09da0af442b832306be034c06880cf054a150c00880bb06a2035c18b803f011607b407182e7089604fc19682350002001c07280e7133e24ec43b83ed038208f425840e787ea13645e940e5884200fc18b80090fc2203c3da8269048e2f4c0e084d909b6138455484ad092a0a2c138816b01f20ee404f824b02dd038e01f80df01420374070c03f048e01940c681cf1341037e18b87e10332203c4088bd3170611e2045c03f0022005402b83c101160b44173811315060eb45ba408b80ae00fc18b83510116028405780dd927614344f640d788aa0d444ea880b00aa02bc19440bb8166205c4ee89f3045204e421a822a815f0fd427180a8811706645c0880e80ab26744ea82511015009600d84ed057a215c1fb832306be034415285430022009405d8055002a07b406b803f01160b44173844b065a08d4002817f01ba02bc0de8229047a2704258839c81bb00fc18b87f110121efc41d81bd02ce2f4c11e81f309c2133c3ff8495045a10d40b581f1013e06a2045c0d7007e022c05781bd06ba07fa06bc9b3104e0bd450e405580360c8c2a1835f01a2215c27682bd01760a9402b816300aa112c11a86e109d6128403e8233010d02ee4278977146204bc52f405582c6015c045805501420d441e080bb062e01f4041849909360394256852308660e9c19740bb944a2bec4a9405594d628c41d28a5e804b006c27682bd10ae0c8c1af80d301a2033c2a18483004a015422582350176035c4df8965107222040fc81bd0142059c1c440d7807e0c5c059818f17a6201c3de81c709c207e40b384d4817726c4412895117c621fc060816705b1015602680d700aa03fc3f7818f12c90156412824312a1009624182bd10ae0a9400881ed002a015c0b180bb01ae0b44012811300aa037401f8137081629fa06ec825143601941fa8b2281af2104511818f14a102ee24180d7017601f404380651435035e3f788250136046a05dc49b0866125c189848307ea0e344b240b9882e0462057c93505ea0072045c843104e03fc3f8404d936224cc07f89c48097255c41682431369005e00d83230022005c065850b1692012c05784390a860344045844b046a013436f89eb142620c44ae848f037a291411482bd146d01361528483009a1afc40689d3057a0c5c01f89e1048e0fd429240af8022012c00b80cb0a16006c19189e90dba292c4ad8a110872150c2448795105e290c0de82bd045228d200bc01b0646004402580170872150c04580b7090602ba05bc6bf101a274c1f38938802f012c19189e90dba292c4ad8a11087213b42a184890f2a20bc521809b057a005c51a40af90620f244ae408b8ee6120c3cb404b8096215c02689eb091e2912026c48109062792025c9e91496122442b8a428037006c025804d02b501fe1a6809b046e141c1c6407b81360372039c26905d501361ca81dc8097006c0ad839516d601ea00ec971057a259a00dc439003a006c025877b140e269422c804d13b600fc0398317169203bc40a80a101820fb410484af0962132c21980b7128101ce00d804b0ef6007402689db007e01fc008814f13ce27e418982371282026c16e84ff0a062d6424a825705f20b8a026c32110ae2d342a189ff017227c2025c01b00e6006c00e8011015e01ec42b804b0a162d2415e80ef009a11fc160404d880e0fe2025c011009a02bc03d88570632012c23f89fd13be106408e803f056608dc09484ff0a0611145ac849504ae0be40b5404b8022012a026c1cd02e9006e026801a80fb00fc597404d80fa007400881d910ae01340ba8a73139e10a42858b49057a03bc52e82f5109901360ec88570022120c5238a2d02e2013407f828714ce10ac0778b4880fb006c008807d0a162d24077848d0922121c1848857057a108a03ec07d091a1244243817114d601ec07f885707f1007600e807f0022022c4f38a0703da2814090805707822dc44ff8857029e276c05d850b16920af407789f1078620541fa84e28177040417489f8811700740f68073024200440258b6308fe215c4f5894513be015c1e0841b05660ba44fe850b16920af40778426809727a44a181c5015e280442b89dd007e05a44fd850b16920af40778406803b004400e804b03b205c400d8857009a)) (q (ReplayFast.packedGroup 6 0x3c009843901d6249c1858095011e07540e1848f017e05e4346401394da28b452d8a4714ce24841eb8028801f002c006801701ee10e407581d506ce003c08081b11615003e246800f037e10e4005800d002e03ac0ea80f7074600440618023072a0d9c24881851486298c2808a28801f002c00683950385002e21c801700220b442858b49063603bc06780d104720b941b5836f086e116c23a847706960a4c13780c50016000c12082c704ba0fcc5a9821b0161003621c80170022003400981c9001e04044fc89ff140a279c3bd834d08f20eec28c84fd1302149c109846908ae2692007c00d001e004c0e483670872005c0088035005e084c0f681d5124e00941b2802d01ae05cc0af829f166100be0178151008e028457d80ec806b003c0098439001a072400b8011064222e45a6835b01a20a9401a821303da0754493805501da02ac04d848f017d015637b884b14b6291c1788021002900d6017848f0de204741db402f90961eb44e6824314cd004e007800d0872005c0088013005e00d42468491017e01743794035813a00d4029848b0d8a009c4fb8779038a1bbc478405385de204a017c013001a0d9c21c8017002222e4068802f042607b40ea836500a604040d8812106922cf2029c3670872123424880bf0442298a017c013001e003421c8011005e040401a8223006a0cf40e2848b1026009c43389f6806b27a43be8817114227ea017c439091a0c1c2488a6316d2090c4e44013801a070a007c00d0872005c00880ef00a609340ea8013124e070c09180c301de22e40118439001e00940a8802f006a01bc11b80ec806b123c513402f931626dc17680ca804b1bdc4cd8a2d0f5a291c3968a66802703bc00b824d001a10e40ea8013025606fc2488146802700440778017018622e40118439001e093407d802f025d003621c80170022044442b8013001a009402a8927005a1b1c4f889db102a08a43bd402d805a00d403686410e1e1d743c3879d17c207f45d3406d8a52011c57d80a7144208a45274055822200b421d8213161e042402a86c713e2205404e80e10ef50156016803500aa190408d870e80ab011c03f80a71236293c0ae821c808f01b40234035948e1b6c50780cb0f2600fc1ae4025801a004c42b801702220d9c21c8011004a075401a81010362027405b80770806015203bc07901f22bca01ac3670872037c24680350f121c443cf875f00ee190a06fc1bf08720044065841d1616034424682210f290096006801310ae005c08884390022084c5878025013a02dc02ac05501be040c38140df81be038c08240df8c9e02f601f80de816f03cc4ee409d93d2032c05b8772804b044442b8439004a123404e40af81fe05743ed409d806a1e243b687110f3e00ec3a1403580b2028443680a714a200d45114059904a210407f865a804b1234057882e801b004c00b811106ce10e400880ef0a86014c12680bd060607bc0ea8b4f013a0032009c857002e044421c8011004a016409483b300261a843a8894f12c608a43f641298d2e1f840d8819e80b310e40088017004a075442b80ef0186054c01180fb025e0ecc017897300b21d42017c1d5025200ba097c1d5025706c40914129836a04a4037848d029501be1b38ab1167200fc0aa402f83aa24dc560895100b201ba012c857022210e4109824d01f60094009802f12e5004e0098129891a1d4a009c129091a004a012c0250d2d004e00986a282531f8424687ee824f018c0b08aec823b21144e382f514a900b60168a2c82371dac17a879c82131b3c1f089da80ab0d4435e899d0ee2115c02a4105814e1abc03986c082071d843ba80730eed03f622b8800805b1bdc016803f0f5903ce36484070ef9035e10a831c8077030401d40bd843e0a441af40af8dba02bc50840b3891e1e42057ca4713d226e417987948153123c36c407d891e20b200dc35307761cd200bc01b064605ec00b407583820caa02bc16507ee015c13c8a77075a0a5a013c93f13ee026c3bc40258e8a1f8449b80e1127500860328bef092e007602b8b8a802f005c00e843900420ebc3bf82d30f61008600d832309da0a942a1843910ae0af401080250efe1914389878b0f422d1c17a84ef0ede12b40f680a90029009624186370e061dc43ba8b47015e13dc09084b703da0e843b040218f62190c388877d0f121e7c101806517de01d200ec017004a00740cd802707950076012801b06460d7c06980d1019e13b415285430022007403e80bd05760084501881913be0eec050803f016607b44a2850d13fa0b2c173844b065a044c1c28005154205fc54b40b38166280a010c48108aa204c4ec80a1062e00fc01081ed127e268c16480d6804300541b2834900ae2a0c481802113ee0d0456c40bd86a202f4501881913ea0b04134806503da041400a40bd86a2120422a881313de0a3c05780c1024207b44d1407d803a009400d832306be034c27682a50a86004450088171412028403e89f30576277418b803f017a07b44a189a706b2116406bc3ed0182077a05eca01016700541b2817704f101f6134806507aa036419880c1020a0c4200ec02500360c8c1af80d109da0a942a1807d0906123c42480a101660a1c15d8a2b003a06f407f816b14ca128c252844b16da12b411a839d0dc203cc4e540b38906123c424833514b2) (ReplayFast.packedGroup 6 0x26c1218adb137e07b40b9402784d20ce442c84cd08be08b40fb813d11f100960508965004a09a4446402392b6032c51a83130672128c1c6400f801210c4066801f0046003c20b8025037a009c0148a51048626fa014c0a104d2019442c845315560a3c06c80f509620d341e982f7098a27140988b411325009e050833101821cbc4e24025814225ac4b28933069a09a403280c100922162011c5af0c32090c2e7401f92b6032c12189b880272d340048001002e002c27682a50646150c21c8011108e20bc41c871110821fbc0b681bd001a07b44038013003b1f7c09e806709260aa2009c7110fde06f4189809b069a09a42c4800f082e2dfc5ef810b05f213e43fe8aa9051204c2007c1ad089e0e7c11f829c801b004400583230a8620bc0008847002e2d4406980cf0a2610c40f78005802a0334001c17300ad000600b800b16a2034427682a50646150c289843108720044088885700120034009800f05a2086417282e7065a044c11a83850842000c003800516f62f3401981e90826114434781ab047e03e4000869706d2007a000c32d000e000408982e7003a067c00f8399067e0f6200fca87150a061c546401d90161c0c406835101c9003e191811100260274007833d003a029c31b80a101cd0076218801d0e8a1dc43ba87770672107c11b830f179d007621880a1003a04e401f80dc803b275c49b804f13a9004e36480bb0ef9003e04e864f1016205c05e8702801b005c088800910ae002c5a880d109da0a9419185430a2610c421c8011001a0b4410c82e505ce0cb40898235070a105c2108003000e2dec1028bcd006607a42288bf508a607c40d581d1047e00dc5ff81a1048a004c007801d003e18c431a86390c7a00ec31d401f803e0094013869d0d161acc011866a804f0284045804306ee00ec33140258d321ac43338687004703040ac82d8803f19a41b986cd0086045a00ec857002e044427682a508620c8c21c8011003e008c00e80250e461cfc0208063022d009617a80650666045c38d40238f1a1e0439080650082045a00fc451035602840118b57003e0c5c01f84ab02d5007e484887d00c6007a011c0a108a206ac0118139071205744864023941621ec032801f807a045a007c00f0ca218b4323864b008604540a68116801f0dfc007801f0dfa0dd408b401f803e1f6440e815d047a1bb200fc26901920ee42078157045a133c268823d093a1edc0c487d4801f20a43eb800f0f71004e0098125003e041c11680c1099a26fc19c86ba803f04ec056866e8027196c41c87df06fe1ef4007c067022d003642b8017022213b415283230a86144c21c8011001a0cf40078013003e008c00e8025014e1e645a382f500ca13dc3b384b704262f943ac4025803a005c08885130872107c11b811909f213fc55484c9004a18f413482a7053601a42018634804b2db400b811109da0a94218843906721b8439981ed0eca2e1c5dc8757161e1cfa00ec857002e044427682a50a2610c421c86390f060bd403283390ec6125c0f6801d0e61008e00884390a260c8c2a184ed054a005c0888857003e0cf421880cb0f1a18ec3c0841f00ca0ce4187849709f20d1c09a82da803f18b4382870706e21c24385830f083e046413984f909fe2aa45ac8081054d004e0888009054a10c431987010e961d1c2aa874900261d32007c011002e10e427685130646150c42b800d02220a94218800f037a006400f80a115f6029c011813902d6128c5b6839d1376084c201898d0416244a011ca1504d20bd4032888d1355007e0de811100120a94218801f0046029c2c081a5035a00940fd87f701460e240ab80af07ca2fc41be840e804b00fc0888833037a084c5878803015e1f6c0fa8090804703fc1ae80430c8d007e40f865104ca0d7200cc0cb06ba2bec050836c801f005c21888570646004408f811109da0a942a18513001e0064050801f0046029c09c895e80470c5c0088323002e10c428985430222215c007800909da0a9411b80230d3a14c403981a50d2a06b422f81ed113e2fec0f28417021e19d420487fb04e5008e0508111001210c419181390b5606940d68451082e06ac08c8b7d02d5007e34c894905ea09a4032888d1259006608880090c9a15cc3f387e90fc60ac401f81a506262f4c0d684db082e0e0a007c9470fca1a6c09c8954801b044400482a508620c8c006800f0f4a1e2438885690f2a1e7c321834d002708dc18781a5067210340d6400f886206f40078059002601fc053813914a1004e51186d10626007a007c82f146a1b7409c8a10801b1a8c3f7895112ca04e43a9400b88720044005800d07460e5415f80130392003c4fc89ff13ce1dec4f8807b13b5003e005800d072a003c00981c9074610e40088019091e02fc5308845076e01fc5134019874603a4516884b148e01fc5334013801e002c00680f706c20a9415f8395074610e400880130202008c029848b13ca1de44ec802713ee27bc05082b5087e0062011c9e913ba1df44a189fb140201ec4f94013891a003c005800d072a0e8c21c801101d2070c2488a4314c628a403f8b68801f002c006817b060603dc1b082bf072a0e8c00b8011018601ac5a7808d01aa026400780130046016c4ff40238022002c00683a3072a0afc00b806b018603dc1b0817b06062d3c04680d50132))) (q (q (ReplayFast.packedGroup 6 0x5b400787430402018c043801503da1db40608bb9020e12bc0d584f50172113a007c0cd07e21db409880c101b61d7a002c00d0012002c2898011000a1a8c36886dd00fe029a002c00d0012000400b800b16a2034c067851308620c8c008800f003605b400f80c7009a07b4002401f82da02842d789510b62020c4948213009a07dc0608389021a06ac09988ee803728a44b780ff14c5003e0508a4312b6284400f816d037a084c06688f50711003600580090646004400085430a2610e40068281001e006605a80a6801f004421c800b0a260c8c2a18009001a0004007848f104220f407f87ea801f00643f2400d905e1c4402c87ee8013000400b800b16a2034427682a50646150c2898431087200445a68009001a003c00d80210a721afc36086c506a209a41dd802304320b94173823504be105c13880c908a20a5427180f9066d008e31b869703b6070433240218036004400b84390016144c191854309da0a945a88001169a003400780d10862008c17282e704ba105c118809f00421dcc3bc877506a207840134021802e002c5a880d1002210e427682a500022d3400685130646150c007801b00460b9c21882e504be114412e8231012e027c20b82190012094c012835100560eec01385dd12760a5403c80f9004223fc56e8af103de049c0c3814315bd00ae00880170872002c28983230a8613b41528b5100022d34006800f004a0d44218801b00460344172825d0462027c12f89ef00ca09a401088591346114c1284025802e002c2188011087213b41528b5100022d3400685130646150c007801b00460344172825f08a2086400489e50bb2278414a833911fa125c5e0803d10e9008e218833d004600943a287790eea1ddc0f080650672107c290802708d20be419d8453176100960048431014200941dd802b005a0194134885908a6117c1cd85bf051d00b649d89ed00ea21da015c0a108620c8c0d68451082e06ac013893b065627b2013c065067209a4290885908a611a2012c9f7127e013c4f7402392722784065804f0ee5006e00880170872002c28983230a8613b41528b5100022d34006800f01a2203c3f088130e0620341b1826906a2004c40882e505ce08d412f84170192115c0108800802711e428c841f09fa1fd4293821301fa11a2007c00908621b242f389e90efa205c4a18a0113e60284032826910b2114c22f8327134e06ac060818d01b20bdc1e983d7014a11ec483821b130500365a6800100162d4406884ed0646144c21c800d001e0b9412f825d0026017c00880170872002c28983230a862d440008b4d001a003c218821901a20b9c27682e504be097400982a5046a105c00d80a90012008c010848f0d3e1b8c35b826903ee115c06080c905b20e3c131402388620c8c2288295091e151200dc48f0cad004e00084390022004c00d80b3091e00845df401b8026002c19180010a8610e41404013802e002c218832308a206ac10c8009000213b415284390026006c24780250042008c01382f503ee030448a815d05b1009e5f589bd11ee0ce41008ba2804b10c419184510012033414a85c905ea182200dc017001610c410c80010872004400d8021091e243c4ab89b5040205742124021802e002c218832308a210e410981d0803710c41918451052a123c2ff4013802e002c218832308a206ac10c8009000213b415285430872004c24787eb106a160c14a81950fba019c00d81ef100a04b40fa822d099a133c26084a7155210cc263802b07a61a345c781a108f5006e008800b0646005c000825316a2034c06785430a2607b40b980308027002c19180110002150c03e400f801a002c19180010a86144c21c800f014e02d402f400f801a2d34008800b0646005c000825316a2034c2a185130872003c009802500f22d54059801b03da008200dc01b02e62b5459b8aec804b004c007800d169a00440058017000210e406680b30043123c5df4013801e00345a6801100160c8c00b800104a6150c28980a1004e01e401480250022002c28983230a86005c5a8800104a601e401480a101a613b4152843103da227c0b981f100422bec12c82d70025008624789610042228a014c0a10196007457d81ed12ae23ac1d88173024d009e00780a1001a2d34008800b0646005c0008543019a0074012c02315f6123c52689c28047123c49782f512c10076065848f0095004e0228ad4801f003400583230002150c21c8281091e20f43f5835d007a1eea006cb4d0012000400b800b16a2034419185430a2613b42188439001a1a8c321865b0a96003c04486bb014e07dc060821905ca0b6412f891f052a1142007c213019a0182006cb4d0002005c0058b5101a213b415283230a86144c21884390022003c10c82e504be097422882310356027c0068013024a247c00e8917040208b42698b7903721e7a00ec339004e133448882010459004e218832308a206ac00480cd052a188430785cf02da03c2006c017001610c419184510356086400480010a8610e40088847105e20e42c4800d02da07b414a801c801f2d340008017001613b415284310872004c00787530f521e7c0b68339099a01c43b681f7045a06ec395400f80262d34000801700162d4406884ed054a0c8c2a18513086210e400880a1001e01e4092891f004600940de802714a2) (ReplayFast.packedGroup 4 0x28400983bb002a000c00c89d7134203045c3897d178e0844480401988f2107c28684fd007e149c238899c8007005c5a880d3019e144c2188323002207b40668003024100562188323023e13b45a88439126e24f401f834301262aea009c9d913ee0f8c49f400f867a1f84409836300262042006c9dd102e250c4fd803f0142026c0db82e2800f002c289801109da000400482cd0646005c1298b5101a6034421882d104320b94173832d0a3608bc1c28421000e07bc1f48b8f08f60a341a2845d04920a8c02880390291001600580010a2610e4002800f00be003c0088005001a002c004851309da000416682a5002a123c008833d0872005c3c287a30e9e0c3c11b841f05b613e427f8b6d09921b8439a81ed0ed22e1c5dc868d178e1d0200ac00f000a004400084390165003e002800b064600042a1851300320014006800b00120004007848f0142144c00884ed059a005c1528015037a2bec50f816b094610cc5b684cf073a02144e14015929a25a401f8237002a23b41008063178a2dbc0dc4015819a0fc44978131073a1a3425881b30479003e002800d0016144c00884ed000200241668323002e094c2a18431003a03345fd829900510016006800b0a260044276800100120b3400b82a5087200143a987a50f121ea43ca8643046e)) (q (ReplayFast.packedGroup 2 0x1404e800d0e8a18dc3bc87710efa1ddc0f08003067a107c3b0811908ae2f6a006c0110872002c289800700120c8c2a18005013a005c218811f0002094c5a880d1001a1a5c35e86c90d8a029c11b83bb01362c12006c0110872002c289800700120c8c2a18005013a13b400082cd002e094c006833d001e) (ReplayFast.packedGroup 0 0x872004400583230a26150c0008009000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16882 : (runProg 6 (evenMask 217) (s16882,get4 s16882 0) p16882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h90 h94 h96 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16882 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5258 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1580,(R (R Z5784 u96 96) u126 126),Z1580,Z1580⟩,(R u64 Z2858 64),Z4636⟩,⟨⟨Z354,(R (R Z5401 u84 84) u126 126),Z354,Z354⟩,⟨(R Z1993 u110 110),Z6721,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u64 Z3266 64),(R Z4811 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5545 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z2229 107),Z7246,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3713,(R Z4924 u90 90)⟩,⟨⟨Z1309,(R Z5669 u96 96),Z1309,Z1309⟩,(R u113 Z2556 113),Z4230,Z5021⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5281,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1619 u96 96),Z5804,(R Z1619 u96 96),(R Z1619 u96 96)⟩,Z2975,(R Z4714 u126 126)⟩,⟨⟨(R u43 Z519 43),(R Z5435 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z2044 u111 111),Z6789,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3399,(R Z4835 u90 90)⟩,⟨⟨Z1007,(R Z5584 u126 126),Z1007,Z1007⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7451,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3873,(R Z4944 u84 84)⟩,⟨⟨Z1392,(R Z5711 u96 96),Z1392,Z1392⟩,Z2671,(R Z4362 u126 126),Z5041⟩⟩,⟨⟨⟨Z160,(R Z5301 u126 126),Z160,Z160⟩,⟨Z1780,Z5832,Z1780,Z1780⟩,(R u64 Z3063 64),Z4748⟩,⟨⟨(R u45 Z634 45),Z5477,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u112 Z2086 112),Z6875,(R u112 Z2086 112),(R u112 Z2086 112)⟩,Z3572,(R Z4861 u96 96)⟩,⟨⟨Z1114,(R (R Z5614 u90 90) u96 96),Z1114,Z1114⟩,(R u109 Z2323 109),Z4026,Z4975⟩,⟨⟨Z1427,Z5737,Z1427,Z1427⟩,Z2754,(R Z4516 u96 96),Z5208⟩⟩,⟨⟨⟨Z304,(R Z5323 u84 84),Z304,Z304⟩,⟨Z1876,Z5857,Z1876,Z1876⟩,(R u109 Z3150 109),(R Z4785 u84 84)⟩,⟨⟨Z750,(R Z5504 u126 126),Z750,Z750⟩,⟨Z2179,Z7083,Z2179,Z2179⟩,Z3660,Z4883⟩,⟨⟨Z1211,(R Z5634 u90 90),Z1211,Z1211⟩,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z4092,(R Z5002 u96 96)⟩,⟨⟨(R Z1490 u30 30),(R Z5761 u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2820,(R Z4568 u96 96),(R (R Z5237 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5267,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1588,(R (R Z5788 u96 96) u126 126),Z1588,Z1588⟩,Z2876,Z4658⟩,⟨⟨(R Z378 u16 16),Z5419,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z2017,Z6734,Z2017,Z2017⟩,(R u64 Z3273 64),Z4818⟩,⟨⟨Z941,Z5552,Z941,Z941⟩,⟨(R u107 Z2240 107),(R Z7357 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3721,Z4930⟩,⟨⟨Z1316,Z5683,Z1316,Z1316⟩,(R u113 Z2602 113),(R Z4246 u126 126),(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5285,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u64 Z1634 64),(R Z5812 u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R (R Z2997 u90 90) u126 126),Z4728⟩,⟨⟨(R u107 Z548 107),(R Z5452 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z2052,Z6819,Z2052,Z2052⟩,Z3436,Z4843⟩,⟨⟨Z1090,(R (R Z5596 u90 90) u126 126),Z1090,Z1090⟩,⟨(R u107 Z2278 107),Z7571,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3878,(R Z4949 u84 84)⟩,⟨⟨Z1412,(R Z5716 u96 96),Z1412,Z1412⟩,(R u113 Z2708 113),Z4420,(R Z5052 u126 126)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5309,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u107 Z1827 107),Z5836,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z3080,Z4769⟩,⟨⟨(R u109 Z659 109),Z5484,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u112 Z2093 112),Z6936,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3589,(R (R Z4866 u96 96) u126 126)⟩,⟨⟨Z1144,(R Z5618 u90 90),Z1144,Z1144⟩,(R u109 Z2327 109),Z4040,(R Z4983 u90 90)⟩,⟨⟨Z1431,(R Z5748 u126 126),Z1431,Z1431⟩,(R Z2781 u126 126),Z4538,Z5219⟩⟩,⟨⟨⟨Z320,(R Z5336 u84 84),Z320,Z320⟩,⟨(R u45 Z1892 45),Z5861,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z3183 u30 30),(R Z4791 u84 84)⟩,⟨⟨(R Z774 u111 111),(R Z5508 u126 126),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z2206 u110 110),Z7107,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3677,Z4890⟩,⟨⟨Z1219,(R Z5639 u90 90),Z1219,Z1219⟩,(R u113 Z2509 113),(R Z4114 u126 126),Z5008⟩,⟨⟨Z1506,(R (R Z5766 u96 96) u126 126),Z1506,Z1506⟩,Z2827,(R (R Z4584 u96 96) u126 126),(R Z5241 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5271 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1610,(R Z5794 u126 126),Z1610,Z1610⟩,(R u113 Z2928 113),(R Z4668 u126 126)⟩,⟨⟨Z387,Z5423,Z387,Z387⟩,⟨Z2022,Z6742,Z2022,Z2022⟩,(R u64 Z3282 64),Z4823⟩,⟨⟨(R Z985 u84 84),(R Z5564 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u43 Z2245 43),Z7411,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3741,(R Z4935 u126 126)⟩,⟨⟨Z1323,(R Z5691 u126 126),Z1323,Z1323⟩,Z2628,(R Z4256 u84 84),Z5032⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5291,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5816 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u107 Z3031 107),Z4737⟩,⟨⟨Z559,(R Z5464 u96 96),Z559,Z559⟩,⟨Z2059,Z6841,Z2059,Z2059⟩,Z3463,Z4850⟩,⟨⟨Z1098,(R Z5605 u90 90),Z1098,Z1098⟩,⟨(R u45 Z2301 45),Z7648,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3998 u90 90),Z4957⟩,⟨⟨Z1417,(R Z5723 u126 126),Z1417,Z1417⟩,(R u113 Z2719 113),(R (R Z4464 u90 90) u126 126),(R Z5056 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5313 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1847,(R Z5841 u126 126),Z1847,Z1847⟩,(R Z3103 u128 128),Z4775⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z5490,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6967,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3617,(R Z4874 u126 126)⟩,⟨⟨Z1182,(R (R Z5623 u90 90) u126 126),Z1182,Z1182⟩,(R u45 Z2337 45),Z4056,(R Z4988 u90 90)⟩,⟨⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R Z5752 u126 126),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,(R Z2786 u126 126),(R Z4548 u126 126),Z5224⟩⟩,⟨⟨⟨Z346,(R Z5359 u84 84),Z346,Z346⟩,⟨Z1964,(R Z5871 u126 126),Z1964,Z1964⟩,Z3237,(R Z4798 u84 84)⟩,⟨⟨(R u112 Z810 112),Z5521,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u43 Z2214 43),Z7124,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3683,Z4898⟩,⟨⟨(R (R Z1248 u84 84) u96 96),(R Z5649 u90 90),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,(R u113 Z2516 113),Z4200,(R Z5012 u96 96)⟩,⟨⟨Z1572,(R Z5771 u96 96),Z1572,Z1572⟩,Z2833,Z4606,(R Z5246 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5276 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1615,Z5799,Z1615,Z1615⟩,Z2958,(R Z4686 u126 126)⟩,⟨⟨Z459,Z5428,Z459,Z459⟩,⟨Z2032,(R Z6767 u16 16),Z2032,Z2032⟩,Z3393,(R Z4829 u90 90)⟩,⟨⟨Z995,Z5573,Z995,Z995⟩,⟨(R u43 Z2252 43),Z7430,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3859,(R Z4940 u84 84)⟩,⟨⟨Z1382,Z5704,Z1382,Z1382⟩,Z2659,(R (R Z4308 u84 84) u126 126),Z5036⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5296 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1768,Z5824,Z1768,Z1768⟩,(R u107 Z3042 107),Z4742⟩,⟨⟨(R Z588 u16 16),(R Z5469 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u112 Z2077 112),Z6864,(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z3500,Z4856⟩,⟨⟨Z1105,(R (R Z5609 u90 90) u96 96),Z1105,Z1105⟩,⟨(R u45 Z2310 45),Z7752,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z4010 u96 96),(R Z4964 u126 126)⟩,⟨⟨Z1423,(R Z5730 u126 126),Z1423,Z1423⟩,Z2734,Z4498,(R Z5200 u84 84)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z5318 u84 84),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1862,Z5849,Z1862,Z1862⟩,(R u45 Z3121 45),Z4781⟩,⟨⟨(R Z746 u16 16),Z5495,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2155,Z7018,Z2155,Z2155⟩,Z3652,Z4879⟩,⟨⟨Z1206,(R Z5629 u90 90),Z1206,Z1206⟩,(R u112 Z2479 112),Z4080,Z4996⟩,⟨⟨Z1466,(R Z5757 u96 96),Z1466,Z1466⟩,Z2807,(R Z4558 u96 96),Z5228⟩⟩,⟨⟨⟨Z350,(R (R Z5378 u84 84) u96 96),Z350,Z350⟩,⟨Z1969,Z6563,Z1969,Z1969⟩,(R (R Z3261 u111 111) u128 128),Z4804⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5540 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z2223 43),Z7191,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3707,Z4902⟩,⟨⟨Z1255,Z5659,Z1255,Z1255⟩,(R u113 Z2550 113),(R Z4216 u96 96),(R Z5017 u96 96)⟩,⟨⟨Z1576,(R Z5776 u96 96),Z1576,Z1576⟩,(R u64 Z2845 64),Z4620,Z5254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5262,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1582,(R Z5785 u96 96),Z1582,Z1582⟩,Z2869,Z4640⟩,⟨⟨Z357,(R Z5412 u84 84),Z357,Z357⟩,⟨(R Z1994 u110 110),Z6727,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u64 Z3268 64),Z4812⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5547 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z2230 107),Z7255,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3715,(R Z4927 u96 96)⟩,⟨⟨Z1310,(R (R Z5670 u96 96) u126 126),Z1310,Z1310⟩,(R u113 Z2557 113),Z4238,Z5022⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5282,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1622 u96 96),(R Z5805 u126 126),(R Z1622 u96 96),(R Z1622 u96 96)⟩,Z2986,(R Z4716 u126 126)⟩,⟨⟨(R u43 Z522 43),(R Z5439 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z2048 u111 111),Z6790,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3432,(R (R Z4836 u90 90) u126 126)⟩,⟨⟨Z1008,(R (R Z5588 u90 90) u96 96),Z1008,Z1008⟩,⟨(R u112 (R u107 Z2274 107) 112),Z7480,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3874,(R Z4945 u84 84)⟩,⟨⟨Z1393,(R Z5713 u96 96),Z1393,Z1393⟩,(R Z2676 u84 84),(R Z4364 u126 126),Z5043⟩⟩,⟨⟨⟨Z161,Z5302,Z161,Z161⟩,⟨Z1781,(R Z5833 u126 126),Z1781,Z1781⟩,(R u64 Z3065 64),(R Z4749 u126 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5478,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u112 Z2089 112),Z6878,(R u112 Z2089 112),(R u112 Z2089 112)⟩,Z3574,(R Z4862 u96 96)⟩,⟨⟨(R u94 Z1132 94),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u109 Z2324 109),Z4028,(R Z4977 u126 126)⟩,⟨⟨Z1428,Z5739,Z1428,Z1428⟩,Z2763,Z4520,(R Z5212 u96 96)⟩⟩,⟨⟨⟨Z308,(R Z5324 u84 84),Z308,Z308⟩,⟨Z1884,(R Z5858 u126 126),Z1884,Z1884⟩,(R Z3153 u126 126),(R Z4788 u84 84)⟩,⟨⟨Z758,Z5505,Z758,Z758⟩,⟨(R Z2202 u110 110),Z7087,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3671,Z4885⟩,⟨⟨Z1215,(R Z5635 u90 90),Z1215,Z1215⟩,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4096,Z5003⟩,⟨⟨(R u94 Z1493 94),(R Z5762 u96 96),(R u94 Z1493 94),(R u94 Z1493 94)⟩,Z2821,(R Z4576 u96 96),(R Z5238 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5268 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1589,Z5789,Z1589,Z1589⟩,Z2882,Z4660⟩,⟨⟨(R Z379 u16 16),Z5420,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z2018,Z6736,Z2018,Z2018⟩,(R u64 Z3275 64),Z4819⟩,⟨⟨Z959,Z5555,Z959,Z959⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7360 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3724,Z4931⟩,⟨⟨Z1317,Z5684,Z1317,Z1317⟩,(R u113 Z2613 113),(R Z4248 u126 126),Z5028⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5286,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u64 Z1643 64),Z5813,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R (R Z2998 u90 90) u126 126),(R Z4732 u126 126)⟩,⟨⟨(R u107 Z551 107),(R Z5454 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2053,Z6824,Z2053,Z2053⟩,Z3439,Z4845⟩,⟨⟨Z1094,(R Z5597 u90 90),Z1094,Z1094⟩,⟨(R u45 Z2297 45),Z7574,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3881,(R (R Z4950 u84 84) u126 126)⟩,⟨⟨Z1413,Z5719,Z1413,Z1413⟩,(R u113 Z2712 113),(R Z4442 u90 90),Z5053⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5310 u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1833,(R Z5837 u126 126),Z1833,Z1833⟩,Z3093,Z4770⟩,⟨⟨(R u109 Z660 109),Z5485,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u112 Z2095 112),Z6942,(R u112 Z2095 112),(R u112 Z2095 112)⟩,Z3591,(R Z4867 u96 96)⟩,⟨⟨Z1161,(R Z5619 u90 90),Z1161,Z1161⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z4042 u126 126),(R Z4984 u90 90)⟩,⟨⟨Z1432,Z5749,Z1432,Z1432⟩,Z2783,Z4540,(R Z5220 u126 126)⟩⟩,⟨⟨⟨Z334,(R (R Z5338 u84 84) u126 126),Z334,Z334⟩,⟨(R u109 Z1918 109),(R Z5862 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3211,(R Z4792 u84 84)⟩,⟨⟨(R Z775 u111 111),(R Z5513 u90 90),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u43 Z2210 43),Z7110,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3679,Z4891⟩,⟨⟨Z1220,(R (R Z5641 u90 90) u126 126),Z1220,Z1220⟩,(R u113 Z2512 113),(R Z4116 u126 126),Z5009⟩,⟨⟨Z1507,(R Z5767 u96 96),Z1507,Z1507⟩,Z2828,(R Z4588 u96 96),(R Z5243 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5273 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1611,Z5795,Z1611,Z1611⟩,(R u113 Z2937 113),Z4672⟩,⟨⟨Z397,Z5424,Z397,Z397⟩,⟨Z2025,Z6743,Z2025,Z2025⟩,Z3337,(R Z4824 u126 126)⟩,⟨⟨Z988,Z5566,Z988,Z988⟩,⟨(R u43 Z2246 43),Z7413,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3763,Z4936⟩,⟨⟨Z1327,(R Z5696 u126 126),Z1327,Z1327⟩,Z2645,(R Z4272 u84 84),Z5033⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5292,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5817,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u107 Z3033 107),(R Z4738 u90 90)⟩,⟨⟨Z565,(R Z5465 u96 96),Z565,Z565⟩,⟨Z2062,Z6842,Z2062,Z2062⟩,Z3464,Z4852⟩,⟨⟨Z1099,(R (R Z5606 u90 90) u126 126),Z1099,Z1099⟩,⟨(R u45 Z2306 45),Z7650,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z4000 u90 90),Z4959⟩,⟨⟨Z1419,Z5724,Z1419,Z1419⟩,(R u113 Z2720 113),Z4472,(R Z5193 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5314 u84 84) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1853,Z5842,Z1853,Z1853⟩,Z3105,Z4776⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z5491,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6972,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3618,Z4875⟩,⟨⟨Z1188,(R Z5624 u90 90),Z1188,Z1188⟩,(R u45 (R u43 Z2393 43) 45),Z4068,(R (R Z4989 u90 90) u126 126)⟩,⟨⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(R Z5753 u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,Z2787,Z4552,(R Z5225 u96 96)⟩⟩,⟨⟨⟨Z347,(R (R Z5373 u84 84) u96 96),Z347,Z347⟩,⟨Z1965,(R Z5872 u126 126),Z1965,Z1965⟩,Z3252,Z4799⟩,⟨⟨(R u112 Z812 112),Z5528,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u43 Z2216 43),Z7135,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3684,(R Z4899 u126 126)⟩,⟨⟨(R Z1251 u96 96),(R (R Z5650 u90 90) u126 126),(R Z1251 u96 96),(R Z1251 u96 96)⟩,(R u113 Z2518 113),(R Z4202 u90 90),(R Z5013 u96 96)⟩,⟨⟨Z1573,(R (R Z5772 u96 96) u126 126),Z1573,Z1573⟩,Z2836,Z4608,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5277,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1616,(R Z5800 u126 126),Z1616,Z1616⟩,Z2959,(R Z4688 u126 126)⟩,⟨⟨Z475,(R Z5429 u126 126),Z475,Z475⟩,⟨Z2038,(R Z6769 u16 16),Z2038,Z2038⟩,Z3394,(R Z4830 u90 90)⟩,⟨⟨Z996,Z5574,Z996,Z996⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7434,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3861,(R Z4941 u84 84)⟩,⟨⟨Z1383,(R Z5705 u126 126),Z1383,Z1383⟩,Z2662,(R Z4312 u84 84),Z5038⟩⟩,⟨⟨⟨Z141,Z5297,Z141,Z141⟩,⟨Z1774,Z5825,Z1774,Z1774⟩,(R u107 Z3044 107),Z4743⟩,⟨⟨Z589,(R Z5470 u96 96),Z589,Z589⟩,⟨(R u112 Z2080 112),Z6865,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3519,(R Z4857 u126 126)⟩,⟨⟨Z1107,(R (R Z5610 u90 90) u96 96),Z1107,Z1107⟩,⟨(R u45 Z2311 45),Z7755,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z4012 u96 96),Z4965⟩,⟨⟨Z1424,Z5732,Z1424,Z1424⟩,Z2748,Z4500,(R Z5204 u84 84)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5319 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1863,(R Z5850 u126 126),Z1863,Z1863⟩,(R u109 Z3143 109),(R Z4782 u126 126)⟩,⟨⟨(R Z747 u16 16),Z5496,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2176,Z7041,Z2176,Z2176⟩,Z3653,Z4880⟩,⟨⟨Z1207,(R (R Z5630 u90 90) u126 126),Z1207,Z1207⟩,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R Z4082 u96 96),Z4998⟩,⟨⟨(R Z1487 u30 30),(R Z5758 u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,Z2815,(R Z4560 u96 96),Z5229⟩⟩,⟨⟨⟨Z351,(R Z5382 u84 84),Z351,Z351⟩,⟨Z1970,Z6716,Z1970,Z1970⟩,(R (R Z3262 u111 111) u128 128),Z4806⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5542 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z2224 43),Z7192,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3708,(R Z4903 u126 126)⟩,⟨⟨(R Z1301 u90 90),(R Z5665 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u113 Z2551 113),Z4220,(R Z5018 u96 96)⟩,⟨⟨Z1577,(R (R Z5777 u96 96) u126 126),Z1577,Z1577⟩,(R u64 Z2849 64),Z4626,Z5255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5264,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1584,(R (R Z5786 u96 96) u126 126),Z1584,Z1584⟩,Z2870,(R Z4644 u126 126)⟩,⟨⟨Z366,(R (R Z5413 u84 84) u126 126),Z366,Z366⟩,⟨(R Z1995 u110 110),Z6731,(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u64 Z3269 64),(R Z4816 u96 96)⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z5548 u96 96),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u107 Z2234 107),Z7274,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3716,Z4928⟩,⟨⟨Z1311,(R Z5671 u96 96),Z1311,Z1311⟩,(R u113 Z2558 113),Z4240,Z5025⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5283 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1623 u96 96),Z5806,(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R (R Z2994 u90 90) u126 126),Z4720⟩,⟨⟨(R u43 Z531 43),(R (R Z5441 u90 90) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2049,Z6793,Z2049,Z2049⟩,Z3433,(R Z4837 u90 90)⟩,⟨⟨Z1044,(R Z5594 u90 90),Z1044,Z1044⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7558,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3875,(R Z4946 u84 84)⟩,⟨⟨Z1394,(R Z5714 u96 96),Z1394,Z1394⟩,(R Z2678 u84 84),Z4380,(R Z5045 u126 126)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5307,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1784,Z5834,Z1784,Z1784⟩,(R u64 Z3070 64),Z4750⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5479 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u112 Z2090 112),Z6933,(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z3575,(R Z4864 u96 96)⟩,⟨⟨(R u94 Z1136 94),(R (R Z5616 u90 90) u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u109 Z2325 109),Z4034,(R (R Z4981 u90 90) u96 96)⟩,⟨⟨Z1429,(R Z5741 u126 126),Z1429,Z1429⟩,Z2772,Z4524,Z5215⟩⟩,⟨⟨⟨Z309,(R (R Z5325 u84 84) u126 126),Z309,Z309⟩,⟨Z1885,Z5859,Z1885,Z1885⟩,(R u64 Z3169 64),(R (R Z4789 u84 84) u96 96)⟩,⟨⟨(R Z772 u111 111),(R Z5506 u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z2203 u110 110),Z7090,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3672,(R Z4887 u126 126)⟩,⟨⟨Z1217,(R (R Z5636 u90 90) u126 126),Z1217,Z1217⟩,(R u113 Z2507 113),Z4108,Z5005⟩,⟨⟨(R u94 Z1494 94),(R Z5764 u96 96),(R u94 Z1494 94),(R u94 Z1494 94)⟩,Z2822,(R Z4580 u96 96),(R Z5239 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5269 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1590,Z5790,Z1590,Z1590⟩,Z2885,Z4664⟩,⟨⟨Z383,(R Z5421 u96 96),Z383,Z383⟩,⟨Z2020,Z6737,Z2020,Z2020⟩,(R u64 Z3277 64),Z4820⟩,⟨⟨(R Z983 u84 84),Z5559,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2242,(R Z7390 u16 16),Z2242,Z2242⟩,Z3733,Z4933⟩,⟨⟨Z1321,Z5687,Z1321,Z1321⟩,(R u113 Z2616 113),Z4252,Z5029⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5288,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5814 u126 126),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2999,Z4734⟩,⟨⟨(R u107 Z556 107),Z5461,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2055,Z6829,Z2055,Z2055⟩,Z3460,(R Z4847 u126 126)⟩,⟨⟨Z1095,(R Z5599 u90 90),Z1095,Z1095⟩,⟨(R u45 Z2299 45),Z7593,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3886,Z4952⟩,⟨⟨Z1414,Z5721,Z1414,Z1414⟩,(R u113 Z2713 113),(R Z4456 u90 90),(R Z5054 u126 126)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5311,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1840,Z5839,Z1840,Z1840⟩,(R Z3099 u128 128),(R Z4771 u90 90)⟩,⟨⟨(R u78 Z699 78),(R Z5486 u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z2098,Z6959,Z2098,Z2098⟩,Z3614,Z4868⟩,⟨⟨Z1164,(R Z5621 u90 90),Z1164,Z1164⟩,(R u45 Z2334 45),(R Z4044 u126 126),(R Z4985 u90 90)⟩,⟨⟨Z1433,(R Z5750 u126 126),Z1433,Z1433⟩,(R Z2784 u126 126),Z4544,Z5221⟩⟩,⟨⟨⟨Z340,(R (R (R Z5342 u84 84) u90 90) u96 96),Z340,Z340⟩,⟨(R u109 Z1925 109),(R Z5869 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u64 Z3216 64),(R Z4795 u84 84)⟩,⟨⟨(R Z776 u111 111),(R Z5517 u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z2211 43),Z7114,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3680,(R Z4892 u126 126)⟩,⟨⟨Z1221,(R Z5647 u90 90),Z1221,Z1221⟩,(R u113 Z2513 113),Z4120,(R Z5010 u126 126)⟩,⟨⟨(R u94 (R u78 Z1553 78) 94),(R Z5768 u96 96),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,Z2830,Z4592,(R Z5244 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5274 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1613,Z5796,Z1613,Z1613⟩,Z2942,Z4680⟩,⟨⟨(R u65 Z440 65),Z5425,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2026,Z6746,Z2026,Z2026⟩,Z3339,(R Z4827 u90 90)⟩,⟨⟨Z992,Z5568,Z992,Z992⟩,⟨(R u43 Z2250 43),Z7419,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3830,(R Z4937 u84 84)⟩,⟨⟨(R Z1330 u30 30),Z5702,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2647,(R (R Z4276 u84 84) u96 96),(R Z5034 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5294,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1731,(R Z5821 u126 126),Z1731,Z1731⟩,(R u107 Z3035 107),Z4740⟩,⟨⟨(R Z586 u16 16),(R Z5466 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z2065,Z6844,Z2065,Z2065⟩,Z3465,Z4853⟩,⟨⟨Z1101,(R Z5607 u90 90),Z1101,Z1101⟩,⟨(R u45 Z2308 45),Z7669,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z4004,Z4962⟩,⟨⟨Z1420,Z5728,Z1420,Z1420⟩,(R u113 Z2725 113),Z4480,(R (R Z5198 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5316 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1858,Z5847,Z1858,Z1858⟩,(R u45 Z3108 45),Z4778⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z5492 u126 126),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6978,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3619,Z4876⟩,⟨⟨Z1197,(R Z5625 u90 90),Z1197,Z1197⟩,(R u45 (R u43 Z2394 43) 45),(R Z4070 u90 90),(R Z4992 u96 96)⟩,⟨⟨(R (R Z1462 u90 90) u96 96),(R Z5754 u96 96),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,Z2795,(R Z4554 u96 96),Z5226⟩⟩,⟨⟨⟨Z348,(R (R Z5374 u84 84) u96 96),Z348,Z348⟩,⟨Z1966,Z5982,Z1966,Z1966⟩,(R (R Z3258 u111 111) u128 128),(R Z4800 u90 90)⟩,⟨⟨(R u112 (R u78 Z816 78) 112),(R Z5530 u126 126),(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨(R u43 Z2218 43),Z7149,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3686,Z4900⟩,⟨⟨(R (R Z1252 u84 84) u96 96),(R Z5651 u90 90),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,(R u113 Z2521 113),Z4212,(R Z5014 u96 96)⟩,⟨⟨Z1574,(R Z5773 u96 96),Z1574,Z1574⟩,Z2839,Z4612,(R Z5248 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5278,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1617,Z5801,Z1617,Z1617⟩,Z2962,Z4692⟩,⟨⟨(R Z509 u90 90),Z5430,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z2041,(R Z6772 u16 16),Z2041,Z2041⟩,Z3395,(R Z4831 u90 90)⟩,⟨⟨Z999,Z5581,Z999,Z999⟩,⟨(R u107 Z2270 107),Z7442,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3864,(R (R Z4942 u84 84) u96 96)⟩,⟨⟨Z1389,(R Z5708 u96 96),Z1389,Z1389⟩,Z2665,Z4354,Z5039⟩⟩,⟨⟨⟨Z158,Z5299,Z158,Z158⟩,⟨Z1778,(R Z5826 u126 126),Z1778,Z1778⟩,Z3052,Z4744⟩,⟨⟨(R Z590 u16 16),(R (R Z5471 u96 96) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u112 Z2083 112),Z6869,(R u112 Z2083 112),(R u112 Z2083 112)⟩,Z3563,(R Z4859 u96 96)⟩,⟨⟨Z1108,(R (R Z5611 u90 90) u96 96),Z1108,Z1108⟩,⟨(R u45 Z2312 45),Z7764,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z4020,(R Z4969 u96 96)⟩,⟨⟨Z1425,Z5734,Z1425,Z1425⟩,Z2749,Z4512,(R (R Z5206 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5320 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1864,Z5851,Z1864,Z1864⟩,(R u109 Z3145 109),Z4783⟩,⟨⟨(R Z748 u16 16),(R Z5497 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2177,Z7049,Z2177,Z2177⟩,Z3654,(R Z4881 u126 126)⟩,⟨⟨Z1209,(R Z5631 u90 90),Z1209,Z1209⟩,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z4084 u96 96),Z4999⟩,⟨⟨(R Z1488 u30 30),(R (R Z5759 u96 96) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,Z2817,(R Z4562 u96 96),Z5231⟩⟩,⟨⟨⟨Z352,(R Z5383 u84 84),Z352,Z352⟩,⟨Z1981,Z6718,Z1981,Z1981⟩,(R Z3263 u111 111),Z4809⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5543 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z2225 43),Z7200,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3710,(R Z4921 u84 84)⟩,⟨⟨(R Z1304 u90 90),(R Z5666 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2553 113),Z4224,(R (R Z5019 u96 96) u126 126)⟩,⟨⟨Z1578,(R Z5778 u96 96),Z1578,Z1578⟩,(R u64 Z2851 64),Z4628,(R Z5256 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5266 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1586,(R Z5787 u96 96),Z1586,Z1586⟩,Z2872,Z4648⟩,⟨⟨(R Z377 u16 16),(R Z5418 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1996,Z6733,Z1996,Z1996⟩,(R u64 Z3271 64),Z4817⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5549 u96 96) u126 126),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u107 Z2239 107),(R Z7355 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3719,Z4929⟩,⟨⟨Z1315,Z5676,Z1315,Z1315⟩,(R u49 Z2588 49),Z4244,Z5026⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5284,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u64 Z1632 64),Z5811,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R (R Z2995 u90 90) u126 126),(R Z4724 u126 126)⟩,⟨⟨(R u107 Z545 107),Z5451,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z2050,Z6803,Z2050,Z2050⟩,Z3434,(R Z4839 u96 96)⟩,⟨⟨Z1065,(R Z5595 u90 90),Z1065,Z1065⟩,⟨(R u107 Z2276 107),Z7568,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3876,(R Z4948 u84 84)⟩,⟨⟨Z1395,(R (R Z5715 u96 96) u126 126),Z1395,Z1395⟩,(R u49 Z2694 49),(R Z4416 u126 126),Z5051⟩⟩,⟨⟨⟨Z189,(R Z5308 u126 126),Z189,Z189⟩,⟨(R u43 Z1789 43),(R Z5835 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z3076,(R Z4768 u84 84)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5480,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u112 Z2092 112),Z6934,(R u112 Z2092 112),(R u112 Z2092 112)⟩,Z3578,(R Z4865 u96 96)⟩,⟨⟨(R u94 Z1138 94),(R Z5617 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u109 Z2326 109),Z4036,(R Z4982 u90 90)⟩,⟨⟨Z1430,Z5747,Z1430,Z1430⟩,Z2776,Z4528,Z5218⟩⟩,⟨⟨⟨Z310,(R Z5326 u84 84),Z310,Z310⟩,⟨Z1890,(R Z5860 u126 126),Z1890,Z1890⟩,(R u64 Z3172 64),(R Z4790 u84 84)⟩,⟨⟨(R Z773 u111 111),Z5507,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z2204 u110 110),Z7095,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3675,Z4888⟩,⟨⟨Z1218,(R Z5637 u90 90),Z1218,Z1218⟩,(R u113 Z2508 113),Z4112,Z5006⟩,⟨⟨(R u94 Z1501 94),(R Z5765 u96 96),(R u94 Z1501 94),(R u94 Z1501 94)⟩,Z2823,(R (R Z4582 u96 96) u126 126),(R Z5240 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5270 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1592,Z5793,Z1592,Z1592⟩,(R Z2888 u128 128),(R Z4666 u126 126)⟩,⟨⟨Z386,Z5422,Z386,Z386⟩,⟨Z2021,Z6738,Z2021,Z2021⟩,(R u64 Z3279 64),Z4822⟩,⟨⟨(R Z984 u84 84),Z5562,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u43 Z2244 43),Z7408,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3735,Z4934⟩,⟨⟨Z1322,Z5689,Z1322,Z1322⟩,(R u113 Z2617 113),(R Z4254 u84 84),Z5030⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5290 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5815,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u43 Z3009 43),Z4736⟩,⟨⟨(R u107 Z557 107),(R Z5462 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z2056,Z6835,Z2056,Z2056⟩,Z3462,(R Z4849 u96 96)⟩,⟨⟨Z1096,(R Z5604 u90 90),Z1096,Z1096⟩,⟨(R u45 Z2300 45),Z7614,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3984,(R Z4956 u96 96)⟩,⟨⟨Z1416,Z5722,Z1416,Z1416⟩,(R u113 Z2718 113),(R (R Z4462 u90 90) u126 126),Z5055⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z5312 u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1841,Z5840,Z1841,Z1841⟩,(R Z3101 u128 128),(R Z4774 u96 96)⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z5487,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6961,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3616,Z4873⟩,⟨⟨Z1167,(R Z5622 u90 90),Z1167,Z1167⟩,(R u45 Z2335 45),Z4048,(R Z4987 u90 90)⟩,⟨⟨Z1449,Z5751,Z1449,Z1449⟩,(R Z2785 u126 126),(R Z4546 u126 126),Z5223⟩⟩,⟨⟨⟨Z343,(R (R Z5349 u84 84) u90 90),Z343,Z343⟩,⟨Z1939,Z5870,Z1939,Z1939⟩,(R u64 Z3220 64),(R (R Z4797 u84 84) u126 126)⟩,⟨⟨(R u112 (R u78 Z807 78) 112),(R (R Z5519 u90 90) u126 126),(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨(R u43 Z2213 43),Z7115,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3682,Z4893⟩,⟨⟨Z1231,(R (R Z5648 u90 90) u126 126),Z1231,Z1231⟩,(R u113 Z2515 113),(R Z4192 u84 84),Z5011⟩,⟨⟨(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),(R Z5770 u96 96),(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126)⟩,Z2831,Z4596,(R (R Z5245 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5275 u96 96) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1614,Z5798,Z1614,Z1614⟩,Z2946,Z4684⟩,⟨⟨(R u65 Z446 65),Z5427,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2029,Z6760,Z2029,Z2029⟩,Z3392,(R (R Z4828 u90 90) u96 96)⟩,⟨⟨Z993,(R Z5570 u126 126),Z993,Z993⟩,⟨(R u43 Z2251 43),Z7424,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3858,(R (R Z4939 u84 84) u90 90)⟩,⟨⟨Z1381,(R Z5703 u126 126),Z1381,Z1381⟩,Z2648,(R Z4288 u84 84),Z5035⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5295,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1742,Z5822,Z1742,Z1742⟩,(R u107 Z3037 107),(R Z4741 u96 96)⟩,⟨⟨(R Z587 u16 16),(R Z5467 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z2068,Z6863,Z2068,Z2068⟩,Z3467,Z4855⟩,⟨⟨Z1102,(R (R Z5608 u90 90) u96 96),Z1102,Z1102⟩,⟨(R u45 Z2309 45),Z7695,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z4008,Z4963⟩,⟨⟨Z1421,Z5729,Z1421,Z1421⟩,(R u113 Z2726 113),Z4484,(R Z5199 u84 84)⟩⟩,⟨⟨⟨Z263,(R (R Z5317 u84 84) u96 96),Z263,Z263⟩,⟨Z1859,(R Z5848 u126 126),Z1859,Z1859⟩,(R u45 Z3115 45),Z4780⟩,⟨⟨Z724,Z5493,Z724,Z724⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6997,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3620,Z4877⟩,⟨⟨Z1201,(R Z5628 u90 90),Z1201,Z1201⟩,(R u45 (R u43 Z2395 43) 45),Z4076,Z4995⟩,⟨⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R Z5755 u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,Z2797,(R Z4556 u96 96),Z5227⟩⟩,⟨⟨⟨Z349,(R (R Z5375 u84 84) u96 96),Z349,Z349⟩,⟨Z1967,Z6054,Z1967,Z1967⟩,(R (R Z3260 u111 111) u128 128),(R Z4803 u96 96)⟩,⟨⟨(R u112 (R u78 Z818 78) 112),Z5538,(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,⟨(R u43 Z2222 43),Z7152,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3688,(R Z4901 u126 126)⟩,⟨⟨(R (R Z1253 u84 84) u96 96),(R (R Z5652 u90 90) u126 126),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,(R u113 Z2549 113),(R Z4214 u96 96),(R Z5015 u96 96)⟩,⟨⟨Z1575,(R Z5775 u96 96),Z1575,Z1575⟩,Z2840,(R Z4616 u126 126),Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5279,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1618,Z5803,Z1618,Z1618⟩,Z2965,Z4712⟩,⟨⟨Z512,(R (R Z5433 u90 90) u96 96),Z512,Z512⟩,⟨(R Z2043 u111 111),(R Z6775 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3397,(R Z4834 u90 90)⟩,⟨⟨Z1005,(R Z5582 u126 126),Z1005,Z1005⟩,⟨(R u107 Z2271 107),Z7449,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3868,(R Z4943 u84 84)⟩,⟨⟨Z1391,(R Z5710 u96 96),Z1391,Z1391⟩,Z2668,Z4356,(R Z5040 u126 126)⟩⟩,⟨⟨⟨Z159,Z5300,Z159,Z159⟩,⟨Z1779,Z5827,Z1779,Z1779⟩,(R u64 Z3057 64),Z4747⟩,⟨⟨(R Z591 u16 16),(R Z5472 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u112 Z2084 112),Z6872,(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3569,(R Z4860 u96 96)⟩,⟨⟨Z1111,(R (R Z5613 u90 90) u96 96),Z1111,Z1111⟩,(R u109 Z2322 109),Z4024,Z4972⟩,⟨⟨Z1426,(R Z5736 u126 126),Z1426,Z1426⟩,Z2750,(R Z4514 u96 96),(R Z5207 u84 84)⟩⟩,⟨⟨⟨Z300,(R Z5321 u84 84),Z300,Z300⟩,⟨Z1875,(R Z5852 u126 126),Z1875,Z1875⟩,(R u109 Z3147 109),(R Z4784 u84 84)⟩,⟨⟨(R Z749 u16 16),Z5503,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2178,Z7078,Z2178,Z2178⟩,Z3656,Z4882⟩,⟨⟨Z1210,(R Z5632 u90 90),Z1210,Z1210⟩,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z4088,(R Z5000 u126 126)⟩,⟨⟨(R Z1489 u30 30),(R Z5760 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2818,(R Z4564 u96 96),(R Z5233 u126 126)⟩⟩,⟨⟨⟨Z353,(R (R Z5388 u84 84) u126 126),Z353,Z353⟩,⟨(R Z1991 u110 110),Z6719,(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u64 Z3265 64),Z4810⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5544 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z2228 107),Z7238,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3712,Z4923⟩,⟨⟨(R Z1305 u90 90),(R Z5668 u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u113 Z2554 113),Z4228,(R Z5020 u96 96)⟩,⟨⟨Z1579,(R Z5783 u96 96),Z1579,Z1579⟩,(R u64 Z2855 64),Z4634,Z5257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16882 ok16882)
