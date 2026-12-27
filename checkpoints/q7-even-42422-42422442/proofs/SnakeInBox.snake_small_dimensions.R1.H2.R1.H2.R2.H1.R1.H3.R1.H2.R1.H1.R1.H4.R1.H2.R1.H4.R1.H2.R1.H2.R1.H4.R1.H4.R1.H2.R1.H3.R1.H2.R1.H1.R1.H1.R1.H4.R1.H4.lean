import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150688575524852891828) (lf 6051198663690790535176) (lf 57349)) (node (lf 1946378259) (lf 105564659540012) (lf 8781496952580097933360) (lf 1946378259)) (node (lf 33538661720085) (lf 6641602572536254922782) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 950340894631034892) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 22541666230281) (lf 3326221) (lf 8707529812508821061644) (lf 22541666230281)) (node (lf 125906229469349) (lf 6346364587667236257808) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094124077) (lf 864793394311282728) (lf 4094124077) (lf 4094124077)) (node (lf 2056403) (lf 1004410478975811604) (lf 2056403) (lf 2056403))) (node (node (lf 918828891648401540) (lf 3277113) (lf 6567779561946705330196) (lf 918828891648401540)) (node (lf 90068884532266470469812234) (lf 918817891967795224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302181895) (lf 900825490670551092) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 1004399485067329574) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 8560081973902582349860) (lf 7748434236364146507923)) (node (lf 16040468623) (lf 105563719712796) (lf 16040468623) (lf 16040468623)) (node (lf 114912724033677) (lf 139651668508748) (lf 114912724033677) (lf 114912724033677)) (node (lf 893005) (lf 1044957721042681906) (lf 893005) (lf 893005)))) (node (node (node (lf 1204363) (lf 136905708437736) (lf 7674584199774221926408) (lf 1204363)) (node (lf 10478164980977407000588) (lf 927848737836482614) (lf 1062952873400696888) (lf 10478164980977407000588)) (node (lf 846776247694688404) (lf 7527091324072197799966) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038938879508502) (lf 950362884863918092) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 84122371432581) (lf 3408153) (lf 8781388846397831544844) (lf 84122371432581)) (node (lf 15503532199) (lf 6346436645261274316816) (lf 15503532199) (lf 15503532199)) (node (lf 12953542839) (lf 139653010489384) (lf 12953542839) (lf 12953542839)) (node (lf 778319) (lf 116010423418930) (lf 778319) (lf 778319))) (node (node (lf 10671480967) (lf 3342661) (lf 846758097833099284) (lf 10671480967)) (node (lf 33538124898317) (lf 7822176175558769311768) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877768) (lf 139653010587700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 1071979318001647654) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190661) (lf 3506557) (lf 8707709969688055742500) (lf 99516071190661)) (node (lf 3288670225) (lf 837764092583575580) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465414) (lf 1144030867007111240) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 130856044576824) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 4630814725) (lf 8255348797) (lf 6936777487219280986120) (lf 4630814725)) (node (lf 106113677910169) (lf 113262785462350) (lf 8781713156148537688168) (lf 106113677910169)) (node (lf 31339772715033) (lf 1144024267118673950) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 1004393985898496014) (lf 1777753) (lf 1777753))) (node (node (lf 2885804043) (lf 3178789) (lf 9002803818478277361676) (lf 2885804043)) (node (lf 57727112241161) (lf 864790094165737488) (lf 57727112241161) (lf 57727112241161)) (node (lf 1499295) (lf 7822257251347178405932) (lf 1499295) (lf 1499295)) (node (lf 827459) (lf 130856850292846) (lf 827459) (lf 827459))) (node (node (lf 10035389090457605750792) (lf 3457359) (lf 882798996190953514) (lf 10035389090457605750792)) (node (lf 130304007577771) (lf 7822230218754297856024) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 1008922876978036790) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 1062965521945559082) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268893319) (lf 878288798956634136) (lf 7674692302657953431590) (lf 10268893319)) (node (lf 63225878470707) (lf 918834384642424860) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465169) (lf 116010288668720) (lf 5436465169) (lf 5436465169)) (node (lf 7315726417) (lf 1044951125180874820) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 8781587002582412951560) (lf 4764852231)) (node (lf 352291) (lf 954875282128011340) (lf 352291) (lf 352291)) (node (lf 12685107371) (lf 7822194198753371848744) (lf 12685107371) (lf 12685107371)) (node (lf 761883) (lf 116009215361044) (lf 761883) (lf 761883))) (node (node (lf 42334217707533) (lf 3309867) (lf 6936642382528994508814) (lf 42334217707533)) (node (lf 97318121808009) (lf 7527172381168909221904) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412161093) (lf 7822347323339725979692) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 1004406082002976804) (lf 1925315) (lf 1925315))) (node (node (lf 114909770817673) (lf 3473755) (lf 1098986071956291652) (lf 114909770817673)) (node (lf 130304812884109) (lf 136352327991320) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 1008922877246472250) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266859) (lf 1044957720908464176) (lf 8255266859) (lf 8255266859))) (node (node (lf 84628054252196339615170568) (lf 16644595740) (lf 8707709972986590625834) (lf 84628054252196339615170568)) (node (lf 33538930286643) (lf 139651399090204) (lf 33538930286643) (lf 33538930286643)) (node (lf 8265082710607389065360) (lf 950357387037261832) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577880243) (lf 1099005867393450088) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 155659) (lf 7986896951) (lf 7231790284410349322248) (lf 155659)) (node (lf 3959644179) (lf 139651064365100) (lf 8781695110963702595632) (lf 3959644179)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 950349690724188172) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 79790579942186610048679940) (lf 3375377) (lf 846764700271607820) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 1143997877899690000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 954868685393788968) (lf 4094009373) (lf 4094009373)) (node (lf 2056347) (lf 1062965520469164052) (lf 2056347) (lf 2056347))) (node (node (lf 43432789811215) (lf 3440955) (lf 9002749779680795328532) (lf 43432789811215)) (node (lf 15772000427) (lf 6198817661073102192664) (lf 15772000427) (lf 15772000427)) (node (lf 13893165191) (lf 123158188687412) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 122606687027238) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004497941) (lf 3228021) (lf 6936777502612443775012) (lf 29139004497941)) (node (lf 1400975) (lf 136350045290524) (lf 1400975) (lf 1400975)) (node (lf 130306960629957) (lf 139651802726478) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 1098994319501459506) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1597587) (lf 136905574121688) (lf 6936723444023752441864) (lf 1597587)) (node (lf 10478164998020038557708) (lf 105565599064122) (lf 8707746011679214305340) (lf 10478164998020038557708)) (node (lf 1098981675319459988) (lf 7822257243650597011486) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2023641) (lf 1044957718492545036) (lf 2023641) (lf 2023641))) (node (node (lf 110511187435657) (lf 3375389) (lf 7231889365801174908940) (lf 110511187435657)) (node (lf 15503515783) (lf 1116985076228620304) (lf 15503515783) (lf 15503515783)) (node (lf 1581239) (lf 7527082324569524437036) (lf 1581239) (lf 1581239)) (node (lf 2089183) (lf 103364831109180) (lf 2089183) (lf 2089183))) (node (node (lf 9346855575561) (lf 3457353) (lf 8781496937186935144468) (lf 9346855575561)) (node (lf 26941055082509) (lf 6715389545532692463640) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1144016572147777590) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1004399485335765034) (lf 16577798375) (lf 16577798375))) (node (node (lf 810731505810817156) (lf 89619861569552) (lf 8707908128071660404772) (lf 810731505810817156)) (node (lf 11879686289) (lf 927836086473162780) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 1117009269511323724) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 950367286131720252) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221568645) (lf 892989) (lf 1044909887320424456) (lf 13221568645)) (node (lf 123708011454623) (lf 15033958563) (lf 123708011454623) (lf 123708011454623)) (node (lf 1405154423445291032) (lf 1117005967889383454) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101272277) (lf 950357387439915022) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476770955) (lf 3309861) (lf 7231970430594467725324) (lf 11476770955)) (node (lf 31338833158153) (lf 1116992772810129424) (lf 31338833158153) (lf 31338833158153)) (node (lf 1144019870952112286) (lf 927847087897952300) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 942147) (lf 950350791846445092) (lf 942147) (lf 942147))) (node (node (lf 114908697059469) (lf 3424597) (lf 846773497706807344) (lf 114908697059469)) (node (lf 103915460059277) (lf 7822239225953552613400) (lf 103915460059277) (lf 103915460059277)) (node (lf 7181295691) (lf 900825491073204282) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 1098994318964588586) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671546503) (lf 927848735823216664) (lf 8707908129171172032550) (lf 10671546503)) (node (lf 92487031319405306755432466) (lf 105565598990364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436416017) (lf 950337595827666952) (lf 5436416017) (lf 5436416017)) (node (lf 7315529777) (lf 1098994320709419076) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 9003074032256896827400) (lf 11208302727)) (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 103916399583387) (lf 6862999535715749363752) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 950350790772703252) (lf 614427) (lf 614427))) (node (node (lf 81000834017453136196747268) (lf 3244337) (lf 6936768483318561112078) (lf 81000834017453136196747268)) (node (lf 792726454291169416) (lf 1117004867438215184) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 97926681115943859833552900) (lf 1117009267363840044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 1004417077119418404) (lf 1597603) (lf 1597603))) (node (node (lf 7674638247921714299016) (lf 3514795) (lf 747687701855387684) (lf 7674638247921714299016)) (node (lf 8707709976289488486540) (lf 7822338305145354944536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 139653010636858) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1071972721602969648) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122774184073) (lf 105564056305694) (lf 8707800044979138199594) (lf 84122774184073)) (node (lf 33538661834789) (lf 136353266909212) (lf 33538661834789) (lf 33538661834789)) (node (lf 1008921229187940496) (lf 950362884595482632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852564565) (lf 1099008066416705644) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1138821) (lf 16712130743) (lf 792721504474628104) (lf 1138821)) (node (lf 12550627467) (lf 107215270084660) (lf 936846584397103154) (lf 12550627467)) (node (lf 134702859460787) (lf 1116987276191432734) (lf 134702859460787) (lf 134702859460787)) (node (lf 9002984002601856041108) (lf 950352989259120652) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 79791760605869320014209030) (lf 3522833) (lf 6125057699778824273932) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 105562780172304) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 1117002670025539624) (lf 103916399665325) (lf 103916399665325)) (node (lf 761941) (lf 116009483894820) (lf 761941) (lf 761941))) (node (node (lf 87420906365067) (lf 3277117) (lf 6567833605142233874452) (lf 87420906365067)) (node (lf 1417261) (lf 7379409281792660979736) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1144024268595068980) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1004410480183771174) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3449251) (lf 846766893926121508) (lf 46732801187861)) (node (lf 1958055) (lf 819747494782369820) (lf 1958055) (lf 1958055)) (node (lf 8707854109071898132676) (lf 16644833472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 116011630624824) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1409359877) (lf 17114816747) (lf 6936741458422261956616) (lf 1409359877)) (node (lf 1288081172555055118) (lf 139651064479802) (lf 8781587031169715273788) (lf 1288081172555055118)) (node (lf 65424633258023) (lf 900825489194156062) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728663) (lf 1098994316951322636) (lf 1728663) (lf 1728663))) (node (node (lf 7379382255801213173892) (lf 3490077) (lf 8781415867995595816972) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 6862963493724590800912) (lf 31338833174565) (lf 31338833174565)) (node (lf 2089153) (lf 864791195556429868) (lf 2089153) (lf 2089153)) (node (lf 1013431976714764496) (lf 122608701145156) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361898505) (lf 3375437) (lf 765702107344224292) (lf 44531361898505)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 954868686333313078) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 950362886877184042) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087049461892) (lf 105564056190992) (lf 8707628905994274553894) (lf 954862087049461892)) (node (lf 106114751766697) (lf 139649519812636) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297806) (lf 139654621413454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909421) (lf 1062952873400885308) (lf 909421) (lf 909421)))) (node (node (node (lf 11074183301) (lf 17114816751) (lf 8560136001704948105224) (lf 11074183301)) (node (lf 123708011454609) (lf 16644571203) (lf 123708011454609) (lf 123708011454609)) (node (lf 1531963) (lf 139653010407454) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1004417075643023374) (lf 15101272265) (lf 15101272265))) (node (node (lf 13624500363) (lf 3227943) (lf 8781496932788888633356) (lf 13624500363)) (node (lf 57728186064937) (lf 1144016569597640720) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557105825) (lf 139650863038508) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990885) (lf 950356289404665892) (lf 1990885) (lf 1990885))) (node (node (lf 114909770817679) (lf 3359063) (lf 129753110380600) (lf 114909770817679)) (node (lf 97318390243469) (lf 7379535382582227583000) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 123158188736570) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425608) (lf 122607358115888) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1253401) (lf 89620801110044) (lf 8560081977201117233194) (lf 1253401)) (node (lf 133603213615283) (lf 109964048269340) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573321) (lf 950349690455752712) (lf 123709085573321) (lf 123709085573321)) (node (lf 663601) (lf 1071972723750453328) (lf 663601) (lf 663601)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 6124985642184786214924) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 136353670520916) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16845856947) (lf 1116991674909098024) (lf 16845856947) (lf 16845856947)) (node (lf 1810643) (lf 950356288330924052) (lf 1810643) (lf 1810643))) (node (node (lf 95117487743109) (lf 3227955) (lf 8560136005003482988558) (lf 95117487743109)) (node (lf 1044931881915957384) (lf 1144030863249014800) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8412670172896167502018) (lf 139654621134892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 1062972118612672548) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422740499) (lf 3178857) (lf 6494019616045590200356) (lf 3422740499)) (node (lf 1450155) (lf 1144027565250953240) (lf 1450155) (lf 1450155)) (node (lf 100344827939107644646129676) (lf 954873085050912840) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 116010422566962) (lf 16040943787) (lf 16040943787))) (node (node (lf 720660063086346376) (lf 918841536971112478) (lf 6936777509209513541680) (lf 720660063086346376)) (node (lf 64324987412517) (lf 139652204494876) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 1004417075240370184) (lf 1728707) (lf 1728707)) (node (lf 136905641320629) (lf 6051162634893771505672) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1138823) (lf 16577781943) (lf 6125057697579801018376) (lf 1138823)) (node (lf 33537051025421) (lf 139651064430644) (lf 9002857882564526833714) (lf 33537051025421)) (node (lf 103915996881045) (lf 1116991674238009374) (lf 103915996881045) (lf 103915996881045)) (node (lf 729111) (lf 950357387305697292) (lf 729111) (lf 729111))) (node (node (lf 110510650499207) (lf 3277077) (lf 6936714439023520940044) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 6346391609265000529936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105565801365684) (lf 1144026466813050920) (lf 105565801365684) (lf 105565801365684)) (node (lf 761885) (lf 116009886548010) (lf 761885) (lf 761885))) (node (node (lf 113810124972175) (lf 3195205) (lf 801722101290909716) (lf 113810124972175)) (node (lf 59926672416811) (lf 6641584554839210524696) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 1144027567130001460) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1044957720237375526) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 1071946878650089508) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 954855485616750620) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1008918480139419720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 127557509644344) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483134469) (lf 1144052310303654074) (lf 7674638242969750470664) (lf 2483134469)) (node (lf 10805829783) (lf 109964250579016) (lf 9003074060844199149628) (lf 10805829783)) (node (lf 12282388647) (lf 123158188507166) (lf 12282388647) (lf 12282388647)) (node (lf 2023623) (lf 122606285078542) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399556) (lf 3440927) (lf 7674638245168773726220) (lf 7379454317793767399556)) (node (lf 26940786663433) (lf 1008900884195016720) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114292407) (lf 1116992774689177644) (lf 17114292407) (lf 17114292407)) (node (lf 1013431976446263456) (lf 127558315409512) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 44533509398541) (lf 3539277) (lf 1062939682751217700) (lf 44533509398541)) (node (lf 59927477723149) (lf 1116987275788779544) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443769540) (lf 1144024268729286710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 950373881993625642) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691192343) (lf 136352529252368) (lf 846767993437749286) (lf 3691192343)) (node (lf 864788446778294416) (lf 136351521865756) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436465229) (lf 116007604314120) (lf 5436465229) (lf 5436465229)) (node (lf 909393) (lf 1071979319478042684) (lf 909393) (lf 909393)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 7674728314962298044424) (lf 1006706695)) (node (lf 1008911880453079184) (lf 17047249088) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11585104750433446281242) (lf 6862963506918730334248) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564270233) (lf 1062972117136277518) (lf 14564270233) (lf 14564270233))) (node (node (lf 42333143932939) (lf 3162411) (lf 8707908114877520871436) (lf 42333143932939)) (node (lf 92919941079177) (lf 954868683783176208) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 1144024268058198060) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 116009483042852) (lf 1990887) (lf 1990887))) (node (node (lf 97317584773261) (lf 3490135) (lf 1062952876890751036) (lf 97317584773261)) (node (lf 130304007577741) (lf 918839887301017624) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634004080183119200394) (lf 1144024268997722170) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020815994978472) (lf 950367285326413872) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 48932092846101) (lf 13087801372) (lf 846770192461004842) (lf 48932092846101)) (node (lf 8929043885775664726162) (lf 15033958428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 950352988990685192) (lf 114912724066449) (lf 114912724066449)) (node (lf 8255332403) (lf 1062977070374420584) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 22541666164743) (lf 3195149) (lf 6936642381429482881036) (lf 22541666164743)) (node (lf 99517413531813) (lf 17047486659) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 7527091329569755938856) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 122605479067668) (lf 1827019) (lf 1827019))) (node (node (lf 918813498284261508) (lf 3408183) (lf 801728704534691860) (lf 918813498284261508)) (node (lf 58827831861259) (lf 774702701744455704) (lf 58827831861259) (lf 58827831861259)) (node (lf 8412670172895966150788) (lf 864793395116589108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1099000915631702052) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3342697) (lf 8707628904894762926116) (lf 12013707411)) (node (lf 11879637135) (lf 139653010358296) (lf 11879637135) (lf 11879637135)) (node (lf 130305886871749) (lf 927853686309896268) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 950367285460631602) (lf 1941613) (lf 1941613))) (node (node (lf 972865490711134344) (lf 139651064250398) (lf 7231970450385677025328) (lf 972865490711134344)) (node (lf 64325524332597) (lf 6346436652957855711262) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610181) (lf 1071972718918615048) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 8559919828922833928200) (lf 134705544077493) (lf 134705544077493)))))) (node (node (node (node (node (lf 155653) (lf 1103514964915290292) (lf 6493920521460625080328) (lf 155653)) (node (lf 3959660571) (lf 107215270019116) (lf 9002857881465015205936) (lf 3959660571)) (node (lf 64325524299813) (lf 6862963501421172195358) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 1004384090159480844) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 40133852274697) (lf 3211535) (lf 738678309214519308) (lf 40133852274697)) (node (lf 99517413499013) (lf 864774701002719248) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094124061) (lf 1116994973444030504) (lf 4094124061) (lf 4094124061)) (node (lf 1728667) (lf 950373880517230612) (lf 1728667) (lf 1728667))) (node (node (lf 1171471) (lf 3309881) (lf 738671706507608084) (lf 1171471)) (node (lf 10994736881380117200906) (lf 954846689523630104) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893181639) (lf 918839889180065844) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 950357389050527782) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3457393) (lf 8707655926492527198244) (lf 1220629)) (node (lf 1400999) (lf 900806791724777500) (lf 1400999) (lf 1400999)) (node (lf 130306960662733) (lf 954876383585796174) (lf 130306960662733) (lf 130306960662733)) (node (lf 892973) (lf 1062965522482430002) (lf 892973) (lf 892973)))) (node (node (node (lf 1335435) (lf 136905708437720) (lf 8560027915313891016712) (lf 1335435)) (node (lf 10478164998020038606868) (lf 136352529563702) (lf 1071960072789655608) (lf 10478164998020038606868)) (node (lf 1098981675319574692) (lf 1144014371513876510) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777875) (lf 950367282910494732) (lf 1777875) (lf 1777875))) (node (node (lf 92918464454789) (lf 3424537) (lf 6936723446222775697420) (lf 92918464454789)) (node (lf 100616656707719) (lf 864783497095872528) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581243) (lf 139654621102120) (lf 1581243) (lf 1581243)) (node (lf 778271) (lf 122607493185586) (lf 778271) (lf 778271))) (node (node (lf 13892837519) (lf 3375433) (lf 936830091722686484) (lf 13892837519)) (node (lf 59927477723179) (lf 1116985076765491224) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485861384) (lf 139654621200436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798631) (lf 1098994318696153126) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235077) (lf 3539325) (lf 8781496945983028166692) (lf 117108257235077)) (node (lf 1369121227708629008) (lf 105564659351580) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 100948774286038799349235726) (lf 139653010751560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 130856849883192) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 9463472261) (lf 8255283261) (lf 7674647250169005228040) (lf 9463472261)) (node (lf 123705863954585) (lf 116561118781524) (lf 9003074085033454960744) (lf 123705863954585)) (node (lf 31339638497305) (lf 1117004868377739294) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385289) (lf 950352989393338382) (lf 5973385289) (lf 5973385289))) (node (node (lf 5033287691) (lf 3195173) (lf 6936777489418304241676) (lf 5033287691)) (node (lf 31339370061861) (lf 1116991673298485264) (lf 31339370061861) (lf 31339370061861)) (node (lf 2089143) (lf 1008908582655574060) (lf 2089143) (lf 2089143)) (node (lf 876647) (lf 134154579869812) (lf 876647) (lf 876647))) (node (node (lf 10035389090457605734408) (lf 3539279) (lf 1062942981286101034) (lf 10035389090457605734408)) (node (lf 103915460059301) (lf 1116991673835356184) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443753096) (lf 1144030865799151670) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 1062972119015325738) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12282175639) (lf 105564056256536) (lf 8560136018197622521894) (lf 12282175639)) (node (lf 92484965266054652776169490) (lf 954863182198259740) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436448841) (lf 14160748600) (lf 5436448841) (lf 5436448841)) (node (lf 7315726385) (lf 1062965523690389572) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 79187223900077411688054791) (lf 3293443) (lf 9002947931467330224136) (lf 79187223900077411688054791)) (node (lf 417827) (lf 954875284275494988) (lf 417827) (lf 417827)) (node (lf 12685107355) (lf 1008900885805629480) (lf 12685107355) (lf 12685107355)) (node (lf 680011) (lf 122606285127700) (lf 680011) (lf 680011))) (node (node (lf 42334217805837) (lf 3326251) (lf 846764700405825550) (lf 42334217805837)) (node (lf 128104984289445) (lf 7600959357463881646096) (lf 128104984289445) (lf 128104984289445)) (node (lf 55531042054213) (lf 1117005968828907564) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925283) (lf 950367284521107492) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559497) (lf 3490139) (lf 1062963872007028816) (lf 114910844559497)) (node (lf 6936768500368374268044) (lf 139650862874648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1117009268303364154) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 1062946276331118640) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330573028832560988168) (lf 17047248924) (lf 8781496949281563050026) (lf 10330573028832560988168)) (node (lf 31339638579237) (lf 123158993141788) (lf 31339638579237) (lf 31339638579237)) (node (lf 941365585509941392) (lf 1004400582565707784) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224480056519836713138) (lf 1071986467847127148) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 548883) (lf 16712130803) (lf 7674512142180183867400) (lf 548883)) (node (lf 10671579283) (lf 105565196288035) (lf 8781713125362212110384) (lf 10671579283)) (node (lf 93091568025196665124454420) (lf 7600833264370896437278) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 1004392886252634124) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 79791760533807327459983364) (lf 3408145) (lf 882793497290637324) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 711647907975233552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11658617006051033448476) (lf 123158188589096) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9224371956932425629850) (lf 1062972117538930708) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9961376916589078724614) (lf 3506491) (lf 6936723450620822208532) (lf 9961376916589078724614)) (node (lf 129205167038635) (lf 6346391613663047041048) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 136352328220724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 950362886608748582) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3277173) (lf 7674647265562168016932) (lf 46731190542357)) (node (lf 1958059) (lf 139648580173852) (lf 1958059) (lf 1958059)) (node (lf 121509793800333) (lf 123159530963028) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 103359663538232) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 7158066364012550996100) (lf 2056315) (lf 7674593206973476683784) (lf 7158066364012550996100)) (node (lf 1302559) (lf 107215270133818) (lf 8781532987974186729532) (lf 1302559)) (node (lf 1499191) (lf 1008908581716049950) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 1062965519932293132) (lf 1777815) (lf 1777815))) (node (node (lf 110512261177481) (lf 3391773) (lf 7674611223571009454092) (lf 110512261177481)) (node (lf 8486322021408760414342) (lf 1144006673992843280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953510047) (lf 7600869300864496861228) (lf 12953510047) (lf 12953510047)) (node (lf 1826975) (lf 116011094507580) (lf 1826975) (lf 1826975))) (node (node (lf 26939175854093) (lf 3490121) (lf 9002857866071852417044) (lf 26939175854093)) (node (lf 59926672416805) (lf 6862963498122637312024) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 900825490804768822) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 950357389318963242) (lf 15638257863) (lf 15638257863))) (node (node (lf 954846693886673028) (lf 107212047613968) (lf 8781713118765142343716) (lf 954846693886673028)) (node (lf 12953460905) (lf 954857684640038940) (lf 12953460905) (lf 12953460905)) (node (lf 131405666967695) (lf 1144030867275546700) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 950373883201585212) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 10000375941) (lf 7852630077) (lf 1062924286098341896) (lf 10000375941)) (node (lf 106113677861009) (lf 15033958467) (lf 106113677861009) (lf 106113677861009)) (node (lf 11511025036863824265240) (lf 1144027565653606430) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368585) (lf 116008006647822) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624254603) (lf 3326245) (lf 7674692288364302270476) (lf 13624254603)) (node (lf 57728185999397) (lf 1144014370574352400) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953559217) (lf 954868685662224428) (lf 12953559217) (lf 12953559217)) (node (lf 106994141370981130044981282) (lf 1004393987374891044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 88520417992841) (lf 3473749) (lf 1062946279820984368) (lf 88520417992841)) (node (lf 130304812884139) (lf 1116992773347000344) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302214667) (lf 918839889582719034) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899561) (lf 950357389721616432) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282224791) (lf 954870333587488792) (lf 6936768498711723900970) (lf 12282224791)) (node (lf 102816619602099) (lf 123157785034780) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858317001) (lf 1004380791356112904) (lf 114912858317001) (lf 114912858317001)) (node (lf 860241) (lf 1044951125986181200) (lf 860241) (lf 860241)))) (node (node (node (lf 13355786375) (lf 3424519) (lf 6936615359831718608908) (lf 13355786375)) (node (lf 1466531) (lf 123159128334414) (lf 1466531) (lf 1466531)) (node (lf 138001394393259) (lf 864790095776350248) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 1004393986301149204) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017453136398098436) (lf 3309873) (lf 6936777490517815869454) (lf 81000834017453136398098436)) (node (lf 1044931881915957412) (lf 1144026465202438160) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 117111747322053) (lf 1144030865128063020) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1044951123033391140) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638256168252850316) (lf 3228003) (lf 6936723459416915230756) (lf 7674638256168252850316)) (node (lf 8707709974640019669132) (lf 1117004867975086104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 139654621249594) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1071979318672736304) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520954929289) (lf 105563720015902) (lf 8707908131370195288106) (lf 88520954929289)) (node (lf 33538661834773) (lf 139651801792540) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 1004406080123928584) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 1099009165123027054) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204357) (lf 17114783987) (lf 846764700003172360) (lf 1204357)) (node (lf 837756402512576650) (lf 918841538447507508) (lf 1071954575231483954) (lf 837756402512576650)) (node (lf 99517816152213) (lf 1144008873955655710) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1004396184787566604) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760605869320014209028) (lf 3178773) (lf 6272631652368769122316) (lf 79791760605869320014209028)) (node (lf 10846928731713944436742) (lf 123154966216720) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115557138605) (lf 1144024267789762600) (lf 106115557138605) (lf 106115557138605)) (node (lf 6241820701) (lf 122606553661476) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731956875) (lf 3350935) (lf 792714902036152340) (lf 9731956875)) (node (lf 26941055131685) (lf 1116979579207270424) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1117004869854134324) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 950373881725190182) (lf 16443547813) (lf 16443547813))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 936838887815708708) (lf 83417800140907063963435012)) (node (lf 16040386703) (lf 105564390883356) (lf 16040386703) (lf 16040386703)) (node (lf 8117504253868195217548) (lf 17047486656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307833036972) (lf 122608700391480) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 2483101701) (lf 17114816699) (lf 7674611221371986198536) (lf 2483101701)) (node (lf 1288081172555022350) (lf 109964048269347) (lf 8707908141265799938108) (lf 1288081172555022350)) (node (lf 11437233557518980268054) (lf 918839887703670814) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1827015) (lf 1099000914021089292) (lf 1827015) (lf 1827015))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 9002776796880513089548) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 864785696119160848) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114341535) (lf 7379517379178834346028) (lf 17114341535) (lf 17114341535)) (node (lf 8302034753247350751392) (lf 116012436684880) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 44533509398543) (lf 3391821) (lf 792723705108496420) (lf 44533509398543)) (node (lf 33538124849165) (lf 7600833261072361553944) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668971721) (lf 123158188703798) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 1004406082405629994) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087250813060) (lf 107215269789712) (lf 6936768496512700645414) (lf 954862087250813060)) (node (lf 97318390276241) (lf 819754091852234780) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092016033906830) (lf 139653010849876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976881) (lf 1062965523153518652) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 13221666949) (lf 17114783983) (lf 8707709954294892953608) (lf 13221666949)) (node (lf 864779649745617040) (lf 16644595904) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 33539064487979) (lf 139654621020190) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711950553) (lf 1044951121556996110) (lf 16711950553) (lf 16711950553))) (node (node (lf 7453250302387237781643) (lf 3260711) (lf 9002857861673805905932) (lf 7453250302387237781643)) (node (lf 57727649128457) (lf 900825488254631952) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115489988768) (lf 7822320301741961707564) (lf 106115489988768) (lf 106115489988768)) (node (lf 1876163) (lf 1004399484933111844) (lf 1876163) (lf 1876163))) (node (node (lf 88520417976457) (lf 3408215) (lf 882808891795603516) (lf 88520417976457)) (node (lf 130304007577765) (lf 1116994972370288664) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 136352328269882) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425576) (lf 846773492539424816) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 31337759301653) (lf 107212987154460) (lf 8707655929791062081578) (lf 31337759301653)) (node (lf 133602810945683) (lf 112163071557660) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858284177) (lf 1004392885984198664) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577299093589848621104) (lf 1071979320820219984) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 6272559594774731063308) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 139652205404244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12550758555) (lf 1144013272673321000) (lf 12550758555) (lf 12550758555)) (node (lf 1810635) (lf 1004399483859370004) (lf 1810635) (lf 1810635))) (node (node (lf 112711552868493) (lf 3277107) (lf 8707709957593427836942) (lf 112711552868493)) (node (lf 1044931881915941000) (lf 139653010292752) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7822338331541218279556) (lf 864791196093300788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1071972720797663268) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422773267) (lf 3211625) (lf 6936741473815424745508) (lf 3422773267)) (node (lf 11879669903) (lf 1008922874964770840) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114897932) (lf 123158725656648) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 122607492333618) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969714099905612644488) (lf 927848736225869854) (lf 8707664940288851722288) (lf 7969714099905612644488)) (node (lf 64324987412501) (lf 16644833308) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 1044957718224109576) (lf 1990867) (lf 1990867)) (node (lf 136905641205973) (lf 6493884492663606050824) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1204359) (lf 9372063017957968363702) (lf 6493992579054663139336) (lf 1204359)) (node (lf 33537050976269) (lf 105565331415094) (lf 882808885621522488) (lf 33537050976269)) (node (lf 134702859460773) (lf 1144013272002232350) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 1004400582834143244) (lf 680007) (lf 680007))) (node (node (lf 92919001325703) (lf 3293461) (lf 7674584201973245181964) (lf 92919001325703)) (node (lf 10847144912192639614982) (lf 864777999537651728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 105565801365676) (lf 1008919577503580200) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305045) (lf 122606956314666) (lf 15101305045) (lf 15101305045))) (node (node (lf 13892722831) (lf 3227973) (lf 6936777493816350752788) (lf 13892722831)) (node (lf 33538124898341) (lf 6862945483724127797272) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 1008922876843819060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1062965521677123622) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190675) (lf 3416479) (lf 1098968476816965668) (lf 99516071190675)) (node (lf 26941055115281) (lf 136350716461084) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898083468) (lf 1144026468960534600) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960527) (lf 127558314950712) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 4630618117) (lf 1007733) (lf 8560081958509419560968) (lf 4630618117)) (node (lf 10805829775) (lf 112163072270412) (lf 9003083068043453907004) (lf 10805829775)) (node (lf 1107986125593821334) (lf 136352328040478) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 950349690858405902) (lf 1630359) (lf 1630359))) (node (node (lf 1138699) (lf 3473695) (lf 8560081960708442816524) (lf 1138699)) (node (lf 57727649128487) (lf 1116987275251908624) (lf 57727649128487) (lf 57727649128487)) (node (lf 1532063) (lf 1144014372453400620) (lf 1532063) (lf 1532063)) (node (lf 843877) (lf 129756533358700) (lf 843877) (lf 843877))) (node (node (lf 44533509398537) (lf 3359055) (lf 846768000148668454) (lf 44533509398537)) (node (lf 97318390292645) (lf 1144008873553002520) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 1144026467752575030) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1004417077522071594) (lf 1908841) (lf 1908841))) (node (node (lf 3691241495) (lf 139648916652048) (lf 1044926379994841126) (lf 3691241495)) (node (lf 1466419) (lf 139650056749084) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 116007872749580) (lf 44535523155985) (lf 44535523155985)) (node (lf 909361) (lf 1098981670956720188) (lf 909361) (lf 909361)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 8560172030501967134728) (lf 2617319431)) (node (lf 1008911880453030032) (lf 136352865214536) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11585104750433446215706) (lf 864785697729773608) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16711884953) (lf 1071972719321268238) (lf 16711884953) (lf 16711884953))) (node (node (lf 15944059559941) (lf 3195179) (lf 8781695091172493295628) (lf 15944059559941)) (node (lf 128104447402149) (lf 123158188392464) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 7822338316140471222316) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 122606552809508) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817677) (lf 3359067) (lf 1071960076145508412) (lf 114909770817677)) (node (lf 103915460010125) (lf 927847086555775000) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1117004870256787514) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1004410480854859824) (lf 1925227) (lf 1925227))) (node (node (lf 10330428896601853558792) (lf 112163272884252) (lf 7231970447087142141994) (lf 10330428896601853558792)) (node (lf 8929061900174174208146) (lf 16644571164) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 1004396184519131144) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 1071984268823871592) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 40133852209159) (lf 3244301) (lf 7231790286609372577804) (lf 40133852209159)) (node (lf 95119098552453) (lf 17047683267) (lf 95119098552453) (lf 95119098552453)) (node (lf 33539064504349) (lf 7822239234749645635624) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056415) (lf 950362885400789012) (lf 2056415) (lf 2056415))) (node (node (lf 7527046280383705464964) (lf 3424567) (lf 846764700808478740) (lf 7527046280383705464964)) (node (lf 10994520700901422022666) (lf 810731499300290584) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1630279) (lf 1008908583192444980) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 950352991003951142) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403111059) (lf 3285391) (lf 8781415881189735350308) (lf 10403111059)) (node (lf 16040468647) (lf 139654620971032) (lf 16040468647) (lf 16040468647)) (node (lf 112713566560397) (lf 954875284074168396) (lf 112713566560397) (lf 112713566560397)) (node (lf 893035) (lf 1004410480989077554) (lf 893035) (lf 893035))) (node (node (lf 972865490711117960) (lf 107215269986344) (lf 7674692308155511570480) (lf 972865490711117960)) (node (lf 31339638464533) (lf 864783498035396638) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1071979315988381704) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117027414004498644) (lf 8707493781512778776584) (lf 1117027414004498644) (lf 1117027414004498644)))))) (node (node (node (node (node (lf 90119) (lf 1117027413064843444) (lf 6567707497755597504520) (lf 90119)) (node (lf 2080595987) (lf 918841537910636588) (lf 8707746005082144538672) (lf 2080595987)) (node (lf 64325524299797) (lf 864785697058684958) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 116009215295500) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 40134926016521) (lf 3244303) (lf 765699906978791436) (lf 40134926016521)) (node (lf 125906229502117) (lf 7526956208386795044880) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 918839888374759464) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1044951121959649300) (lf 2056395) (lf 2056395))) (node (node (lf 17043571204103) (lf 3359035) (lf 6936714443421567451156) (lf 17043571204103)) (node (lf 12550774955) (lf 136349642620952) (lf 12550774955) (lf 12550774955)) (node (lf 13490512007) (lf 927847088434823220) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1004400584578973734) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944596496403) (lf 3482023) (lf 9002803831672416895012) (lf 15944596496403)) (node (lf 11476983951) (lf 927828389891653660) (lf 11476983951) (lf 11476983951)) (node (lf 121510062301325) (lf 123159128309838) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1062972119552196658) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1597579) (lf 1121531563521933528) (lf 8707601867903835865096) (lf 1597579)) (node (lf 10478164998020038606860) (lf 139651064447030) (lf 1098981670956531768) (lf 10478164998020038606860)) (node (lf 1098981675319574676) (lf 864793393640194078) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827033) (lf 1004410478438940684) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325701) (lf 3473689) (lf 6494019602851450667020) (lf 92919001325701)) (node (lf 12282290311) (lf 7379454313390888255504) (lf 12282290311) (lf 12282290311)) (node (lf 12953542815) (lf 864790096044785708) (lf 12953542815) (lf 12953542815)) (node (lf 1843423) (lf 14161281080) (lf 1843423) (lf 1843423))) (node (node (lf 7600770206283894702214) (lf 3408201) (lf 1098959680723943444) (lf 7600770206283894702214)) (node (lf 59926403964941) (lf 1144006674529714200) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 864793395250806838) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136316053) (lf 3383707) (lf 9002857874867945439268) (lf 117110136316053)) (node (lf 11879686313) (lf 900814488306286620) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 139654621364296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 134154579509304) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 10000343173) (lf 958573) (lf 846751500763332616) (lf 10000343173)) (node (lf 106113677910161) (lf 116561320345684) (lf 9003083092232709718120) (lf 106113677910161)) (node (lf 11511025036863824265240) (lf 1144026466141962270) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973385241) (lf 950356287928270862) (lf 5973385241) (lf 5973385241))) (node (node (lf 9597722763) (lf 3227941) (lf 846753699786588172) (lf 9597722763)) (node (lf 26940786647049) (lf 1144013271062708240) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114259615) (lf 900825490133680172) (lf 17114259615) (lf 17114259615)) (node (lf 942183) (lf 134151156957279) (lf 942183) (lf 942183))) (node (node (lf 79724190736521) (lf 3375445) (lf 1098971778305130538) (lf 79724190736521)) (node (lf 95119232770189) (lf 1144013271599579160) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 139653010604086) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1071972721200316458) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671546515) (lf 107215269855256) (lf 8707709970787567370278) (lf 10671546515)) (node (lf 92487031319406406334308386) (lf 136351656099868) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535388905489) (lf 950336496316022792) (lf 44535388905489) (lf 44535388905489)) (node (lf 893009) (lf 1062972120760156228) (lf 893009) (lf 893009)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 8707908112678497615880) (lf 9597689991)) (node (lf 1351843) (lf 136353133649996) (lf 1351843) (lf 1351843)) (node (lf 16845873339) (lf 1116987276862521384) (lf 16845873339) (lf 16845873339)) (node (lf 679963) (lf 950349691261059092) (lf 679963) (lf 679963))) (node (node (lf 80999653353768227677749252) (lf 3178801) (lf 6936714440123032567822) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 1144024266179149840) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 1144027566593130540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1004410480049553444) (lf 1990851) (lf 1990851))) (node (node (lf 114910844690577) (lf 3539291) (lf 1062977066146562152) (lf 114910844690577)) (node (lf 8707709976289488486564) (lf 1117002668951797784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1144030866067587130) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1062965522348212272) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560971784) (lf 878304192522305566) (lf 9002857878166480322602) (lf 10330573028832560971784)) (node (lf 31339638579221) (lf 136353132675100) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229322190992) (lf 116007603994632) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007157) (lf 1071986468652433516) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114800375) (lf 8707529810309797806088) (lf 77978150488493595035746308)) (node (lf 10671579275) (lf 105565197197364) (lf 9003074054247129382960) (lf 10671579275)) (node (lf 103915996995749) (lf 7822194193255813709854) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 950350790235832332) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 79791760605864921497911300) (lf 3440913) (lf 1062937482385784844) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 756683904920027152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 136352328122408) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810525) (lf 1071972719723921428) (lf 1810525) (lf 1810525))) (node (node (lf 9961593089371192508422) (lf 3178813) (lf 6494019607249497178132) (lf 9961593089371192508422)) (node (lf 15771984011) (lf 6862900447727854010392) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 139650863104052) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1004406082137194534) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 3342709) (lf 8781451909986754379812) (lf 46732801155093)) (node (lf 16040419471) (lf 774711497837576220) (lf 16040419471) (lf 16040419471)) (node (lf 130305886822541) (lf 136353670496340) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 116011093688376) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1089541) (lf 1007675) (lf 8560036922513145774088) (lf 1089541)) (node (lf 10551960965571011592206) (lf 927848738104918074) (lf 8560226102284798001212) (lf 10551960965571011592206)) (node (lf 31339772796967) (lf 1116994972772941854) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 1071972719187050508) (lf 1728711) (lf 1728711))) (node (node (lf 110512261243017) (lf 3440925) (lf 8560054939110678544396) (lf 110512261243017)) (node (lf 1384489) (lf 6641602564839673528336) (lf 1384489) (lf 1384489)) (node (lf 17114341559) (lf 1144013272941756460) (lf 17114341559) (lf 17114341559)) (node (lf 123709890896033) (lf 122608164274236) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 44531361898509) (lf 3539273) (lf 8707800032884510294036) (lf 44531361898509)) (node (lf 33538393350157) (lf 864785696656031768) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 918839889314283574) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 116009885696042) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087250813074) (lf 878288798419763216) (lf 9003074047650059616292) (lf 954862087250813074)) (node (lf 11879653521) (lf 123156845395996) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 139654621397068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 1044951124644003900) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 11074117765) (lf 7852499005) (lf 7231970428395444469768) (lf 11074117765)) (node (lf 123705863905425) (lf 15033983168) (lf 123705863905425) (lf 123705863905425)) (node (lf 1405154423445192728) (lf 1008922875367424030) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16711885013) (lf 122605076414478) (lf 16711885013) (lf 16711885013))) (node (node (lf 10403045515) (lf 3162407) (lf 8560136003903971360780) (lf 10403045515)) (node (lf 57727112224777) (lf 864793392700669968) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559201) (lf 123158188621868) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 950352990869733412) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059465) (lf 3490133) (lf 846774597218435122) (lf 114908697059465)) (node (lf 130303739125901) (lf 1144014371111223320) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291179273090748661770) (lf 927847088837476410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108474212521) (lf 1004400585250062384) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159239) (lf 136352529317912) (lf 7231916403891613597738) (lf 12282159239)) (node (lf 100617462112403) (lf 136351924568092) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573325) (lf 950340894362599432) (lf 123709085573325) (lf 123709085573325)) (node (lf 860209) (lf 1062965524495695952) (lf 860209) (lf 860209)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 720657313635139596) (lf 11208351879)) (node (lf 1351717) (lf 136353267867726) (lf 1351717) (lf 1351717)) (node (lf 12550824107) (lf 7379508369780556333096) (lf 12550824107) (lf 12550824107)) (node (lf 104576584825608356753915930) (lf 950352989795991572) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743115) (lf 3162419) (lf 846754799298215950) (lf 95117487743115)) (node (lf 8560081976655523119240) (lf 1144027564714082320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 136354475638828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1044957720103157796) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3309923) (lf 8560036937906308562980) (lf 1204243)) (node (lf 8707709976289488437388) (lf 1144026465739309080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 918844288031883336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 1098994319367241776) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520954912905) (lf 107215269904414) (lf 8781695107665167712298) (lf 88520954912905)) (node (lf 64325524299827) (lf 123159530078236) (lf 64325524299827) (lf 64325524299827)) (node (lf 696403) (lf 950367282642059272) (lf 696403) (lf 696403)) (node (lf 13724904574675183108148) (lf 1099009165928333422) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1335429) (lf 17114783975) (lf 936836692550746120) (lf 1335429)) (node (lf 15944730714125) (lf 927848737702264884) (lf 1098976173398360114) (lf 15944730714125)) (node (lf 134702322573477) (lf 864790095105261598) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 950356287794053132) (lf 729159) (lf 729159))) (node (node (lf 84122371432583) (lf 3195157) (lf 6493992581253686394892) (lf 84122371432583)) (node (lf 10847144912192706764834) (lf 136349105750032) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 864795044787683500) (lf 7822338313941447966760) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 761933) (lf 116009618112550) (lf 761933) (lf 761933))) (node (node (lf 87420906365063) (lf 3547567) (lf 6936768486617095995412) (lf 87420906365063)) (node (lf 33538393350187) (lf 1144001176971493400) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933166948361) (lf 1144026467618357300) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1004417077253636134) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 1044925280483213348) (lf 83418980840614172431630340)) (node (lf 1958031) (lf 900812289282998300) (lf 1958031) (lf 1958031)) (node (lf 8707800064226900869260) (lf 17047683264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 116012436029496) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630585349) (lf 16846315707) (lf 8707628889501600137224) (lf 4630585349)) (node (lf 88521357615255) (lf 109964049014856) (lf 8781695117560772362300) (lf 88521357615255)) (node (lf 11437512781245968695334) (lf 927847086958428190) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2023647) (lf 950340894765252622) (lf 2023647) (lf 2023647))) (node (node (lf 7379454317793297612932) (lf 3359007) (lf 6936768482219049484300) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 1532087) (lf 7822239236948668891180) (lf 1532087) (lf 1532087)) (node (lf 1013431976714764448) (lf 122609506451536) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 26939175837705) (lf 3440973) (lf 801730904363253796) (lf 26939175837705)) (node (lf 59927477723173) (lf 7822194189957278826520) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 136352328237110) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 950367284923760682) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 918841536031588368) (lf 8707655927592038826022) (lf 1237015)) (node (lf 106114751766673) (lf 105565196288028) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 139654621462612) (lf 1712209) (lf 1712209)) (node (lf 909417) (lf 1062972120223285308) (lf 909417) (lf 909417)))) (node (node (node (lf 13221798021) (lf 1148555360443678942) (lf 8781496930589865377800) (lf 13221798021)) (node (lf 1008894837821472912) (lf 17047224355) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 32439015923739) (lf 6641602578033813061672) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272217) (lf 1044957718626762766) (lf 15101272217) (lf 15101272217))) (node (node (lf 1155085) (lf 3309863) (lf 8707745985290935238668) (lf 1155085)) (node (lf 57728185999369) (lf 918839886764146704) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 1008916279237083180) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 950357388916310052) (lf 1876131) (lf 1876131))) (node (node (lf 97316510998665) (lf 3424599) (lf 936852087324147772) (lf 97316510998665)) (node (lf 103915728511117) (lf 1144016570134511640) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 139650863153210) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 950362887279837232) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759301641) (lf 100060054863900) (lf 8781442906086034505770) (lf 31337759301641)) (node (lf 6863008549520194945170) (lf 113262583201820) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573265) (lf 950350789967396872) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 1098994321514725456) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1122313) (lf 3326217) (lf 6493920523659648335884) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 17047486499) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16845856939) (lf 6863008542915004121128) (lf 16845856939) (lf 16845856939)) (node (lf 2056413) (lf 950357387842568212) (lf 2056413) (lf 2056413))) (node (node (lf 112711552835717) (lf 3326259) (lf 738678309751390228) (lf 112711552835717)) (node (lf 1400875) (lf 139654620905488) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7527091336166825705524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1071979317867429924) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3260777) (lf 7674611236765148987428) (lf 10134659219)) (node (lf 16040468651) (lf 1117009266021662744) (lf 16040468651) (lf 16040468651)) (node (lf 130306155323595) (lf 136352865189960) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 846774592051052594) (lf 15772246187) (lf 15772246187))) (node (node (lf 972865490711134356) (lf 954870333990141982) (lf 846773490995888176) (lf 972865490711134356)) (node (lf 33538930286629) (lf 17047486492) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 1062965519663857672) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 6936606350433440595976) (lf 136905641205941) (lf 136905641205941))))) (node (node (node (node (lf 1335431) (lf 136905775554793) (lf 738665109437841416) (lf 1335431)) (node (lf 51129237020685) (lf 107215270101046) (lf 936852081955274808) (lf 51129237020685)) (node (lf 134702859460757) (lf 6863008537417445982238) (lf 134702859460757) (lf 134702859460757)) (node (lf 581655) (lf 116007872430092) (lf 581655) (lf 581655))) (node (node (lf 110511187370119) (lf 3326229) (lf 8560027917512914272268) (lf 110511187370119)) (node (lf 12282306727) (lf 1116979578670399504) (lf 12282306727) (lf 12282306727)) (node (lf 103916332548268) (lf 1117009267095404584) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305037) (lf 116010289201200) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480971) (lf 3260741) (lf 7674647256766074994708) (lf 10671480971)) (node (lf 24741897609229) (lf 864783497632743448) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 1117009267900710964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 1062972118746890278) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108257235091) (lf 3441021) (lf 7674692301558441803812) (lf 117108257235091)) (node (lf 3288703017) (lf 139649251344412) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1117005970707955784) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 129756532932664) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 2483200005) (lf 1007725) (lf 8707655911099364409352) (lf 2483200005)) (node (lf 8191075032088930599054) (lf 112163273834572) (lf 8707800059272789360708) (lf 8191075032088930599054)) (node (lf 31339772813353) (lf 139650862923806) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023575) (lf 1004392886386851854) (lf 2023575) (lf 2023575))) (node (node (lf 1006739467) (lf 3490079) (lf 8707655913298387664908) (lf 1006739467)) (node (lf 31338833174537) (lf 1144008873016131600) (lf 31338833174537) (lf 31338833174537)) (node (lf 2089147) (lf 864793394579718188) (lf 2089147) (lf 2089147)) (node (lf 876645) (lf 129757338665068) (lf 876645) (lf 876645))) (node (node (lf 10035389073414974177288) (lf 3408207) (lf 792727003643379754) (lf 10035389073414974177288)) (node (lf 103915728511147) (lf 864790094702608408) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560226109437932765320) (lf 7822347328837284118582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258185) (lf 1044951123436044330) (lf 7047258185) (lf 7047258185))) (node (node (lf 10268893331) (lf 139651064135696) (lf 1062940778772758566) (lf 10268893331)) (node (lf 32439284441139) (lf 837769590141796380) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 116009483362340) (lf 5436465225) (lf 5436465225)) (node (lf 7449747505) (lf 1098994320172548156) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1543626759) (lf 3227907) (lf 8560226073697495678984) (lf 1543626759)) (node (lf 303139) (lf 139651400097864) (lf 303139) (lf 303139)) (node (lf 11585104749883086422042) (lf 7379472340983537303592) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761931) (lf 1071979316391034894) (lf 761931) (lf 761931))) (node (node (lf 24740957921293) (lf 3244331) (lf 8781713105571002810380) (lf 24740957921293)) (node (lf 128104984289447) (lf 136352327925776) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 1117004869317263404) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 846766895469658148) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559501) (lf 3391835) (lf 1098981673909780540) (lf 114910844559501)) (node (lf 130304812884133) (lf 954868684320047128) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 1144026468021010490) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 950373882396278832) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573011789929414664) (lf 113262784528412) (lf 7674692304856976687146) (lf 10330573011789929414664)) (node (lf 8929061901273685835922) (lf 17047224348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085524113) (lf 950356287525617672) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 1071984269629177960) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 40134925950983) (lf 3260685) (lf 7674512144379207122956) (lf 40134925950983)) (node (lf 125905692598437) (lf 684626310076760080) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094124085) (lf 1116992774420742184) (lf 4094124085) (lf 4094124085)) (node (lf 1826971) (lf 846758100181942292) (lf 1826971) (lf 1826971))) (node (node (lf 918828891648401546) (lf 3178809) (lf 1062937482922655764) (lf 918828891648401546)) (node (lf 10994736881380184383522) (lf 837753097467166744) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302198343) (lf 1116994974249336884) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 1004396186532397094) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3342703) (lf 6936768495413189017636) (lf 12013723795)) (node (lf 1450127) (lf 756691601501437980) (lf 1450127) (lf 1450127)) (node (lf 130305886871693) (lf 123158994092108) (lf 130305886871693) (lf 130305886871693)) (node (lf 893029) (lf 950373882530496562) (lf 893029) (lf 893029))) (node (node (lf 1269787) (lf 105564659351587) (lf 8560136023695180660784) (lf 1269787)) (node (lf 64325255864357) (lf 7379454321087469649950) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 1098994316682887176) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 6936615357632695353352) (lf 1117027414004498612) (lf 1117027414004498612)))))) (node (node (node (node (node (lf 155655) (lf 2023543) (lf 6936642379230459625480) (lf 155655)) (node (lf 3959676955) (lf 927848737165393964) (lf 8707908134668730171440) (lf 3959676955)) (node (lf 64324987297813) (lf 7379472335485979164702) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 122606285062156) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 40134926082057) (lf 3293455) (lf 792721504743063564) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 1116976280135467024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 927847087629516840) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1044957719029415956) (lf 1663131) (lf 1663131))) (node (node (lf 43431850270727) (lf 3391803) (lf 7674584206371291693076) (lf 43431850270727)) (node (lf 11611234443) (lf 139648177504280) (lf 11611234443) (lf 11611234443)) (node (lf 15503843527) (lf 954868686199095348) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 116009617260582) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 3178869) (lf 801730897383931940) (lf 46731190509587)) (node (lf 16040419495) (lf 954849988058529820) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323533) (lf 136353267843150) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1071972721737187378) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335443) (lf 136905708339416) (lf 747672308692598792) (lf 1335443)) (node (lf 85837127663780156267462668) (lf 105565599850554) (lf 7674728343549600366652) (lf 85837127663780156267462668)) (node (lf 1098977826827436180) (lf 7527109338470707314718) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 1044951121422778380) (lf 1777863) (lf 1777863))) (node (node (lf 92919001391241) (lf 3522841) (lf 6936741460621285212172) (lf 92919001391241)) (node (lf 15503646887) (lf 1008898685171728400) (lf 15503646887) (lf 15503646887)) (node (lf 17114341563) (lf 7379508371979579588652) (lf 17114341563) (lf 17114341563)) (node (lf 1827023) (lf 14966587448) (lf 1827023) (lf 1827023))) (node (node (lf 1187857) (lf 3424585) (lf 8707709960891962720276) (lf 1187857)) (node (lf 33538393350181) (lf 6641602569237720039448) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 7527109351664846848054) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 950356289807319082) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283269) (lf 878285499884830736) (lf 8707800041680603316260) (lf 117110136283269)) (node (lf 12953460909) (lf 918828887084204060) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929432590) (lf 1144027568740614220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 134155384815672) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 11074084997) (lf 958525) (lf 936823494652919816) (lf 11074084997)) (node (lf 123705863954577) (lf 15033958435) (lf 9003083094431732973676) (lf 123705863954577)) (node (lf 1405154423445291048) (lf 7822347315643144585246) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 5973286937) (lf 1004399483456716814) (lf 5973286937) (lf 5973286937))) (node (node (lf 10403029131) (lf 3260709) (lf 1062926485121597452) (lf 10403029131)) (node (lf 57727649128485) (lf 864791193677381648) (lf 57727649128485) (lf 57727649128485)) (node (lf 2089119) (lf 918839888643194924) (lf 2089119) (lf 2089119)) (node (lf 942187) (lf 134155385176180) (lf 942187) (lf 942187))) (node (node (lf 88520417992845) (lf 3391829) (lf 96767761121328) (lf 88520417992845)) (node (lf 130303739125925) (lf 864791194214252568) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 139654621216822) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 1071979318270083114) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282159251) (lf 918841536568459288) (lf 8781496947082539794470) (lf 12282159251)) (node (lf 92487031301390908245950482) (lf 139650190983196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448785) (lf 1004379691844468744) (lf 5436448785) (lf 5436448785)) (node (lf 892977) (lf 1071972722945146948) (lf 892977) (lf 892977)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 8781713103371979554824) (lf 10134560903)) (node (lf 1368227) (lf 139651668533324) (lf 1368227) (lf 1368227)) (node (lf 103916399648939) (lf 1144008874626744360) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 1004392886789505044) (lf 1007691) (lf 1007691))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 6936723447322287325198) (lf 81000834017446539126980612)) (node (lf 128104984289417) (lf 7600977371862391160848) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 1008922876306948140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 950373881590972452) (lf 1990819) (lf 1990819))) (node (node (lf 6493974569610265067656) (lf 3318163) (lf 1099008062188847212) (lf 6493974569610265067656)) (node (lf 8707655931444491223180) (lf 1144024266716020760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 136354475753530) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1062972119417978928) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520954929301) (lf 105563719753758) (lf 8707746001783609655338) (lf 88520954929301)) (node (lf 64325255864371) (lf 139651667558428) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322158224) (lf 122604673761288) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852679253) (lf 1099008065611399276) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1106053) (lf 16712130791) (lf 8781316786604770230280) (lf 1106053)) (node (lf 12550627475) (lf 105565196410932) (lf 846774590507515954) (lf 12550627475)) (node (lf 103915996995733) (lf 1008900885134540830) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 1004393985764278284) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 79791760605869319544422404) (lf 3457297) (lf 1098966279404814348) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 774698303697944592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187757) (lf 139650863005736) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820749) (lf 1098994317488193556) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961593097067773902854) (lf 3244349) (lf 6936741465019331723284) (lf 9961593097067773902854)) (node (lf 8633913990596238000266) (lf 864778000074522648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 40136939708425) (lf 1117002670830846004) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 950367284655325222) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509573) (lf 3252619) (lf 9002812838871671652388) (lf 46731190509573)) (node (lf 1368207) (lf 810740295393411100) (lf 1368207) (lf 1368207)) (node (lf 130306960629901) (lf 139652205379668) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233580) (lf 122608163455032) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 872488965) (lf 17114816755) (lf 8707610875103090622472) (lf 872488965)) (node (lf 1288081172555055126) (lf 136352529596474) (lf 8707800054874742849596) (lf 1288081172555055126)) (node (lf 65424767508531) (lf 1144016570537164830) (lf 65424767508531) (lf 65424767508531)) (node (lf 2023635) (lf 1071979316256817164) (lf 2023635) (lf 2023635))) (node (node (lf 6198790635083801870468) (lf 3473693) (lf 8707628891700623392780) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 6715389541134645952528) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581215) (lf 6863008545114027376684) (lf 1581215) (lf 1581215)) (node (lf 123709622460577) (lf 116011631378500) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 26939175854089) (lf 3244363) (lf 8781713109969049321492) (lf 26939175854089)) (node (lf 59927477755949) (lf 7379472332187444281368) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668906181) (lf 927847088569040950) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 122606955462698) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 878304191582781456) (lf 6936741474914936373286) (lf 7822230218758660702340)) (node (lf 12953460881) (lf 136350984929308) (lf 12953460881) (lf 12953460881)) (node (lf 8191291231262545068174) (lf 1144030867409764430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976937) (lf 1044957721713770556) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 13221601413) (lf 14020074998952721350716) (lf 7674692286165279014920) (lf 13221601413)) (node (lf 123708011454617) (lf 16644571171) (lf 123708011454617) (lf 123708011454617)) (node (lf 1405154423310975000) (lf 1144030864188538910) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564368537) (lf 950362884998135822) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476885643) (lf 3211559) (lf 8707709956493916209164) (lf 11476885643)) (node (lf 31339370061833) (lf 1116994971833417744) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953460897) (lf 136352328155180) (lf 12953460897) (lf 12953460897)) (node (lf 1925349) (lf 1004396186398179364) (lf 1925349) (lf 1925349))) (node (node (lf 97317584773263) (lf 3539285) (lf 103364830920760) (lf 97317584773263)) (node (lf 103915728511141) (lf 864793393237540888) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 954868686601748538) (lf 13893214411) (lf 13893214411)) (node (lf 136904835670185) (lf 116010288349232) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6715326495144419672198) (lf 139651064201240) (lf 7674638261661448142890) (lf 6715326495144419672198)) (node (lf 102816485367955) (lf 139650459451420) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858316945) (lf 116009215262728) (lf 114912858316945) (lf 114912858316945)) (node (lf 7047094321) (lf 1062972121565462608) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 11208417415) (lf 3211529) (lf 6051198665889813790732) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 139651802751054) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12550824091) (lf 7822230227550390878248) (lf 12550824091) (lf 12550824091)) (node (lf 1827037) (lf 1004396185324437524) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835723) (lf 3195187) (lf 7674692289463813898254) (lf 112711552835723)) (node (lf 1044928033423917192) (lf 1117009265484791824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117111747289221) (lf 139653010522156) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1062965521542905892) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3342691) (lf 8707610890496253411364) (lf 3422724115)) (node (lf 11879669927) (lf 1117005967486730264) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114947084) (lf 927851487286640712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1099000916437008432) (lf 16040943819) (lf 16040943819))) (node (node (lf 119307817394313) (lf 900827138461597726) (lf 801737494453698608) (lf 119307817394313)) (node (lf 29140480991253) (lf 136353669611548) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 950373879711924232) (lf 1745107) (lf 1745107)) (node (lf 136905641320661) (lf 5460866824533992112136) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 1597573) (lf 17114783927) (lf 1062937482117349384) (lf 1597573)) (node (lf 33537051025429) (lf 139650057658420) (lf 8781496953679609561138) (lf 33537051025429)) (node (lf 134702322573461) (lf 7527082316872943042590) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 1004399483322499084) (lf 974937) (lf 974937))) (node (node (lf 92918464454791) (lf 3227925) (lf 738667308461096972) (lf 92918464454791)) (node (lf 10847144904496058220550) (lf 139647640633360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 864795044787683500) (lf 1117004869048827944) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6241755165) (lf 122606687879206) (lf 6241755165) (lf 6241755165))) (node (node (lf 9731956871) (lf 3178821) (lf 8707655917696434176020) (lf 9731956871)) (node (lf 26941055131661) (lf 6346436649659320827928) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 1117005969365778484) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 1044951123167608870) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840616371454885892) (lf 3375485) (lf 1062939679261130788) (lf 83418980840616371454885892)) (node (lf 1071953479747289230) (lf 918826688060915740) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898132620) (lf 7600977402648716738632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307430383788) (lf 122609505796152) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 1409392645) (lf 16846250171) (lf 6936768480020026228744) (lf 1409392645)) (node (lf 10805829787) (lf 109964048269379) (lf 8781713131959281877052) (lf 10805829787)) (node (lf 11437512781245968695318) (lf 954868684722700318) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1826967) (lf 116009215311886) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793767399558) (lf 3408159) (lf 7231916387398939181068) (lf 7379454317793767399558)) (node (lf 31339370061863) (lf 7822194185559232315408) (lf 31339370061863) (lf 31339370061863)) (node (lf 12550856863) (lf 1008906383632285740) (lf 12550856863) (lf 12550856863)) (node (lf 1013431976714698912) (lf 127557510103144) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44531361882121) (lf 3457357) (lf 846766900637040676) (lf 44531361882121)) (node (lf 59926403915789) (lf 1008900884731887640) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 139650863120438) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1004410480452206634) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080579607) (lf 927848735286345744) (lf 6936777503711955402790) (lf 2080579607)) (node (lf 106114751733905) (lf 954862082686615580) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523156041) (lf 17047683296) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944113) (lf 1071972722408276028) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1105927) (lf 3162371) (lf 9002857859474782650376) (lf 1105927)) (node (lf 1008911880453079192) (lf 17047224483) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 67623924949035) (lf 6715389554328785485864) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885001) (lf 1062965520066510862) (lf 16711885001) (lf 16711885001))) (node (node (lf 15944059559947) (lf 3326247) (lf 8707800028486463782924) (lf 15944059559947)) (node (lf 97318121824421) (lf 927847086018904080) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 1117002670293975084) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1004400584444756004) (lf 1925351) (lf 1925351))) (node (node (lf 114908697043081) (lf 3473751) (lf 1044938478381236284) (lf 114908697043081)) (node (lf 130304812916909) (lf 900825488791502872) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 1117002671233499194) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129196200) (lf 1004406082808283184) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 31337759285257) (lf 12886237212) (lf 9002803834970951778346) (lf 31337759285257)) (node (lf 8929061901273753084066) (lf 116561118134300) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085556937) (lf 1004393985495842824) (lf 123709085556937) (lf 123709085556937)) (node (lf 8255365235) (lf 1062977069569114216) (lf 8255365235) (lf 8255365235)))) (node (node (node (lf 40133315338247) (lf 3178765) (lf 6567707499954620760076) (lf 40133315338247)) (node (lf 88255274414894044026257412) (lf 17047486627) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224218816401005428890) (lf 864791195287994408) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810587) (lf 116008409301012) (lf 1810587) (lf 1810587))) (node (node (lf 774698310208405636) (lf 3424565) (lf 765699907515662356) (lf 774698310208405636)) (node (lf 58827831877675) (lf 756688302966538264) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412670170696942895236) (lf 1144014372990271540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 1098994318561935396) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403094675) (lf 3309929) (lf 8560054952304818077732) (lf 10403094675)) (node (lf 1450151) (lf 1144030863785885720) (lf 1450151) (lf 1450151)) (node (lf 114912724082829) (lf 139651400073288) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 950362887414054962) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 972861642219094152) (lf 136352529367070) (lf 1062946276330897456) (lf 972861642219094152)) (node (lf 33538930286613) (lf 17047683100) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1062972116733624328) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 7674476113383164837896) (lf 136905641074869) (lf 136905641074869))))) (node (node (node (node (lf 1597575) (lf 1121531563521933528) (lf 6936714436824497684488) (lf 1597575)) (node (lf 10478020865789331144716) (lf 918841538581725238) (lf 1044938474622779448) (lf 10478020865789331144716)) (node (lf 134702322458773) (lf 864791194616905758) (lf 134702322458773) (lf 134702322458773)) (node (lf 974871) (lf 122604942196748) (lf 974871) (lf 974871))) (node (node (lf 110512261111943) (lf 3375385) (lf 8707601870102859120652) (lf 110512261111943)) (node (lf 11342766215) (lf 1144001176434622480) (lf 11342766215) (lf 11342766215)) (node (lf 105565801316524) (lf 1144030864859627560) (lf 105565801316524) (lf 105565801316524)) (node (lf 14832804045) (lf 122607358967856) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124955787) (lf 3293509) (lf 9002812830075578630164) (lf 113810124955787)) (node (lf 59926403964965) (lf 7527028270378879615000) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527523827993837576) (lf 1144030865664933940) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927751) (lf 1071972720931880998) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136283283) (lf 3473789) (lf 8560136017098110894116) (lf 117110136283283)) (node (lf 3288702993) (lf 819749693805658140) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806735) (lf 1144027568472178760) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648378493627318350) (lf 129757338239032) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 4630683653) (lf 1007677) (lf 8781442887394336833544) (lf 4630683653)) (node (lf 88521357598865) (lf 113262583898190) (lf 8781713136357328388164) (lf 88521357598865)) (node (lf 31339772813337) (lf 1117002669354450974) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002143725928598) (lf 950350790370050062) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 2885787659) (lf 3522847) (lf 8781442889593360089100) (lf 2885787659)) (node (lf 57728185999399) (lf 6715425569931664982032) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114292383) (lf 7379535393577343860780) (lf 17114292383) (lf 17114292383)) (node (lf 942181) (lf 130856044986478) (lf 942181) (lf 942181))) (node (node (lf 10035389090457605750796) (lf 3440975) (lf 846770199171924010) (lf 10035389090457605750796)) (node (lf 97318390292621) (lf 7379508360984463310872) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 1144027567264219190) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 1044957720505810986) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671562903) (lf 107212584484888) (lf 7231970444888118886438) (lf 10671562903)) (node (lf 32439284424723) (lf 105565330522140) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523123217) (lf 116009886015530) (lf 44535523123217) (lf 44535523123217)) (node (lf 893033) (lf 950373883738456132) (lf 893033) (lf 893033)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 8707800026287440527368) (lf 2617368583)) (node (lf 319523) (lf 927853686511222860) (lf 319523) (lf 319523)) (node (lf 12685107379) (lf 7527046293573482151976) (lf 12685107379) (lf 12685107379)) (node (lf 1007709) (lf 1098994317085540366) (lf 1007709) (lf 1007709))) (node (node (lf 42333143965709) (lf 3260715) (lf 9003074034455920082956) (lf 42333143965709)) (node (lf 128104447402121) (lf 139650862809104) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 1144026467081486380) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 950362886474530852) (lf 1990891) (lf 1990891))) (node (node (lf 97317584773257) (lf 3440987) (lf 1062957274937262148) (lf 97317584773257)) (node (lf 130303739076749) (lf 123158188458008) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1117005969768431674) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1004417077924724784) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988180) (lf 15033983004) (lf 8560136020396645777450) (lf 10330573028832560988180)) (node (lf 1482805) (lf 136352864206876) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 1004399483054063624) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662515) (lf 1099005866588143720) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 40133852209157) (lf 3293453) (lf 8559955859918876213260) (lf 40133852209157)) (node (lf 99517145063557) (lf 6198790635077291409424) (lf 99517145063557) (lf 99517145063557)) (node (lf 33539064438813) (lf 1144014372184965160) (lf 33539064438813) (lf 33539064438813)) (node (lf 1728715) (lf 950367283447365652) (lf 1728715) (lf 1728715))) (node (node (lf 918828891447050372) (lf 3211577) (lf 1098966279941685268) (lf 918828891447050372)) (node (lf 10994736873683535806474) (lf 105563317043224) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6912811079) (lf 1144016572013559860) (lf 6912811079) (lf 6912811079)) (node (lf 7852564517) (lf 950356289538883622) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 3375473) (lf 7674638258362913259556) (lf 12013756563)) (node (lf 1958065) (lf 774706000279355420) (lf 1958065) (lf 1958065)) (node (lf 130306155323589) (lf 136353133625420) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 1044951123972915250) (lf 7315693613) (lf 7315693613))) (node (node (lf 2080612379) (lf 105564660326444) (lf 8707709976285125509168) (lf 2080612379)) (node (lf 64325255864341) (lf 1144006674932367390) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1004380791624548364) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004367540) (lf 7674485120582419595272) (lf 1117027414004367540) (lf 1117027414004367540)))))))
set_option maxRecDepth 524288 in
private def p36988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc821904f20c64b06389828f0026117c94b52bf919e4a864ca88da892f0ddc24b4ca98e5a1d4a4c3c859130e1fb24bac16f078523ce43088f2896b086c05f832109160bec957890c892f25d4831902b04be166c805816d208e125c82f84b5209e0dc48198323257e00b402680551fee41642ca821b017e1be42b38ca9254203a4821887702de10b4229885911da0f0a95fc97520c6125c25a904f06e240cc389902b04be166c805816d208e0994145828f055a0b8c20a905d20861c6c0b7842d08a64afa25ad05f0e2605b4132841b051e013402a8ff720b216542b38ca9064a0dc4819449792ea418c389902b04be166c805816d208e099425a904f0836132c1448497055a0b8c228845f20ba410c38d816f085a4afe1e188ef10b6233c14a44b592ea418c389816d04ca12d494e903306423fdc026828b055a25d483187132056097c2cd900b02da411c13283211fee01341478415208605bc216845307864af622388ed132623f225ac16d12ea418c38984b5255b40cc94ec76b0f1d12d6949897520c640ac0b69047194a1054821842d08a632c425a8cbc92eb40ac0b6929d20864ab44ba52bba55e21da956c42b255a49f6132840d24f94ae626c80550e2a13d2959c4d900aa1c5427b52b18ed60c3a4bad02b0b36402c82392b3055a0b8c82e86f10e364ac42fb85ff20b2136402a871509ee14343a08975256b21844808446a56340ac0b6929d2086099495a905900aa1c54958828ea56b166c805803f25660b8c82e871b02da0ab412f92b510b2233414a52b78c9a184295ac4d50de24ada959c59b201605b494a905909aa1bf401f85ff2566417495a88cd10b24ade48b84e90ab61e043c9905ea56b411c15f871b1137097c14a486590ca226a959c16d253a410c132870905124ac620692aca55f264c46c52ad908e413a953c76b0f214a7612f859b201605b4823816f0faa10b41e388ed10b2261c94e929520b24a8e37e85ff0fd94a76823842d04be1f542cd900b02de0f1c476885911fa0ab4223459b82da0994028859b20be1c3c1478419083e4a6e8279299908e418a941c99511dd166e94c859a99eb098c0038057078e10ac155459b8b363fdc028816d04ca0a3c143871519e94a060ac901499eb1de41d680f70202008406581b10d3e16422cdc77900a205b413280d5253640cc94c828f050e166c94186d10e121c5438982d7067241642ca904f0ace4a048238d132056410c2168cf5102210ec3158824a5370c942cd9299a5461064827459b81aa1de4028816d208e099414786d10e2a1c4c82c90630ace212c827859519520f9c821817908be0f6a2cac59b0ce616520b6c26506220d4c1a783510676417c8278ff720661d7405f9299253a416438a92a7051a0b5c1d8902b208e4ab4805816d0362182494d416d84c205b40bc904308a610b418088dd131e0f8447883c2a55b411c7fb904f2557086c1fb8bb4a55308ec12952a7a53a416438a835320be0d3c82783511fee0cec81992990eba0c441ef92a320164a948218415253521fe4b3887ea54b00dc10d84d9017e0984229816f0602236442c8877112603a40cb855b0bee13e2951c41f25354a761a88ff7067640cc05f835320be1d74130834f209e0c4437c856700764a74950904308a60c0446c885910ee03a410d884b2016107c83152a18076135420984152016418c10d85ff01d213a494fc87b1237263c48d529d86a23fdc1a9905f069e413c19d9033253209941d2828d0e264a6e4259062a53302fc3ae826106220994009802d00aa0a0c02890592016135437c8567043603a443b887b10b2217c46c891b060213a422884530bfe410c83192978fbe0f6a94ac26500aa1c541455293899e4052948c5ff16694a3e4c788c4a51b1bec01e8276a5171dd4068830ea5074a0c8059287a50e411a944c467209d4a1e1fb83e507fe413c821906308ce4a1638987df07b6004c147528380a20a3c3688713208e418c1fc83e7209e410c940c46702f20f6a93fc7c320bd25ae42f896b0d9549f622f927b87aa0f5c00986d1051d2ad67fb83991ffe05a40958ab4a48f1a6c32486b28f271e4c3678796a48b098402f8296a48722246cbc9a511692b8e383875095c32b8c2e485c315c12b8e6cb8ae10b722b8a6cbc5c70b82365a82dd24320b52bbe56187eb15dd490e92387b12485416e92392449ff32b0c5a180831a1d2b9e82d90650ace3fe2570cae70b7a2b8293cc05b0e360a5a923c7bf0f6a491a93bc7df0e0a1fea494c98512511d6635286510bba1aca3abc7590d9a1d5a93ac6a50bde192431f52738d4a194c35a52718d4a17342a785ae8a5f032419f80f68a4b14bc292863e906f3d6c7ac863e906b49b43d64543906e20d4375453d8a86189c29e526f89b2182438884f8a4db1dbc3b6868a8cb319640fb526b8cb207e2934c99b128d499e3498603044249964a489911159498e2a3856a8aaf155c2d952618ca21a942e8925f0ce61ac22e5c6a70a06153c2e585aea4bf140c35285d10b5d497635285d70d3a1ac292dc1e324b322d44d2889e88d7196c0fc4469840611ec22c41fb88d20c3c235868a83e307ec31581f088d311a4067830ea4af1c143a8525596c234d421f8d0aa4a706ec1175251a0c2417c3d99038a49f031c065868aa49b05e41ec524b84ba09ca924c04b01f1) (ReplayFast.packedGroup 6 0x40cc13081fb0b360bfc229875d209e0d7482f52e391ba234492252c187464b0482f835f1fee4b7e09592d9872a3ffa928c75f20c1215e42b800ca0bb05b41c5905d24a14a1609583a2a0bb125c82e8281250a4a7282ed28502da099482e8709051e0134965838d253a4942965cff703f611340b690391ffe05a40958aaca0bb125c0b6903920ba0bc41c387b720c14b2616d87cd20b94a160b69284a58f097c21683c48af7017c2bd8296a55b23344c9879791ca0e8a37bc70f0f1d162612f829700be0e247ff41fb82da40e40fd870f20be0cbc827831920661b3c188826506623fdc0648461061d15ee390838b20c107ee18881fb209e05b481c832f20be0c5495641fb862205b481c9287201615ec0168037007e3fdc82c858920be0c640fd90328b1316343cb41fb82da09946f78df1019203fc2c681fa8af70c44943900b02da40e4132858920be0cc418c8ff720660134064828f01fe1034821841b20c603240b682651bde37c437b85ff0af51bde2ad905f0dee0324226816d04ca37bc6f8891d253215ee82c81fb8b1615ec0fd877124a1162618892872016113413285891fee0134147841b081a418c82192c70f2e156c2c690590dfa247494c52c78bee17fc82c92c389b213e62c684f8a533135437e85ff09d14a1e132805108320a3a2c4c31102da40e418b92ac8af316242bc868a8ddb0c4426a9286892f11340b6903904ca125c188929520b21354376828b051200b402680511fee402c18b8331065a40cc82f904f258e1dac20d904320c64a1e3ca86fd0bfe4a62376c49706224a5482c84d5089a05b481c86ed0e1e1c4c82f906306620c641978ff72066413c026928701921064206900b208603fc2ff803f2533156c48e84e891db264c47648a783c621a643488a690bf23c44c788dc892f217c827849725314ade26c84f8a4ff01c431f498b8e4e1d524c3c7270ea52436425905e90bf125c831816d207209946f7890d0832402c823885f009a0d6c14592950e12416482e85ff05a2318495b8c6490bf243420690430832402c24b9063089a3fdc01b885f252a416426a86fd0bfe2474274855b130e159c82f870f254d261e7fb885f252a416424b90630dfa243420c900b0bfe113420690430faa40cc4c380bf121a1064805840d208605bc24b90630faa098c823844d11b223b417f83c70ebe10b48308391205524763ea8861923a21844c587ec90bf243420c900b081a410c0b7849720c61f541319047089a05b41a1835d2066417c3ae80bf05fe237442f88f1078e10b4815839124a124360b6903924fe2432943c265009a0d6c143490d892e418c97090590dfa13541328289051a0d0c1ad835d005a01448198ff720be402c13080bf0eba159c2ff82ff09d223644c98916892f09943898497121a413c20d83430511243624b816d121a4a161a392c2956b21e4487c99511cd243624b8713089a099494a82890516107c20a8011005a0134805904720863fdc10d890d1fee41640b6903904ca1144187876b0712417c2ca8ab4921b098c0b7848b121a243c42c885f11da225c4ba8193088231642518c5a892f1c4c22682652066098424b82890516107c20a841b009a402c821904f1fee114c25a449782da4b0c819871304ca0d74827849708a2114c8218415252e004c146449786be3fdc1ae904f206609842269285083e125a942c35f1fee0d74827903304c21c4c2268265051a014424bc4b520151136943844d08a20f7c13292c9208e125c821928520c60ffc965528584ca4a12965d00b00a205e414786d107b549ee132927aa593411c9649043250e113422883df04ca4b0482f835d209e0fdc1fc900b20c605e494b52c9a50e4b24226903308a64b7a964c343209e4b2496c9042a5934b2c0bc92c8a5974a1c226845107be099496552d193262332943c3df04ca098413190332086411c9438343209e0fdc1fc900b20c605e42369296a50f411c131904304c240cc1ef8265250e402c0288179051e1b4438983db20c6119c1fc904e889b0f7c226826525a21c3c144828d06ba014482792c9a592402a970c26500aa1c541464ab58ace2ad2226c44d2086411c1f0849725bf413c1ae92d091a3217c46852dd91c625be365886712dd4b6e026828e892f0f7c13283e507ce402c24b9062a5b3411c1ef826507c20f941f3904f2016418c1a1849780a21c4c147444d87be05b481c8265092e402c028844d051e49fe384870f24fe4172944d28920654b3e3ae82fc889b411c967849720160f7c132844d249a1f7c83183f9259b117c827444da59a40cc24b900b02f2014415683df0856166c46c885911fa11340e881a8a5af1e3496ac7670ed21a2a969c7c720bd4b4682f92c182da4b022cdc31102da166c81c52cf892e402c0bc83df04ca4a5c831904707f2413c0bc826507aa01440d481b10386193c0fc84cd09314b3624b900b02f20f7c1328343209e11b4965d29720c60fe482352c987ee411a943c26507be4a1a963c04d1fee00440b6903904ca0cb4198904f20be4ac623392b0a58b099438987df051e004c1ec4497892e4b14823459b8b360bf47fb875d06be417a962c16d07ee413c1ae92c3a0be4b063e39038892f411c1fb83ff209e125c831459b817e0c5c17d449787be0994960416d84ca05b4823859b2016125c1ef83e507ee)) (q (ReplayFast.packedGroup 6 0x132c24d446182da40841348371071640e483087210b1223344c988c10af60ca4193832b1fee413c82f846110cd15ee080904302da4084238c3d508db05b4810825d04de09c40168041007a00e437d86ff20b2402c7fb905f20c61634937410182da408412e9047020240e4161846d25d2236c23888c11326233446c902b11de40cc1c4857b1ffd23be46c902b08da4ba446d84711182264c823816d2042040481c82c324fa1aec97348d988da4ba446d84711182264c46c816d204209741c18391071e4b6c81948db820240e40b69021064e23bc82748678ed603241a6830e8af3243c461449582da40846f78df10af111c6238904f208e05b4810810120720b0c979886688e3411c0b69021020240e416183f5121911b6228904702da4084080903905860974236845f2066413c18983f5121a23044c988d92536411c0b69021020240e4161904f07ea40cc189890d1182264c12e8391105240aa080d04702da408408083f5259a4ba2080c16d204204047fb803908de0974238845108da4a24819826f1182264c46c92b088e309ac978904f20ba11bc48688c113260dc481988d908e1053e067868a820311bc0a7826b02da408408092e906e240cc46d905d063e413c82f84cb092a1044979840f20c623248058967007a247c80a815901fa156c2c6929920b1236e080837120664ba4237816d20420ddc1be902b0d763ffa238c37f24a205b4810825d06fa0bfc0608ffe8203117c827810125b111be823816d20420ac446d41019be237bc238846f24f6053c94080fd81fa004408052f98dae1e3a97bc65b03ed15e638086fb20b2417c029857924dd219e0b6902104ba09c413786ff10ce418a978c14f25e14bd63f08822a5e34bc480a52f382da408412e8411081e418c80586ff007a09d282ec16d20ba4082978c4d109354ba6823816d20420fec1fe900b252e418a0a7c14f067a40cc1aa8ff7017e05b4810803906ae417c3ae86fb0622411c12e837720560ac49748272a52f09ac94b52ef8e221ff293ec75f24f9053e188904f208e05b481083f506ee40ac158890d1186265447f814f03a205b481083f5089d4b6e8308fff25271d7c954490d82da408412e9292829f053c46dc3772055053e96d90330622411c0b690210562053c7ff80c100be1aec1ef83fb07fa0fd48059063209e1f7c48646bb80be097446d82970d761b0c13892cb2551236e12e88cd119e264c4ca88c111b609c435e92a8a52709c442d826f0df6418c27c905e829f4a4c0a79014922325ec488529782f2105c94b52ed888e230c4ca88fea5d710ac22352a981820bfa93ec72124f9053e0a792a8a5d323044c988d905fd4b9634d860ea5bf195c3a78824a5b70cf4827834125b3212482f52d389aa159c27452cba55e2302964c967123d4a260b69021063a0ccc94452c1a5a22302958c16d204209741bf929ba4a20bf293dc57d0b1e1a2a926c04b03514176199831b066a3fdc819905f01921dac19f830e956b13542ff84e6931b097418980c105f623744c788c504ed24360bc826b02da408412e924d07b610ac2288467052640cc46792a105f523be135816d20420c44194831306563fdc819905f01924ac2433c16d204200b4020803d20b2402c3048179036113e6385816d204200b4020803d007241648058ff709b2182427c485b84ba1bfc201827090b302f409580e49053236446682fd05f61b0c00282969043192c31f459ba0720b0c82344978e0a1d52226c0530c1206c21eac3e3208d01c603882aa85f3014c937429590ce2632108c8210c5220a20fdc7650f1d05b60fd816d20724b2424b420f8422083c01541fba0ba05b4815903304c207ec24b82ad089a411c178870910b20be4821842d052a233c42d88db11de0f548278453258e1b1c17e43d587aa4174819826103f611341329287201605bc1e386c70faa0bfc83180bf08364b6c7fb43d5a0ba40cc130859b25ca114c05f904f06b63fda17cc2f903f6113455a904f24f6105483183d5121949ee93d8ca487ab125c0b682f10e120f543b282f90f1d49f613088cd11b20a5c00282fea4f712a4251927a956b103493e84a919490be617c83d5a0c205b43dd903885f3125c13c885902da4174815903304c207ec156844d20720be42158295119e216c46d83951ffe030417f875d20be0d7c7fb8169025612a456042f9a0ba40cc130929b0b360f5417c92d287ab099424b827920ba05b481982612536166c22883d502f2402c0fd82ad20720bfc3ae905f06ba0d7c8278ff7006e086c96083a3156a039243cc99510f14b060b692df20714a6e24b885920ba40ac81982ad11b6216c467924525b12166823902b0d864a6c965842b085a410c96988d910b2239496052d3892e09e482e903304c207ec132859b05fe114405f83d71fee1f7c1ad835f20c6243482752c1a056125c94d872120c205b40fd82ad258240e2965d29b02da41748199039259602fc7fb835f25a54b2e24b902b0e424184361905d206609840fd82ad05fe236c42d88cf0526017c96c529ba0561c8483084972536013413f839525954a6e815872120c21b0c82e903304c207ec94d82ff01824b6294dd0472536125c156844d11b2216447e8446a53705b48238265092e0bc4384828f205610b494d9042a5cf4b64830529b881a105494d52e5a0ba) (q (ReplayFast.packedGroup 6 0x58405b4815902a233299fc4fb199e193499f53438d4e140c31f534187fe101c8c85331920e22da819c1f503f2067447c4aa18d562a8227dcccb26822cb466784fb199a195c92e93312666091c60289470fca208c4068cd0928f19140ff81b70d46062c2f686990c0a40cc4a35341999e13ec66686572662093499fd25d26654cd62ff8f6ca6674cd43035331999e13ec66686a50cae181c92e86b90bba4cd2981ccd11963203441344fb999e13ec3298ccc8a3f1a641018483044513ee6658cc5199e181c66684fb0a3e2cb2301c9251142077430e81b70a4230142e493028a3f021c0c586a50c8617b434c851f09c2331c34e86b10b6a173439f8cc919a213f44068521124a266c4a393370c09147e04386430bda180c4a3899b124a22840ed81dd08821874658851f10222e32997c7eb265d22d62ad878109c21e4c8b2933122bd13ee3038cc5199e332c666873f0d4a190c668880d266e4cf4121824d180a2acc1dc86a303fe0e842e4808509f64ccc4d2869d116a1ac42e68cc9021208c299ec6a5198a332c50186b50d3a331c3c9878109c245948b3915f0e0a13c248fc91f12654cee3848754a673070c0fb53378fca208a3accdf10a35166e34d86070b361d642eb933595660ee41d093339566331c3c980fd0f02037c85e53318e0e13c2997c699090e4c5a996cc6103b54cae2a793298d3a17342c84c678d4606dc117492784ca319a48ac991124d22ce48a88b291e3263c478532788863292992c811104d40863bc9020a64717b4301532181be0892671cce30ba2335a98fc9271322223298ec4fd0a4113ee49188890a4205040a184fb09fa040c06f8cc924e2331a978c69725e1236e34988daa637196c4115319904e1cac31f53178322236a98ac80d10454c4e0c88222a617108c9858424a6230fcc1f6822290c700344b38862a61f2af406f8cdea61b17b40c18604a61701441455309815207c2929c6a324a54c1e414888a914b24a4452494d92d22532448c915112124ee4d2893aa60b1c9c3d641e5808603da0edc1e50c32076a981c24715654b6e352824325b513ae2f784eaa603037c2dd813e892b17bc24a4983930a260a97fc62b0c7a208a632c64518c904460df86ab047e08f40fc81f50222066c47c52fd8316088a307c5ef0c1d4bee34c818924fa317c0ef419f834e067c01552f3840611ec0c48222a5e3037c11052e98d4a4b6a973c0a924d523e60508095005510de21b845911f2241e4cd8906a5cb17b42708600a5b7195435a52d989fa25464d289510c4125064c2894098cb062c0ef46078c0e3192966c0df21194ac61de84688c1f0694307529b8e5a1d52944d24f00554a064088822a4fb06242438222a4df18740ee525981060772633c7090511181e3038c66a4a317bc97248bf922a22fa923c69d0bb61aca47dc99111f5228e4c888a2a0c7203c40586ea98c7188444f89a512a126264c789888c0f181c40688230ca6318a830c831105e1baa3f1c5f3105e1f8a82fc5ef0d3e183a305c5ef0c1d13ae275860aa0bb1c0c3c750218a8a16627ffc5ef0c1531861118c5f9052228262dc1ff036e1cdc1174c59a4b2077a05cc1b7204102de05b800f0171315e3938bf98e061d525c6c73b104d25263d187a90dd5181e3038c5a917b1fc43fa86ea8c0f181c45e8bf90492318a45ecb8d129231843fb88bc92931a8c30387e51292318a62ac18b11b717b446d48bd98ce129c62c882d18aa081c35184ad18ae494c1de88bd08d225a4485460798ce1aa43f28c630ca61ad4346869b0d3a318462f8b8d18b6129c2598fff18b22fe4103882d09061a8c3038969134241663c0884ea08f196c0fa4c5d900e209a58bc65b11892a8610681110479181e2f688b1129a258c11386050c0e19b42af864318be318c92e8c5c921b19142f6890c929307fc34985ed0d4a09447ff824f15422c5c32281b70c0a251c4a4899b132222dc45088ad045a0774821c129044140e6103882d0d4606ec1de8459120e40ce4cd88b7045d40ae28185409333266c4cc50218d46081c1174409877a102280ac79301be1e048464fff8ca61a4c2f6818303162c5c12786b503ea07c435c869d0c7a01d42da8c5f104e1cec29a8c5d0c8613843008ff78a4637c64a3891f93362492487c9911291243630281df11df251c4cd88a091b7181446cc949132222b411148cd8e4e2152462c1c303e922ae08481409053266c455473784461cd645a89a51151166e35292468b1320342bdc7f709f319344114273808209ca24ac69f09d61832238c7370e6a18fa038c2670e6e01c2237c0c901ed11b647688c088cb1c0c3a9446186824a721eac3110f1d05b6385878e820304040b690210b3611bc080c101208605b4810825d07aa40ac1bb838307220e3c81c903320c23ffc189929311ba263c462847087ab0404821816d20421184819846520be0c7c1ea44658b12413c230903302da408412e857b08a21194189903906fa0dfc7ff906101821d7c39092e3060511962c4904f0af61194231845108c240cc080904302da408412e846d10520fbc1f889932016418c460849509f209ca2c4c46120660404821816d20420fa418d846c8af70404821816d204215ec1eac3d508db1184819816d204211b435d88c11ffe264c1ca927d20c115ee230903302da408418883132072) (ReplayFast.packedGroup 6 0x3154667535f808a02c29aecab3198e171c5d18ab3198e03f43c980df0f02435a9adc02103514d6636c87faa62f148c6f8cdf10c01071e0e39316a6af22e449f8992a6ab01ec12d53538c3a14729a8c4fd0b454d3e02484f2a4e31c2c41245d38aa21a2a03dcccd00f649c466385c3198a16e466481db0ca202ac2e9874f199d26960e689a4a4e3333403d85b50d3a49c435b53498ca61ac2938d3491992333434e807b0b6a4d440a3934f24e14d462a7869d0b2e164c386878f0eca16b49a7c6270d614d26666807b0b7a49746625347836e07fc11653418e6a08b203fc18b19961a7c03f532789c24c8c2b4891f926e252a3acc68f09c21d64991407b80f6333a45ac51b123e15a203dd327199a176c66385dd00f6194c6628a030d6a1a6c6658cd1116a20345c641c5838a00aa99fc4e122bd4c9e03d8ccd251a333a98bc3cd03014b4e38884f4a54b1f943bc884e900b153c2d647ff900a1b443ff528d8ca61ae293ec6690b4549be43186caa07f194435850118e0e13d22d0c7af0b4123be47781dc80f701ec6674cf58d3619243584a0180aa1c5414749fd8a8e1682102c41305b610ea03dc07b1746076c596820502ca333434d82470bb617742ea8c05198e331466481ff09fa151c06c87f7194a1e4c24f84870f0225d48ff88a90f761f5e49d85a081b319341088fff0c161d2c06c473d9ffe182c0d384f4840b333467a807a81b3014c27a407f8c9a060c0c4927d0c1501ee5d18b2d19961914349818b00f601fc06c8cc7199a091c2ee8c05198a06dc27081dd11de4c8a06cd2a500ff01ec5d18b2d1996062c349864503b64044663928d0156331427093231296253c494886924de147203dcba3165a332c0c586930c8a17b450089fd00ea40fc663928d199a091c2ee85d5180a331466486a303fe06dc03d807f09c213f42a38979264603644a2894b1b2e24ec4aa8951125216843eb851b0e7a0812967c6570e9e14fc31c8824a51b2e8c596818b0d2619140ed928d264625146cb8ccd048e3014954c1ff18cd4a3626f84e10a7a331281fd2a5202140ee2ba868aa023333462ac65315cf1a74358453d8e9e14f22cdc70709e108163ce879b0d96218c1028c6683b7076c3038b2d15ce2acc0408ba309f60ee41d09011016e166c66641db95ce2e8c27d8ccf0c9a096c0ed85b518a9076e573825b165a2e8c573933f198a191c05b928d09f61a6c3038ab30102333c1dc933307421cfc2e6903b199213f4290892d10d2076c2bf84ed207a1d543d88727207d4a365d184fb199e33d63268c5495cf2b9c5d184fb199e19346668c5b8d361ad2573cc5b02b605940b08b2d19ea33143238607010e2e8c34c84fb199e193439f928d09be4a9466387930f0240f457387bb20ce333466887a90d361d543f98ffea54b176c666528d8b6a148c4928933199a176c2ea934683b719347ff81db0c1949f63fb8ca4a4f30114024860ca4cf01ac31f503389da3ffa0edc1830fee4c9c0ed4cf598b617746664c5b974613ec667864d199a315634d86b0934b071c015499b8b721e042b485a1127624c2376c3e70dd926561f592a493271a849a449918c9e40ca4c7c693262d26163518c5a92fb1a4c62a491d87ce24724bdc26719e912d613084b492f317b493349758d3249f24b6c405268109ce380827292d3097c95449678df24b4a4b2c26312e9258e160927892c30984967495f84ba4a32118c6a304610a4e12f8292878f098c1e343c584c60f121e4c26307910f0e13183c2852f097c14b429b84be0a6a17fc26105fd0bee13082fa8603098418042fd84c20bf2181c2610605139626a84e489cf135427344e989aa13a2138c25d04e109de12e82768b471a842d146058bda1812300c5ed0c0108b6351822c84671a8c11945a78d42169a2d0c6a10b41169635085a484eb097413a426f84ba09ba4abc96912ad21ae4b4886a916325a4458492b92d224aa006c98f0019225e4c7889690e3263c4384919932a246244ac9951129230e4ca88c2926f261449b488f930a223a497c991125d018e4c8806291ef264447b49539336254a499c99b126525564d28954920b26944824913922625f24aec91312f124864898920910f259c443487392ce21ca480c97b120122664bd889890af264c42b46cb92da1b2a336c9650cd9256e4b0866c92b3257c336495792c619b24aac95b0cd9254e4ae866c8c43255c310492f92aa1882435c9590c4121764a986208a9b24bc2a6406390d6018a006c85d00194d3638d829984be0a62117c6a3045d13ae325869f09d520563548814a48f1a9492353258cb64c9294cc03f25314a4e1309292a58b105496245578d4e155a147c265051d0a36132828c89e3136427844f789b213da0c0c5f503010a26132828885170994145428784ca0a1a155c26705551ade35286b68d6b1a9435a46b38d4a1aca358c6a50d61184e2f786128c1b17bc30646118bde18422acc4dd0ab113ce26c84f289eb136427a45af8d4e16ba35cc6a50d71142e26d850a861f09a418745b18d4e16c22d6c6a70b5916ce35385b290ab1aa442a43db84d60f6a1eec26b07b90f6613583d887af09ac1eb534b838611aa11ec6ab04791f8e40987e290cf09a4433528b84d24a2a92ec65124b94d2611686690b45174e28185d30a814d1e6638cc9268b1e042a38568919b)))) (q (q (ReplayFast.packedGroup 6 0x255e4ab89a08a6713f429953d1a7a24f6c9ec91cb066642929edc31306520c9c85353d986360c7485a53d1a7a245f484a832122e14f469e89093065a45ca9ebc31306560c9c8f053d386360c7c8ff53d1862e0c5484c537382ea073a8ebd20321820c848eb535d80a24d06389828e98b306dc62c8c66a61f014c95b52fb8d1e151c3ac87bf264d14ce04193728a4f14cc293863ea0871cac394863e99cf339c2d74ced8b863fda673c3950b59338e347856f123e1812670c70f06be0a3a66bc4e1264533564ce884e8c071a443014cd381820bea660c3b106d9102623e8408981b4a844734ba184061a642418224956f10fc97d41df8312077a486cc6103b906ce458890a835b06cc00981ac8c0706e43f5890c848b2e8403d82450c0633ac59a8249181a094455b8cc119d1330e00880b099831a640ff8653094e12b44068cc1196a20b49bd8483116e22ec4148999111e089406f8cdb10461a7492e87e50d62334c42785b50b9a020c3e388ab19c1180e03d8ba10c06091265bc6532501303e0db81ff0c8a062c34988ef0c0a25144a78d971166410c1164ba592aa22a2599c643264d2cbe08493408c071a4c12482510c062a0458581ff16722cec32984a726ba2cac45b88bb105a120c41489991282089406f8b31262a1a7492e87e50d622cbc42785b50b9a1ec45d28b328c07092412886030962304a55dc7e52629180e322818b0d2607fc0db8c0f1576180c92e8cd7010623bc0ee884718c1280e41482228c072aec0db81ff0d261e4c07e8cdd01be171c3c086031406338c86b4c0f83161a4c3298cb7096206dc0ff864503161a4c6078793261e03f466f8a030b8e1e043018ce521ae174466c4cb7957a129c9e78ab0981f1a7492e86b119b216d42e6808319ca2cde27e937295734de445449ff809a03da2a6c96b0a9909166768ce7166e4f4403d82450956303a122d3d113fe2e8403d8c0f196e091455c8cd527a6330a66ac1b903161a4c24182030a3e25f445687e51146243c63281dd2646110403a808309be181c9678cd48def1dac37b53d199ce2e849e88b36a7ab05942c953d180f64f449e9c4a719dd4f460c5869319864f3e2418984a79b4da42d3490d887e24329e5c6730d61077e21f81dea79313743454bad8e261fea5d5c08502812e9627e81090b4d2e8603d8bad175609241288ba1173e12b45d84ba180f62ebc3488af90c8a17b45bf86a3151e194c5d8880d094e2e84416820726f622dc9348953262a209c3f2860127962e942e4808327914f2e92e874f0f262e9c07e86070f02157c22090c6a793194c40684a7262a209c5d087e50e764dec98b88b909c224545d385210d3a13f435885cd17514f1e3a58210a6f3365c9bd535d894e2cac9bd84ad16514cf639387050dd54cce830885499a301341474ccf85020baa3a6c7470e9a1baa666c70b19931d943754cc582124de42d24cbd8e9e209a602c10904592e8e48d84e493ff339c3228b3689f72484465407b999a01ec32a89ff0d6a2e8c34d84fb199e334498a880d0fca209c39d874f26791e9e3d387a10dd52ace38684f49407171c2a38109045a22dc45d8933128215bc3d885a493ff2acc666807b049a2e8c999865513fe280c9ae8ccf19a24c5440688270e9e1c143a285e320c21eac42a4ab380f633341218c05049a2acc32a869d0d621734664810924ba331427e85b5174607fc4ff8a03199e334498a880d104e1c149dc906110661d143958cbd0936181c27d83b924ea120c1d0808503d640da9dcc8550f324ee42d3420d8056083408f823ca78b07fc11753c381be1e0486753c18a1618fa9dfc601123e15ca9dec4e121154eee4168954a773250c45f8230a76f1ffc9dac7eb0322121c89553b39152365c49d937fa6fe08b2980d3010f6615ba9d8c70524ae1b643fe53af8e2213c29d6c7dd0ff94eae0e080b2a753031407b53a78e56495a9d2c1c303f14e8e28185aca743199c2b7539f8136070497b539d8a8e25529cdc04f09e54e6631e81f4a72f013c38884f6a72b13f44fe412189ee1c342cb411d823a048401541db89fa076a9c9c0a703e14e464068854a71f029c0fc538d846e1a2a9c5c6270c7607da9c4c74b0dd54e1e38a92b6a70b02b432c5277884249dc21453838c7a07e29c0c1bf03f14dfe30e85a2a6fb137c967537b840e494a9bcc66904594dde3b2879098b7192462d537580d20baa03fc829044101ee03d8ccf00fe3334663c69d24e501ee03d8ab3174601fc663901581fa40527fbc4e10d1e3fdc9915373836e04240ee88a326ad4dc606280faa6df13f4084936f26ad23be4778604a6df24542905365831a23bc98153558ca21ad2981c691031a1fac3024ccb8d0a1662652c56f18ab24dc4574b2d8e9e1d2c27a407f80fe333a4c9c0650161076e084899280ff076c6628c5526aa1abc2da807b15662cb45d1869900fe331c3c980fd0f02037c668880d0c06332c9818ca5093e121c86746038c8e13840c593270cd225e203fd35526ca2e8c596807b1566076c662808318aa1abc03f8cd1101a180c25f8cbca6db02c400d81a8a6071fdc41146038c8e147c4148b8d0c05076e6678c5526aa1abc0ed874f26054dae42a8799046616949b4c94111754d9e2c380faa61b1f94986536580f6094a9b1c04b01ed4d8631089290a4131569aa807b26ba) (ReplayFast.packedGroup 6 0x1d41cc825d06220d941b1885b1ca2514c1768c9b0eca514c35386a90d4a1eb438c945512c61f3c78a85871d2e056c2f24c9ba8a601d435386330d4a18947908aa701e6051c0a485411d6a366464d4f21824e04ec35586a7018a049402b87650d521a943d68719052e3c542c393e09ca31a9c35283a3024e04ec79d485b871e0e4472e812f0745040671982f907320cfca2083df10b60d941b1831102023d1c6fd94610622372c72e86bb1e42010c35386a51ca23f743e78f3ba80e3f4a728c06905be02cc29a94371fa5372e35386ab1f71040635386ab28a6040479f8df31b963ee472a4dcba8a61aec1c88f18820339446ed81011b961aec1c88dd682031a943e781010b0e05249f04e518d4e1aac1c88f3b1ca23ee60628fc49e771a9c352858702ae1792728c7cf1e76394435d8f1490b738cc19f831107be216c1a68e2f28a638a437a827111824b441c3cfb9070e383a7dcc71b052e017c1c68dfe90b738cc17c8399067e51041b6831107be517c7dc885b11824b44a2b8dfb28c3054c760545f86220f7c35386a51f72216c46092d128ae37ec7f287c30f923f747e985350bcd515e35386a90ee20e1c3d6838d0e321c9ca2a87c31cb24c1478e54559e324c1472a4fb98d4e1aa47da8fb90f861dc43d687271f5d3f3e3d98fcf1bed216e12e827304de09c442d803d0dea390637d8e409f9f1a9c35287b30f6e3f3c2f385351fb13f3e3de87b31f9d50d63af82fe9f8b0514a1a4e419f8a3f62719c7bb05f1389613782710dfe38cc37a8e290e023894019803d1b8e515470142f985f20dc47204f3380be513a720c3df067e0be477688c1255e0c44799945f1c821aec1bf837d1cb93906a2b8e40a8bf0dfc7a354578622030417f875d28660d64a184f339dda230495792d106223ccc3af929305fe0014a278e4186fa0ddc72042f9867e510418883df1c2e3d5ca2b83651e520be446092d1255e5176a2e8f6b07220e5478086bb1c8d51763af929305fe391c002838f28b7513c78054579c2e0d34a2b545980d200aa005c3c9001625baa2bcf6710923d5a17cc25d0c6618d431b862504e609bc42d8837007a3dbc2c682f91ce53bb612e831104e609bc1388033007a1bd437f86fb1dda3f141ac8e251b8e380ca2a8e329f8b37dc7458fe91f8a5156304941a9e67384c799835910923d0a982c05f052d3bb67ec83591c510cfea20833f1dda4c1477a945506fe3b4aa2ad4531de31f1c77854538e4e1a9c35487650f594c161888ecf260a1eec769530586ee4c143908ecaa89f1c8414b4eeda8823bb4705944f0f9a3b4aa28c75f1819513e77683590f7e3bc2a26c7890dd5512e0628124a8931a9435582591d254c161bb837f06fa3b2c77a8e3d248a4afc949433fa882382c1a6833f1de23b4c18494490d4e1aa43d993051de9512619f8ed3069a3bc43e18eeca88f240422754458d4a322aa21c84b1edd50fe33e867b287d510613c86a90d4a3282a1fc3cb08ed50f60e8844ea8772e4ca1cc483190150de0998aa6a86b01940924aa78d4a2a9aa19ce1706fe38baa18cfe507223c72a17c0c1181b30341d1542d807209baa15d2cb05fd50a635286ab024e09647604435886a3e6c7a882c71db5509e32d88268c3f0fdc1fd91a4886b10d47b082cb1da510d616182d11dd910ce21a861f0865509632b865b016907a60f49372a84714b495c4c0d981a0bfaa10c92110e9507e05f82fea233507c88c8401230d507e1f583e92205484632a824d248d29865318a610055464e32a824f03e9448e3ef83d8a20f441c891919307de48428c5c6d90fde495a88ec043028a4fb2883d107223a0fec8c5510787c60f948834d998b7216f46cc541d8eca1e32a0dc5310e0e012427b54198c0a499497853bf8c864efa938c70324e146ee85a917d066e47fa8b6c7d5258d412602487070a6213d2816c76b0e1e0d1c3c840ff868a013407f5023a05a46548b682bd204540b682482b1059240b2824d049056646eaa0bd41723be467c18991fca82f505c18a832722ed505e8c0831b23a1426e84d919d063a432a84dc3210636426a855d1dd21560ccc8ba5415885205e41ee54138bfe32729fcd41327f2429c18f9098a7f30c949fc5413a19e468418e91e0a8235044190833322f15046857831b213d503e008802103555036007801b0355502e15a82bb22f95026012801701fd501e2c385e4a80b07b40575403808e5006387828aa7ff037c0a153fd8b9a1ac29fdc71305114fe619b9172a7ef013414348a1914220a410f53f585c20a1a9f9d24f022e03da9f8c70f0511198602581b084531a5c0718226843f087c3308228a7df013c9f6c0c501f14fae06480f8a7d3014430953e780a20154306514d89120892331c8bb128222e4351810909fa24bc33185a280ff01fc45b513598be147a24ac64b092942e62e380df217143e636b8750822f012c027860c8147044c08b802a812f028c04b802a99c3013467050f5a1f243d41f783eb226d43e687c914d080244d281cc47d20714f9627d84e4a7c721cc4bb53e18b561792993c04301f107262a385a4838b07240e245a18b86151c2d09326a7b71a749ed53df81be41b296cc6a125b14f7632885dd0d714d8635084fd26c14f6e2ed86b68c07063430153d98ab21a2a9e6d3cd04594efe34784e1277d43d687d83e921e9)) (q (ReplayFast.packedGroup 6 0xe3c1c1839108720a9c72c85e11cde38f477a8ed71db63b3c06087d5059e4a4c6e988dd11c223c443f888712f60f1c08680030b3e37dc774855b0a6a177a737c0390dfe0b0c13b8f2f1c9a3e8c46092af252539667698f291c8e3dac01c86ff25264b2c13b4e2f9c363d4476982b11e01386e70d8ecb05863c2270dc2b7055e3b6a709c0d5067e124435586a909261324002877906ce0e0c4228e038c6a18dc21d84111e4a3dba19fc4910d561aa424984c908560c441ef867d0cf218d431b866f0c4a0994141834306ba103420d841906b610ec19f81810c160e4415280d3005613642cc8e031ece39cc7b78e171c363d6a701c66f0c4a182c7018fe90f663fb2701c66f0cf2166433e80d30c6e06047018e6f1e86384c79b8e1b8bfe159c5304e039cb23a0470d8e031c5e3dec6ff4e599f0a3f947458e591ef71f540b7929310be0f1a740c0bf0eba0bfc46e88e111e221fc740803b0ace37da740cf7b1d021f540b783c69fc31cb47eec06905553f4e3ae82fe9f9f245498e4e6b9cf20adc7354fb99fba0b447d147af9f720b447d187af1f3d3ee67e78fdc9d4f208c3a94e979d2e0adc7534f259f4e0adc7924eb99d720b447534df39f8a3ee46f94fc585a60b3c7cd4fb985a20b4c6f34f478d4a1aac12b4ee19dc23d5c1578f0c9e7701140594f219fb2212c7f04ec79d5a211c7634eed88a612d275eceb1056e21247cf4eb190923d9a72ece331ead394670f82b71c1d390602c808c8ec7058477445798252040602c8088800b001408080d511d20e9c2bc944106c51d863b0876312af255c4274e33908e3dba2bcc8e9074e040418883df1c6615e4769942d07120e0c1c588c11c8e3c047208f6a8af30f7c1c4838b0f763bd472e942d0af24a12720d2d11e6538ce47483a7068e0e2c7194e39885a2e42719ce331ed61ec47b34e338f8e1eec7f24ab38cde189420984150c152a9e9608f3291d31aa43528d9290b71a943558258870b007c37542ed829623e418380d2800b124c24882ed000a103419fc6350d5218dc35584c9071e10ea002c2ed000a0df4769839505f31eec77a42ed800a124c17c82ed1d261a9435583a904b10bb6080800505f21244249831107be1aa43558ed305da178400180371cce107420783a31df23b5c47487d511e20f1c21584c885f3124c13c944485db0bb400284930d4a1aac6e98e9304ae09640538c8a85db0014080831100ea0be405e812905da21bc439887911d6039c19f83a31da50cfe2ad849302021a9431b86ab0cde1894141828506ba106c20c81f70c16095c95b8ebd0ace3ac217cc00509261a9431b86ab0c4a38f420c81f704ae38e2176c075000a124c08080d50d4a1aac02c81290112074412b81671d2609e455140058926040406a831107be09b401c942d119221cc002838505da0be41b38779067e38cc72342f985da001408084930d4a1aac1d482591c7204a41d28aa685db0df41c28311020209b406a836710b60bb417c485b87be50b446092af25a2216a1c2c00507be0c44080942d119221cc46092d10072124c19e8ab307163dac7128f011c660e147234e338d4a1aac02c81290112074412b8e9e9c4b016ca274ab38f8e0cfa002cab30f8e00126fdc7bb1bf5178635286ab0bc137de35286ab01ce1786093812b04b238e2002c101092600e41ef8311285a232443f8ab31bee38cc46092d10d4e18cc31a86a50c6e18946ef8f29000a38942ad85650ace3d7c41b852d0bc2058474f4e258d4a1aac71280e6800b001405e8e47071a0e14a2d8f6a9c670cf46ed8e331d3537de188942d11824abc3ae941e9567124c19f8ab31ece37dc75e8e338d4a1aac0af82589567040419f834b017e0f7c188942d119221fc01c84930c6618d435286370d5618941ab8ddf1c66039c2ad8e9f04ae096405080a902c23d7c2b18ab3106d38ce35286ab1c4b049c12c8e9e869738941a583571e5138967b3833d1e850cfe1ef8311020250b413680d507320bb417c833f06cd0e1e12c8ebc867f230496887bb28ae3f9217cc34b05f21eec7a342f9a8a61f3479f42ed82020354136839905ea0d9c05f83df062250b4464887f11824abc96880390922124c35486a50d56132421587bb05fe1d6c361889b05da049ca14825907223a5a176c6a70d52039c2ad878d0d9a1c0c3d687cd1fb9040618883df28820cfc08082f905da0d541b08349070e230496892af10b61f1c6fb8f431b96396435d929328610e1e12e827304de09c401e86f50dfe3902176c3111c66385c71288c125a20e1c1768e12870f385c17a83869c670cf47768e1311824abc6ccc399062238ca17cc101067e0c441ef803304de230495782f91b32385c19e8e131c6750cc949837d1bfd366617c83df067e0c44019826f11824abc968810106aa0d2442dd45d1e510be61ef833f062200cc13788c311ce230496881010926510417c885b07461a9c35286ab024e04bc12c8e39018a0e541c781251d823a5c02b944e90b70e641c3c3670f7638bca2987cd1c510be61a482ed8696515c3dd8e2e82030cfca20831107be0be41cc8e33020200cc13788c111864b4447382ed10b60db47179453070e38a242dc31105f238cc08083df067e00cc13788c125a2230c473944105da0d3442d4c9b80b60a6242dc3a3025e216c1c687c71fc9216ea2b8e5c85db) (q (ReplayFast.packedGroup 6 0xb3c1688181068e000c0e3829b000a044c25182ad079a0cfc22982a6867f378c7c0833f1e090f366ed8efd1e7e0cfe1c78356854f1aa46b542a5800a000c0e3829b054a107c71942a583020d7c70b80050006071c14d86a51ce6086c5f94181800a000c0e3829b1d620a9420a86370cfa107c0c08003038e0a141418265054e0cfc1e6836909b2001415683d1003203b4155872d0e663f143d743d1855a0e1c015875300d237ca1e6c383054d0cfe0028285038e0a9420f82a70c4a19bc30682ad067e01a49ac82aa867f001414282a7055a32a46f942a7800a000c14281c7054a107c15382f91cd60f3c14d82ad067e0d146e58987072d0cfe42f82ed0cf21a943378e510b32159c10d8be285f30be415b82b91bcd0be678482cf1bad0bb67cf82b71e390a9e15683cf05da3c2415c82a71bcd0bb615682cf056e375c153c5310ead0a960028003050a071c14d82ed054a0a9a176cf6f10963d9a153c2ad0ea60f3c7ee8df2854b0a944258f9f05a20adc790872d1e390a967d38f2505a21cb4790429b855a3d5c7c782d1059e0adc7d78deb1fc23c320e3c4a90227000c00286a90d560cfc089829b099210ac0e38e5d054e0a9420a841f07060e4417c42a78d561aa42648f571c5e0e0c21c8f291e9a114c6a941c7867e1aac354829b0992000c7ab80050d4a071c717838308723ca441b8f4c85370cfc17682a7038e0a6a153c005067e0bb400182ad079a10d471782a7070611941b243cd867e0bb4215800302260a941c1839108720be420f8ec685f3000c18883df1d5a398c7518e9b1d8205bc229875f0bc20bf20e3c1c7054b044c2cf8004838f18d431282a7054a0e0c1c7839110460a0c132867d0cf619e420f81c707a222f4015877706be034a14dc003067e00141ef8e2f05da0e0c1c7839108720d8c1b284230e161fdc17c842100964b0c14d82c30e0201047c78f2f1c9a3dcc229898c8227044c7a342ed8d521aac264411387be0c440028003067e1d8c35486ab10b6132417686350d5218dc312843b04ce0a941e681f70336044a1e6c6370c6a10ec15282670cfa1aa40f681c70227296408942ed800a18dc312826b08720f3470d8ab3082a104c79281f71cd6506c176885f9f260adc788485b87be0c440028003067e1d8c35486370d5618947ab84c910b609ac21c83cd1c5e2acc20a84131ede07dc739941b1eb60bb62ff8a4505d9216e35586a9099218d4352863708763d341c18f29106f114c6a847638d521aac41b8f571ea23d8426482bf05aa10ac7808ddf071e0e0c1c8843903da391c7948f6b1e9a1d8c73948378d521aac6f981ed099210ac1e7838f07060e4421c8fb9106e0b447d78f811e7e3a1c3b18e54906f3e3c73c8e4d1e5e3dcc3b1c16f2526114c2f0c85f07850f3e1e78f0905763e6a1e7c2b705a23c6219fc003000a19f433d830508ee09ac1e7833f082a178472e8df30ec63d1c1e882ed85da216a3b1ceb90009178633d80030cfa0c1423b833f082650fc2288005055a0f7c2f083690ec63ab474d8e63096a381a3b1c6a50c6e1aac3128f4704b207dc0a583568bc30cfc33d80030cfa0c1423b84130d4a18dc35586250bc23d1c12c815303ed178633d80030cfa0c1423b833f082a0a1400282ad0c6a189475380050e5a167e74b8e9e87a31aa452c433f8cf6000c33e830508ee0f44135943f08a20014156831107be18d4312843506c60d94717833f0e06167c39682ab001e007c375875b0ea6208c3fb92c31e8e0a6c7498701008209dc46092af05fa3ca41628dda8b3f372c1ab43878db60aa40154357a8a60d241cb834b8e5a0aaa1a4c06900ca0e5a19fc67b000619f41828477287e001415686350c6e189421a83651c5e1c0c39682ab00d207dc20b8ea6822719f433c86a50c6e1aac312825704b20bb40fb81a100560c1c08980ed01a50bb633e867902a60bb219ecc3709c230c214dc6330c6a18dc3128ee5106e0b0c7c940038922124c00283df0d521aac264842b00060cf41a7835506ae0ea41be8377067e512437d829b1dfa0ac4797433f8d4a1aac1c3429b86221d7414d8039017e50ac13b429b87323664a198e0f1bfe2374390805f11a20a6a001c4910d561aa424984c9000a0c441ef833f0696167c7698e1706c20d247b38f290df61784717842b071e0e4421c8e471ed6000c7a645e18696385c1a48f2906c23d9c19f8ed309221aac35484930992001418883df1c063dbc1c78391083a391c7b58e730ec64a4a2cfc34b09221aac35484930992001418883df0b3e0b0c2f08e03071e0e0c1c88f2f1f4e387c7268fa3083a0d849498e791f3e1d8e46e928f12bd178600282c3067e124435586a90926132418883df1c361bfc215838f07060e4421c8f2f1ee639347d180038faa4a4c46e928f11e209dc00183c68b3f0d2c19f8e0b06c23bc21a5c33f09221aac3548493099210ac00283110d4a384c2cf8e03071e0e0c1c88439086a0d2c2f08edb1df238f47678ef5059e107406092931ba6399c470803710fe37dc2ad90491d263b9412c85630ec51786002831107be00e41618f731f4e39347d18f2f083a4a4c2f08e7886970c441ef8ed31e9a3dbc1a58e471ed600e420e92931ce6178646e816f251e23c413b86bf078d167e19f84910d561aa424984c9000a0f7c21582ad06221a9c35284351c5e) (ReplayFast.packedGroup 6 0x1b3c3688838903705e41ed47918daa1b8c3c847db8fb61ff4366881a9ef748e4906832723593dce324925125a6257a410c52d24f213d2282c50510413dbe3b5830e8ae7099413483628adb15b432e85729ed709e41b14f67a3ea0fac8f74f6185e60ba43969256998309e46604f5f8a5640427adc70f05193d463b5878c9e9b1b5c3c64f478fba20e27a1c505013e14fa79fc1090b453cde3ee88390d9e4eb2797c065015d3ca65bb84e116cd3c7678e91509e4b1b3c36f87fa9e431c4c1a884349e3b43f40eb90169e3310e41ee4f1586a61e4a788c1b718093c3636886df0f193a4e3518e929e131c3c1474f05819203ea780c7130519142628485b28b63046c2d84efd995209e49ba80b09df308b477ac1030b653bc6386930e9ddb1c4c3fe4ee98b6216cc28185e89dcb09942104edb8ca217448154ed78a8e042411693690b453b4e32f93a09033206428392749d9f460c73191d29d973f5c3db8fe29d8f0c3c367828e9d83136c2f8863e81e303b4078802a838f119438181c69d7b14242ef41f38c4618c40f94eb9a18217fc83a4eb18c524e62756c1c100e53a8e135826708753a7e31785f307b610ea74dd1f9240617fc88a4e978a8214ec38392b69c9b019402180b29be33934725863e8a3717b43478952812737c428d4091812200040494e93840e4eea745c1c3271d3a1e21484210fbe0f72343c5d50d66189c31585af0d0e08f266bc68f19ad3a0634b93209cf319149b241df8372077a676c64319d939ce3218ff69b971dac6e5438784ce0e1a0c0c163030139be18b941e9cd70114a024e6787ce45b230fc3ff0c3d398e18993d29c7b1aa471e46098e22182272ec69d27f907a603381e881ff032407f4e59808e4fd272ac653262909ce322930284bb097413949678076259a4afc64912bd394620f935c9c8f070c8c94aa1849e316a410c5ef1041266e2a38695133523e621484210fbe1fea11fc23f037e07e455088f89c7b17c426d865b101a18fa719d221218a159c90d4e2f8f021e0c5024e2989b213749944e1f8c921a6c7ff4e1b89ba136c2ea811b0b5d385e26c84db0db61b4c32885dd0a7214ec05587529c270ed4707c49309a5382e26c86e50da6193c3068fff034a1ff2703c8390d15380e170828a9bff426c8554dfb84da4fe419a94109bef11cc3454df38b8a4efa6ebc643131d205e40b8dd69bd70b8c9854de785c6167a6f1c20310b5377e326860c9bb7196c2f884db1022375e0e1863e9ba706fc8234dcb86821e426ccc18b130932a613c83b105e5302632b8cbc95671bac5598a4c97c7196c98a4bc197822f8c8cc83e924452f8e1f183e123452f068c6921307ea485a559c6eb096229e24c6ca3d09c229124beca6714ba13845394963a83a1e343b388548eb313f434b864709c2062c9918759128a24ec2d0495f8d361832474c0dd01be3022304c60909ed219e9b98175001e06a242fc7452711216e322897c906f1c9c3b686ea8f5f0e3c1744101825e04023b1c4a310cd19f6027870d25850a7614e843a8cf70e4417846798eee1baa337c25f12c511b623683c88c6b01a4057462584d20c3c370802a8bc30134a00459f8e1210d6026828a87a34b2ca1643cf85d2181a1e6c7d507910e1643888dc86af1c2417282ed808e0a2a153c2df1fc10a6e14d88c8854b15945d3429b90e602220e3c6d70f21060617383b88007000c1d388e882270c241838387070a0aaa002c7330555000e31a86250302209c0e38265022618d43128181000a0ab433d867909520a94396838307220aac00f800306be1ddc45e882280070a9c1528005055a044c254872d055601a41c8838300060a6c0e3818107be18d431282ed1046105420f8357059e37ea1abcf731e5e3bb473c42ed9c3e0b3c6e342a7854a0014156811309521cb41558069003e0e3c1c8838300060a6c0e3826503020c4431a86251bbe3ca47b58e4701824a4c470887f054e0d7c70b8129005e039410d8e73083e208a153c67b0cf23d9c3bb88bd28850a961538f011ea200141528003022612a414d81c703021a9c31a86a50c4a134c41187f7082a107ca0d8f4d085a0d5c1e682ed02c2179a1e6c1c7000a000c14d835f1d790d5e1538f011ea2071c0c086350c4a208c20a8f4d085a001415287f72836107c089800309520a6c29a8f5f05da0d7c3e28f6685db3d7c7ad8e730cf219bc70b85930436158c5e042a7800a0a9400181130952071c14182ad05da0d1ca2983570692134c0a580b30a6a1f4415342f98d4e1a9429a814d0bcd0bb600287c705d90a9e78a82b71f2d0a9617c8f511bbe0af478041c78226001415681c68303044c00282ad0302071e21a8e2f0e5a071c03484a90555071e0e382a51da60b246ef42a5859e0b0c6e941c79ea23b6c1628de68303001415681c703020a9415383cd079e37cc7cd806905561ccc3db8fb8879b514c3dd8fa2867f14d405942a7854a06041af8347000a000c0e3829b055a0c4416882cf056e0a9c1e683d10b3e0a9c152818106be00147358e51000a0a9417c83110006071c14d818106be0b4415382ad068e0b3c15b83cd07be0f4425a821b08a60cfc55984151e4a506c42f85ff17dd167ea29838f06ae37ea1e8c3cf1c523a1c1c78391043600dc72a8fb910b24aec94943cd9bb63bf47f08f3e854f104c00282a5056e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2e3f2884e9c8f196c0e188110d4a32dc1278e47291a528ca13934b252e19c42938705208610ec16f8754a97b02cc0fb54bb836207daa5cc82d0906080c22c54b790be0baa2e9c5d30dd552d61b4841906cd52ce34c92f29963194c65854b190c62382a57c6310c4607da969d27925a552b634d92791ee552ae3fa94a98e060842a53c0ef01ea00aa971c4a3061d1af6971896888db1af4363846d04ed19e62f885f30cfe1a0433c54a58e0e13daa51c6550d7121862ff886115694ca646e928f11e24ca2a50c75d0601527e3969218852b0a543f6521980e20aac037863e954f2a9c13a518f8b66178a88fc34706ad101e8a482af22750fae1f584072432100c1f4911e87d7527c1f591a507e646221f5c3eb080a463aa4fd101220a0fb48845219880e446c1f8912a880f101c20083ef2431504600c8011015d4fe69fc941106720c8c849549d82de0652a4dc7d5078d4a4e37f8407007a09d2086c0c12526043444388e0a9331bd413a4c9b885a326aa4bc2b104e952569f7911d0a75524e12393dca07f177481f5491849a4ba2a47c7b511693cee0328f3aa91b093c97454379276365c0ff94368d0f175434353ab83ea4eac0f8548b86b6167a0c9c16f032503ee012801701f5522632b86530bd115562aa85b282ef05dc109548784ca099c1744c558ade31541135485a5c20a34384853ea613092c9844c9ba5a223b464d86c5078d5086379851701225084272548385f64afc44d54819eb60da4143536984ca4da4146547f808e51f6384828ca8f717d42f781b0a8b71f7c1eb5399840e4e627cbc41f1f2d19be379866f244b139448c88cea37746eca2d460f8c9e183a90ac773061d466e8cd918f24320fd490a519ba33646941f19224a3370f841f4919aa2070ef421e920e9d6b3acc75a868a9d8f200c6ef87fc88cf10341a1846722060f6c0108ec6a8f300dc10d80e4a8ef02f407351bba8ee46ec1938329219d46eea3b90bd066646eaa3bc335066e0cac85a545ba8ee516c84a83392375516e197945aa8ef460c84f832d234111c623893c0a8eb06244c254739276365ca194f299e522db2a38c17703514ece2f785f310053b6e3a780ad1db51a1e08c8687048e19cc33b85af0c7608f2980c5470b76042434b80df03fe08b49d988b7117624cc4479300a24b20cc42a5103802600442338343061e1b7c1ed46ef805e1bbc2b3823f8a2e1392105d121224a100c88141118222082c11f4bad975a1092966c0fd25993be60da863b1df1286e50d946f83862044751546d8e921d0c8304cc59276365c662546b90be209a819c7f30c9a40ca343c2470d0d335e3218cd69c9b0514726411384ce044a2d0c4fd0b411bb601d86ec8017098c00547618eba1d82a0cc69328314fce2f793f2a5f716f497d499586422652331c5bf0cc52ade0dc8ab683b716fc0ed53178c864c5a477c64511dd1d662dc8758a8d31e643e95467905a213aa32c74f0a7d518e20a94618fbe200a9d9c10927661692a2fc1cf278151763898802a8b70cc484c5457901e209aa2ac85f05e55126028828ea88b1d0c41354438e16200a93ec5f50be60f62284c54f0a11078e04081e2a0bf193482f41e38882078a30ec93b1b2e0424119c2330462187493e5253a4a62d1a77ac04d1de9154e2a980d2a79317c49e44bad975a1082772c26b1dc9408626f90209d5b027432c429f853e3ab2a20c1091a5d4dfe49d8d970cd6199c9bf44ef89de1832a1fc91912e533160848cc50c3a169aa1bc547286704249bf52898c6207049445431875201ea9c1c629270550ae0c58604a853005401381a8a83f157c28d46138c16184c32592b8a56f1c3495b5415863e44faa03c0330df609d2a02c051036118260298608a8030cdc8a552d38c1a4b4c30553fd85060d8a9fac2b91c494b0e2a392c2a7c301b415548a58e1a1c2c7ff41e183c2229498e53d3809606aa9d9c943117e08b29d6c78322b14e8613c830509220d929ccc1bb045945463c99150a6634cc422d539580ca00aa9c4c0df09c225e2090c1210b254e1e32e8224814b02940d081f0a6eb16049cd53738d2e038c11253698da600aa9b2c84312a54d7637a8276a6b3038c846532987921afc13b4af995f209e457b532181ba0892987c11701f14c2e2db93948d67173435953038caa1aca276c4ed1c3d4bbe30692ef0c15484e084854727660892782c891129d168e2a385a29deb0d1478245459b2e06ec1038e93045a151477a51198e1a13c2855c5c701c2484c88c47758ca242aa2acc7750ab14b0e27e88b490df21bc04445a38b76168a960c62f10a949463249250a437194428185d10a75484e09f8891127146664448140a31b060c4af48798c92045c7b9486f90f221ba88cc5c701c21e142b74ed78d46151c08485bb1dae08b430d90c192a622da855c5d10d61426e26f87e51c3d41d60c6912aa057151c28d501188521c2c47c4ff790c623527f6c2f506c53fa605585409fcb25044ad49fd8a8e24ec4aa861b13f93f860268f009f8b4894200919a9f7344648c8920f07de44827a6c6cd1e99381e37286e109ba381a7d7d0430ea13e9e1708f209f470e0c1754f9f80aa4e1a7cdc4f309e24ae4024870705e524be49789588ea71b3c36b87529f2f01441464f938a6a1d5a22ec26104c611727c7c27908513e16a0a84229f03) (ReplayFast.packedGroup 6 0x302a656c1ff29e24bc2655c64724b1302ea998cf096171a542a385bb286e037c90989311615301ea98934f03e1300e34e948c980316fc9b74ba98baa528a5bfd3e726812cee323808326dd2cde34992fc81b3036403d4471a4fe11c2049c64309c216dc27e80928b43062c0418cd71e0a4ffa06cd54501b21684127948d15421a742588ceb19be2ec4aa287810f262cac55e93dd19b24ebc99f4b2b824e4b322d0c4b10b412a663c094668b4355143298a990d6a1a74346928d0b6a316c06c87e517622cec66f8ceb0c8a062ca1589451296253c49d89371166168455e941901be19a410f8b0b909215ba2d0d54518b633ac0c586450ca61ad434e8cdf0d1a4a349ee85d519b233942d08cec956307fc42d4a9981b21f94aa282510492091467a87f70b6a2a642588bb116762af46098cad19be07fc34c848701be25d4557c8af116624dc4d18781155b3b4c4274a99aa8a091467a85b501b21fdc12482510ca6497472e8b37094e2c2c54c8aad180e329c65f84ad207232ca556d5450ca62034413873b0c8e020c6008b7f175206dc9b74a99894e2ab454c8ab1095a40e45574b0b894e2c2c5938b2b095a40e45944c01aa8a194c40688270e763004605952f19553006323931d1246249430e8829180252cc6014b3797622cec55e8c13195a336467286470106062459b40d9aa8a194c72a8cb704222ec465d873b1ce61d3c66c9151167606e43238ced04a209241228abd18261a6c06c85c901064dbca934cedaa8a194c9468c5b0d6a33ac34e818b19be33b43ac808319ca175455e5151aa8a39541088e730e9e3364127948d15424a3434e8ceb0b6a538c66f4e73aa8a39543298823101e084439d8cb719764bfc303954d19d64544127948d23264a340fc869d030616d403a853519be39cc66c5151aa8a194c59d8441048a1ad434e8cdf0f024542aa6ccf51c3e1c1c2958754aa971cd411751f38a6a17a2265c4cb23e54a5e94b843aaa9352c417f4437837610daaa3c41b27f55516a998cee98bf317c0ee4deb9bd6108a9b6c04526d9550e0439044847f00d411f538f84964e3aaa0c7f7035154fe00f8029039e3b02a9ec64d104d54ee406865728da209aa9cc6430c0954dea679028aa6b17642cb5533896201eaa98c05309e510de1de820708fa10daa97c699090e51d29e4c0250052084c9e4552d83fe4cbaa64c68f299154ae040932c9b331a4c6cc55298d2e484aa93ce5d19c931660ff8c588c2f185c21b552587ce526a0b6c76502d9548e2c08f5eaa4305742c080fca8e723f4a39551f83a2022aa8ec2610182016442b551b8c9e3ffaa8cc80712a149ae48e926b09d12ad601f8ab4aa2f21b40474c9b82de326a14ac295113954560589513803203daa88c42b07b951ce2168444a4d7156c07e43cd82de0f32842d26b21124214191908ca26344c489c8323226d5056a398335282951ce8a1831b22b14f8e2ff891d12cd380e0238e02a7971b7c4014a858e824f8c0474a7d950a03840718a7c950b2a1406e8b00a70f159c2ff8b6895d32ba406e80e117c949ae935914306424562935c339064a44fa574cae901c62a52235c46b06221e4a89ec31101f911ae188913d01fa11aa8a5c41b268144f68a58331064a44f28a5d143062e452a235d087211a0c64842420d814e11aa0cdc889111651cc4149386814b06fc052926b03f207d42f1809b033608329d1c6510ba24f2c9d14233927a22dc1194cbd8cae204465e44fb8e02139c27d825ca7d301549f4550f9022196c99284971045543607087870ad9542e1db80a702cd542627e85bf0b4d3bfe7a78f4b085a3bfa7edc7b30f863f6aa83cf5510963db2991c18b264554161289272aa071a6c32487f71c3e491439e55018d2650aaa7fc66919c550660c586452831417e3fb905ea9fb1a742e6859284431a4c0c58220a9f73d7c108419f833e182aa7ccd972789044632d8110a9470934a5154f783e23ac429a9426a9c7084498d873b29c5183e3fb860ea9eb1c148218754a9e701d497b521383fe037c2dd9212a9e350dc454514d81ba4532a77c7ef0fe62522a76c0a703ed4fbe32b8826a48b1c1c40f4f978b024fba3e9c7131f2d08fe379823e8c771e043e94633a5a24abc92286c312d114a631986270c7618b482182e70a521d52a75c7030f1953a6408865b264a208c3829460a4d702b493554e7837a066c82354e5a7a20d8c03d4e3d9c7a2962a71ceb12706060c03a8e72a9c3031c07c54df87422b52a6ec07b073a0e7c5514da98fd636a2a6dc98d1471536694f80e8902f1aa440b54d78382499aa6ac32522e14be636692f8a9a73c940b652899b1a1fac68551a1837a4a228b9c8110af5317639d8c5c9d1719541268e8a8a4b1ca4821852509ee19343ab4e63a2e64f5c73191caa2e745f48d0831922e5496e040864524b602e2a68c2bd2025533e16482bd22d53f163938765156525b68e082b12339082e105896d1f89100e201918687db0fb48cd43f187e20f9c1fe918887e346441f8920ea99b0b8c49354cb85c61d52a64c5c509c24c5aa63c4fd0b7e04249e653138d264c4a662c5c11989531612194a2a987196c65e543f80621bc428b85ff09ce50fc3a046b38d3a1acaa60c80310492bc6244937295b32b645784fed8406120c5d0845b01aa3fb256cc4b115b152fe1b492a50849)) (q (ReplayFast.packedGroup 6 0x25f626c86e10da61a6c34e8a670f1a1e0498089bd04a24f744be915e93c309449ee49db839628c40e584b1145527363228693116e49a452f942a939707fc11849c18396270452c84bf145527060e584b3097628c24adc73f263916e60c485b91431205e52981cb145e129c53d461b84a2316a0e5c1cb13c21a64101882d12b626dc35086e10dca17c437484db0db61b4c5598a7b096627dc4e08a710bda186c4e6948d0caa1a7440b8a651446151c860937a8c3717b434c8203105a1a840c5851f1152365c4aa861b0a8e26e453289c784a24f6a4e0c4d918b628844af8251139a060c4dc851f1152365c30d49bf836e496a4dad1dd239e0c9c8ba49ad8a8e16dc34b937301c632924d3c95f1ca2387a4adc1cb14a5256604189590cae28e24acc4d909b601d404194651471186e1038f108b7313640c1818b145a29ca2d3c0d91bf64fe2201c6e10da61e3a0f1d19b03c6100c1f841e3a3360fe41f840a9814e02a43aa41cbaa4e26dc35081cb03c6169c4d99211049a28f42a385b90f02276441682030c36316c522461b8d2a17b44ad89370ad213849ee8a388b4f169c4f681bf1c79169e3528ddb143a04249cc88bb128222dc103882d0b4e28f42a385bb0d2a186a2d3c82d0d4a376c50e8109273222dc4cc81bb040e38f431e931b13b249743f28699090628e428dc84f0f62531a0f1c1cb03c6523434e84b114cd078e0e584af0d4a376c4db86a10a8e078c258882d13c6080c28d88b713f24dec51241e3954212c453941cb936e169c0f18a41039627d42598a72839726dc2d381e30396269c2a3855b002e290401481ab0d4a114435080250bda1a3c4ac824904a2274c07c89ad0406062c2dd80df25e241f445486ad12aa20ac9e4495983961a3c2f689b70b4e078c4d385470d424a344da89d30406062c41684830cda2564459890f1d02335c4d685dd13dd26d64db85a703c6072c4d38017148200a40d584b313c612cc416868f0bda151c2ad86a10dc21b4c101866d12b222cc487878d03161a3c32293230406120c13982270452159c06c9127092628624d3c9c10966273a0e5c9b70b4e078c52089b50396271c4d389c0936b27d453189a78492331a0e5c9b70b4e078c52089a7002e00a40d5845103961a74939824914d9072e3228653002e00944f889db136a03e412481cb0406062c8368a1f156e03742418a13140a124c87d49a78ca6094492389f10966299a0f1c65313da27140e58a4113b2287452289a7147a078c4d98247248d078e32281b90316080c26c84830a3e216c45687e5114632ac0ee81e3147201d496789fa934f290452285ed138a27640c58693040600a400b81ab0d42151c4d389b325e24eec45449a78ab6062c37086d30f1a16e43c08759225a177451c45a7936e169c6338a4114ba29844e589a7137e1a44241921294c329743528a61198129ae2db8a6a94c308ac5304cc1804a00a411584510426081c2f8882d1c0e1a344d589bc94bb2904115825127ba298452e89ce94c3194c3528a6094bb278c539875914b9319e35082070a8e271466088b718cd3306416851b1407290452249ab836e3b5a2d3c207045611444db89ab0212280c53689c5036e170460288bb1282223c92e85a694db1a7432986a50be200a401282131c0e298640684ad2a7d280e4d58207002e00a4012801f138e06dc6028a4113b622dc53084830d32062c50149ab802e1b8401480250da6007c4d589c71982316c0d589db0f1a2984241818b1562211487e49ab8ca61a744d58a6d136526ae34e822b0ca61a9422885f1005200949398251042629044d589a715b2381c2418abb1561330651e82511369169e51c84fd0106169c3dd814094df01dcaa44a6d8bb61ac2535c6950bda13843218e9314d324c44a28569108a180230dc6a112a6186c79f4a5f8fca3952520c4d9002e00a44af95411c3d27ce40889f2945b19343fb8610936f26dc5204a078fee281a510c69b1c1526de4db8a6c942b124c6604a078c9e33924f9c6a50ca63b024e4c2e528fd26de4e48a21136e1b4c3729531100632dc53549c9936e54c400b86e500521b4c53581b113e627248c9880325fd27cea988a69136e180c50a49dda82a44c24dbd53114d22774a998a2d14de27cc4db848314d61a9465b8ddb0fca2ac44e449b794de27cca998a2d13ba54c453486e10da6120c6cc89c90cb64eac4db824b1c26281c535924714be38bca04879526b14eae53789f32a6628b451089dd2a6229a42418d99139206ec1018017045e22dc414851f1742060c06e8a0709264eac5354a6f896629ba9d5c65b2326093c31e81f1251a134c413816329ee0b9c9d55533894e29baa98c4d92a621fdc70f8a6a839720440e55531aa4e1aae26c80170052257c55081a883971aac0e58ec0aa4f1b94a78c6e90da61b8436d8ab2931f190c3f5898ea64311fc99054b389260362a33d3e728f92cee0db8b3aa8c7038c06e8aeaa6df056c07e533f80a2106414352fd8de2145c55a499b89fa13844cd52cd8e26518a93fc33b1c051e7e3ae8e6e8a9b1d7c3cf44ff89fa13fc2a652598d42151c4aa8cb2a2a31f94a71456b926e15aa782c2030c8e138406f818b12f139ce20d8f0099db097c390896e99d7407c15c916a99cb06943084cbf834a417a65dc7f724a132ce498856e981703f484540d981b2) (q (ReplayFast.packedGroup 6 0x1bec37f86f51e6a3d047a48f3d0cfa506c7088dd90072016c672808d011214340eb86091cd9065e14d837d056200b4464887309e63cd402081971c2218842168f2b04d60a6c8608dd900b6074c06285f3085617d41ee845f1e620a4413686310c463c9c174832703aa181c1b2858701f2012c73681f709461c960eb8b1c85373a640cb8e110536010c158802d09e63cd40208e43154e3d14310842d1e5617cc21585f507ba117c798845107b209ac46492c9118e244448088c125a209b42f885ef216e39b421487251e4e0c9c982848b0e321c6c79e9277089e062c45e84e90eca1e047a04725856200b42798f350082390c553837f1e890a6e158802d09e63cd40208e4300be065c70888c910e623049688dd9053604bc7998f268e4721247a0429b85620a6c8b4808883ab376479a862d0c463ce429d851302762a920e9c127029202342898f38832f00b4463890105624bac74c81d5056200b446488c125a223b4463889909e63cd4020819708f209b439185f50be6074c79583d9085201142f790aa8e4709b4158802d11824b4447688c909e63cd402081d5118e22640cb833303a63cac48885f30bea105c3108e6d0856086c1ee84510915188615892ed0059105e2f785f5008a105c0d841d388f20a4434186810bde17d43178631077610b421d847703a639b4022850f8356103e0f68e9883b30114a3d41d388f217d40c1821b1d0e2eca0cbcf311d3201d49648dbf0be617ac2fa82091cda143c22f840f07ba3d2421592990bfe0f3c06f85630332065c0e981d9000e0a649a687250e461884494852114c1143e795842d02de0f1c362889a881f17cc2fa845f08220f6a1e7c5ef253217fc2b18ad902c23ce2104c5ef0bea011485541d5805a13cc79a8041119221cc43f88c111da4b4415882911b7e17ac2f78dd900b6339414d8089011a39b40e8864703aa143c74c83cf08f206b420e840f1e923cac21695251cce0a64104872310d6242c416845a879f37642898f3919ca0354020826d0bde3cc419983cf02ca0df456c8e4309c251da1e7c363079d13ce464887309e638448c985ef0f8246546ec941b0a5a4d3c79e857f0f7e3d028cac039056217bc2fa805b19ca0a6c0448e6d03a206aa672c12919c9464e158804900a63764736805b03ae0a6c2bc8ce5826a390c1be8f268f8313cc708803905623ce43e0804900a63764736805b026e0a6a3e0cf391c22232443987c10f963cf23e0c5ef283652946ec850d00b63392279c8cb12ba232443982b10bde013c2798f390f823cf4a0d94a51bb21434019805b011e278c8b4c1d1213e39b2279c04f0bde548c2c08f3d09e61c6c898c50d0e811f062f7867d0f823d02016c02d056217bc38086fb0dea3cd47a08f3d0cfa3844a1683110f2629c42bf8f450f723ce2016d497005a00cc01e8dd91cda44b685b8e98a2130f7c1f1927d1e553cce1be837f1c863ccc7a250c1808617c42fa80c5272942de2f785f5215707b40d5509f8bde17d49e950939cf6075c6f4507d9baa075c73450339ce2075c6ee429b856600cc1fd81d70536525a7cbcc9b10d93cfe18a90ce9dfb3bf479f90a5064642d279fc339064a472a77ed0bd23a60c848ff4ed79dae0ca4198831722f13b5e76b909f062642ba76bc3190656424a760c32906623bba75cc5671f7d3a7e38593b29c7b15947e14e298fbe10ea429c64325c9187e0c18cd687e318e442985ac8417082c705861f220a0ff489541e383c60fc48cd43ed8b9235b20f1c3ed03c5386e38288009c17082c30f83f507f24422703c56704b937ee34e941c9bcf1d7c6f34df78ebe02fc6f3ce25257e0bfa23ac4751bed339609b808c998343448d18337246d319e0bc81aa98b33ae485b4b33a1de47748e086bb23392ad655a92090f7e482a55ac7b10f6a481a278c4f1275e49122dcc39f0b7119be01a866e943f00d4a10497d89fa287a12ec04104b915e601785788a670c544be40938d1e024a14fc6470a65026e04d829e89f7010427d4aa18496542a53dc645264529ce32494ac943317d450c4a098e0228224e7c319139d1bde1a386f6879b0fcc1e64a718eca4172536c1491f2d298e322950094c31bf455a4a5d9c36072a518c3511bcd17861af85e08ab303442ac4a2f8d3e40ca512ce290395288e1d88efc83c3191c0f04a21873e42aa4fec6a113f9287e32192fa943318c474f4a138d1e2cca43cc69b10f1282602084e8940b1cd474049f989520a9a4fbc80f0e5a509a4fac6cd0db2203c3a289f3aa7a200a4f8c1ff229927be5a2818b177527968dd836d01b1278e0eb808e93b71d7405f891712424abc4408301090603a212ec70127ca09724e7c0c11fa527068ca82c122d126f61958331210513be34f84ee936f1b3c9e5499184f21d524bec75f08a60bf240bc3a52741197e0d8802b0382264230bc47b077a081c0dd843f28ea316432f86168d5709e493b45338b7e14ca2dcc0dd027d072e2dc89c10d56072c4f284a713f11aae4e089ed0b73276c2dc84bd14b116e64ed8817094e549c4e789e3136e1b8437286d30b7225f4247848d24e65414504878f0d56286440184d1137a1e0c1cf8a730fd648324e7c1b5037627cc51245b993b6205c253952713c627044db80170052009400f897d2a0a523409289bd139e290408485b914e606ac8708847181d) (ReplayFast.packedGroup 6 0x3cf402d871b0de250fc79a92b30a1a2a1220bc3fd1bb2075c0168ecd0bde4a5479a85ff16420af430443fd86fa00b476682e107fa1f4c7a4844b1c064cfc3878416889700b476682e107fa1f4c7a4834f06a6105e798884b1e810ff67218f2d005a3b3402382e104ca1a0c33f85f10bde17d431786311cda0ff41888351069e0d4c70880d31e623d0405e8037043600ac02b80691df6097c20b8f01082a10ec795842d02de2e444ea800d057e21ec79e80e92836159c79a44179e8201b479843fd9cda3cb40168ecd05c217bc31786231c060d5c94a87131e7a3cd47a488250bfe327415f860887271c6c9824291817a51e20cbc72704e9051e2f783fc820317fc2b38cda807b145c337402d9e5a00b477d803d1e6218847938327058604040a388c311ce065c1d142758be617c43818cc8832f3c9c0cb8e43072609c63dd8f44832f049c095812f026638446ec8f39008601a416f833e828f188479382c3007a3cc4193819704de09c40a386fb1e8104063108f27007a3cc4193826d02020d9406c4101828e040474c41478bde010401c8f350cfa3842080c02d1df6051c6ec80690c423c9c1618197007a3cc41938f3d0dea09c4464887f04ce17c42f785f502020124225852d256e19f40158f390ab6384405d813901cd04060a38dd90c423c9c01e8f31064e3cf41368f35020209761b180d8820300b477d80690c423c9c1618197007a3cc419386f504e2231c480804302a642dc73681010c423c9c1618197007a3cc419386f504e22324964802d1df6099c2f985f10f6e29847a28f490e6633320a3cf3d0c423c9c161803d1e620c9c13685ef00ea0bcc303814706c6145c33e8f3480db212c7a4403d8c423a6479382c3032e00b477d85ef052201b403482090086054c736803d04ba0c4419580fd1e82156c2c3867d1e723cd4380827511924b24272850d0a2202cc16f8f3c84bb054c0168efb008601a416185ef082e113479e82df2836181c0598f3506c214d412e8f410ac23ce2226c44d0f9e3ce2226c4fb06a9105e1048e6d007a065c161826f118e24040168efb00d2010c0a981018a1a50f4058406d85223c9c16181970bde3764080806d1e7a051c1fec50d0a2e146479a93751e71051e0198197058609bc4648873005a3bec3db81d31e8a0e4c7214101806617bc188832b1e8219f427d8f351e721c04289827511924b2443984e503a6156c721814701f901b66ec80330586065c0168efb04ce17c42fa826f11924b24439810103a6390c03680c50056012c736841703ae0ff220bc5f10bea099c03680c50056012c736872d09f63d0437d8a6d07263cd433c84e70e0a17fc7a441d380b204bc04641019bb200cc0cb82c304de2324439802d1df617bc28681d31cda427c02581d1294a3cd42898f3909f63d043d98f450726040472141d39bb200cc0cb82c304de2324439802d1df6074c31886230306075c0fb84171e6a144c79c844d025e390c1c98f4509f61ecc7a044fb86c2161c9b7444d8a263ce40ad8a8109262a0a148cf270586065c0168efb1c2200e4194826f1186239c148844d1bb204d41d1444d8e5a3c9c708832904da17bc16f941b0c0e3cd41b387030eaa143429a825d0ac63ce2148ce110072065c79382c3065209bc46389010522113a225c0490bde13dc386835485233cf479382c303a609b42f785f50c5a18bc31181d10522376417981d71cda10740d5882500a63cd429f829b8a2e3242148c1d11c2200b477d82670d0619fc2f885ef0bea01a414d82911e6a012401580d30296264c56c852d02723ce2148ce1105860ca40168efb0bde13ec2888f3902c22b6409582911c850a6e1048e6d031600e40cb82c3065209bc464887f10b2390c0168efb05231edc1c98f4483a7065c0168efb0bde18bc31182911cda0a6c6ec81d30c423c9c161844b089a209468e818b177111361488e6d03a6188479382c3032e00b477d829b1bb2112c2268f3c8dff0d9c06c444b8bde0b7c637818b171d074e14d8dd9052239b401e8197005a3bec2f786211e4e0b0c0e9941b054e3cd4215870104ea231c480844a83a70a443108f27058639b401e81971e7a074ca4c4621805a18261bb8efa89e718bc311882518e1113674f83558f863d0214dc2911cda065c0168efb04ce17cc2f885ef0c62188c03a82c903ae07dc58c8b4105363d2494985ff11923cd443983550e5a0b743838f27082e1bac2268e11026a0ca40488b270a1a1e247cd444d9e4e09b47a0832b06ce2c9a20bc5ef009e5294a91850d07fb3ce409d809086ab18bc311882516850a6e0cb8623052218c403a81f71cda075c1648b19007a00b477d826d1d3e3d04a0388c910e60a6c70883fd1c8601640478089026204bc79c8f2706aa0b74a908f3d0a2e3cd21fec07504ce1a0433f83930eee0de42f985f10bde0bcca2a8e1a8537065c1648e9f1e82501c4648873052239b40eb802d1df609b406a83370af20364721837906cd0a460cb85ef035a07442fa81b1008a376416480531e6a1c040ea8e11007209d40e9d447118d065e1ef83fb07fa0f8c7368f491e56065c79e82cb03aa38442fa844d082e3cd40e98dd883ab012ca3d41d39d3e3d040cb8f3d0a2e0cdc70341978e0a4eca016c291005a0f7c1fa83e322122864798845f1e5500b615885ef005a232443981970e02)))) (q (q (ReplayFast.packedGroup 6 0x3d042b38b1e811317bc2fa8051083206c2036cefb00b600bc0478f27026a0b3c00081d7011221b403682991e560f9464d42998be617d422f83da80db023c79382cf000200b476683df081a326c7954031805a3b343848dd9011e3c9c1678001009a0d6ca45828f250e0b6c1ef840d1cda3bec79581d7193651ca000c02d1d9a01b4000841f006109c62168cae8327156c7cf4001805a3b340368001082a00c67a488471e6100067368f2b089600041568f2d04e201b41ef802d1d9a09940eb8dd921820b641728e431df63cf42168393256a234a000c44b055a0ff47368f2b02de3cb403683df00623bec216844511fa23fc96888ed112a0f1c0c986c500020a62018c44b055a0ff47958e6d1e5a01b41ef802d1d9a0b646ec803103262194481844e88973cc40168ecd089609c21fec2711e6200b476683fd0897178439143fd805a3b3403682791cda3cc4340868308ee3cac79682710c62188c06c847f07fa10b477d82d905b637640fb8f3d09e6075c0a38b5087fb01b41568f2d07be4af44b2427187fa09c40478f271e5a143c22582b713f23bea225c3fd0bde143ca0d8f351e5a112c1388e1100da3cc40168ecd0c5e18c43048e6d04362e642ff8f49082a14647954609805a3b341fe8047225914664fc8efb087638e2287c02d1d9a0ff402385ef0bea143c0478f271e5a3cf4168844b1c223cc431786231cda086c4138b9a88970ff40478f271e623844196806d005a3b34317862304f20b64172844b1cda086c28c8415104a2eba28ccefb1e5a18bc3188f2b087610b45cf444b9df63cb40168ecd0c5e18c4311841f08262094795843b085a32e21fec08f1e4e3cc4708832d00da00b476683fd088f09e406c43fd9c223764017808f1e4e04d41388f31065a01b40168ecd0bde17d4317862307fa0da41418f2d059e146420f84131e923cac22388251d322aa412581aa888f00b4766828507be09940cb8f4508963bec396808f1e4e0b3c3ea87550a1a182443688fd011a111c02b842b06951826476897b011a21cc47583a28a3337640478f271e5a0b3c7988e11065a01b40168ecd0c62188c73681f7043613ee0eb8af88897023c793844b25a24fd2225c05b011e3c9c16783df005a3b3443688fd0112111c0eb842d089639b2226d3f505724ab21fec08f1e4e181c1678f2c84e3023c7938f311c220cb4036802d1d9a09c4141807a84e317bc2fa827103560ff220bc2b7085a31da207c14b1e5d0ff6138808f1e4e3cc4708832d00da00b476682650d0619fc2f885f51cda086c796807b15fe09e40eb8b931bb23a6415b8efb00d200ac05782758296034a138cf311c220ff4736821b011e3c9c196806d005a3b341328f2d00f60da413c8b9305a20adc79e8efb0e5a09d413843fd9c22103c0168ecd00da023c7938f31065a3cb403d82790d021a0c20984771bb20a46167943a80db00b476685ef0bea501479885f50be61a04341806d08ee0f6425082911c223cb49558e6c8523023c793802d1d9a33847a08417005a3b340268f2d0bde17d46ec81d9035e39b40eb83f7167907662f785f50c62188ca5d406d8be617d41ed81d900da3cb47088f2b1e62023c0168ecd0c5e18c41f0843b07fa376402382d9290101b67958f31005a3b343178631009a1134796843b07c201b416d947c80db00b4766804d00da0a420ecc1d91c223cc40168ecd19c21c8a036cdd9011e3c9c0168ecd19c23d041978f3d028e13cc653827d276601b2279c5ef0c5a188c29f85410b023e7a226c08f1e4e00b47668ce11e82105e4e487c31e790a460478f271e7a0b440168ecd1e0213ca0ecc5f30bea0f6c7958f31011e00b476680d505223764023948105b23bec796842d07c23cc40ec8e6d04362eca148c5f30bea0f6c7958f3105220ff603a8f31005a3b3431886231e5a0a6c73681f70436075c57d429b8bde17d4a02429187c23cb2047c02d1d9a17cc2fa83fd1bb2023c1a8834f1c223cc414882d7076609e477d8f2d05360f6c50c8f2b07c210b46728abe85370ff46ec802d1d9a0a4416b8efb00b60b8c79e808f04f20ab41a88e11005e0d4c7a0834f0d061a042f985ef0bea11dc67283d908564d3446788d5123221cc377808d1e6a14349594291805a3b3404783531e820d3c798806d1e5a0ff46ec802d1d9a023c1a88e11005e0d3c79883110c62188c3e98e6d03ee0fdc10d81d715f62be420a82bd1e563bec0c983791132390c43e81290521023e1fe8dd9005a3b343188623011e39443898e6d05360a2caa38f21001e3cc4708821b1e5a07dc0eb8af7057a0b5477d8f3d15fe12a41a5429b87fa37640168ecd011e39447368031055a0b5c1718efb1e5a3cf402d871b05363cd428b89e310da4b4414c842b085a4b14795429b80b600b47668e511cda00c42f792b3140214341ef841513c63e5c795408f87fa00b476685ef0c5a18bc3118f49082e0a6c15682d705c63bec7968f3d104a1bc40478f9f25661c542a092870afe16047988f411c220ce406c408f9e7a1c6c6ec805b005a3b3431686231e6a14fc01a85170e8225c44bb92d110e60a64047843f085a343c225c4131e550a6e0168ecd00a23764316862f0c464a541458f351e5a1c2479e88250a7e0b5414d44179e5a0ff46ec8e6d006200b476685ef0c62188c0eb81f7082e0ab416b82e31df6) (ReplayFast.packedGroup 6 0x37a43af94350826303446e8de1025623c422987d51b924b1c1c78dd4801709940cb83170dfa00ec05f83df0e1217ac16782b71b7237e46e68dd51bd21d7ca1a84130e5a237447188df1bc223c448d89891222114c3ea875509160f2400587ed0a1a2134420821902e21c7c38e85f909ca0a5e2af892e80f310641ae8e771b9a0b3c303406d862e1f9401d84d5017e17bc3188623030617fc0fb806d081a0d7459a860700f20b3c0a3c2451b9d01e61308de51ee23e8403c816f296250d2036c6230c62060c0fb8317017e17bc212806d04362e6458181471bca3e8409a9435257651e20a3c5ef059e0adc2208dd508722f0a036c6230c6207dc2f78f8d1bd2424c1678b208063000405f83df04ca011c1ab82e5062200c40368353032e051c14b82990ab6158c0cc84451f5506662ff803b000202fc10d835512422984286840f28f221ec43b8897255e0664a1a81d11fa2233475f440f824e0d240594355817e220444e88e310b20664a1a8ebf1cb607442074299807602fc94c891712424abc440943501d2086c7db42978fca00ec7aa821b052e536494c42978c5e188c2b182991eb9051e132806d032e0d5c1a9803106220b9437e84d5000202fc13081470ab6158c14b8f691eaa39c47ae875f082614d47a58bf908a61f5438c92dd06010a5e3f2835506ae0c44172804704ca0a5c2098e83088b14d47a68bf8852f000405f80d50d0619fc2f885f5052e01a41f3c02b079f0e3c0694297a86a237446888e30ebe09841e786c50faa3dc47818f7d056e14d46068297024e015c05943cf92d633b438c8f130a6a2fe21aac265032e0b9431786231fa20a664118f92828f0994036819706ae0d4c018831105ca011c37e803b09be000405f80d507be19fc338814706aa104c14c85930a6a2fe439683cf10f621dc47892af286a3e847c38f1f08a645b21e7c0e7024e02dc05981ed00ca3a740958e3686ab00ec05f8e8d1ce21d7c17f88dd11c2246c43f84e501ce1434093812b0166019471a429984ca01b40cb835700620c4417286fd0076000405f86830d02104c23b829908a63e1c3af82ff11ba238448d887f09ca039c2868127016e07b475042998fca18bc31188231ab5051e132819706221bf426a870904c239ec7db84130ebe3ddc17f87d511ba246c4b584e50e3214343aa406d806201b2047c1ed1d5502262b383110dfa1f9401d862f0c46276c272850d10461d5a036c845108e3eca018c2e506ae137c06a867f0bde19c41a78419081a0d74249859900da00c47b88f831cea3c0c7a585670bfe0adc64a40318c5e18c4036843b01aa19c426f867f0b320b9401885ff1cee39c474485671cd20adc2168c7880db1c24132872d072219e2018c0d50ce2137c33f85990bde35ec17285ef0c5e18c42b185671eca3f347ce8535006210ec78d82b7085a31ea018c2e50e124a6a016c5ef1af500062f7802d1d9a0004018806d06ae2724a0d835b06ba106c20c840d1e6a38447a08f491e5a39b479586fd27c501b60168ecd000200c40ea8f49028e01b479a80891c223cf43798f2d011e0a6420c840d1cda3cac2ff891d079e3a62047c02d1d9a00040ea8f3d1e5a023c79382d10c4618bc41280891c2201b479a867f0ce21c3c7a085990662159c64b827d19b90a660168ecd000200c40ea8f491e5a188c3178825011238440368f35008e19fc338828f06ba3d042cc82990ace3cac1f38d1283ab17cc2f7862f0c461c4c20d8354828f00b476685f30bde18bc31181d5028e3d241fec71306ab209c400414780da3cd40188e99041239b42ff87e503aa17bc31786231e5a20940a341d5806200040478f270112384474c82091cda01b479a8f3d0de600b476685ef0c5e188c20d840d1e923cb44128f2b0bfe0b4448e8c9d253209e40708ce881133cf40368f350de600b47668031008e00041ad914b1e92075420c840d01123cb47368f2b024e17fc01f926a83ab00b47668031008e00041ad914b1e9201b479a85ef0c5e188c0ea8e6d1e5a20942ff814787fe3472044c02d1d9a00c4023800106b6452c7a48f3d00da3cd437985ef07be10642068e6d1e5617fc01f87d515b221840ab85111e7101b60168ecd0062011c000808f1e4e09942f7862f0c62188c95987150a5a3ce4044835b21823344145914b1c86103416c80ab104a04cc03640898bde00b476692b3006214b479c87151f3e011c000808f1e4e19fc31786310ce2188c708859702720d74500828b2296103416c80ab104a01b67968f2b08763bec2168ac880633cb46ec8001005a3b343188623011239b40fb81d700623cf403683551c2201341ad84f3028e452c59f83ff1e910d5603680311e7a00b47668001011e3c9c1fe8a0106ba0d521fec08f1e4e376409a806d00623cf40168ecd0002022473681d70c4618c40fb82cf0c5a3cd429f8a1f0a2e159c59f8f4107fe3a7c7a4406d806237640168ecd0002022473681d70c4618c40fb808f1e4e0b3c2f7862d0c5e106c7a4882516ea2c8c2ff82791e6a2ce47cf92b309e61504708857f06623d02018cdd9005a3b3400080891cda075c311863103ee023c79382cf04ca19fc2f985f10bde19c438480311c2201b416d872d16421bac1fe841b1e9217fc79a8f9f25664a5429587890b2d0ff67088001005a3b3433f8671124e4b841ae8f350b32)) (q (ReplayFast.packedGroup 6 0xb3c1e683571bd237b420d802d1bf90f3605f826107be3a147d68fc1006e05bc20d83cd1fbd091616d827905b252bc12244398f6e3eb2122c3170bde09143db8eb682e70c5c05f826107be05cc76c83550ebe50d446e88e11cee3e3401b816f08363e9422383cd1f224a541ae840f8f663e721e6c7d511e2135437e886312d61c644bd435587223e8214cc681258105ce76c803108a20eec18b80bf0c5e18c47c6843b1e0e05cc7e982951f3905ce7c68317017e237447088d1110e3a94266817309920a647d093f51bca1edc3d98f991f3a0d741ab429984ca17cc2f88949040b0a1406c4173845608ec725812b00be042a018c317017e00c40b98ed91cee3e3420d8fa5040a0f320b9c031062e02fc1ef803902e605bc73b417388da4ca4180408985060362018c317017e0f7c0188089118205c40b98205079a2594216839102010a5e78d829586ba03620b9c3df062e02fc0188089118205c473d8e65083605cc102c8f311be0bea0b9ce8f1cce0e447344089a55e0bea018c031062e02fc1ef8e8d1f6e05bc0448ef302e2230495788ed06021b1c1e44089862e02fc20d8feb079a23cc46f94a100f33afc7f1835d099a01ea018c317017e0bd406a83df0cfe17bc338943511ba4abc94788f111ca02240188e7b02e2399420d8e8f0016399c73f8e691f3e4acca0d852b05b601e42cb417180720b0c137403191e24a3c18b80bf04c20f7c01b816f079a25941e4842b085a1afc3648277001a015c01882ad069604067858f2308363b22018d285006238ec1c78ec881130c5c05f94350f6e2374478928f07be02247428fad1fbe00dc0b7841b07923bac35f82c3249502261e6807d8f6e3a12018c03105b609e413f8f0b22963c8a018c60706960a0c7858e731e4500b638480010d061a0431786310062002c01682e305b609e403e9287040a104c7aa84771e963bfc1908453195d01f67a785ef0c5e18c431181f7011239c4819840d0bfe3bfc21d8b48805b002c01887e5000202fc38482610c5e188c01683110516014403e81010e4e3a9a03ec6230c6207dc37e803b09aa0f7c2f78ddd1e9e022473881d7081a17fc5908f4b02de2474a4e8a61112601f442b41018c4618c43848311051601440fb83210dfa00ec26f84d5017e03541ef867f0bde19c408085ff02e210347c69093160603740718eab15b24f545b441718c4618c4384828b00a207dc3178377087605c4783907d1e0652743ea829482e309840b88de51f423dc402d875f0e421f540b7926e82e309840b882bd1bf237843af87210faa05bc216896f11ea54920b8c5ef164231ec0eb842d1bc10406384828b00a2373473b8e8d1cf61d7c2068e750faa0ddc734805b085a0af467688d7052500b600580310fca0004384802d02020a2c303805102e205cc2ff8dcd1cee0af41bb8e6882e7188c2f7862f104633a20b8c6230c6207dc2f78f4f1ce240cc948410184ca065c37e803b09aa02fc1ef870904c217ac1ae83531eaa37047b4875f0112104c7a584530faa0c0446e88f1123626244b583c90e321c7c38e817102e61d5428687ed09ca213442085f9052d02267a78f550bde18c431181f71ce240cc2ff821b160500b60058031000200b40808ddd1bea0d3c0448de8820300c4005802d01aa19c426f867f0b3200042f786310c460a640fb810106aa3d3c7b29033270d0d562ff80d50ce2137c33f85990bde0d3c1aa93870112075c7c643558bde3ecc7ce821b03ae2c0a14cc001017e1c241328419082621147d98f9d1f06114c14c872d0e4e3c6c7f182bd1bcd0a6600085f30be21bac33c875b060223744788e6707223c6a080ce891ce20d3c0448e7a805b1c2413286310c460a2c303805103ee00b40808e771ce20af473481478e5a0dec33c410181aa19c426f867f0b3217bc2ff8b3519b6075c2b38f9c805b035433884df0cfe16642f78df502023732005c03109be035438480010cfe17bc3388399062e002c2cc8147053237d42b3802d0516336c02885ff1b9900b66fa856701aa19c426f867f0b320da4a5a8493005a373214cc0d50ce2137c33f859900020c5c1cc85ef0c62188c14c8369296a124c0fb8355059e103c74485ff03ae2c82207c56719090d5606a867109be19fc2cc8f9d1cee159c016c5ff00590a6606a867109be19fc2cc85ef0516181c02882cf1cee04047ce4271a576039a0a3c00104f201b618b80d88017000418b80310dfa135405f82650bde18c4311819700160ab416d827900da09c40c185ff03ee2cd40eb814684e30b6c1568001062e02fc13884191d1a37346f38e6884e30b6c1568001062e02fc138875f286a238c14c8dcd1baa104c67687d51bc10a6618b80bf026a5142138c27905b6000434186810c5e18c47468fb71e3e081420984771f0e114c138406d9bca3e846f38f06801709940cb8001062e00c437e803b09aa02fc1ef870904c217bc2fa806d00f2002c6f28e771f1a3e8409a805108261d7ca1a8f7111ba114c3ea88f110e225ac1e48719000e1d54286951f0355002e0188001062e09940cb806d00f202fc0058219026a0a6420994511d190a660188265032e0004036831700f2002c10c8135017e1a0c34084770e1209942f985f10c5e18c4a288fb71f0e114c606875b0dd61cb421d8f1f085a31d210cc001062e02fc1ef8df91b9a) (q (ReplayFast.packedGroup 6 0xb47c48f71058601e442d844e80f328244b3855b1f061c2ca0e402d89aa3a8401b85ef0bfe4a6406f856315b23df40b081511bc23924162951d030a15e2005c5ef0c5e188c20d8f711f12002c7bc802d0bfe20947bf82d1193a09e4674400b806e17bc7cf92b30ab6143400580e710f621c403c8de1059e075c04840798bde506c2968f7f0f9e3df2005c139026a3df42968de0800f00c418b80bf07be17bc318807900fa002c23c840d08363e1c73a8f031ee23e243af9435006e1c8415b88dd1bce1af446888971bc23924a2780071d4213340a5823b04a607440ca85ff1ef24acca0d9385079a181a005c03100161eec7c3400b80fa01e418b80bf05ea0e641ef85ef082a01b413c8283043a002c73b8fa11e0e3e9401b821b286a237447088d110fe4fd4a3c80e91bca04e42ad81991f3e3e42005c07900fa0874036827907be17cc2fa800b1d1a3c7c10d82b7096a0bec5c9400b80f201f410e8415062e02fc17a85ef286a238443f87b7043239a47918f17006e086c005819301d1086618b807900fa087405f94350f6e2374468806d050609e420a82f507be17cc2fa8721056e4fd444d9451289e10ac093813900ae0f7422884b51d1e3a1410c833f1d05087620a8317017e0bd42f78f0b1f6e3ef47c682b7043a379c7d68de90016506c7d442fb88a212a41ee42979f4a17fc7c8407d80f200c418b82f5073203541ef829700fa097214bc317017e3e1c7818ed5286a0abc1e8407d862e02fc1ef85f30bea01f47798ed91d9250d415b872111ba234444d842b08be0f7203ec317007201f44608171052e09ba03ec317017e17cc2fa92d1255e50d47d08f1f058639bc17d86c308a2544444d4079806201e403e8317017e0f7c1aa835d07ce10447f58fa5078e3bda1f3c317017e3edc7c68edf078f50d4965817086bb10542068fbc86ab00c403c807d04ce0bd42f985f10bde1f341aa840d1f5a1cb416d8709001619e43758fa91f3e1e2494a4355806201e43f2807d085209162f985f508be3c6210ec7b71f6d01f618b80bf05ea0f7c7c38f77286a23749478f7102e23b541e3841b1f12099c39682db0e12002c33c8f7906ba4a5203cc031043a1cb403c807d1d1901e603c845106aa09141e3c7b71efd0d562f985f5078d087601883df043a0d5422884b4878f3c647c34355843600dc18b80bf048a3e1ca1a88e110fe21641c78e48848b17cc2fa8f18843b11e40188317017e17cc2fa8e751d1a50d495788e51e32128c0188e7507960bd418b839901aa01eca728279055639dc1c780691c6a37341679284806300c42298079043a1eec746421d8062114c06a847905ea0eec03c8e771dca109418b80bf0732087438c87270e663a1473482d1085a520a10ec09b02e70da406c407987be12d2018c079006209b41dd8317017e0bd41cc80d507be39dc213817111824b4495794351d1a10e4734826702e501e60188039062e02fc13083df02de01e410e943511ba238494788f104de09dc15682c7055e1afc36083c710c610ac02b8f0706963e6210ec079006208747d08245072a392a122c245052f0abc7834245862e0f7c35d8f06843b0d5403cc031007209b41dd8317017e0f7c2f985f10bde18bc3118171084e230446492d1255e21fca1a807904ce3f4c17f875b07223f8c38587fb0dd61cb441341738e661bfc04dc5f30be2333203cc0bf062e50d47e982ff0d860f9c78f8f1b0e1601e409583951c7d01e618b80bf01ce156ca0e403187be05cc03c8e6502de00c4764842d088a23cc1e386c70d8a39bc95f83e6806301e4732803702e60eec2138031062e02fc1ef85ef07223bcca1a88dd11c221c444b887f0136374409a82cf03ae0244073949d0a1a156c27093af1dc5026e01b8317017e50d4470887f04ce1f946de845508ae0bd406a86830cfe17c42f585f500d20e3c0698e3b005604ac42c804901ce087477185670abe255a03cc245013601e41c88fb680f3091404d83df08360a5c1c8812b062e02fc2f78e8d1fd600dc3ea807905fe2374470898910fe039c2ad8f9f25463f1a03cc75d00f10a5e122809b071e0e4472d42959f5a1f0c7d9409b82e60eec3178631087609141ef8295056e10b414b809b088a23cca4d800702de0a4c74488cf25421e7a222c8d311be10e61f386c31cdd026e14b842d056e09940188455062e0bd41cc80d507be1a0c33f85f10bde17d43168439088a106c1b48b9f0c0e32d442d827f072a2ca4069809b005511162168e8f1fce05bc3cf88dd11e223441e386c507cd0a5e216826507760c5c1ef85f30be21c3c14b84390eca1bac38c83e7119e4a0c9508e6f0d8e0f1c0b78e7b08363a3a21ccfb708363faa14bc2650fca10941ae8297032e0d5c74694af1bf2075c59442978fca18bc311882519710a5618b81011e160a5c17a85ef0f921f0c7898f1700163c3c29592b2848b05cc18b80bf286a2374468824508723c2c14a87b31e35064e0c98f0e88730adc216872111350f9e15b842d11350f36142879904ca0bd4316862f0e7210e41ae8678848b02fc18b943511c21e64122828505060f34396843906ba1edc3d98fd6879b099405f82f504c20354341867f0be617c42f785f50dd619e43c4835d256e39ec7d4803702de1354431805707cd091612280bf062e50d447088dd0ebe0bd4303929505a2) (ReplayFast.packedGroup 6 0x1a5c4fe88a925e510e63ff8499251244aa213c24b03864b9a207c1292051103640686531caa0f9e38288268727203441788310d0219d435481ad285219341c984f90fe61bac41390430472219a0d9c51f036652e21e8c6a928de0f366ed826e878f192497743a38fe649421c9c029002e13640d48dde86cf40fc129435da5c21c4c7634355904e509c32982568687217ca1342fb90a2488a161c36305834f4406c42a586ca398c06c42978e1e1c2c105427584fa0d8c1b2878b01f109be41788310d021aa40e1865b264a54ec42f90432a1d091681b82c123f9040632d928081d31e045d34079877a483a036c0791d723f3201cc0bd10fe039c0748107030e218a018c23b02a20962003c3df000e00040188101048a01b401c827504de230c47392850f760e2472d42778a5a4d3a13ac06d00621eec779424580da001c00083111d820914381929c848b01b401883291de61edc775421d80be3fda10ac3311f6505ce7448fe70bfe3f0a036c17300da00c410a8eca82e705cc036c1010062001c00080d507be19fc2f986310ce2188c10a81930b3201b41a1846708360d5c0fb82450662181c16d821d0f663a3210ec62f0c6210ec13a8ded1ef23e4410e8f0e84eb17bc2b38cdb166217fc14b81d71bf90916311863103ee03540c985ef1d1237d47e18f831fce3e7401b85ff03ae5274590889305b6326c78d406d81aa08540c9810100620914196827500da01e410d82a51f860b0c1728276858737d4a5784fb1f390a962b387b31f8d09d60188101042a091419680d50ce219fc0c9859904e909de2f78b990ace13847e68535172909d613a821b1d1a1ecc7444275972e09e45d342459f661ecc7db421d83ae10b45944215800e05c637b80008203001c0008171042a086408082af056e3b6210ac101056e00c42078fa082e3040415b83311f3a0c4408082b9055e0adc1568ed928063792080c171055a001c00085f31cd20854136821d06220cb419892951e16040478d8f0f08ce1dac3878f030dda3c1a10ec171043a3c6c01887b31e3d087610a8007000208661a380d8842b05c476482c31e0d06664258fde832719fc2f786711f3e4acc2958596830b09a42f985f10ed61c3c375417380623f6a0b8c0070706000204bc2bb072502461a180d880fb0adc1688f1680db3a242b38e7e8063001c1c58000805b17cc2f8933c8017124403d400780fa002c003802d006209ac0cb840d00da1f34775406d8c461044317826b032e2094206831707320b0ca59824505d63232018c00b005a103418b82f50732035437f402d801609ac003831705ea0e6406a802d02e6065c3e68e84805b00c406a807d005a002c135800705ea0e642f985f10bde10540368279050a0da43b281970dd61ccc048821b012e3f7c78b82b7173217fc7e0857f1f3d025e311862f104a0b445cd40918c4618bc41285ef1f7a02447d68fa905a2504a048c5ef1f3e4acc2bf852b052901f60058091012e09ac00382f507320354036807d06d1025e2068ed881230c5c06c826d001609ac00382f5073203541b3807d832e1f347cc4031862e0bd4018402d80160c5c17a839901aa00b4206807d0dfd00e601c80371cc901f6005802d082210341358007062e02fc17a80d507be19fc2f985f10bde18bc33886230eca065c412807d006e05c47e58ee71faa0614163935d1192232c43f92c912ba3acc04b81351bde064c7df870d0122012437581210e3244c20c9d2990bfe037c5f740979f9600dc06a86830cfe17c42f785f501ce156c0488fbf0bfe4bf456c8c9d1bde09d404b40918bde18b4311809082e309ac0cb8317017e17bc316862302721f3c7758f9902e2232443f80e70ab6158c0488fc0830b1bd43788ef680fb0614741402d801609ac003802d1d0601f40cb81858f9e3a12048d2b7223201242a0407d81aa0c5c17a839902e500b618b82f507320354016817280f3158c71e402d801609ac003831705ea18bc3118197005a3eac7e5821b006210547ca882505a22ebc13c8b9a80630e6406a825c805b002c1358007032e00b410d87cf1f5900b605f803702720c5c072887f11d6035406c826b032e1d9417a83990be617c41b182850dd61ccc3e78f991e2e0adc1d1400b800e00c418b82f50732035473a800b1eee086c0168f7d00f203641b18265032e1f3c7bf40799efa035433f86711f060da42cb82a4805b00c473a800700163ddc10d8037062e02fc17a839901aa01e4a3c887b02e6246c17a807d005a156c2bf8f7901223dfc11f8de102c23a82048cee5032d00b617a8399005a3dfc0cb826506c61e42016c8d1251e0f7c016935d1da900b63b285f30be2099438786eb0e663c0c15d8393005901f63b283990be617c454789a906c609e414281970dd62a347bf873305763c0a03cc12b005b0e54724400b806e0c5c05f82f500163b5403e88c910fe00b442c80e901ca39242ad8127027204d47be8de10b56178c29a87cd1efd00b618b803705ea02fc0058ed500fa232443f85ef0c5a188c01680791efa04e4073855b0aca3e0c95b9119002a01240cb854080fb0f7c0b88f7080f300b417a80bf062e002c06a807900fa1c34a0e407d85ea0e6437f4079862e0bd41cc80d50afe1bfa016c21505ea02fc18b800b1daa11e401b83df1ef21c0413b88c1118e232448092c910e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e463bb91e1065a42ba3bbc32f06620c6485346178312185a391c9f908751c7e2e184e10ad91c7638e89bd22720ca4846471da266500484346219dae1882386cb7f1ffd1886310870d066e5352386d095063e429237fc021002603da37dc3311e9d1bd6103933126f51bc63898cd08ddf151c5094511a2ca457c288916282f7006c0bd93c08ddb122ca3893d8860b0c1406c46c9901a4fba362c1f5037a3a1a361c08317f91b0640e85268aaf316c0d8411f823e155a050c24b014207c235fc1c11d591af634288510b6519be645866d89623282331c997109d19061eb945b0fc24c6a315c6531cb9188676b918323a60c7485e4609835a319c21146078c5e49b483145f98486374a2f8d26519ad16c637c803b09c9159638783531c0615fc1a992b3252a0b8c2a0455f8f0642348a1831d22711466326863e8a1f1c24a6544fb8cae14ea234c7f90c15119e2ea85b0845f12c41174457a2b21ec48ad4439a2b221148ae4409a0ae211482943cd8f02305a1aec66318090d560c484432a550d0e8f887bb242d08be117843908120d0c50d83cd1a650d0e263835508ce08bc81c8c3885f71f4c1ae422f88ce10e4204883309320d0c1aa822f0cea524496d8a9b136240e41e68ac6845f19d496d848304061a644178833105611a445b822f1216241445889970a3e4c4c74082fb08ae10ac81c83d7186e27a44f68be329de1f9490b847f8f62213a22bc67525b6196c23f43cd8d520f32117c65b0cea1ac42da92db040620ac35492b1143613ec45483cd101a1a0433a86a9143a307c117861d036a1864697863f265e141c698845720c10bee241869910560fcc17d44fb90564ac433a92db0cb6120c1018e8108ff0f4460f8d2d13963974a2044698906080c34c882b1052241c4cc851f08d24c4417dc3e5109e1ec417d44678872102432d81d106860d5424182030d3220ac33a8a0f141628445068d0925b652441378c15158233cc9bd88b7117620a448389991282147c1128e81229a116ca5c80db01ae340c1e0925d1cba340468281092a121d7c3ce82ff11ba225c4b5949d0efa1fa4427440988ce10242618cf288cf119c5af83430812119c69984c52a5e30e2233c439106612641a183550906080c34c882f106220ac233818912ea22b4459890f134609cc23f84fb140639543f28803109e143c37582652852446c89083e32209143e4068653104e395433a89f50e4e519c3d88bc089f7103421c447f877606ca233c4390cea194c358883309320d0c1aa8483040620ac2338699035a2d742f68191131e4c4c73e8b57115249742e8895516b2151c5ad44678872194c33a86b124e62034419849906860d5424182030d3220ac23f8467161e094c351903f02ca176c2ea8b5716b2258c5ad87810a8e47fc7d889530f7624f498544679386271421c867509f649ca204c43906860d54233850f207210242638b0e8813080c0c4843f12ea22b447b84091ca9143e1aa8467106620bc21583d709320d0c241807916bd10263f2840888cf119c68444fb905e20c433a864d101a11fc37586810d5208e498c4467967a10e4406834306aa120c101865308ce341c99b885a88cf10e432986750d6249cc406883309320d0c1aa848304061a6423f84671056091c2ed85d5182a258c6818d050d464dec3c08547117e3ec433644b5832206245ae448b80224d6a236c2f501aa0c74a1894e4887336441aa867508724b6c6858c3b207211162618d348873342c419834306aa120c101867508721ac435a84450baa119e2638252888b19d4222925d207e35fc56e84671b0d111633a883306860d54101848308721ac435a8499105611142ed825316c206244ba88ad11462b746ba8cab0372131469a44458b6a178c0b28b610906080c34c8975115235fc6c386a10406151c22289550f763d4a21cc6410c924cbc5ae81ad031210e2233c6a1024e20cc24c834306aa120c1018699105e20ac2dd80df1d02151c45488af12aa24dc754856f04a621142628fbb07ae3bb476e8f7507c63e2a22bc64d08fd0e4e3f58ab086ab20cc1aa84b119f10d5622b834310660e4c25883551a9e3544419952f169e196c0ff84870cea1ac4a4885b5159a263c9898d491152174430e8d4c86ab0d0c22b8393096220cca978b4f0456354433a9273106628ac4178831144e203432d847f0dd6119c24c86810d5239541aa931913ea519c13781e71902349421e8fb88727122c4198393096630aa1c9c48b0686121c22b88330cea12cca469273095a11b460e8189087e133422b83932241122e41984c7184911fe22587f3103d115e4198d53106633f41a188330cea115ca468d6688db12cc586445790661a145a98d67031212cc61681ff036e25d445488ad1b2e228c487822d04e6040c6b1861b159e04246558d5f24be355a1a1c4b117b6115c57f89d913ae0d0c233c82f106609bc1eb434386862e4c22b8aff176a20cc5e4847d13b2275c24c826f22062efa1a1c45715fe20344ec89d7105e20c41a144578962115c233883309322f2423e8bd913b2275c40681d1105e20c433a92730ca654ec358882717a2217c5c988cd0886550a03cc43f00f1119e2588bb488af2ee45ed84b308ad117e3d593a288af2f6c4198bcd171240e42568bc488ab06345eb43e78c560f9c97f444b8e0e1c147ff44458406) (ReplayFast.packedGroup 6 0x106c20c861297831dcc41c433d867a30ca5b4c0830c8e24544518b68927b1a8c4a988b7127a50ca5d9ca9b01be30ca5d3c7ad0e4e0bc219bd159066e44da5cfc0432a292e6e1888af70c921a6c67a8c5b1312056c0b288a497330c4424e49f793ee543a452c31111492e5ea948d82972b03740718ad49723468c868831d23c522968dd93d1114a4a9a5c7c787277d2c7e3c98785163d2dfe39b934695f317bc57c4723838620449d294e90e464c925bad5291b0d2dce56f8081191d2da69a98caa96a3062c2f84b49905a35aa5a0c0df15812cfe3c08d7e96771e045ac48a18316319407188a082ef05dc345427d84fa036259ad037025243a234fc0fd0d3e4fca282c5ef0a0a3af431f4b318d261a5c4654b2b8316236211ec23d25b529ce9b68a729653020c0428b248917192434d811701f2122c43c4b278b7632b2591c4791c1516c62b385b087cf18f41f34a7b8d2629ea590c43717ad13be32784ee954f013ca9140a5954e029227fc4d709fd2c7e2ad8b2a8a4b1b342924b19a90e515231bc63723412c363818fc4931f121c4c74b038b7e2cea4f8c69913e12bee34d864906da0d94064930e95f3493c9874af79402269a3fcc7f909d9050e04185bf02850a8e26d84dd11a907360e682a308752bc60798168959f20b4958473d901a194c9388dfa8ba71fdc2e944ef834613ba2e9d2ff0ba5112e39e844b0421168e49d85a2833f19343fb819e8ba71fdc65f81a5140e4bdc82482108a87150c2e94abf848e316a55dc5ef114a4b5a2d7c5af03952aa696a878e91b31a4c46c45a18b8a1682553c0a727012a96350939c945728ac2114a8f83fe080c61645f181be17c219bc337211117c62f8821e951b48b48ce82b523812a162bb80fc91ff23fc4754a8187060ba2536c0c5072d148e2e38643010a1cfc27093ff263e148a515d30d084120162e68804943f0e947b5488d9f9e223250ec69d06d616642cb85d7256527be0c889ee892f208c24b882691b3236466b483d907a15a250ac64327111e2e3c5944c941f18a431e94ec941743ec8a985ff22b928262e5878c940752d406c49718b7625c225ac365096a0da24fec01b037a4f024f1c3651fc20da2429c36510a527563e291fa9397149c23849498f56072c4a443d187a24e424dec949136b41849c849ad874a036211ec677047926a632b881e9313176c573496f8f8222da4aec7a1117a3952233c7ab08ce2476342939092231a649b24901810616fc0a04115822a01ca1b3c36726a9229e21b8d8c9137226c04388a7125910de4d484a3086d23d613c8a1527d60d92050c1a1014110de257891d12de244421b84b111ea232c56c84831d0222a46cb84a9131110de48088f51752232c3c083af105a120c12786550d2e528c2da84b1189e36bc6da85470952350c4ae8931132e15bc42780e30fca036498d92ff1c26201c9c78d1f193e10f421b495d9196151c3c0882d0d2e24144fe8e9325621eec68f895d1ec5240648089a989622fc24b8c0df0d2e151ca1b8cb292af174435c4901894612bc480891189623592480c96f1222255c4808ad9105a120c47a88cb0d2e3a0445488b31b2e268c4b88781109e1f9472a898892e320b42418697196e1f9482c4901922224042588b769203094494685d50ca620b424188f511961a5c25489011b5e25c445b878113322aec427490184a24f744d48da10f0226b44808e1301b126a6128928d0b6a541433a869727221e644fe89970f021a5c4c9ca5f109d2626627937b1a8525ee4068975a4e2258a4b8cd3d26f6311a4b7c1ff040630a249fc489219d244649f891092cf3ba42f2491197da35845b988f5119624446a08967189a12cc6d94967905a120c10186970dea40e49bd898505ea346c45b81831052241c4cc8e8117422bc422c8ad901aa03641dd83b5092652fa4aece130f2523d647a8c03123923d647a891d198e255e2588db4928708444058802927f129c6d94929821213f42df93b891eb24741288ad9049212c492e869d1b6a18ac9a485b5189e2ddc6d08daf11ea191c04181090f6a14862e484fd2a1224fc4a18915112214843e68140923b12c46d94911895a36ca481c1bb06b9240668f8d431b42191c55b48ffa60e050a47acb771b4236bc59d8c4e91d7080c99048e78fca4c6a472c7090e26209246ac5b3039503d607a93fc91a71e241848368919f16041b648cb9af612c46d548c7905a3fb2461c189053d230646088c3233e0ce484e48c3866a0cdc86648c1a1b246a41999232917f0ad4813489d86da0d8c4528f509137191c043895a913315643454895802a007432d86570161224e4af88818b0233d225ac04d28f9115625a845515fd21f667c8483176921ee83c9127064a443a430cc77087e2c72189c9b510c20c6c189486190c2467243bc24b272521ae0a984d290cf474485d832123f9219618b832d23bd218e16d872d27c121864da831522fd0c4e8ee831323f5216689b913f0626452242bc4db09ba16b40e5485381b22146731885110a60c54197917890a7460c191917090a3398c9eb83351d9d1dde3bb80d8909b032497147ed8d1e214a3f0c015004e06ac77247c18d4240aa3cfd1d70f3e434c18b91e48f3f0cb418a90b28f231e7c3c891128f3f3d9c3c8c79107ee0f948f84791a22a0f8488847779dfa1ddc3c883171e7d)) (q (ReplayFast.packedGroup 6 0x40c2380c3710e0205643ee83b519991f76380815502b21f741a88d6319151f763ee87018e020e9c6c9837f098e115e12c84569b7f09646b147018e0228c46dcc37f1b711c0606c8701077136f6384898a8a27169c6ab80b70a6a144a6dccd651b5536d68498f8c9b5f18e439584969b5748cc3d8923491ab1d2c6d586e509ba252446a4dab8e8a1d2c1bf89b49b430af48284d658f6a1efc91b496d92da48725f6cbed209d358e89d9013056644da35ec37d0d79355e6ab95372371355e6ab82b3299e46426abd01f0562411266dd1c723460acc82a4bf197e248c43d8922e97e31ee43e292368e03133c4ee45a78b4e1c0490f82b1233d2fb68ce82b323810c7e8d1831f23c52f968278ff5025a3ff24b0c0bf17e115de2bb8961025a43c415a90e492c3426415a90cc8d5b1ab491947dd82b233323d2d01f20a60c7c81843e587c646241f2910487c70f8c1fd911a8e031c042d3417782ee48ba3b7c44316c11c0615f82b523211ab68cf831f23bd14662f785188b4f470c8b582cb23710dae1b585a68aef428c09690e6854b133c9d64177a3ba0c7c8ce40598e0247fc6ad82a500b21a7435686530d6a3974573925d144a34743808f551eae261c61487270e1205dc406838b20c21ddc927817b8aee1a2c0bd8237097a084a0bbc7011a3a30a438482a500b249744c58bed206e1c9c34e86ad0ca639744c48ae71eaa47fc7ab87ad106a1b7c3b8876f0eda472c3bb804d154e493c07b91f9062209e401a81771006355a0bbc6f90d3a156c2fb889309d251c448b92db02ee4abc22889608d5b0a9402c925d0e0247fc6148d5b0e4e2f9202cc70123fe356c38091ff054a34744c38c290fba0a4c02c914902b62752149cc2901d30e2c3bb40598e4e013407c802500b21eac149874f1caa1e8c66d4059809a03e406280ff23961d74065802529c21c9c07483111eaa3d5c02c883513aa1ab48a442938bc62b848fd4059a1d2472c32987090e4e497c5f6898b206e0ab416d805923ea46cc4b488dd0f4a23443759063052634f4411842d259a47c23eec7010fba47fa5f2d2571aad1f763c08be4854b1c048ff8d5b18521c9c5f982a5101a1c048ff84b10f561e8c0e587c523f61f7468d838b098e1ddc6b18cdb26351f763d584b1101a1d3c2ef85e70716131c68d87771ac603cc0ad931b1ca24e4a152c70123fe356c1528c290e0247fc5ce87c523f6346c60a903723ea0af46b242a598521c9c5f9874f0e962fcc3808f5523fe3d5c4c38c291b26277c3e291fb09a60e2c25782a50eee01340ad82550bce17a432d87a50b5216143759063104618fc3ee86369af747f48fa82bf1acb0e448d94d6384ae45226b0c56717e1357e15990369ab71efc8fe4b35966a42d26abc845240533a68fe82bf23e9332616c867a98f704c48744a9387de44520f7cb0701062f820f5c1ef03d618fa4c3c26504d20a92380cc29130e0e2c3bb87c70e0233aa4c3ca930962339463d8c2915261eac0e587a30f52261ca6e8d1d04ca1c244c5838b0cae332498a4c7b99ca30a4549838b054a0b941ca84b10f8e414c879812f15212a4e6728ce9173a2a4c5ee8c290e4e3474384898b24ba355c3bb804d01f212a400c84d3000a093ca088c7a9aaf1dc41c692610f592a4e54983a1173933a6614838b072a33a41524d418f8e488269ec7ef09f134c662d8802930f30a468e8d31130e3392698cbdb1a6234f41288bf29a7b134c5ed4d319a3a2f6c61484b1072a33a654b87c719ca43cc1728ce882ef17bc327860d249e05da68fc4b117b534766148d1b87160a92163c2c7055e0aec8cf42c7a2d60b1c8e14d058e4e1cbc41342878b3e0a1c14587f50421340602382651a02084445e8f009a03011c132947d17da14dc679c8bd262933ae3e387d1245d261e384898699d304bc8294ce58f8e1f3491949f593ea084266ecac1158e180c5414cdb84ca22f47f04ccda75a0362664c8bd13c532e687290eb07de4382623cc47209e04cc7fe4c7198e2438a31ac0470c6926964d2843a996b20143138e5c9967013402a8598811b00bc04646298c4e18a439c9332847b090c11e4caf800e3882656cbd317a22f540498b20994f3fd482985672099327e64f8ff502563ff23bbc3690eed03ae09a80ea993f04bc09a906a993b04d482a49f384224e44406882f13e5326e05980b70cb6535a64ac653104d0b4e16982b9238531ee63d902919230adc8224c7b857231e616791b898ef3ef47d485ff1cf531c6097901298df31bc82882cf243d31be16982d12089319e1959232989f0adc8c842c5858a407c169919e858b0b1c1629050989b33ac16282af2051235626d88d4988f04ec09790ee985330a48ff8c2b8f624802614c7c70f7648da380c15b22b1144e298859480831c0402082b300b6144c912944e97df01945f74c158a6a2fb2606c52b25712c4629a8b10867f010c0ab833e97fb1c3c1a98e0297e300eca6c84e481d700ec19885670b624a7c0754bef829a02ca5f6c72705ca4cea588c1630bd1221656d83a11915220e3af888511062344950944f05fe0ab4584c3110771255e3288956847b06fc11e46c38d862c440428b088d8702043614be397ce13845f04bd7952204245ea4975901a52244ba4bc5a9be32125e1c781186524f62a3893c81d31e0c0744613a0da422c2ff908e8833) (q (ReplayFast.packedGroup 6 0x1ca63f8931a8e030d7c062936685a700cc02f870f0bca364c9c8867505321aa43448aa90ece19b4169824519161a9e13c822e85a7364c417826505a61d1455942d38b0a322a122c24505a646ca336c5e500be00cc6c9863f86a61c3c3548299272219d43448aa88c6732bc7aa4629a4021ed48fe46078f761f3491a42d3848a0b4a2f2c5371b6d16b664e90d08b57058426942d385a640a22d3d079219217fc8694585989e31e2294cc2b17dd0fc62d683f10a0e4cca177d21f1b42470a0a2c2c301e6161202fc52905de0b0c02f8397028a0ba22c2c85901b114de2588d908a530bbc161805f00660e5c06282e9264e161c203c4070f721f449004407a3f61eec91842ef80be0eb41be84070546017c1d580330a52292446a82ee8a53017c28ac3ab1b25101e203805e89d31da44b3440787563642177c80d05de043c41388950c510c762c38974821f1c2ca54405f80be043c3364181a33e433418e91de821f060408787bb08d906060c08d5702be17920c0c5a70066355c203810f0bca06043dc896c85f306b46ec41818e0614a40c0853505f213a45fc872903d5101e7858edf05623e3219fc407226d017e645805f05860e5c06280331dc2103c163870300860d2419f8857028a393479785371492364c860802b037a410c4da846488db1f748d942c7858e46cca0591fc881f1c0462691b280bf0df4645805f21ce439415890ec83031c0c294846c80bf169c02f810fa38e468c158922280bf00cc0c0812707721c0c3dc805f0a5211b44b6405f80660d64207805f056604a484c405f80660d64207805f024e40c406088830a2a1674087822b1b7d14566c281091b26131c61c446d962214d42ba87c4881f103c851418195b6060466d91a323c6055423690d083032b6c1d480d90f7214540c08d628a2b2fb40aa8dfe89d314d4466444f84f227ca01ac86b052500ce019839100690c7ea138254858b31bc8fe91f505aa40da149c2c522fa40dc16691fc806b00d4614425f988e232481b413182622f92100c7b120a90766a12882682c7003ca89403586ee00ce0198c91006600d41494059993e2cd201ac03302c600d418f80331a3900d60ec803302c62fc42698059130e0ab417482f10e121d143a7877f0ab630a44ea8aa702b616142f385a90d4e16ac257825503a2181c188879704be47fc81b91f5239643a48fc863f00b61d7431989690182135401a86f90a2a23f448b88dd001a13a42278201265d181e4ff8cd1004a031c303931b1ca222f4a57926c8eff07640b18bf100660ba402682f109a60ab407f8b2d13aa056c3bf4bf183b22a4e2588db68eff03e407e85e9018a0c4428684af04aa07443bf87978f8e478482990f3025e18cc3cb477fa06e18fe02d91cb23f243a401a86332a2d16a6064834513fd0c7e1728ca683b30764019829283b300cc0b181d91852329c1728d1a83b3364401981d913aa056c18f80f319990c7e0b18033194e1d3c61489d50bbe1eac6c941d99b2200cc0b18c29194e27543a785e70d4e16a42d582e9009a2b6c3bf825b04b2196c0df81f7063e4c6c31f841f03b1232663d91fa8f4b47c4549917c8eff31c48a443fba5ee18f4a13431f901a364a152c2a5208900ce0198db8854b10b4820403382c626b40b183ad006504de267915880670a940198d4122b100ce0b18033135904c609890cb025243ba098c137026241aa019c16305c600cc1b587b106ea3302019c16305c61ec4019837307020c7a019c16305c60b9c3d887a50efe1e1418882ad1ab609a41ba80c917e20a8c8d1922302ba2a9c542803326c648ac89481d707f6501c46492c909ca4a64286923b0bce1c142d9872b274e4e2c4da8b789ab7058c17187b106fe0c7a3d2c7a506ea41526a0c259098e364a675c12f285d33a6033926693ab33ac4ea4ce5808e3c02653cce51ab647fa0b1c1630cdd2fbe8e182d12371058e0b18bef192346cc3e391c497df058c5f78ce918570aec15b921e97df2fbc15b8d4097df058c6488bef23fe275460a8c2a93ab27548ff47dd8fba45f2648c163192231e2122c24505760ae48284c79a36631e48144c9182c6313e62782b91921313e81b82bd23e92fbe0b187dd189e45f23eec2b1055e47d2380cc4d1abe45f2142c05b011909c613882fe82c7058c258828482c736dc65082850e021f740b183a70c9514260238c150a6a179c0598bef0a11192e70183570a271c4c10841638c961c041428ca11b921f740b18db706d6169c28985350cb6179c2a78daf06ea0dcc2d947dd994e37443d88dd306ea1f7419283a701b1376650584369b9336dc650864b050a37246ec8b1104221c4c1d38e029bb30a14665c4cf1995374e8e39223057a4152665cccb194137468e29053057a48826e4cd571622169a665d13b29a2453a653d0a3218a0af47fa47c58b66179a325c285099e1f122f2d13722760ac48a7445786e24212142cdc9050a374c2f28d911b261c0432586bc850b36446c98dc904ca0ee435e882f045e0a14263894908ad1af61bf93908c9719d466545e59b2636444068c8b1b921c046e885e502c6192c6be8ca71c660af43c091c48c9730347cf92b90c96209a2f2c5e90bca1eac28186bd10a9374e1d492949ba30dfc5f84dcd88aa2cf23e2d1550f8a45626b1c1651ac53726380837106d51f768d791d9057a) (ReplayFast.packedGroup 6 0x1c425184b109a6092c02f812702361b5c36f875b0aaa0aac007801b00ae01a4037828b051a0f740b483110006177c6db8ca10cae0b14295812d103a16741a18263026243a48e5920123f2480c05e82ff021a135437e87d511ba1e744b541318f7641541679222825b1414293940d0c65046e019802f07060bac1614049875a0122077d01f200e0fbc820404980be0a8c024802f0066099c150853701cf043c4da40499b26012402f80b589a6056c203405f872200ba024c02f00920e0c1614049805e012416d844e80930b6c664402f816a0124019811b005e29246c88c8b01ce2b6c02f80ef07720d641a987ab0f521af41c08577039620bc546878b12e9017e024837f0066039c017811b1916017c2f0888508d9017e0248033005e315c08d80e715b60e5402f853500b1039e073812d01df02d408d8d91101a00bc645803300921d94163824503b2007c3d48d0081cf00cc0248a7107520124019802f18ae1d94a7585d90236016c05a8d910e4e1d943d583950716072c0b48d01058500be08d803300921d946c8802f01ce0d6419f40e7806602d408d8d91005e039c18e8049072a046c56d80b5098e096423040e7805e046c6c8803300921d9407380f3067d039e2928d9080b71d94a7580f314e100be017837d005e046c6c880330092016c1d68adb02620b9c10883a502d9016e02480b502363644017803314920eb43d583a511aa179c0b680ee805f0d040198049005e016c538813880b700cc024802f0236017c0738139016a3644524874f032e1c9c586880d0d521eac02d838b098e130c1618a1f04f634f456c825919ba196c0f889fd0361039e01780b5023605a40b580a7098e095a02dc2e507160b0a017c02f00b602d408d8d9100921eac0bf405b816a046c6c880490e9e1eac2f3402f80b6058401782ee80b70bc4017c127016a046c6c8880d14920ab4354803300921d94381872729d629c40cb874f0ab6160c2e785750afe0c440e5885f20c2131c25e838b143e130c34582c3139234cc13d81671a7a095c0e8865b13fa190410981b1065202ec02d91af21ce40a48df910b236e15e401784d502de5474436405b854a00bc02d886f01cd11868aa84612291103e6cc8436869b1bfc109431f9dca22f2175c70f0f1905fe36485e6823712c405a40ef901a26a205acd93023603bc20780b509a60bc40b08138823703bc20780b5009200cc6c984d30236054c28a411b81de103c05a803300920e2c3b287270f5a046c38182c305ca05a42e7878c81df103c6db80b5006601243b28d93021e134c1ca84af071603bc161817f05e208443c7878d15e6287c02f89f50b0615fc3d685cb0b0a3b1c405831e82ff0b9402c8af281df00cc6db80b5021e103c024876501de0bac1af878e81df00cc02480b5081e1454077858723e503be01980490eca1c9c3d680b51b6e103c6c9851505ca1d3ca29804309a6128c1c584af072a0ab4292857d19ce189c31c862d00d6208c05881ed14e20c440778f4724f6084c0bf834d0fa2441c5994525821e1e3228ac67b05d20d7c538440f8a2a02d21a6d1b321d245f48e587a50d7502d605a8341872a0122177d1570f9a452209cc1390fa21f2c8fe4139a3f61f3491640b5994204e409680b5009104e601980490eca1c0c3938c5714121eb2096c37f0091017e02f8139025902d62948d7a80cb136c26e85ae80bf1534835404980ca12c402f80330dee017c1c48065068200cc02f876b04d20a8c0248d91272220bca5b404985460d0403282990d5200cc02f876b04d2322c6c882c729d6103c40693910e064174a3686750d0a41841a6872b0b6616ac177872b02d6164c0f580490a4a019c05a45ab993601242f38592825b43a409691fa86830dc402f40658066017c37b834100ca0bac0328341058e32822a6d0b50266432a230c13321c50d0602f803306821dac6db833f821e1e3a169c0191985019602f80330dee00cc381805f0ed609a41698d9300ca1d8c230838909a60a8c19f8db70e9e1d1442f854d02c2101a2a6c05f07120a8c019876b04d236dc83184d3080e15d42f385b30c4e208c45e87df0b0a2bcc2ce854d1a41167685a87bb21a116160f6936c8a9b1e440958cb888c30b4c6c9806508c216ac032840688c300cc02f82d300ca0cfc20385350aea179c5fc872b071216ca19fc0330e063d4402f4139827204ac8774329a146431421690c285df058419f42d380ca0ba4032840f1941052e76f8f5506523882032c0330e06118402fc05f00660bbc5fe844f00be00cc1778bfd008e0b4c17284d3072e01940a580b30a6a101a227c6070c510bbe2f282ef0066017c38782990d524e4433a8689155218fc35385850cdd0bbe22782ef048a0bc465042ef85a60eac2278ca11ba61ed4177444f85a619b4269844f072e0544203444f8eba0ab4336805f00661534188835f15e6113c3dd85ac8a9b19b42f2875d0e9e0ab406c84070bce1674579839f2366472c90090370e42389446b89130a991d763368585194119b6169805f05c6332a227d1b32396480481b8df721690b4e2f2803300be1c3c132866d05a6011c1cb8d9306921aa414c880d2722258c33a86850d122aa41af844f05ca27243ae814d10ae164ca36941b0c1e02d2227c80d089e076602381d88ebb4e44023826505ca02cc28488572a75)))) (q (q (ReplayFast.packedGroup 6 0x2a3c6ba8c3b09fa04240cd84c31a6a06ec9e6879b1aa630ec69a937b1176223c45b8907105235d45288a4f105a1bd43dd851f174252e4133803701ae0efc53741df897a018e005869d1806524456f800b0caa39746018d8924ba002c601869d0caa1ac42da81dd03c236540ef8479033604240ff84990c1e08b40378233046222a448388b9117625046bb84fd2a124d446aa879b0cce135c2a5851f174252e452a8d371b1e116c01b816f0376190c17f835d11ba10c4006807700c508b608088110386104421d829d13ed078634e800b1806524456f800b0caa39746018d8903ba077c0ff869d0016195435885b51806497423c8109033601ec2488d9503c235dc34c8d0d1a6e263c0dd8d8f045a22dc45d882913322504111950926a2060c3d88667269649420f0c00b0caa39740e5869d24ba1a9499281011022070ca3784630e0a4ecc82184711c52150a0efc69d00164b6c6018c3c83bb002c32a8e5d03961a7435885b51806524492e81dd03be2f6c54889d717a22f545eb880d03c22f241038929105e20c411784c31962183c5df873b10be2c840dd8b930c86021460041e1897220cc5df81bb125219a49b541df8016300c5ee41dd8d3a002c96d8c031701066e08481ff01ba066c2dc400b80164f6c4c482510ca62d8400589890ca6176c67a88a71312194c9ed824704a211e41758bda83b319ac427410d971a2c0a005c69d021a194c35a84cd0015050e4f893070b7104f60ff8109180a490c2dc400b8d3a043432986b504a6131c5b1800b09321a7408686530d6a094c35885b51cba49745ee84b71b122b7c6bb8d371a1a076427e8647010606e40ef8ab70312078444f86690f6a1f5a005cb630d3a043432986b504a62f7456f86990ca6397492e8479001604f46c48d771a6e0a946c786a109fa191c04181b903ba24342bd889f0cca546209ed1731b1d002e23c812d1aee34dc04181b902d60aa46aa80dd001504b640884b710461f9442d82031aa9043634e82ef021a173426686b6821b0bbc34e925d027a04345b78b65150e2dec2598b1303fe16fc23c8699025a08bc5a184ad1252263c5a58813086e06ec1e38c0503061cda096c493167227c430e88a8821b04f41778479028612cc0868a9d05e6103a086c2ef05e60bbc0a184b3027a497421b810d0316497423c848d151e2cdc45688a3025a367462481b7195504b623c848d151e2cdc4548d9709261a4c92e8f11187e04b46168c110b7e098a179c4cd18b5050e0a18db0853f07fc0db828c828704f4177925d02862bd462d8249053e12342498a8f18a633c44f887351e210a7e6298d23118636920a1caf5027a0bbc21b818b24ba050c3ff81ad021a092487f818d8fd6348a086c18b08f204320a1c437031611e424980d901ba087c457888f1b4a0e7c0a1410d821a09cc4a788b3166e087c0ff8a8f01ba123c608413d960a0bbc92e847917be2a545f48647010616fc27e8bf709662e240db8109053e4d5c0c189150a3a137c4af8437031a17f42ff8bb9091a124c30e8bcd175e22244cb882d120204f4198884e84c70e7c13142ef9b2a0bbc3d58cb485df4974177825318b6229c5b08bdb03162b746ba8d87053e30ea177c4c71b290bae6cc8c3a80bf1a4402f42e78baa48f205acb6d0d2a3ca45bb8569123e02d216ecea328b22692033c64924f2019a035d279092a019e058806700d649d2163c0df1a950b16502937a855319140c58c5f043d0a960c1818b1976363a150c64503160772149c52d23190a363228b370316317a133c5c11155098e06e88fe848b171c1f641d99a1a10fc69b417fa43636220b6c4411a6905ae322818b18be147a0b3c6cf21f105165b18131187904e670f82f305d214ac3968ae2826306dc0ff869303163184632412d987e020c54e411b831644d4632410d95863064687829f1a2d02f669c8d430dde34fa05ac7eb04e61fb45b34071929a1fb2037c5c10c39016e121805a80bf1a54465405b8caa4e02024cb29192500d61a39294806718f497b402f805e0e3c01a8033005e0e442274033806600d61bb802e806700cc024802f0e5a11943818267006a0e4415189b51b2500d60198049005e1cb42328703006a099c254834b054e007c02d89b500be097c579405f805e099c01987030e5a012423284a90696007c02d89b5054e00d457980590b0e13a43c6405b8696007c39684650e061d5432b82670eca065ca2990632431012602d8d91005e0b7c16e8033006a1d3c56d804900b1016e0178383096200bc16e82db058636dc01782df05ba00d4019874f15e6012612f85870bd100d60378035005e0dec0ae815922aa1ee48ad4035809201bc01a805f054614dc017805f00661784258939119160e0c02d829300d2010c0a99425028a25ea02dc2670e5a1c0ca368754806b00cc024806f0bc200bc02d8d931b6e32843c985870b1a00d439687030eaa12a44fc807109f5016e019804900de178401780f31b2632847a684a9055601a4149805b016901be0178377006600bc02f806f017a0e0c16182a30092099c6c88c8b01ce2034154872d03b20b1205ecd9300df017c1518049005e099c0198383095212c4161870f00de02f46db8ca1021a01a415381d90f12418a086c169058a176494d40bd85860a2c007834b089d01be019802f07060b0c38780490952) (ReplayFast.packedGroup 6 0x12345e78207105a07bc946800b17ce1a5432989e104e2255c54b805f160d077e58386031cf2077c5e340638d2e038c03142a983fe2caa152d15103b90a7e62d803900b6002c24981bf181509ce09c805b0072194c00584790106062c14f82a5184e123c24688e9182e087c9328272854b0a7c101816b10b606e43f29281184109c6a7b841d0422208c29a938283df133402d41e183fe2dfa0a2c79301c2435209cc4af00b504464a586690ad5035e61a897d1861018e3c28c5480b72f7401c800b08f21a646c0805b0932343425d8c3d01ae35dc088806315be2ea4a4894a31b121a6c2da87810a8e363c0c88a1280c707fc06f85c5044a263c45788b31b1e24dc4d1878100c615b2088c4bb187a3434a3a8b6281af30f46c08111187a2d8c1b3869b0726363a02dcbdd0016360434c80390ca611e41388d8f0bda016c61e86a301ae04446bb864309c204e456f81e11752528c69b8d890b6a1e040dd854709fa07bc62e88b4827330f40ff847902723a0469b88a9037653e2088c78102222b7c096c5dd294504460ff80df0b8e25c47408d89115e3b6c930888f191e040c1d0813e81af30f40ff865316c605141528ab111b21f946bb8823042220443a78d370882323a02dc03904e2363c52b8a590ca6002c09694c5047a090c02d85f901ae04440528f3a84e31fdc13882c6825b2f745b1800b1b0204b434394931b121d646bb412d97ba00e45b182a500163604329847915be037c09685f1043e08c469b8d77115a1f940dc890f055229ec03a937d16e50bae5cb8ad8858f1fdc329800b0d36112a138ccf504c7387c29582108463298c4a788b3031611e442d821f04062e5403d8491058e2b32116cdc5000e37720f7c54709fa16dc4a889310ad10786a488671049a4f7432986a5264a04040e18e8b29e9077e58381ef010232f45ce41398202070c09c841d29e5035ea62805b01ae17e20dfd3af0b3608420cac20712dd04e6408882710461cec3f294c881af107429a82108073035c6ca8bf70072186c21b800b1662278423c8139037e2deca5185b5031a36943f6890f133a077406c848f032907760718b8e837f04e406b800b17ee365401c861b086e09444f084930f2606fc27080d901c61e1c5bd94a30b6a301c2b690d5126a055c487861f03e106fe4f08da48273035c6ca8bf70072186c21b800b166211e409c818d14c62ac44878c53133a12940cacb4920b104e606b800b17ee365401c861b166210dc4f0847909260364071818b1b4a138409c8cd70cd2252c49b87870ae100e601c8af4831f17dc0c58dcc830f038c0a0c5b7154a24c4931413989c2062c53d92650451036e7b0813880ef151c53540399b2a0bcc01c40639da6426c427405f93562faa01ccd95001611e402f8bf7086e17b4031824f01ae036c3ff8077091e2d240a0803906c24e6c0c38a8f031a459c8b08e811d8a15745d24187849e1954005823d037e44740fc4039828236545fb80db01ae037c031824f086e002c3ff8039108a423a0a0cbf708f2035c6ca8063049e255c2578c532a5236c203bcbf701ae3654031824f001601da06dc00b17ee365424980d700c6093c03b40d7801636b2031cd9517ee10dc0058063035a1ffc06b80db02822dec0c590ff27be21141b090fc828301dc06b40db899a365206bc7ff035a10dc5b58d131b52062c322952d21fe092462140639b2a2fdc00584931b5a018c03bc1272029018e0058d9517ee12346d6843700c62dec6b58f051b49018e6ca8bf7086e11e4005848d1b5a2d2402f8249151e3a042f688a9154a365c5bd8c531b624d1c081926080731ffc847908d0fd644649de8d0e806f07b4969400b8d3a002ca4881df180600dc56692db153607740318add09862b1c9bd88b7105207fc351855b08f2126424d860f06221a64416851f17422b6472a86f5031e02fc2f687e50ec209c201bc69d0016077460186551cba077c01b8d4d25b630d401c8d2f26f622dc4cc926910521a8c101925d1ade361c03184790932183c34c882d1742360c72a80d50bda190c3f289530c02408442740398986018a01bc1df00c6077400586551cba1a7435885b525d2300c92e86a508f200dc406803903fe066c30e807b132e035c4948681105608bc6588e550822106c0a0818703fe2034494822f07be20c441786810c3a22a40e5865503a21a9403b801d0dba142c24b81eb074a2c6203bc40d0e7620ac340819b021207fc3529061208608cc11881b5120e22eca63845908b611744a0879b26a2197426b854b044a088c17f80db02de237444b800d032a01dc3218c00830f39543f281ff1a4a06ec34c851a8283070c4e5843a81af00e40ee81df24ba002c6018d4908f21a7432a86b10b6a018c01b861d098634ac0dd8a33146e265c454819b021207fc24c860f0d3220b428f8ba11ae2395437a818f030e035c3f2884f0f623f4c9e688dd0a02003201cc1dd0d3a002c96d8c030caa397435885b500c6077c01b925d1862130c60f8c25040627a44f389eb0d42072c2ad86a508f2126424d8699105a32c430783110e7630dc2068e550bda190c3f287f111b625240c78299136a1c643a2904317f606d404283a1262e4c749b084e312462494496880912aa20a444885491742050401c86ca806f077c03181dd0d3a002c32a86b10b6a4b6c601925d08f2)) (q (ReplayFast.packedGroup 6 0x27144068653207e1d243a18671136a12f45a7882d02722d6c9a187a70fe24bfa09cc7c1116e130c92940d794be2ac205ecd9916c1018e05a8039017a035c2c48063186d035e61d8abf114d02f605a80bd00b600e400585f7028a194c406897b027213c40318b0f067a30c45e1818b0b860b9c06b41398072016c05a8145196217b405e869908f2524c3a4874f0e8627b44f48b0f136a2fec0c58139184a080c416851f0366216c45483bb0fca2a943f187a7186904e602d803908f212e42488c1f00f606e422088a0817b002c0318c32816b016c01c800b08f202f411581ff04a6316c05a88cb16ba2b640db954b1d0102d61158253028202d493986752722366454195290f562d6a05ac22b04a62b7405a8957027105066cc8b58817b02f401c8141028b131c61d41418b12131c61b413996c22d446ba40bd80c630ec587803900b6002c52f8230816b2dd456e407785d630da038cbd113362c8202dc039096200e402d805f897a126202dc0390962016c0388c5b00be4f7401c8077251a1754939867527221e645e88b2113362f5203bcd1f0071017e01c84b1027201c462d805f00b600e44ec8b2113ae2a445e485ed0d1e171c103882d17b649cc6588675102a4e443cc895d0d462f5c5ea85471fca1692038c07104a2093405a81390072162402f805b081a39543f889d913ae01dc2ea87a7123a0fc205ac07104a22f6a038c4cd017a017c115805b0072002c23c82530caa2f6c4068cb10b124c6c3f287f100e24e443d580b480e31a544158781109e26845e88071164102d620685e30d6219d440a80b4827312f401c40bd899a017c115803904a62f6c4068cb126361fc43a4874308be02d60e589d7137901de5ea8aff17922c8405c882d0329017e03b8c5b00b600e402f880d24e64a3433a88550f3202d49ee85d500c62e1c5c1899b170902d6005805f0ca600e403b928d19622034939867510aa25ec3cc88150d1a016c03189d313a22a2c05a85e30f4233ca05ac781251a16d439d89570a6a1d3c5c28b7d0a8e0e8431d897f130224ec49981c90ade04a480b407780c613345c04063898e00e202fcb89007212cc5ed405b80162f4c2588039801611e401c805b0272017c0f7928d18b616d421b8b3100c601dc05a80bd03fe05042ea81451a3206443f5878119ae284c487866719a9051627085ed0a8e0514a7187e50fda25144a58aa5126e20f20a2c9ef12f9050623c805f001600e402d813903de018c03b80b518b610dc05e82a9251a16d43298141158a2a240c887eb0e46335c0ee8acb128a0364482848f159e2b420a0c1ff01be3a044578781126e1c7a05ec479001600e402d813900be07bc0318077016a316c21b8b31251a16d460d81910fd6335c0ee890f182626742478a99185d02d662d84370c863114a968d1480ef018c02d803903de316c21b85ed0016017c598928d0b6a04e423c848d092601dc2ea80b509c202f40ff82a901b2077407187e51076538c0a08b70817b30bc6098c4b105a080c0c340b5807207bc94680770baa016c249848d18b610dc03186430bda002c02f8b310b6a04e423c8c451aba337c6d3882d0f0636645b68e471a7606ec05a87e5083a213c9c981f11342326403a892b12b502d698d8211100e4e0c39d807526c101de02d84930072018c0f78c5b086e4a342da805f027211e403b80b5055202f455e82a5151102f602f81ef00b6316c21b806300ee138428680df053d02d654f8c1316a207748a88b1480ef016c249848d00c6002c02f81ef18b62cc401c84370272311457582731aba337c5b688eb1c8e22a49bc8d3a80c7016c01c81ef18b610dc94685b500be04e4329800b08f201dc0a289e10baa31046cd8d111b3e07fc3c081910fd6151c55880b500c61c8c66c80bd091e40e46ac414580ee002c02f81ef18b62cc402d8039086e4a342da81390ca611e40a281bf03fe07645728ac512ae06443f58aed1562151c54480630e462af4565848f20722b420ecc1ff0b6a037ca948225115e22cc49b89a304e2255c0ec8d1084e334640ecc7810fd62ab20dfc5b5153e310460d80df12ae06443f58c4b0f02151c2b78939126e22cc4cf81d9044d05166228aeb1b3634540ff89572a5a4c4c6d38619165d01de02d803903de316c21b85ed0016017c598928d0b6a04e4246849301b201dc4f085d51b3631046ac8d9f01c61e1c0ff882d24b101de0f7805b09260364246803918b610dc2f6800b00be2cc494685b50272518c03b8145153e2b9456881ff0f0e255c416925915d905160f7805b0926036403b805f00162c7a03bc03903de4a342da805f0272002c23c8c4515d6366c4ab819b1b4d017e01c805b00162f9c34a81ef251a316c2da843700be2eec3f5807717c22f8c3f6894b126e051454b85d5268a2faa0a2c05b007207bc62d843700be2eec3f5800b17ce01dc5f087ed121e26744a5893717c64a342da869508f254345d8848f15322f3a03bc05b03de316c21b805f17761fac2f6800b17ce1a5409c8b8b08f2255c5f587810a8e01dc2478bcf105a3a4c331407780b604e45c589e1152e07bc4ab8beb0212002c5f385470d2a28845d8405f80b600e40f78c5b086e4a3409c8b8b00162f9c2468493179e017c5f081bf17c605142ea807717d505165f38bb10f0e2a5c07e814480bf00e402d81391716) (q (ReplayFast.packedGroup 6 0x12c41e08b0709462a5c5e38441179e2e2c1d689bf07d90fc62588bf487df18ac4bd43ed886e0f9e3fb857b0422203caa643e3901e195ca2243dd80722fd21e3c3a7077e19bc1e384a9077202541d384b11a8a2bcc690843d0742451a1a1c5c9068507c632d81f10422208c4e49382878f00e41dc43c189622fda1dfc03909a50ee61d384d2876707fc1b18cfe875b2e2c5dd9039178d0e762418d66872721248344377805e0d9e243848319f505e60bc855686c71a64243835486c310dc0d693b686bb15fc46743598c8a18121a6d30f11390d1ea708aba85d702540174003a2e6000c2f7864d145e1fdc275821104de4bfc821899105d50d0e1d08baa82c309ac132816083e31f4c67281f0868302144ad41dd834a0772118c1a50fee281c65f92b9046108a6135826504510cfe67b92f31a510cf62418d528653120c6a7431d8906352217fc4831a490bde2418b4e85e70374244821e806f193c01b40c7818e0d32143c04d050d0bbe3a289f485d702547c242e7812a3a1a13bc82104ed0b1e0a4870085530fd41f142a5812a2e6214fc03917350a3604a8f8e8507025450f4273812a1f8207ac09501e909c616c863484df202c69e4245812a1092118c095085108a604a8422840f025421041f5812a12720f7c095093d07ae04a849883bb025477241d9a8f61bb20e4c65f035106fe04a88f483672314362419b812a1aaa0cac0951bd5061e1d0852282c30254515400b801628720a0c5f513f904c64079318823b0c944ed411b812a2eb208cc0952021030e04a88f8817b15947cf40b58d360f1a054c12303960472051c095050610a40258362814317040cd4095816a00e404a8d69091a364a04ac0b50072364c05a80391b6e02d401c8bf50d32124c6778783023220b42288a7714ea29e423c85d30236196c6d98d45095e314403d8af3049602840a094e71b460ebc05180c3017a213c31e880b101e4e0c3f2938f07ba02541088ca1069602a41ce94ab23ee46d421684ca81870ebc0a0824b03761a8c2f6865b04061a644168479132e26844cc8d97120a3a4c458894d273252e422d80c307820bd417b813110ee07d475881c107ce509c1a5898b072d04c632185ed0d3211e40c1841d0c0a08a498d87e9100e13fc42e4119816a00e46c98039016a36dc01c80b516f22fd42498cef095e314434c878308f2046410884cd016a00e45fa849316f211e44c28d99030604c421b414184964c24973841d25fd04c632687f720be18443c990491e39046e0e18101083a133482341198fca1fdc6f1843681af1fd49e340b58962130c25e803917b21a646c8880d016a131c61c8d33148e292c5268a4908f2126c6a88311105a4dec37a88b71052241c4cc8ba1297202fc1e0931b0fca1fd406b884f136a1df43bd82ff0e324b7206dd117240a17fc90640bd905a1e0c05e40d7901a1ca44a440bd91ce213a05ac4b1007202d46c88b5f017a30e45ec803908f236648b98d8a817b131405ac0b50126131c01c8c391a662d7c645844108f22f6409885891b1502d626184b1007211e46c88b5f0b12362c05a82110fca02f461c8ab117b102f601c8d91016a08443f285891b1612fc01c8d5116be11e46f18bd8816b00e46c885891b162d7c23c80b5187236645ec40b58072364425f8d510e9e35cc2c48d8b1a662d7c5ec849b0406062c0dc803908f20a3446c80b500ea020c6be8d8515b604642e783b315e102d6101882d031617b432381b90236147c454890525b210bc22c40938072364203dcab913e101de2a38ca480b71cfc0494039807212c402d405f961e30dc61a87591861016e01c805b00bd018ea978d0680b7016c01c800b00c601dc1269491175204b4a518c5b0cea16d403d8cb127223954206898b083a4e4a03dc6991afe2cfc6c38d75114e151c27e84e10c86266c50988b50f32060c39f8855141e323203bc0630caa016c01c800b0d4a11e403d822b03fe035c4068cb10b12395420687f10836107405e80b501b62b6403b8a4514863a043d388a905324e444da8d970d0a3be498c40db9caa1f9420681ff0d32036c0a089b113662b4c3d387810fda4e44487882b19a9050606f85c702732abc74040db881a195440686a50bc64a3435886710cea4e4440a898b273e142c0f583910d7a0ba205ac40d1caa1cec40694c30e86117c0e580db136202d206dc1cb03fe54a42e38e81147e321c4578781136a0e844c19468817b39543f8840d101a07fc32a8699147a28ec56a88cb0bda02f46b6824501b61e9c9c89125136a1a141378d4b0a0e1d1469685b3190a2f142a28103010a466206dcd6d15aa178c6bc86b10cea24a205eca3d0179035e0ff8d7f15ba3a044548d97097a130c6a9937b1a6901ee031805b0072002c03d8cb11caa10343f2841d0bf230cc54d8bb31786171c06b858918624efc61b40d793d227b405ec743016b22f43d189b480f7051401c406380b61a6401c80b500c602f406b858916ba016c00580390b12232c3c081ff08f24aa445b882913324dcc03d84911a9e20b44c940d78072002c5b088a7036e33d462d869b083216d42ee85d502ca05846ba8d8701b6191c646889b098605b205ec05b00c607fc05a800b0d3200e423c85f7017a194c4068cb112f61cec06b8b59167604e42788b570b861384321923d0baa4b0c5ad41399386) (ReplayFast.packedGroup 6 0x1b4c3598a3d0f1a037c2e3878121ae43542e894da80670954019824f2a4d00ce019825880cb03641b580a7237500ce122824b0dc21b4c3c681cb048a01942e880390cb6005c01480250db6007c13980a706d6143c059803326d2209c108863d083e07da019c0170da60e941089427051e107c01940b3802e007c17080b284e7091401c87770396137426d8389071616ca032c24b00721b84369806510ae0e341c0878d0eed092e0e584d909ba53f2122c65b0396005c01280f701f2000c125824504ab1b9412194f08497005c012865b01f2072c3599526848b397412c42418b0e2b9a113c74b199d081e6358207172508368e482b320c9081e23d8c8083e31eec3e3924083d307a419a8333211907a68418339227106fe18a90730bfe42a20d9c32d064244342ff91cc834b46ec23788508337280438640a786ea0dcc151404980922aaa001c4b1034a025401c8d21034a00e425881b300062de40c4848f0d3207a40cd40038962069401c8db7014e000c21381c30496069424781be83d312ac05341bf962e083440881c313ee4a5c08040a7895e029a0d9c4b107ba0692053c4b1034a025401c8d21034a00e404a848f09622fd423c8db71a8a35a426683bd040620b422c8909121623dc47d88b1014e2de430b8c50814f1a6400183b5037e21dc05381832706089c0d980d508162a8413687ae837f190400183b50cde07c421e918723de0abc21941b38fca1fac12041a7a4d220a4110941f14f501fe0ff807f2551069600183b904a2069425184b107e9069600183b904a20fc20cdcb791ad24f3c628416b9b6e2fcc253829281873ee415483f707c2440205cd4ff283102d637c8d608147193c97093e71e02546a03cd3e7022e0db2035c6d90e8a203ca604003895209540b583b1094601ac13c8079014633d405c83470006069c0b583b11c1e092467a86490bde09e401c86a5068e49743fc835d016a387a05cc69b0c9209e401c83b105ce257c234801306ba3d7c13b8ca8816b09e41d88a231f5e07a47b040a38c9200e412781a480f305ac03584a304aa00e41d88e0f049e092413980790ca6035c1bb80b5281a503c05180b926be011492e81bf24921e343b5828281731fc4329827900721a941d88ca905d220741c1953f05060d943c59248816b194c1bb80d7076200e413c820705ce0f4c010801300521bac184828306ca1e2c07c407982d60ec412a803900d6383c124824f086e128c25880790306028c3f282df0d222c145e68359128a365c05c8b88814709e430480a3008a2a0203cc27905ce030c0cd802100263e8c13a406b84aa05ac1d8803909a60924251806b016a12c4127807917762b145a2869919fe120c0d98183130a306a0d9c26f04aa33d40b583b10072134c1278a4105de09241d1925112be1f940d9834d0072224c2b988d30dd506ce41684830d3200e492e874f0a5a0bc41c7805901aa2e8445488b31b2e268c05c83cd109d01e612a816b076200e42698249094601ac258824f0ca60cfc0d98245090e54bc6178079184506ce1d68bce816b128c035825502d60ec401c84d30492093c21b84b1016a06cc5a2840f18350cfe1eb945b25e902d63f581b3048a121ca978de30c063072035c25502d60ec401c84d30492093c25184b1067e0d8467a8cfd17722d1462984830d3226140c180b524ba01aa1b0c25502d60ec401c84d3049e12c41248bf718a654bc5bd434da5720d1a19fc25502d60ec4251803909a6093c21b8249069a0cfc5dc434d835a1ffc21b83610fd62f34582847d20e902d61a3869b0c9200e435280b524a2257c7868f372846303457c834c80d71a6c3248039016a49444af918b0fb615fc2c0806b069b0da41c182f0868f1a6c3248039068e00441a643778e8a515a1b3c943104d0d1e34d80390d4a2bec1a3889c867f2d0c2078c1885d7136c26c853885bf314c2078b7a825f04bc5774255867e12ac16f83f106c60cfc0b583b104aa12b4707869906ce34845bc947518a10b7e1f8836315260cfc0b584ad05d6196c408837702024c9426681c3274a231416f929686c7128419f42eb87da0baa19fc4af07e2128c258840685270e7401741df8d3206443f5953883672a5c5c58bbb160e06dc0ef41a5834a06ca0b5c4a902d5090627c843682d705ac2588c7f02d60f1c120824909622ffc5558ca30ca60cfc352829303720e9c251840f06c610dc97f82110bde04c4aa643638fca00e460793c52a5e10dc45b869b0fee09bc414890718d20bec463433f82d612c45ce429382d60f1c120824f09622c92120c66f02d712a41e383c10482128c25882930492093c1dd836301020cfc617816b18450cfe34c92a9081e22dc21b882907ce0cfc040816b07650d8e54f952f081e0d8a1ddcaf5010235ac0b58d46852709241278039074e091634c8b4d162a07fc0dd93c5116e20a4483899916aa120c41690390a3e2e84a5c845b168a060c06a83bb05ea1ddc952824482d7120c1018699007206e4220816b086e41149968cf5052602da207c947108e36621b1c43707ce2b12120c3c70782090412a84a504aa12cc5bc8af31ad20fb4101802f06c60254690424189620f1c1e08241094213341fa424189620f1c12083c10946101e6a28d69090600bc04a8d21207231421fac02f07db120c6b443c189520f1c1f88249049e))))) (q (q (q (ReplayFast.packedGroup 6 0x46ca06cc36d01b100961888024838f0c440e341fb862207ea07ec31101f910ce18893f680f301e406c419b8622066a0d2c3110349005e00b80d88007000c06c443186224dc2214c311173d109e18892f883cb0c440f241638622058a176c31105d910961888434818f0c44063442386222a12210c31128910a1e1888286883b0c449b1441b86221a7a20cc31115ed0a3614680d885070a0c06c400b801603621a3c34701b110461888aa8881f12d406c440b93c60362203c8d301b103d607a80d888070c444d343f586221bc21f8c31113fd0fb618886fe87d30c447b743e58622249a1f0c31126ed0f761888e0287af0c445004195862206521e9c31129990f3618893fa878f0c44a6943c1862233421dec31125c50eee188921487730c449a043b5902e03621d9c3111e1103c607880d886af0c441ab43b18622167a089c11301b10ebe18893a8875b0c4472c43a986224fc21d3c3111ca10e96188929487470c44945439d8f1203621afc35f01b10d4e1a980d884f709ec06c428f86220a3a1a7c34f01b10d6e1ad80d8868b0d1406c435186a2036219dc33b01b10c2618480d886170c2c06c4307860e0362144c31105110a2e188828a871b0ea406c430f86220c3a0f7c31103dd03b607680d8834733d462d8e1f24a2094c0d194fa86db1ddc1b583a51e010da619f88228247048c93043658372318c6554025824e009406c4361914a227406c40f381e60362012c4890049071e3ab925d038d0d7683d90711fde00f483f40db86ba036c196832f21aa437c2ff9080837f282c3098321228243dc2ff914483671e7c0d98e9b0b4e0c5c88785ff23b5036e06d833918b106ce0d981bf18b10d7674d85a70662449c91485ff24710d663b882a8802f005ca5342dd802e0b72073c01701cd0c7e00b831e869b005c4da4347802e1e2a0cfc017033d0cfe00b90628393005c0e44337802e54ea052c01701490bbe00b94ee838b005c0e242eb802e18da16fc01728d903c600b80f08593005c41b42c1802e217a107c017041d0ace00b874c8563005c45e42af802e4182154c0170dd500ae00b802a854b1ed482842a3875e094612883be85270ce48cb916f057a409213cc33504f2412c158902e84f30b2415991bc84ef09dc19a8ffb0592431a13bcff121220af484b427584ea46a418d91ea84eb0cd4191917684e709cc8cf8c6723f909ce1398327066a481a139d1a9065e4602135c02909a50956001884c849746948d6832f23090916430843d08862d1a049c029012507ae01481eb097a00e40148d9283eb196c41241e99eb24cd473841cb89f24c6c0d641b186a24a520d4c35105ae10d207ec01725f21e3c3718765136903de8bd8333216103be00180d9015f07a419b40a78006036415284a7012a00e4690402780061e4a00ec0f7014e09941358a49141a00e40578027003a078c05389e9141a1b9c36a87fd143640e425e8a26804f029c01c8a0d04ca009c00a826b035243d400e8252815f029c52480ef014e292450680fd049a02ba077c9e9003b029c5068027002a02bc12181a913ae00e4132801504d6007412382431362270c0c481b124ba28d4058808301de40041f490048363099400a802304d628ec07c80df20de41dc1f4907881fb029c4eb8a0d2a5e270a07dc0f906d502be62d803904ca009c00a826b036202bc1f540f7814e295a061c0c307c902ce13482650ae60b02057c6e70daa200a053c0a70053000c01440a7814e02bc00180d9090a00ba057c0a70dce099436a826b015e133c69881e2815f000c06c86e304d2099400a80230daa4f4442880b30f29029e2588a1680cb005ca354033866645da014c4a303e900962ad80e10f0e1e4c07e90ce802f005c26c86e10dca1ba401286db0da600cc001878f156600e4324861b0d36269c512930f00c9005e0148033000603643c186e10da61e3ca9380170396136436d80a70baa385c12887510a22296a053d527144a029c00180d90072005c07d89b901c2211c8674029815e005c07b8a650052549a07bd5270dc21b4c52c8a6700061e3c51240b3938e03da057c01714a61b4c2ad86e10f1a549c01c86e5002e1fec00180d91c5e48e424086d30ab61b843c6952714ba000c06c855b0dca005c36987fb01f6437c07084a3135d029e00b8a648067005c529402983961b9437484db0da625244024017aa4e297400b401f834e22da00bc0a70066271405389b3002e27640c184d9031606245228a2d1421005e00f8017006602cc05780a70dc21b9437486db0da627ec04080288167029c01981cb002e007c05980b10cae1d3c17585d1149902ce05386e10dca1ba436d86d312b200a655980a70066072c26c80170052290490d81ab147240242e4898d0b9a402a053c003002e009407b80d90da6091412580a7075602ca125c0030805091600f80290006009400b84a30c4902ce145806509a2157a053c00301b2005c36987770c4202541474033848a00cc05980a70006196c0e586e10db61b4c01c86b3077e1e544ab80650c96143c9c19426814f02cc00180d913be12240198245002e1b84369878f005e0254147855f014e1c72059c0b30066091432d81cb0dc21b4c4d989d9090e549c01c86b3147a1e349e140b38066091432d84d90dc21b9437486db0da626cc4ec8a11140e2acc0e584d90dc2) (ReplayFast.packedGroup 6 0x188c01e800308660f04384853f015644f201ecce1009a00a4132862d0c4600f429f853b290a1c2416d874f07820d6c020814901da01ca020d3ed0bde17cc40081710f8e17bc7f38e57025e37d201ecce1005218b431189c90a72055c89e835b035e09f49d985ef0c5e188c0208171104a4a2401e41af8c5a188c4e4853902ae00a489e835b19c23f840b88ce106b63f84020803d0bde18bc3118827251105c6a838f64808319c43418198807b1f0c7f3402984ca17bc2fa862d0c4607942ec85d700820aac014804d19c20fd421983c10e1214fc7a183ad015a00ac0d780c9000205c421b825b007905c60b9831903d100a6155804103ca175c33f862d0ce2188c2cc83b30752011c29f83d30e9e05c40148d90855701040f285d70bb219fc31686710c460254155845d0b32118429f8bfd02e1118604a82650d0217bc317863106ae065c0b882e316121bdc017843710aa000419081c51c021d4c5fa92f703162de20b8c22902e1117604a804103ca17642c3845d07620b8c230445d83ca161c04a80410bae176431686230a7e1174230c5a9091d117604a8fa7005e0fcc191837100010fce4238fe68557025402081e50bae17642f785f50c5a188c02881ab07e6000422e81630b0e123c518853f041202b41ee803d0d9a12a401782ab0cde0c8c2558fd688bb0fcc000841300820e9c04a867f0c5a19c4311859904521c3c5fe81950a7d0fce2fa80510bde06ac02081e50bb219fc31686710c4616a42cc849f030a02b43a3853e864f08a4000423b8c5e18c421d8e1d1c2a3864706842d073e2b22114c2291c420c5470a422986420c5c7aa41ef904a3642020c041053619fc33881ef0b3217bc2f98041288608ec0f285d701eb17bc7578ec308ba3982020c23b0cfe19c40f7859906a609942f983470432000c0f285d70bb2143431686310c4603d41148d91208e1d0c020853e845317bc2fa862f0c62188c0d5841f03f208a40fac1f51b210966168943a847719fc33881ef0b3209942f98347000607942eb85d90c5a188c11d84610a7e1d0c6c8423b83ca176400185d704b219fc33881ef0b320d4c2f9821903d617bc2fa823b28860c9c5da84bb07b60fcc23e8bc887e739ec7de83f31eed0c9e68493b51b1508ee001825904b60994341867f0bea03d435f802b0476034a0f7c1e50bae176413285f50c62005c0f7809d0cb2000c1a2835b06a20d7c34186810bde17d4330841f0826111c23b832705233d947ce8df505223eca193c003110a541a0f7c35b06be000c0f285d70bb2096c75d88491d55010612d8eaf0ab609942f785f5008e08a40d58eb71cc21bcc01f84e5122e4abc02081ef06be16a41a890c11d76000474e89cf1c6d07be757855b0cfe19c42cc8e0503d60864755800104362582020c67f0ce200f42cc8041012a0eca0f2c67f0c5a19c431185910b2614ec29c835706bd06a621b8b5c808317bc31686231c0a3aac19c8321065a3aec0008e9d0e1e02f493f83731b9e38dc094804105c62c22020cdcf1d5e18b43118eb70a7e145c569403d8bde44f42ad80410b520794000867d0e1e338475780951d560c5474e8a3117fa06a475b8dcf007a3a52020c1ef1d2207942528eab00020c9c0208e9c894b129475541e58f063aea020d13d0b0e17bc33e855b0d061a0433f867101920dd41b781e51b9e3ad47578e911d7e010474a44b5896a052a24dd0ad0936433225cc4b9097f12fc18a90cd0f6e434225fd0b10f6e42b225cd0bb0f6a42fa25ace15064e382207bc0f7172112ce161800327d2015402881b3086d03de07b832106364282189c3130f96505a256ceaf1cc217fc7614181830248ca255cf9d057e3c6a1ddc3bb0d1501ce318862d0bea01ca0bbc17709560c8c19a9174895747a418d91a6894f277400144a586363a4224fc70f00a20a2a0c0c181215a0ce48f5418186460c8486c4033830200cc190849e8943437491b83332355127e18d909c893b44f4057427584ea1ab224dc3152175126689e8e211b6a29f2149d463219d09de13b8d56806700cc85642798ed60ef213bc27704f20a4a172c69703fe25c4a94884305c9007e0ff801f2551124e66b891f0e3d019e34d806688cb20c423243418b7a0d020b0c16100390a1e143800286b309a41ac42c7809a0b1a1dec3bd000507760ee801c85cb16ec49e41c9803a0722114c2e50a1106561148194863f025418f44918d3600e44af88791ee64ae48dd8078891f0004246c48d062a0c8c7b2448d9eaa0c647d94471867a2f6a0b6cc8d02da2d82039c073005511b62368ed11dde0cbc76f446d88da0c9c19a8f6488db3ecc1958f5488133c6c791884b1e150666340867f08e206647d643938812211c1c943c388da342a180c3c3091a0c0480d448d86560cbc80f43c3a07a4094193905286030cd481b4009a55e23b41e183c500121b1c18043038ebe030418144799b8a371c34544719fb23f5c345446f9c3a1bec7ce43598e4e0d62236c76f1919076e13388891b2e24ec0ed44658d5249b49c84463897a364a230c1ed04b5117e56c8ad309c22b5222ec0030bfe362a22cc5832075113e02388e5051d029e04a8039014e3422225c70907a60f043bb41c58e1e0f5208ac1c5022a00aa21fc40510f910f60178bd90906354221ac70f03f50db62ca85930e1e15441ea4311857a)) (q (ReplayFast.packedGroup 6 0x2462f9862d0c46024429c83590f6638b2048c5350f86389a020c031000e0e6401486830d0219fc31886710cb201040538e1d03aa380423c82cf03ae40b4715832f01210106018803d0c4618b429d853f000e0e64389809504ca010471080ff091e10940cb82c705b60e5a07fc0951bd23e341678db50c621964048c003088e2c72020c6810d0600c401e8415012a11dc00086310cb2001c33f8671062a111c0208e191c3a380423c8453059e075c58d4041806200f43408683082a025423b8001062a0d7c223831500060e643e38290807b0244020803d014e00047b68031012a3ef418a844700063a3c31880ff1bfa19647d282cf0e4903fe04880411f9200f405380011eda00c404a8fbd062a0d7c7f386f91d1e00fc28682652182397c4e788dd123613942b08fd50a6a1f0c7ef4091807a00a4316862314620d4429f81552279010601e80a700620254014850d008239c47ac8a61007e248443a8091091e44f42f0812701e20ab405581491bba39047224091812a3d541af884b1ec9010601e80a7000200c404a80411f520c541af884b1f85010601e8031012a14340488e7b18ee298401f892110ea0104078815b1d5503c613285f50c5a188c29d853906ae024a020c5ef15b2029c0268031012a00a428686310082123c218839b0e1e17841f08e4f03a64e141cb82711bd1010601885ef0006111c0204091807a029c000831506be02444258172814f00a407f4091807a00c413285ef0bea000c1af84470122024c0208ad881331ce433c4093813203c2048c0030bde18b4311853b00822b640ad884b1d7501061d08c88807b00c404a80290a1a09942f985f50c5a188c01e853f0082024411681d5014e05c47008e231c2a024c5308197205a245c716800125a24abc3af93f50a6608a417e8e0d1c32114478c417183aa17bc0038e7104362c82053ce31000e3db2048c0290bde010446586230c5a00f429f8709006202540488fc91c623ef42b380f51fcd024602085ef00620254311862d007a14ec01488cb014e3c54048833b000204bc0b28ad901be2c82053cf15012705c471540418c4618b401e853f0e1200c4014850d0126010428680290062188c316803d0a7e1c2405381e90126025463b80f502e205ca049c0a703d2025463b8e3101ea0244049817281eb372c1a983210001029e1cc81ae807b00c407a8bfd007a029c0f481af835e001c718403d806203d45fe81d50052009c04a86830d0217bc12b81af119600f4223821919120ca423b83cb03ca385410d8e7083cb001c70e82d1056e389c1538e0c83ab025431941af83d2001c02041718bde05c44258c771195063e7158fb304363a2207ac031005202542f780f5119605c41f98fb282e304542b38fc910963ea208ace21109638c207ac031012a00a463b81730a1a02444258093812a31dc7e48e31007616c42b38007023a07a419d80008123024c0538c7702e6024419c8e30814f17bc59040938bde095c048803d1195024663b81730672010670085ff1c4500f607184891c4100c62f7862f0c4600f4020829b0126011c01883b90766113c04880a7040d024623781af02e238041ff8e308063099401e8093008e18b431189c90a720454048814d03aa00e4001829b0d0619fc2fa818f013a00ac0698031007203d20a6c6830cfe17d404c814d01a600aa0c7c00304b603d208ac093139217cc2f7862f0c460ff401e829b0006024c4e48047005217bc3178623022a3d6c05680ab104a229c63b81e5176a340c0c78b411c01045601e80410126011c13285f50eee045404e81f284af3a3c718821b1f790456020803d0eee000c31180931392011c13285f50c5e207c08a8f4303e70c1c01541158bde4a241e18fa481d71f0c75d40938126000c07540938c4618b429f809304ad03ae14d80eb022a00e407a86230c5a14fc38493b2822b188c316853f0e124ecc14d80eb03e617bc13d81e5095a341a075c11504ae000c07542578c4618b429f87090536010401e80290be617bc1f282290e9e0004400902d040f036c45340eb8c4618b429f870927660a6c3188659022a09ec0758bb503cb079474783f71f4907961fc84051ced03ae01e8041053604540f286230c5a14ec3188659048a14342f7862f040e03ac4119288840f0a6c318865904f6188c316853f0bde08640008257040e0b6c3a78a1924aa4a247d2427b8bde31dc6da81a884af1a0c34085f30bea11dc25b83d8848b095c2ee8252840f17cc2f785f507b6081c1228b3d1a0e33e40c584531ce909162f7847b08aa2d3c2218e7683cb17bc7388f551c2a07a47b6840504362eda075ce8f1bfa3f247188fe71f7a086c07541158c4618b429f853b053600f401c80930006024408a80a7007218c432c825703ca130412241e58bde115473b411580060994341867f0bea18b4318827b05b6196412b825b022a0544069409387ca1d3c04941af88de3a241ff8fe682e31de4198846f1ce20ffc7b640418bde17d4a02803d0c5a188c020853f0a761c241e982e3069e0cec1a98001025e52bc00181650be617bc317862304a612ec4018823078639dc7c6843f1f4904be28680b59c0a3aec7578eab1cc202fc10d80b4808327245fe83ad05c2000c672862f0c46209c1bf85ef2512416a01ec62d0c4600f45188351075a14fa01ec0290c5a) (q (ReplayFast.packedGroup 6 0x158c6a54097856e50ea048cf551f6e1ef47d5406d812a024c0368f551c423c2c6f480911f6d024e70e8f4f1e0e37947d08091817e0ae46f3406d800602440368e1881231a04341809505ea11dc2298c811a4a3bfc21682cf1ba901b67a58de11e063e1c09a844c807b00c40068205088e0014209841f012a00a428682650d061a04317863106a20cec1a9800108ee00f40a3843b01223ecc7ce8f831c563c6c229842d1a4e31d403682bd0a6a37d2048c0030c5e18c421d80911f523e347bb8e211e16159c2168d2c8123212c7e480911c6100f60188005083e02540068353067600041a8844700521434049803d012d024e31686230a7e0014006868306760d4402882650cfe17d4034802b06f2034a01ec03d0126024408a409390963f2201ec62f0c4620947d48f8d1f5a38847858567057e325a006c031000a104c20f862d0c4600f4053853f17fa00f4311862d0062001420f8413014e14fc170862f104a02540148093001a0ce41928fa91f1a3eb4000856706de325c15f8f0a801b00c4002841f082600f4053800d012a3ecc04b805d06de0002053c7090329025e01880051f3a104c7c18f1b085a18bc318843b083e18b4311853f104a3f5c17084ab18f9024e00687831c5500f600680050062025401e849f00c300fc71080419c560cbc70a403d8c5e188c0188005083e00f4412862d0a7e025400682290002104c014828101560b6411d803f01fe061201fc03f042a3d5201fc32d06723d9201ec031012a0034002805104ca17cc1ab870905160b6c1598229000200f41868072807b08a41c48000801b00140288031012a00a4132862d0c46003401e848f1dea0324078814902ae01cc29f82db076100f6014862d0c4628c429f853902ae44f2006c0050c5a188c24f800d05c62ff429f400d800a00a43168623001a14fc29c820902ae3bd4235400d800a127c01482650c5a188c1ab819705b614ec81682c7072d001601880950d061a0431686310c4600f43898415000a003429f8659007e010403080a71462109400084771e9e3d2c3a7903308a62d4a030c041007e001401880950052018470a8229067200048168f6480c3010401f803d001a188c316853b0a7e1c4c01482e300c22c240b28e05067203d475d40618062025401f8029004e133c22b405d86460c847154041807e00c4318800d0cb2188c316853b000a02540148f5509320594755403f806218c400686590c4618b429d8005012a00a4001803f1f523d546da835106760d4c7108001025e3ecc1228567098e2db201fc031088e000c01e8631001a19640028415012a1a0c340803f014e3c8400084771e9e3d2c8198453169d00fe318800d0cb20014014803f067608647a78e711eb23d9470a90330ace086c580403f8ce21a0c0188095000600f4318800d0cb2001420a850d0d0219fc0008477007e0d4c0498e191c3a380423c845303ae0bdc04b403f9e9e39c47a58e152066114c10d8afc801b0014018803d082a02543418681001a2ff47388f551e9600fc10c835f000211dc70a84530436025a01fc031007a00345fe80950e2600a4132862d0c5e0bb41ab82d907c21ce40c28001045243041cb400d800a00f43898031012a00341ee8f551eca123c19c80a71c2900360028031007a1c4c04a80290a1a000c020800d00020cec0538e711eb23d9470a821b0ace2f4a006c50d0062025401e8713000a111c020841507be00a413286830d0217ac13082f508ee02d479090c11e9e39c46e08f591e963d94722816f007e135422986f90182528446e88f1123600344b283c909ce1394030805d085e1f642fe85fb0aba24bc10b8096816b1a04341809505ea11dc001850d0eee024c70c8dbb1c02388c7158453012e085c6a580b50ac21574082815f1599041603a85eb27fe2444445409780062f22049c683012a1a0417a84770006025c73f8f790436024a04bc683012a1a0417a8477000602440c78f830127114c5e440918076159c08e85b080833ea47aa8fb306a249fc71080010b6202fc48b92af1fa50016018803d082a02541ef850d04ca1a0c34085f507320104048800108ee05548608171091a111c04980050a6a025c73d8fa91c9e3ecc7d5803f0df2273c2b08ba311b9025e018809500020e642468003082a00a404b84531ef23e0c7248f7d0ac204cc56a4097806202540008399091a111c00186810d06105423b8c8107422b32002c39902e212340018295000a3a1473b8e7508a602ea002c2652182001404b81071efd025e001862d0c5e18c43118453012e394c05d8df0812f114c0018cd311ba23c44688965020a02ec04b8f06820b3e642168f16800b000c13290c1008e17d43168069005604147e08f7f1ca6135401f8453000a2b32082c105020f1f0c7c14105800618b431786310c46114c56680bb1f2237c426a803f000902ee1688c80800b05bc05d800304c2334c46e88f1001a25940828107085630946a68005023d05c613290c104c20d7c2f0831506ae0b6473d8fa91f5a3ddc7278f0b007e13540b780c1043a025a0aac6810d0600c401e8415012a024423b80010082011c0038399005219fc2fa862f0c6238640ea87770452114c01384471902079416e83cf087502460208031000e00f438980290c5a18bc05380911c56061410c911f05da0b6407fc3e10e71) (ReplayFast.packedGroup 6 0x17bc7cf826500120e942f9801f068e015401a867d001a4b8400187150c5e188c01d87330062075400080950d061a0423b8057000e387412c8e268077001400492e1001a17bc00f867d03aa0e9404a8683005200d400080030d0218bc318803b08ee10ec05581e5287500ee31785ef000a3e7c00483a5005214c497080030c4600c620a803080530024002801f006a00042f78f9f04ca0e942f983470afe19f400692e1012a000c31686310c4615040cb872d0e86024c04880290cb2046c0b683cb08e100a63178631082610ec036401f8012003400283a5000601542f78f9f0d061a0433f85f50ce2007c2c080f30052506c01d803f0356096c75a8e611b9e3a74752813b03ae0b3c53f403f807600142f78029283600241d2801f068a4b8404a80030d061a04a57841308ee10f201dc0050bde49747cf4029800a00241d2801f0bde3e7c13285f5002e03cc2c0800d000613cc04e802924ba096a014c6830d0219fc3388eb51d3a1f2475d401f800a00241d280030bde3e7c33f862f0ce2188ca9a81930b2e14b42eb801f0fa607ba00fc009001a00141d280030c621964034400d800a0e9402a85ef1f3e1c5413286830bea18b431180bd0362010419d81930a5a00341bd83790cf2154c1c3400d8d0600341c0855300e50036316862f0131002600280550bde3e7c38a82650be618b43178623001a00ec00f80bd05c60b8427985410bae00a401f8447001100fe2f9862d0c5e00fc000837306ea01cc39c830d055100fe02e8fb3064a3882014c09507ae0d3a00fc1eb001a001402a85ef1f3e099433f85f50ce200fc035801f00520bc4296809f0b2e03240154029800a00ec2f78f9f0e9e00a2035c03f0076003400285ef1f3e1c5413285f30c5e111c40192df00d60bc429592891eda3f9c3e48fd480d719fc2fa86710a5a027c00b8596807f00ec00285ef1f3e1c5413285f30c4615fc01f8447073a0d1c40182b300d64a247b68fdf0f9e3f5201fc0050dee007a01dc00500060f5c04a85ef1f3e18bc92e8c0902d500362f780051f3e18b431182d705b60b6427985410afe003400183d7012a00ec01f83a7022a38aa006c5ef000a3e7c316862305b60b642a085d700aa18bc00694af28f6107c0fa400d8bde00147cf862d0c460b6c16c85410bae003416b806984b601a2004c803001101a62f780051f3e18b431185410afe3a740758eb680af3d2c7388e151ed21d7c4ca40418bde3e7c33f862d0ce2188c05e83510b2d00f69818d90807700fc02081d480632094014d25d1b21007e2f78001091e19f4114400d8c5a188c2ec8fe880134b7c6c8400580620254002841f007a0024a838031012a001420f800d0012007c3bc820504ca1a0c2f9867100520b4415b819908121cb41548391061219e2014c00900620034223800300521e04642401f9f1a212c7d240098012000401880050826007c3178631070610ea004c62f0c6200c40028413003e10ec215803d001a111c20f8051012a0f7c13282f5007600247c68fa51f3a3dc43ea835f08a601a41e2819711e63e8446f853280773db44238f54801300c40028413012a0bd43178631003e10ec0068447083e01441ef850d04ca18b431180091f660d7c01d853f0a720534047827080770bd4317863108761a0c33f85f5032e0e3c06982dd014d0026317842b00060144132862300123e0c1af803b104a3dfc1688c8c80770bd4317863108761a0c33f85f5032e3e1c1c7875f01a60b7405a40098bde17d4229800911fa06ac0e88448803f00f4018800d040a111c00180050826107c04a82650d061a0401d800108ee007c1af8fb31eca3e747c184530176354c6928fd70e8610b433c8391081100ee01e8031001a08142238003000a104c02882191eca3e747c1803b082e3c6a01dc5f30bea044a00fc03d0062003422380050826107c028809500521434132862d0c5e18c431182f5140601f40468f8d1c3a3d3c7c88fa51b8602fc01d86fd00d2065c431834b054e3e846f880571bca50d409588dd11c2246c438887f110e139c272808b01ca042c420801e80d318b4311853f0a7205340348e6b1d49023613280290062001420f8413001a111c01e807d012a0bd450182050a1a18b4311808d012e14fc7a68fdc812f1a0434182f508ee000c13285f3032e1cb443182a705521d6c05380b508a6025c64082cf1bf902d66f08e49059e33aa053cfa91c4237a47db8e4f007602fc1679435070a074a04bc67f0c5a16cc13082fd11ba000c2f78d4d1a9e320451487e90fce0b3c4b5879d1bf1023613280290062001420f8413001a111c01e807d05ea280c04a83df0a1a3db47ac8f551e9638543ea803b08a6025c0cb886306960a9c7b48e4500ae3774094830311ba23c443883c5011a110404540978062025401e8f55000a104c7a58453083e0034340868305ea11dc001862f0c4620946a9407d812a000c3178623012e2094053807d016a3d5203ec07d1919029e3178623104a1a0434182f508ee3e347a78f991ee23c1c22982bb1905025e17a8a030006065c0368535012e38747c88fa51ee23c1c7d080bf09aa1bf43ea875f19da238ca1a4097812a0244340868305ea11dc05a8097014e383205ac6810d06025417a847701573d2c77f845305fe2ef2053c6810d06025417a8477012e3c0c7878f1308a6)))) (q (q (ReplayFast.packedGroup 6 0x80482940719b2a2d8c3fb8d0d08f611440358adf003a1fbc3f98cf5007201c403c8d770bc6020c2a8833f0552019c82987b10f7e4154393905080f31fbc3fb869b0ca600e4352925d15f215641b58777033626b417d40719b2a11440358c5b04a61a6c2f786a5271901b6926889280d71fbc3fb8cf50d36316c2f7865300721a94a48903f131217540b2815b06c24ae49f38ddf28e22aec3bb8bc1113101a692e932b0b9a33d49cb406587422b7a031c26504d2214a02fcd0b00023432024c049001a2b940408b66801b01245948087001901764088c9480b71c242894059866a01641b7820d059a0ad48174059866a0c6c1368275059a40d201fc20b002a51848918495003605f4a5e403b87da0b9a018c2bf05aa4062016c71b0e82145c4b98977123221cc11f80e1050900a689e8002803f300c89e40018962000200ac0c31f710006000801f1caa005432986bd0cea1a04342882f045e00a493986b10fee1fd45848949098e0df41b8803b1e420d4c005803e80532034417883100c9000672a8015000219d49c880290fe21fd44a44029800219d49c880311caa00e40168029079a0e2c2054029800200c433a9391007203a4329880d0052209a026c7811be500a6000869d003e00b402680f9018a395434d92cd0cea00e433b85a908ee3e7c9c884b113921d3c3d585e315c200a412f845f244d00a6014887c805b00c40008675272200e402c4001800200c401c802d00b30e2c4294001805a000493986530962007c72a80152722131c01d4041956a1f340f8403fa7221a1400f8015101a194c2068827066e0d34395918e807720c440691250d5208bc158805d026100b6329880d104e3954389800124e6194c3588031003e005440680390d5200b43a2874f069a0abc1c58777009a493c01d817b0bc500ee72e80f8805b00b472a8713002a00c401c82fb079a103c36c838b069900b672a8713002a000432986b124e600c4258801f00721fdc3f8841f005a0aa440a87270e560f8c34292b300760e242d985e30b52166201dce55002a1c4c3f880390ca6007c258803124e61ac4000841f005a0aa439384c70d52410c3968777009a094c0e081bd14da00aa016c6d7106211941a68237182a0d643bb804d04a60bac0fb40018062395400a80390be60a646588705005a0d649d98035091e111c0008dbc806300fc01d8653006100fe32983ee807700e401d805904ba0104329805b0d6249cc40684b1003e00543548827007e178c2ba838b08ea4e44073904304720176117825307a206f40f382e6807f0054329880d104e0b7c01f40598082194c02d86b10b6a49cc01d880d24e21de4258801f1caa1f9400a80390d5208644138059105620cc4178831055e0b2419b82c10e5a410c17d87d307ce06d411c808919360e5c081805d00be2b645668a9b15ae2a44349848304662664427405f8742017c0318b8117aa2f4404281da80c70c74042900304363fca02fd037062247d202ecaa3172632245fd8c870d2250e430e866280b3016c329880d104e1ac49c88c1500b60054329880d104e205472a93910eca0ac425e82ef0d620104354897b08b207f41ca84b10072017402c887d007200a402c405d8ca625ec92e84b1003e39543f28ad915822b3423e8ad31bae2a4202dc6750e7a4e4202bc2a520a901063298e55002a0a64682809a8077194c406803a807b12d40a5832d06663b4201dd27101f9007e01e803b04a2007a01dc653131225ec01e8e5500721aa434d8cf50fee40fca48803b0baa08bc14f84910eee4e4403c877103b1007e2638653131225ec01e8039003e2794429803b0cea00fe1c593908077194c939815b0d61007e25e84670ca6262472a87e5002a20343548713003e0bd41c5939105320d3433a882b207e5244413813106ee1cec0da8cad00824f1401d81ff00ad007e72a87130986194c4c4897b007a005440680390d521ddc00f87f11292209c9c88299069a1d14a4f8675072e49cc0a886b0803f01342338e55101a194c354945d1fc20fd436c80ed003e093409693930282072200fc22f27221e642338653131200fc2ee805b003d00fe72a8fe10ca626247cf84670fca203494681530a7a00fc02dc4c308ce194c4c4804100b606ec0db8b4680b74f1445b926900b62734031405b83522d5c0ef8b3c80af22dc4e689071a9e0ca422d404180be30ca01fc8270e7632b201ec653007e00f4358403f82ca49cc01ec6750d7900ee0d48b1d16b22d5c02d8b5a806b1dc43b2885280471b0c80687b1201d0056329803904ca09a4011925d12f60dac429801502b24f72011c26904ca194c01c80230166214c018c24112f5008e263801d101a194c01c803513ae28d434c803b1362172400a8e5d006200f41188a42802b09a41328015004625ec07d403d946a190c4d889e9147e18744a28160807700e4329801d006a28d41348265002a1b54406898912f613d4a818a3b06d6290c3c085c309c2057491e4035803a1b8c134826500461b7436a880d00064c5407e8497063e0dac1db841c806326c451f89e91386043451a402988fa121c5e4401f97aa01c45e9400d950600262588a88800f1a5453440058976094a000c00500aa17bc7cf862f0c4600241d28003003e15fc014853100021f4c41285ef0bea06ac33881ed0079000600280290a62) (ReplayFast.packedGroup 6 0xeac1b784a92046448c00a8c7280b3000c3e687b50f7e359455a923f225e46ac833851700b210041d58c6c80cb000c01c871700ca0a8c0018039009e44f40d2852f0b0205dc3e5827480bf0a8c001805f0e2e019c89e858b0b021ada033c0030072019202fc0030072017c032c8c100720dac4f2800306ea1ed43df84a080bf316c1518003227a331c3ff405d800600e4352804513b9015e2ee85db09e900963df87b10049014e2a88cb2809b11d41dd40458d9e0ef406780d108ea1a2c2588f80802f000c2448481002d00fe24d886510cd00de25f83170f6e0cb48f140319ef6092c19a832b2405002e81a90af23d6479c8d886f3001500b681182cb0061009686d832523d9005e5e68bcb00022f3a005c517005900166c98d950ca600146c7800b15be26246c08017025a1774a498b63187a07fc0db803702064aa445b88b91052228c11082a101aa038c0124037800a002c56f8d950ca6262400b9493187a07fc3518d8f025a2d8c0c58d810d264d1c0f088b7107e069a00bcd950ca6002c56f89891b0200146c78d770c86138400b8ba90baa1a1c5b18c3d031629ec0ff81b7128a253c4bc8d9710d2035407193470542040c012c075071a05a200bc0051b1e3654329800b15be26246c084e10b86190c3498d890f02266c2a384fd291d002e0028d8f00162d8c322818b024e1a4c6ca86530072005c1298c3d0d6a1ae460781ff036e1a742da87e5108e24346c0805d087254a487d80751aee3bc40bf4017800a363c0058b630c8a062c34985ed1b2a194c00b8d8124ba39746bb8d8901061a8427e802510461f9447781b9098234da012c80710220d9469b4017800a363c0058b6303161a4c2e380df0f02014c02b8d77108e048c10f80771b11002e0028d8f1b2a194c01f8a57006e002c12192db298a1a74052400b9b2a194c0028d8f007e00dc1bb80d714ae1a4c61e81ff008a35dc2e486430016060c0d0805f09ee360434e8e5d1b1204240a18017196e4c6c69b88071205005e08487e5056218142a8839d128a252c2cc8cc5111e03543dd813e801700146c78c3d008a35dc3218037007e36543298039001601d400b8d891cba3604012804d0fca0a3200bc5c9021214843dd87b5111a099a005cd95006e4e7c61e80451aee172432980051b1e00fc1bb8a5726724bdc0da81bd25fe1f9415887f1009a360472e85511b1204f42238347002e002c18582e6809b037c0264045806e3654033874f015a0fea01bc0051b1e049c2f68d950ca6323c03280450bf230f40358d7724ba00dc6c0867305ca362492f85d10a064e8ca4a8381217101ae0938065000a363c6ca86530c8602140c3806a808b049c647806514ae00146c7803f1b2a194c0c18045187a019c6bb8643010a017c035cd811cba36241a0931f04cd019e0028d8f007e06840c18d950ca649746c08b271b12255c2e8850303da3a5a022c653048617e411e938129ce0114054403f9a1a019c6bb925d1b02171c0c887eb090e1e040358c3d03fe00fa035d25d1b02037c2e38693047a048c0818d890a8e338c2b786150b4624c2033c1910c86017c6c0869d25b654b461e405f8b92017606f8697142a335c270811080af037c32280b880a7037c2d087c70925007607b87b50065001634d8d950ca600147ff8cf518b600e400e903f131205940ad92b906c100766ca86530d3600143058fff00a633d400e8e5d29f5007662d8d95000a007461e824316c62b7c34d86531ffe137c305818319ea16d401c80571aee178c0418b690afe22b41c982f30a3e4db405b83b51aa9015e6ca8cf5000a098a00ec69b0ca63ffc3058cf518b617bc01c86a50456094c0d1810103ba183c02f819d03ce49745178581039609bc098821107b20cfc3aa81e305c6066c20340058d360014a488adf25b6365400e8d550fee34343f28cf50b6a194c01c8c3d0d32121c0ff803f1b0213bc72e8d890142015c1118225030603544af857f060a036202bc109115222cc662937f134611fa01fc69901be04e201bc77524ba36245858d80800b36543fb8d0d090e1a645b18c5b000a091ca3a8c3c800b00746aa800518b500766ca87f71a1a1a6c329803908a201ac56f847b003a1dd472e8d77006e2d8c2458a7301063fd406f8d80806f36543298e5d0d361dd422887f70fde1fcc62d92db006e01c401f8819102201740fb875510360a7201fc451099100766ca87f71a1a1144035801d0fde1fcc67a869b18b617bc32980390d4a015c96d806700f20b0415480a307c6410c2f181c303ce13bc01f40798dae1a6c02b92db1b2a1fdc22887ef0fe633d42f786530d4a019c40e80790d8214643aa81410a160f6c0e684c880f3114434d92db00e3070c26440679b2a4c9426440579b2a1fdc686847b08a201ac3f787f319ea316c2f786a504a601c403c80570eca50743d687310e5e116411a927480af36543f7845100f22d8c56f87f7003a1fcc67a8c5b0bde194c01c86a500fa0cfc3c682a924ba11646bb8067046a020c821805680fb1a6c62d85ef0d4a08dc96a40798ece20e2038cd9516c61fdc686847b08a201ac56f82030fde00e403888390eda01e434c83551aca36ac3a78c8e80f301c46ca87ef08a220e43b68bc10fee34345b1818900d611ec56f8cf50d36194c01c8d770bc6020c03c936d24f2224c43d80d880f3)) (q (ReplayFast.packedGroup 6 0x6437b800304221c4c145801100421dc4020401380ea007c007800d00061c3c14580130022109c0e2802700361a9412486530d3a497424b862f25aa128c109401f801e0034143801b099e017a007c01b00060034549824f001e2a4c001800d074a100c21b801f00460e9402f849f078e019200fc00d00060e9454984030036093c37b84cf086e000c1d2801f00061c4c792828b00220082011c4cf003500861de805e803f018c02f8051281e0a2c36783bc8037006c00c8003001a0e94011849f00ea000c01180270806331c21b83c700cd006e1b8826a8033000c00c801f00e9006603a800d0006003e21287130bc200c4014925d016e01b2006c00d004e128c004400d801a128c017800b04fe0a041d5826b049e1a9425884af0952000c34e925d00ee01ac3578079009a00dc1c182f1001e006400d8213008d003e251802f0962497434e800b0d4a12bc13280030dee01242cc92b3001e0084187819f02cd003e01581cf061a3ebc0078368806f000c25183ab095e12c401786a504d6093c005827f001a1a7492e807700d61abc03c804d050201cc02f807d007e0084092803707221d945d3403f8756017c001807304fe0a04132802b0822033421a8037872e0b6c01f8071006e1ed4027832123a901f600c801b04261042026c2d30162006c109804d00e6017c1a48ce925aa1cbc3d6404d87d2012402640798aea0e8c02f406b805e497434e800b04fe0a040018cf509ee0db2006c4a3005e002c13f8281075609ac12786a5096212bc2548003018e0ebc1f8816307da44f406581cf0d3a4974214807909ee003457385910c461042006d13d0d3a16a435286af0b0e1734035807d05b6410c006839680fb0bc41c8804080f3220420140778d3a39742e6854f0c92048203ac363005d00de0f58036803b07ac00e404383d6010a039c1eb064d00fe0f5803e807b07ac01e407183d612e2036c1eb072500ce0f5803280d707ac247406983d609da033c1eb037d01960f581b280c707ac06d406183d60d8202fc1eb0eed01760f589e480b707ac6ff405383d60b0a027c1eb2401012e0f58852809307ac030401783d6129a004c003002e1e0c004402f83d6005c017404784d201341c48072806b07ac35c802e801b07ac0b18063106a1eb4063820f00a600d2004c1eb000600bc25882a3008e2a5c004913d052500260f5802f09620a8c0238a971376002c0018fb524ba300c5728009001a0eac8ff84af0f761f3454f92372466366457a838b072210dc113877704de194c164841a801b07ac05b800d20a5011e0f58003073e04dc8ff40398d62056c35a4031800644f401884b124ba0122018c01f000500b60f5843c804b07ac057402383d6421200ac02d2046005445f901c802b0b344e04005800a2f72007c30f1e8e0e8c0a7400b80720a8c005800f198e0054001913d004e03ba00ac00b001e331c013865318b600540018039084200942258366801f008c0018485002a000c007803107560a22018c00b18b61ffc01c800b0062009c34e86b70afe300c62d82f8806300e40058003015e00c400180150782002c01c81e30416012c0bc40318016316c3ff400f877e002e001800b0832005401c8031001e016426782c2801f002c34d8003083219241518039099e003a021c0dd127d00c6005824f0546000c1f6806d2279003e0d2811713c9002e12781ad001e002c012c025002a000c1478011136e0ef2012c01500060a24147801107820f5c21b80390756000c13c80da80170054001800f05120a3c02383c107ae093c21b84b1054600e4018800b0d3a0db4357802509661ddc4db81c4804b0f041eb855b051e011c14481ad07a60b5c1b38b7b15ea2fdc0c580dd06b9002e156800307ae009c3bb844b05ae00940c0800b1aca1ed419090dc806300540018289078200e40fd83ab0eed003e2678015000600e4007805d001e009c92e8031000600e412085870ca64ec43b18312801f00c41278249002a0a8c00180390d4a11b40d289e5001e004c89e806924ba200c3ff86d91016194c254945e8063093c0d682490546000c01c805b034a2794018800f0086013c89e83010d3a4cac92e944b00be4d245778ff91646097a02fc003054600e44f2913d0d3a0694009801110a611b412486a50846017c3b9868b08e6084a02fc03913ca0954429405b802a000c01c802700b6161c02ec0590585016e013925d0d3a093c151800300724d2402d82c3062610a40e387510e5a0ba202dc00300b31dac1ea40158006005420c805900b6093c0d6405b8006005420c805900a200e42ab84d302ea0eb40d6865503f10166258805900720054389800307ae1064151805d227a016c21b405d8962016400a87130e1e1c2400183d708321b3c366932b0f5a416c0c6843680b7348c57484850b4d016602d8015802a043c00a870b004e13b460181ad00720a5c011c4b11a45005636886cf0d9a12c415180030072005438387051c3e10dc02c8249049e06b402e80d507da44f492e932b08521eb402f8cb70e960f641f58bbb168a062c56280230d26062c03f405f886e12c41518c5316f62bd45fb818d181d017601c8059099e279202cc0390546000c24e869d0d6a188c02e40158d9e12c400182a300ce44f4366806500d21eb402f824f24ba10a41f6924d0e2200e402c827504e6) (q (ReplayFast.packedGroup 4 0x342c17a82828037131c00a4019800600540a28003001a001c56e8bdb002a004c6a9807b088900360018bdb00260cf2003c0030bca00345b0824d0032003c2f29211002209340038ba9002d00360018bdb0d32004c6a98015098634d42f284c71876366430b89851b1a342c0c186490d36183467a846900ae01542ed800c800f000c5ed86990026354c41682030bca001c62d8d8c8033179432885dd0069005e0018d86802b000c6ca4013800612f46ca4011800635fa003c5b70a8e17b432184e1154a001a007c003001200140008d748017002c004400d8c921a6c67a8c5b00720594030400b8006323c0008c8c8013000c0168463000701d41518075001a0024001804b099e00340048017000700240068003001644f4012800d00160024001913d099e0172005c00f0192002c0048003083a128c254803a801f12c492e8c03001a0024001805d06de0eac05b80690f062aac0218b9c801b002400780750d4a009c34e80110006109c258925d18060eac5fc800d006600743e587650f5a173402d400da4ba109c5fc80b70ed60dbc006801519450046001803d00a6011402c400f80ea009c00485870b1e000c0058c03269233d408c83ed27a5003608783d48013006c26784a3001a000c00787090516004400982790011003e009800f001a) (ReplayFast.packedGroup 2 0x1c004800100060012003c003001a001c56e80131aa62f6c10180150bca006c61d800b002e1eac2618cb51a6a0b14008400b80062f6c006800715ba006c61d80190026354c41680150bca54a4084801124ba003c037888911520d0c5d0800b01aa130c69a90390dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36988 : (runProg 6 (evenMask 217) (s36988,get4 s36988 0) p36988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h87 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s36988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2996,Z6749,(R u1 Z3 1)⟩,⟨(R u45 Z625 45),(R Z4331 u32 32),Z7657,(R u45 Z625 45)⟩,⟨Z1324,Z5209,Z1324,Z1324⟩,⟨Z2176,Z6034,Z2176,Z2176⟩⟩,⟨⟨Z158,Z3380,Z6913,Z158⟩,⟨Z924,Z4736,Z924,Z924⟩,⟨(R u62 Z1528 62),(R Z5363 u32 32),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2323 109),Z6208,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3585,Z7191,(R Z299 u78 78)⟩,⟨Z1067,(R Z4913 u78 78),Z1067,Z1067⟩,⟨(R u43 Z1802 43),(R Z5608 u32 32),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),Z6356,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3827,Z7429,Z455⟩,⟨(R u87 Z1184 87),(R (R Z5063 u32 32) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1982,(R (R Z5767 u32 32) u63 63),Z1982,Z1982⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6516,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3100 u92 92) u128 128),Z6787,(R u65 Z28 65)⟩,⟨(R Z693 u16 16),Z4488,(R Z7737 u92 92),(R Z693 u16 16)⟩,⟨(R Z1354 u92 92),Z5250,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2225 43),Z6066,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z178,Z3433,Z6943,Z178⟩,⟨(R u87 Z969 87),Z4784,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u95 Z1599 95),(R (R Z5411 u48 48) u63 63),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6250 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u87 Z343 87),Z3641,(R Z7248 u92 92),(R u87 Z343 87)⟩,⟨Z1103,Z4946,Z1103,Z1103⟩,⟨Z1862,(R (R Z5646 u48 48) u63 63),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6392,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z499,Z3878,Z7457,Z499⟩,⟨(R u56 Z1220 56),(R Z5091 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2017,(R Z5806 u63 63),Z2017,Z2017⟩,⟨Z2827,(R Z6558 u92 92),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 Z3165 62),Z6830,(R u1 Z45 1)⟩,⟨Z809,(R Z4564 u32 32),Z7843,Z809⟩,⟨Z1421,(R Z5284 u63 63),Z1421,Z1421⟩,⟨Z2242,Z6116,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z206 1),Z3488,Z6980,(R u1 Z206 1)⟩,⟨Z999,(R Z4828 u32 32),Z999,Z999⟩,⟨(R u95 (R u87 Z1615 87) 95),Z5458,(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u49 Z2493 49),(R Z6284 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3684,(R Z7325 u16 16),(R Z378 u16 16)⟩,⟨Z1125,Z4985,Z1125,Z1125⟩,⟨Z1888,(R Z5693 u48 48),Z1888,Z1888⟩,⟨(R Z2652 u60 60),Z6434,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4056,Z7533,(R u107 Z547 107)⟩,⟨Z1267,(R Z5130 u78 78),Z1267,Z1267⟩,⟨(R u56 Z2059 56),Z5907,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2852 56),Z6634,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3324,Z6871,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4626,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1494 95),Z5321,(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2301 45),(R Z6170 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z263,Z3524,Z7044,Z263⟩,⟨Z1027,Z4868,Z1027,Z1027⟩,⟨Z1742,Z5488,Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z6316,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z397,Z3738,(R Z7381 u16 16),Z397⟩,⟨Z1141,(R (R Z5018 u32 32) u60 60),Z1141,Z1141⟩,⟨Z1955,(R Z5738 u48 48),Z1955,Z1955⟩,⟨(R u49 Z2699 49),Z6476,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z589,(R (R Z4180 u60 60) u78 78),Z7601,Z589⟩,⟨Z1308,(R (R Z5164 u63 63) u78 78),Z1308,Z1308⟩,⟨Z2097,Z5986,Z2097,Z2097⟩,⟨(R u113 Z2934 113),Z6684,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u43 Z3015 43),Z6757,(R u1 Z12 1)⟩,⟨(R u45 Z637 45),(R Z4368 u63 63),Z7679,(R u45 Z637 45)⟩,⟨Z1330,Z5214,Z1330,Z1330⟩,⟨Z2201,Z6042,Z2201,Z2201⟩⟩,⟨⟨Z162,Z3392,(R Z6923 u16 16),Z162⟩,⟨Z931,(R Z4750 u63 63),Z931,Z931⟩,⟨(R u62 Z1539 62),(R Z5376 u32 32),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u109 Z2327 109),Z6218,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z309,Z3593,Z7200,Z309⟩,⟨(R u87 Z1072 87),Z4921,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1828 107),(R (R Z5612 u32 32) u48 48),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z6364 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z471,Z3845,Z7435,Z471⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (R Z5070 u60 60) u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1986,(R (R Z5773 u32 32) u63 63),Z1986,Z1986⟩,⟨Z2770,Z6526,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3104 u92 92) u128 128),Z6797,(R u65 Z32 65)⟩,⟨(R Z697 u16 16),(R Z4515 u32 32),Z7778,(R Z697 u16 16)⟩,⟨(R Z1359 u92 92),Z5262,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2229 107),Z6084,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z185,Z3451,Z6964,Z185⟩,⟨(R u87 Z981 87),(R Z4796 u60 60),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u95 (R u87 Z1603 87) 95),Z5435,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6257 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z354,Z3656,Z7262,Z354⟩,⟨Z1107,Z4954,Z1107,Z1107⟩,⟨Z1873,(R Z5662 u63 63),Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6404,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z3978 u78 78),Z7479,(R Z506 u78 78)⟩,⟨(R u87 Z1230 87),(R Z5095 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2028,(R Z5825 u60 60),Z2028,Z2028⟩,⟨(R u87 Z2831 87),Z6574,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u62 Z3173 62) 64),(R Z6843 u92 92),(R u65 Z65 65)⟩,⟨Z813,(R (R Z4570 u32 32) u48 48),Z813,Z813⟩,⟨(R (R Z1436 u32 32) u60 60),(R Z5295 u60 60),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u107 Z2269 107),Z6126,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,Z7002,(R u65 Z226 65)⟩,⟨Z1003,(R Z4846 u60 60),Z1003,Z1003⟩,⟨(R u95 Z1621 95),(R Z5466 u32 32),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u49 Z2502 49),Z6294,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z383,Z3710,(R Z7334 u16 16),Z383⟩,⟨Z1129,Z4996,Z1129,Z1129⟩,⟨(R u45 Z1904 45),(R Z5708 u32 32),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z556 107),Z4096,Z7557,(R u107 Z556 107)⟩,⟨Z1279,(R (R Z5138 u32 32) u78 78),Z1279,Z1279⟩,⟨(R u56 Z2068 56),Z5958,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2856 56),Z6646,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3339,Z6879,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z5341,Z1500,Z1500⟩,⟨(R u45 Z2310 45),Z6178,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z272,Z3547,Z7109,Z272⟩,⟨(R Z1036 u92 92),(R Z4880 u60 60),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1756,(R Z5496 u60 60),Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z6328,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z402,Z3763,(R Z7401 u92 92),Z402⟩,⟨Z1145,Z5030,Z1145,Z1145⟩,⟨Z1964,(R (R Z5746 u48 48) u63 63),Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z6482,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z593,(R Z4214 u32 32),Z7619,Z593⟩,⟨Z1312,(R (R Z5175 u60 60) u78 78),Z1312,Z1312⟩,⟨(R Z2101 u120 120),Z5994,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u62 Z2963 62),Z6696,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3035 107),(R Z6767 u16 16),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R Z4432 u32 32),(R Z7691 u92 92),(R u109 Z664 109)⟩,⟨Z1340,(R Z5219 u60 60),Z1340,Z1340⟩,⟨Z2205,Z6050,Z2205,Z2205⟩⟩,⟨⟨Z166,Z3399,Z6932,Z166⟩,⟨Z936,(R (R Z4758 u32 32) u78 78),Z936,Z936⟩,⟨Z1550,(R Z5387 u60 60),Z1550,Z1550⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6234 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z328,Z3602,Z7227,Z328⟩,⟨Z1095,Z4928,Z1095,Z1095⟩,⟨Z1849,(R Z5624 u63 63),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6376,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3861,(R Z7444 u92 92),Z478⟩,⟨(R u95 (R u87 Z1192 87) 95),(R Z5076 u78 78),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z1990,(R (R (R Z5780 u32 32) u48 48) u60 60),Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R Z6542 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3145 109),Z6809,(R u1 Z37 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4552 u63 63),Z7784,(R (R Z748 u16 16) u31 31)⟩,⟨Z1375,(R Z5268 u32 32),Z1375,Z1375⟩,⟨(R u107 Z2234 107),Z6094,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z189,Z3456,Z6968,Z189⟩,⟨Z991,Z4802,Z991,Z991⟩,⟨(R u95 (R u87 Z1607 87) 95),(R Z5444 u32 32),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R Z2482 u128 128),(R Z6268 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z360,Z3671,(R Z7294 u16 16),Z360⟩,⟨Z1111,Z4958,Z1111,Z1111⟩,⟨Z1879,(R Z5666 u32 32),Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z6414,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4010 u32 32),Z7497,(R Z510 u78 78)⟩,⟨Z1238,(R (R Z5101 u63 63) u78 78),Z1238,Z1238⟩,⟨Z2046,(R (R Z5851 u60 60) u63 63),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6585,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u95 Z3252 95),Z6851,(R u65 Z69 65)⟩,⟨Z823,(R (R Z4579 u32 32) u60 60),Z823,Z823⟩,⟨Z1466,(R (R Z5306 u48 48) u63 63),Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z6148,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3501,Z7006,(R u65 Z239 65)⟩,⟨Z1007,(R Z4858 u63 63),Z1007,Z1007⟩,⟨Z1665,(R (R Z5472 u32 32) u63 63),Z1665,Z1665⟩,⟨(R u113 Z2508 113),Z6302,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z388,Z3716,(R (R Z7358 u16 16) u92 92),Z388⟩,⟨Z1133,Z5003,Z1133,Z1133⟩,⟨(R u109 Z1924 109),(R (R Z5712 u32 32) u48 48),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2675 u120 120),(R Z6456 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z565,(R Z4122 u78 78),Z7573,Z565⟩,⟨Z1287,(R (R Z5148 u32 32) u78 78),Z1287,Z1287⟩,⟨Z2080,Z5970,Z2080,Z2080⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6662,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z6903,(R u65 Z130 65)⟩,⟨Z905,(R Z4684 u60 60),Z905,Z905⟩,⟨(R u95 Z1505 95),(R Z5349 u60 60),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2314 109),Z6186,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z285,Z3557,Z7140,Z285⟩,⟨(R Z1040 u92 92),(R Z4893 u63 63),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1778,(R (R Z5507 u60 60) u63 63),Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z6336,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3793,Z7411,(R u1 Z420 1)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z5041 u63 63),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1968,(R Z5755 u32 32),Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R Z6494 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z612 u92 92),Z4224,Z7634,(R Z612 u92 92)⟩,⟨Z1316,(R (R Z5182 u63 63) u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6008,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2976,Z6716,Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3045 107),Z6779,(R u65 Z24 65)⟩,⟨Z679,(R Z4468 u63 63),Z7703,Z679⟩,⟨Z1350,(R Z5244 u60 60),Z1350,Z1350⟩,⟨(R u43 Z2214 43),Z6058,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z174,Z3417,Z6937,Z174⟩,⟨Z960,Z4769,Z960,Z960⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z5396 u63 63),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6242 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z335,Z3633,(R Z7238 u92 92),Z335⟩,⟨Z1099,Z4939,Z1099,Z1099⟩,⟨Z1856,(R Z5637 u63 63),Z1856,Z1856⟩,⟨Z2575,Z6384,Z2575,Z2575⟩⟩,⟨⟨Z485,Z3874,(R Z7450 u92 92),Z485⟩,⟨Z1201,(R Z5082 u78 78),Z1201,Z1201⟩,⟨Z1994,(R Z5791 u48 48),Z1994,Z1994⟩,⟨Z2787,(R Z6550 u92 92),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3153 u126 126),Z6823,(R u1 Z41 1)⟩,⟨(R u95 Z756 95),(R Z4556 u32 32),Z7792,(R u95 Z756 95)⟩,⟨(R u95 Z1397 95),(R (R Z5272 u32 32) u48 48),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2238 107),(R Z6108 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z193,Z3463,Z6976,Z193⟩,⟨Z995,(R Z4808 u48 48),Z995,Z995⟩,⟨(R u95 Z1611 95),(R Z5451 u60 60),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R Z2486 u128 128),(R Z6276 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z369,Z3679,(R Z7303 u16 16),Z369⟩,⟨Z1115,(R Z4963 u60 60),Z1115,Z1115⟩,⟨Z1884,(R Z5679 u63 63),Z1884,Z1884⟩,⟨Z2626,Z6426,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z522 43),(R Z4040 u60 60),(R Z7522 u92 92),(R u43 Z522 43)⟩,⟨(R Z1253 u120 120),(R (R Z5124 u60 60) u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2052 56),Z5875,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6592,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,Z6863,(R u1 Z89 1)⟩,⟨(R Z827 u78 78),(R (R Z4588 u32 32) u63 63),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1489 u31 31),Z5316,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2277 107),Z6156,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z256,Z3517,Z7027,Z256⟩,⟨Z1018,(R Z4862 u32 32),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5480 u63 63),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6310 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z393,Z3722,(R Z7366 u16 16),Z393⟩,⟨Z1137,(R Z5013 u32 32),Z1137,Z1137⟩,⟨Z1939,(R Z5724 u63 63),Z1939,Z1939⟩,⟨(R Z2680 u120 120),Z6466,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z581,(R (R Z4152 u32 32) u78 78),(R Z7588 u92 92),Z581⟩,⟨Z1304,(R (R (R Z5152 u32 32) u48 48) u78 78),Z1304,Z1304⟩,⟨Z2088,Z5978,Z2088,Z2088⟩,⟨(R u49 Z2911 49),Z6676,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨Z149,Z3373,Z6908,Z149⟩,⟨Z920,(R (R Z4708 u48 48) u63 63),Z920,Z920⟩,⟨Z1519,Z5355,Z1519,Z1519⟩,⟨(R u109 Z2319 109),(R Z6196 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3574,(R Z7177 u16 16),(R Z295 u78 78)⟩,⟨Z1062,(R Z4906 u78 78),Z1062,Z1062⟩,⟨Z1782,(R Z5598 u32 32),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z6344,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,Z7419,(R u65 Z440 65)⟩,⟨(R u87 Z1180 87),(R (R Z5050 u48 48) u63 63),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1975,(R Z5761 u32 32),Z1975,Z1975⟩,⟨Z2734,Z6506,Z2734,Z2734⟩⟩,⟨⟨(R Z616 u92 92),(R Z4252 u63 63),Z7653,(R Z616 u92 92)⟩,⟨Z1320,Z5193,Z1320,Z1320⟩,⟨Z2169,Z6018,Z2169,Z2169⟩,⟨Z2992,Z6726,Z2992,Z2992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2997 u126 126),Z6752,(R u1 Z5 1)⟩,⟨(R u45 Z628 45),(R Z4332 u32 32),Z7658,(R u45 Z628 45)⟩,⟨Z1325,Z5211,Z1325,Z1325⟩,⟨Z2177,Z6036,Z2177,Z2177⟩⟩,⟨⟨Z159,Z3384,(R Z6917 u16 16),Z159⟩,⟨Z926,(R Z4741 u32 32),Z926,Z926⟩,⟨(R u62 Z1529 62),(R Z5370 u60 60),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z300,Z3586,(R Z7192 u92 92),Z300⟩,⟨(R Z1068 u23 23),(R Z4915 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1815 107),(R Z5609 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6358,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3829,Z7430,Z459⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z5064 u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1983,(R Z5768 u32 32),Z1983,Z1983⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6518,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3101 u92 92) u128 128),Z6788,(R u65 Z29 65)⟩,⟨(R Z694 u16 16),(R Z4504 u60 60),(R Z7738 u92 92),(R Z694 u16 16)⟩,⟨(R Z1355 u92 92),(R Z5257 u63 63),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2226 107),Z6074,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z179,Z3434,Z6950,Z179⟩,⟨Z970,(R Z4789 u32 32),Z970,Z970⟩,⟨(R u95 (R u87 Z1600 87) 95),(R (R Z5416 u60 60) u63 63),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6252 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z346 87),Z3652,(R Z7251 u92 92),(R u87 Z346 87)⟩,⟨Z1104,(R Z4949 u60 60),Z1104,Z1104⟩,⟨Z1863,(R (R Z5651 u60 60) u63 63),Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z6394,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z500,Z3879,Z7458,Z500⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R Z5092 u32 32) u78 78),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2018,(R (R Z5810 u48 48) u63 63),Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R Z6560 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z3167 62),Z6833,(R u65 Z62 65)⟩,⟨Z810,(R Z4566 u32 32),Z7844,Z810⟩,⟨Z1427,(R Z5289 u60 60),Z1427,Z1427⟩,⟨(R u43 Z2244 43),Z6118,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z207 1),Z3489,Z6983,(R u1 Z207 1)⟩,⟨Z1000,(R Z4835 u60 60),Z1000,Z1000⟩,⟨(R u95 (R u87 Z1616 87) 95),(R Z5459 u48 48),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u49 Z2495 49),(R Z6286 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3688,(R Z7328 u16 16),(R Z379 u16 16)⟩,⟨Z1126,(R Z4988 u60 60),Z1126,Z1126⟩,⟨Z1889,(R Z5697 u63 63),Z1889,Z1889⟩,⟨Z2662,Z6436,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z548 107),(R Z4082 u32 32),Z7534,(R u107 Z548 107)⟩,⟨Z1275,(R Z5132 u78 78),Z1275,Z1275⟩,⟨(R u56 Z2061 56),(R Z5915 u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2853 56),Z6638,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨Z113,Z3325,Z6872,Z113⟩,⟨(R u49 (R u1 Z850 1) 49),Z4628,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1495 95),(R Z5322 u48 48),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u45 Z2306 45),(R Z6172 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z267,Z3525,(R Z7059 u16 16),Z267⟩,⟨Z1028,Z4869,Z1028,Z1028⟩,⟨Z1745,(R Z5491 u60 60),Z1745,Z1745⟩,⟨(R u113 Z2517 113),Z6322,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z398,Z3739,(R Z7384 u16 16),Z398⟩,⟨Z1142,(R (R Z5020 u32 32) u63 63),Z1142,Z1142⟩,⟨Z1956,(R Z5740 u60 60),Z1956,Z1956⟩,⟨(R u49 Z2700 49),Z6477,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4188 u63 63) u78 78),Z7602,(R Z590 u16 16)⟩,⟨Z1309,(R (R Z5167 u48 48) u78 78),Z1309,Z1309⟩,⟨(R Z2098 u120 120),Z5988,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2942,Z6690,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u107 Z3028 107),Z6758,(R u1 Z16 1)⟩,⟨(R u109 Z657 109),(R Z4429 u32 32),Z7682,(R u109 Z657 109)⟩,⟨Z1332,Z5215,Z1332,Z1332⟩,⟨Z2202,Z6044,Z2202,Z2202⟩⟩,⟨⟨Z163,Z3393,(R Z6925 u16 16),Z163⟩,⟨Z932,(R Z4751 u78 78),Z932,Z932⟩,⟨(R Z1540 u32 32),(R (R Z5377 u32 32) u48 48),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2328 109),Z6220,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z321 u23 23),Z3595,Z7206,(R Z321 u23 23)⟩,⟨Z1077,Z4922,Z1077,Z1077⟩,⟨Z1833,(R (R Z5614 u32 32) u60 60),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6366,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3847,Z7438,Z472⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R Z5072 u63 63) u78 78),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1987,(R (R Z5774 u32 32) u48 48),Z1987,Z1987⟩,⟨Z2779,(R Z6533 u92 92),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3105,Z6800,(R u65 Z34 65)⟩,⟨Z724,(R Z4516 u32 32),Z7779,Z724⟩,⟨Z1360,(R Z5263 u48 48),Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z6086,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z186,Z3452,Z6965,Z186⟩,⟨Z986,(R Z4798 u63 63),Z986,Z986⟩,⟨(R u95 Z1604 95),Z5436,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6258 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z356,Z3658,Z7263,Z356⟩,⟨Z1108,Z4955,Z1108,Z1108⟩,⟨Z1875,(R Z5663 u32 32),Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6406,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3980 u78 78),Z7483,(R Z507 u78 78)⟩,⟨(R u87 Z1232 87),(R Z5096 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2032,(R Z5827 u63 63),Z2032,Z2032⟩,⟨(R u87 Z2833 87),Z6578,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 Z3176 62),(R Z6844 u92 92),(R u65 Z66 65)⟩,⟨Z820,(R (R Z4571 u32 32) u48 48),Z820,Z820⟩,⟨(R Z1437 u60 60),(R Z5297 u63 63),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2270 107),(R Z6130 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,Z7003,(R u65 Z227 65)⟩,⟨Z1004,(R Z4848 u63 63),Z1004,Z1004⟩,⟨(R u95 Z1653 95),(R Z5467 u32 32),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u49 Z2505 49),Z6296,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z384,Z3712,(R Z7339 u16 16),Z384⟩,⟨Z1130,(R Z4999 u60 60),Z1130,Z1130⟩,⟨(R u45 Z1905 45),(R Z5709 u32 32),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2669,Z6450,Z2669,Z2669⟩⟩,⟨⟨(R u107 Z557 107),Z4100,Z7569,(R u107 Z557 107)⟩,⟨Z1281,(R (R Z5143 u48 48) u78 78),Z1281,Z1281⟩,⟨Z2076,Z5960,Z2076,Z2076⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6654,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3343,Z6892,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4656 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1501,(R Z5342 u32 32),Z1501,Z1501⟩,⟨(R u45 Z2311 45),Z6180,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z273,Z3550,Z7119,Z273⟩,⟨(R Z1037 u92 92),(R Z4882 u63 63),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1768,(R Z5498 u63 63),Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z6330,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z403,Z3769,Z7402,Z403⟩,⟨Z1146,(R Z5033 u60 60),Z1146,Z1146⟩,⟨Z1965,(R (R Z5751 u60 60) u63 63),Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z6484,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z596,(R Z4215 u32 32),Z7623,Z596⟩,⟨Z1313,(R (R Z5177 u63 63) u78 78),Z1313,Z1313⟩,⟨Z2102,Z5996,Z2102,Z2102⟩,⟨(R u62 Z2965 62),Z6702,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3037 107),(R Z6770 u16 16),(R u65 Z21 65)⟩,⟨(R Z665 u78 78),Z4440,(R Z7694 u92 92),(R Z665 u78 78)⟩,⟨Z1341,(R Z5221 u63 63),Z1341,Z1341⟩,⟨Z2206,Z6052,Z2206,Z2206⟩⟩,⟨⟨Z167,Z3412,Z6933,Z167⟩,⟨(R Z957 u23 23),(R (R Z4763 u48 48) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1556,(R Z5389 u63 63),Z1556,Z1556⟩,⟨(R u45 Z2336 45),(R Z6236 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u87 Z329 87),Z3613,(R Z7228 u92 92),(R u87 Z329 87)⟩,⟨Z1096,(R Z4934 u60 60),Z1096,Z1096⟩,⟨Z1850,(R Z5629 u60 60),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z480,Z3866,(R Z7447 u92 92),Z480⟩,⟨(R u87 Z1193 87),(R (R Z5078 u32 32) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1991,(R (R (R Z5782 u32 32) u48 48) u63 63),Z1991,Z1991⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6544 u92 92),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3147 109),Z6812,(R u1 Z38 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4553 u32 32),Z7787,(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1381 u31 31),(R Z5269 u32 32),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2235 107),Z6096,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z190,Z3458,Z6969,Z190⟩,⟨Z992,(R Z4803 u32 32),Z992,Z992⟩,⟨(R u95 Z1608 95),Z5445,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨Z2483,(R Z6270 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z363,Z3672,(R Z7295 u16 16),Z363⟩,⟨Z1112,Z4959,Z1112,Z1112⟩,⟨Z1880,(R (R Z5667 u32 32) u48 48),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4012 u32 32),Z7503,(R Z511 u78 78)⟩,⟨Z1239,(R Z5115 u78 78),Z1239,Z1239⟩,⟨Z2048,(R (R Z5856 u48 48) u63 63),Z2048,Z2048⟩,⟨(R u56 Z2844 56),Z6586,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u95 Z3255 95),Z6852,(R u65 Z70 65)⟩,⟨(R Z824 u78 78),(R (R Z4580 u32 32) u60 60),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1471,(R (R Z5311 u60 60) u63 63),Z1471,Z1471⟩,⟨(R u107 Z2274 107),Z6150,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z244,Z3503,Z7007,Z244⟩,⟨Z1008,(R Z4859 u32 32),Z1008,Z1008⟩,⟨(R (R Z1677 u92 92) u128 128),Z5475,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),Z6304,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z390,Z3718,(R Z7363 u16 16),Z390⟩,⟨Z1134,(R Z5009 u60 60),Z1134,Z1134⟩,⟨(R u109 Z1925 109),(R (R Z5714 u32 32) u60 60),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2676 u120 120),Z6457,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z568,(R Z4124 u78 78),Z7574,Z568⟩,⟨Z1290,(R (R Z5149 u32 32) u78 78),Z1290,Z1290⟩,⟨Z2082,Z5972,Z2082,Z2082⟩,⟨(R u56 Z2863 56),Z6664,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z6904,Z139⟩,⟨Z906,(R Z4692 u63 63),Z906,Z906⟩,⟨(R u95 Z1506 95),(R Z5351 u63 63),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2315 109),Z6188,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z289,Z3559,Z7141,Z289⟩,⟨(R Z1041 u92 92),(R (R Z4897 u48 48) u63 63),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1779,(R Z5588 u32 32),Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z6338,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3794,Z7414,(R u1 Z423 1)⟩,⟨(R u87 Z1177 87),(R Z5042 u48 48),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1969,(R (R Z5756 u32 32) u48 48),Z1969,Z1969⟩,⟨(R u113 Z2725 113),(R Z6496 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z613,Z4228,Z7639,Z613⟩,⟨Z1317,(R (R (R Z5184 u48 48) u60 60) u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6012,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2986,Z6719,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3047,Z6781,(R u65 Z25 65)⟩,⟨Z688,(R Z4474 u32 32),(R Z7734 u92 92),Z688⟩,⟨Z1351,(R Z5246 u63 63),Z1351,Z1351⟩,⟨(R u43 Z2216 43),Z6060,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z175,Z3418,Z6940,Z175⟩,⟨(R Z962 u23 23),(R Z4774 u32 32),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5398 u48 48),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 Z2356 109),(R Z6244 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3635,Z7239,(R u87 Z336 87)⟩,⟨Z1100,Z4941,Z1100,Z1100⟩,⟨Z1858,(R Z5638 u48 48),Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z488,Z3875,(R Z7451 u92 92),Z488⟩,⟨Z1213,(R (R Z5085 u60 60) u78 78),Z1213,Z1213⟩,⟨Z1995,(R Z5795 u63 63),Z1995,Z1995⟩,⟨(R u56 Z2790 56),(R Z6552 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u62 Z3159 62) 64),Z6824,(R u1 Z42 1)⟩,⟨(R u95 Z758 95),(R Z4558 u32 32),Z7794,(R u95 Z758 95)⟩,⟨(R Z1410 u92 92),(R (R Z5274 u32 32) u60 60),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),Z6110,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z194,Z3464,Z6977,Z194⟩,⟨Z996,(R Z4810 u60 60),Z996,Z996⟩,⟨(R u95 (R u87 Z1612 87) 95),(R Z5453 u63 63),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u49 Z2490 49),(R Z6278 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z372,Z3680,(R Z7311 u16 16),Z372⟩,⟨Z1122,(R Z4965 u63 63),Z1122,Z1122⟩,⟨Z1885,(R Z5686 u63 63),Z1885,Z1885⟩,⟨Z2628,Z6428,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z531 43),(R Z4046 u63 63),(R Z7526 u92 92),(R u43 Z531 43)⟩,⟨Z1254,(R (R Z5126 u63 63) u78 78),Z1254,Z1254⟩,⟨Z2053,Z5879,Z2053,Z2053⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6593,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,Z6864,(R u1 Z91 1)⟩,⟨(R Z829 u78 78),(R Z4612 u60 60),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1490 u31 31),(R Z5317 u32 32),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2278 107),Z6158,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z258,Z3519,Z7028,Z258⟩,⟨Z1019,(R (R Z4863 u32 32) u48 48),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5482,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6312 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z394,Z3733,(R Z7367 u16 16),Z394⟩,⟨Z1138,(R Z5014 u32 32),Z1138,Z1138⟩,⟨Z1943,(R Z5729 u60 60),Z1943,Z1943⟩,⟨Z2681,Z6468,Z2681,Z2681⟩⟩,⟨⟨(R Z586 u16 16),(R Z4160 u78 78),Z7598,(R Z586 u16 16)⟩,⟨Z1305,(R (R (R Z5154 u32 32) u60 60) u78 78),Z1305,Z1305⟩,⟨Z2090,Z5980,Z2090,Z2090⟩,⟨(R u113 Z2921 113),Z6678,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z150,Z3375,Z6910,Z150⟩,⟨Z921,(R (R Z4728 u60 60) u63 63),Z921,Z921⟩,⟨Z1525,Z5357,Z1525,Z1525⟩,⟨(R u109 Z2320 109),Z6198,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z296,Z3575,(R Z7179 u16 16),Z296⟩,⟨(R Z1063 u23 23),(R Z4908 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1784,(R Z5603 u48 48),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z6350,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3823,Z7420,(R u65 Z443 65)⟩,⟨(R u87 Z1181 87),(R (R Z5055 u60 60) u63 63),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1976,(R Z5762 u32 32),Z1976,Z1976⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6508,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4276 u32 32),Z7654,(R Z617 u92 92)⟩,⟨Z1321,(R Z5198 u32 32),Z1321,Z1321⟩,⟨Z2170,Z6020,Z2170,Z2170⟩,⟨(R Z2993 u126 126),Z6727,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2998 u126 126),Z6753,(R u1 Z8 1)⟩,⟨(R u45 Z631 45),Z4340,Z7669,(R u45 Z631 45)⟩,⟨Z1326,(R Z5212 u32 32),Z1326,Z1326⟩,⟨Z2178,(R Z6038 u16 16),Z2178,Z2178⟩⟩,⟨⟨Z160,Z3385,(R Z6919 u16 16),Z160⟩,⟨Z927,Z4743,Z927,Z927⟩,⟨(R u62 Z1537 62),(R Z5374 u32 32),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u109 Z2325 109),Z6214,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z305,Z3589,Z7193,Z305⟩,⟨(R u87 Z1070 87),(R (R Z4918 u60 60) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1819 107),(R Z5610 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6360,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z460,Z3830,Z7432,Z460⟩,⟨(R u87 Z1186 87),(R Z5066 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1984,(R (R Z5769 u32 32) u48 48),Z1984,Z1984⟩,⟨(R u56 Z2750 56),Z6520,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3102 u92 92),Z6789,(R u65 Z30 65)⟩,⟨(R Z695 u16 16),(R Z4512 u63 63),(R Z7739 u92 92),(R Z695 u16 16)⟩,⟨(R Z1356 u92 92),(R Z5258 u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2227 107),Z6076,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z181,Z3436,Z6959,Z181⟩,⟨(R u87 Z979 87),Z4790,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u95 Z1601 95),(R Z5433 u32 32),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6254 u16 16) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z348,Z3653,(R Z7255 u92 92),Z348⟩,⟨Z1105,(R Z4951 u63 63),Z1105,Z1105⟩,⟨Z1866,(R Z5653 u32 32),Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6396,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z501,Z3881,Z7459,Z501⟩,⟨(R u87 Z1228 87),(R Z5093 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2020,(R (R Z5815 u60 60) u63 63),Z2020,Z2020⟩,⟨(R u87 Z2829 87),(R Z6562 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u62 Z3169 62) 64),(R Z6839 u92 92),(R u65 Z63 65)⟩,⟨Z811,(R Z4568 u32 32),Z7846,Z811⟩,⟨(R Z1434 u32 32),(R Z5291 u63 63),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u43 Z2246 43),Z6122,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3491,(R Z6992 u92 92),(R u65 Z221 65)⟩,⟨Z1001,(R Z4837 u63 63),Z1001,Z1001⟩,⟨(R u95 Z1617 95),(R Z5464 u32 32),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u49 Z2496 49),(R Z6287 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z380,Z3707,(R Z7330 u16 16),Z380⟩,⟨Z1127,(R Z4990 u63 63),Z1127,Z1127⟩,⟨Z1890,(R (R Z5701 u48 48) u63 63),Z1890,Z1890⟩,⟨Z2663,Z6438,Z2663,Z2663⟩⟩,⟨⟨(R u107 Z551 107),(R Z4084 u32 32),Z7535,(R u107 Z551 107)⟩,⟨Z1276,(R (R Z5135 u60 60) u78 78),Z1276,Z1276⟩,⟨Z2062,Z5954,Z2062,Z2062⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6640,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3326,Z6874,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4640 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1496 95),(R Z5324 u60 60),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2308 45),Z6174,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z268,Z3545,Z7073,Z268⟩,⟨Z1031,(R Z4875 u63 63),Z1031,Z1031⟩,⟨Z1754,(R Z5493 u63 63),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6324,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z399,Z3741,(R Z7388 u16 16),Z399⟩,⟨Z1143,(R Z5026 u60 60),Z1143,Z1143⟩,⟨Z1959,(R Z5742 u63 63),Z1959,Z1959⟩,⟨(R u113 Z2708 113),Z6478,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4212,Z7603,(R Z591 u16 16)⟩,⟨Z1310,(R (R Z5169 u60 60) u78 78),Z1310,Z1310⟩,⟨(R Z2099 u120 120),(R Z5990 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3031 107),Z6760,(R u1 Z18 1)⟩,⟨(R u109 Z659 109),(R Z4430 u32 32),Z7683,(R u109 Z659 109)⟩,⟨Z1338,Z5216,Z1338,Z1338⟩,⟨Z2203,Z6046,Z2203,Z2203⟩⟩,⟨⟨Z164,Z3394,(R Z6928 u16 16),Z164⟩,⟨Z933,(R Z4752 u78 78),Z933,Z933⟩,⟨Z1546,(R (R Z5379 u32 32) u60 60),Z1546,Z1546⟩,⟨Z2329,Z6222,Z2329,Z2329⟩⟩,⟨⟨(R Z323 u23 23),Z3598,Z7215,(R Z323 u23 23)⟩,⟨(R u87 Z1084 87),Z4926,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1837,(R (R Z5616 u32 32) u63 63),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6368,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3849,Z7441,Z475⟩,⟨(R u87 Z1190 87),(R Z5073 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1988,(R (R Z5776 u32 32) u60 60),Z1988,Z1988⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6534 u92 92),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(R u62 (R u45 Z3115 45) 62),Z6801,Z35⟩,⟨(R Z746 u16 16),Z4528,Z7782,(R Z746 u16 16)⟩,⟨Z1362,(R Z5265 u60 60),Z1362,Z1362⟩,⟨(R u107 Z2232 107),Z6090,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z187,Z3454,Z6966,Z187⟩,⟨Z989,Z4800,Z989,Z989⟩,⟨(R u95 Z1605 95),(R Z5442 u63 63),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2476,(R Z6260 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z357,Z3660,Z7279,Z357⟩,⟨Z1109,(R Z4956 u32 32),Z1109,Z1109⟩,⟨Z1876,(R Z5664 u32 32),Z1876,Z1876⟩,⟨(R u113 Z2605 113),(R Z6410 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3984,Z7484,(R Z508 u78 78)⟩,⟨(R u87 Z1233 87),(R (R Z5097 u48 48) u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2043,(R (R Z5836 u60 60) u63 63),Z2043,Z2043⟩,⟨(R Z2834 u120 120),Z6582,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u62 Z3177 62),Z6849,(R u65 Z67 65)⟩,⟨Z821,(R (R Z4572 u32 32) u48 48),Z821,Z821⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5298 u48 48),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u107 Z2271 107),(R Z6132 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3498,Z7004,(R u65 Z231 65)⟩,⟨Z1005,(R Z4849 u32 32),Z1005,Z1005⟩,⟨(R u95 Z1654 95),(R (R Z5468 u32 32) u48 48),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u113 Z2506 113),Z6298,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z386,Z3713,(R Z7344 u16 16),Z386⟩,⟨Z1131,(R Z5001 u63 63),Z1131,Z1131⟩,⟨Z1913,(R Z5710 u32 32),Z1913,Z1913⟩,⟨Z2670,Z6452,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z558 107),(R Z4112 u60 60),Z7571,(R u107 Z558 107)⟩,⟨Z1283,(R (R Z5145 u60 60) u78 78),Z1283,Z1283⟩,⟨Z2077,Z5962,Z2077,Z2077⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6658,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R Z6901 u16 16),(R u65 Z126 65)⟩,⟨Z883,(R Z4664 u60 60),Z883,Z883⟩,⟨(R u95 Z1503 95),Z5343,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2312 45),Z6182,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z276,Z3553,(R Z7128 u92 92),Z276⟩,⟨Z1038,(R Z4888 u63 63),Z1038,Z1038⟩,⟨Z1774,(R (R Z5500 u48 48) u60 60),Z1774,Z1774⟩,⟨Z2522,Z6332,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3773,Z7406,Z406⟩,⟨Z1147,(R Z5035 u63 63),Z1147,Z1147⟩,⟨Z1966,(R Z5753 u32 32),Z1966,Z1966⟩,⟨(R u113 Z2718 113),Z6486,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z602,(R Z4216 u32 32),Z7624,Z602⟩,⟨Z1314,(R (R Z5178 u48 48) u78 78),Z1314,Z1314⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6002,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2970 u60 60),Z6704,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3042 107),(R Z6773 u16 16),(R u65 Z22 65)⟩,⟨Z676,Z4444,(R Z7695 u92 92),Z676⟩,⟨Z1342,(R Z5237 u32 32),Z1342,Z1342⟩,⟨(R u43 Z2212 43),Z6054,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z172,Z3413,Z6934,Z172⟩,⟨(R Z958 u23 23),(R (R Z4765 u60 60) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1566 u78 78),Z5391,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6238 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z331,Z3620,Z7229,Z331⟩,⟨Z1097,(R Z4936 u63 63),Z1097,Z1097⟩,⟨Z1852,(R Z5631 u63 63),Z1852,Z1852⟩,⟨(R u113 Z2558 113),Z6380,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z483,Z3868,(R Z7448 u92 92),Z483⟩,⟨(R u95 (R u87 Z1194 87) 95),(R Z5079 u78 78),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z1992,(R (R (R Z5787 u32 32) u60 60) u63 63),Z1992,Z1992⟩,⟨(R Z2785 u126 126),(R Z6546 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3150 109),Z6814,(R u1 Z39 1)⟩,⟨Z751,(R Z4554 u32 32),Z7788,Z751⟩,⟨(R Z1382 u31 31),(R Z5270 u32 32),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2236 107),Z6102,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z191,Z3460,Z6973,Z191⟩,⟨Z993,Z4805,Z993,Z993⟩,⟨(R u95 (R u87 Z1609 87) 95),Z5448,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R Z2484 u128 128),(R Z6272 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z365,Z3674,(R Z7296 u16 16),Z365⟩,⟨Z1113,Z4960,Z1113,Z1113⟩,⟨Z1882,(R (R Z5669 u32 32) u60 60),Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z6422,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z4020,Z7508,Z512⟩,⟨Z1241,(R (R Z5117 u32 32) u78 78),Z1241,Z1241⟩,⟨Z2049,(R (R Z5861 u60 60) u63 63),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6588,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3258 u128 128),Z6853,(R u65 Z71 65)⟩,⟨(R Z825 u78 78),(R (R Z4585 u32 32) u63 63),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1483,Z5314,Z1483,Z1483⟩,⟨(R u107 Z2275 107),Z6152,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z247,Z3505,Z7018,Z247⟩,⟨Z1009,(R Z4860 u32 32),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5476 u48 48),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6306,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z391,Z3719,(R Z7364 u16 16),Z391⟩,⟨Z1135,(R Z5011 u63 63),Z1135,Z1135⟩,⟨(R u109 Z1930 109),(R (R Z5716 u32 32) u63 63),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u120 120),Z6458,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z573,(R Z4143 u78 78),Z7575,Z573⟩,⟨Z1301,(R (R Z5150 u32 32) u78 78),Z1301,Z1301⟩,⟨Z2084,Z5974,Z2084,Z2084⟩,⟨(R u49 Z2902 49),Z6666,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z6905,Z141⟩,⟨Z907,(R (R Z4705 u48 48) u63 63),Z907,Z907⟩,⟨(R u95 Z1507 95),Z5352,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2316 109),Z6190,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z292,Z3561,(R Z7173 u16 16),Z292⟩,⟨Z1042,(R (R Z4902 u60 60) u63 63),Z1042,Z1042⟩,⟨Z1780,Z5590,Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z6340,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3797,Z7417,(R u65 Z434 65)⟩,⟨(R u87 Z1178 87),(R Z5044 u60 60),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1972,(R (R Z5758 u32 32) u60 60),Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z6497,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z614 u92 92),Z4232,(R Z7643 u92 92),(R Z614 u92 92)⟩,⟨Z1318,(R (R (R Z5186 u48 48) u63 63) u78 78),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6014,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2987,Z6722,Z2987,Z2987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3080,(R Z6783 u92 92),(R u65 Z26 65)⟩,⟨Z689,(R Z4476 u32 32),(R Z7735 u92 92),Z689⟩,⟨Z1352,Z5247,Z1352,Z1352⟩,⟨(R u43 Z2223 43),(R Z6062 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z176,Z3420,Z6941,Z176⟩,⟨(R u87 Z967 87),(R Z4781 u60 60),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5405 u60 60),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2357 109),(R Z6246 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u87 Z340 87),Z3637,Z7242,(R u87 Z340 87)⟩,⟨Z1101,(R Z4942 u32 32),Z1101,Z1101⟩,⟨Z1859,(R Z5640 u60 60),Z1859,Z1859⟩,⟨(R u49 Z2586 49),Z6388,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z489,Z3876,Z7455,Z489⟩,⟨(R u56 Z1214 56),(R (R Z5087 u63 63) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1996,(R Z5799 u60 60),Z1996,Z1996⟩,⟨(R u56 Z2793 56),(R Z6554 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u62 Z3160 62) 64),Z6825,(R u1 Z43 1)⟩,⟨Z772,(R Z4560 u32 32),Z7819,Z772⟩,⟨Z1415,(R (R Z5276 u32 32) u63 63),Z1415,Z1415⟩,⟨(R u107 Z2240 107),Z6112,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3465,Z6978,(R u1 Z195 1)⟩,⟨Z997,(R Z4812 u63 63),Z997,Z997⟩,⟨(R u95 (R u87 Z1613 87) 95),(R Z5454 u32 32),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u49 Z2491 49),(R Z6280 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3682,(R Z7320 u16 16),(R Z375 u16 16)⟩,⟨Z1123,(R Z4981 u32 32),Z1123,Z1123⟩,⟨Z1886,Z5687,Z1886,Z1886⟩,⟨(R u56 Z2640 56),Z6430,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4048 u63 63),(R Z7527 u92 92),(R u107 Z542 107)⟩,⟨Z1255,(R Z5127 u78 78),Z1255,Z1255⟩,⟨(R u56 Z2055 56),Z5895,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2850 56),Z6594,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,Z6869,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4620 u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1492 u31 31),Z5318,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2299 45),Z6160,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z261,Z3521,Z7031,Z261⟩,⟨Z1022,(R (R Z4865 u32 32) u60 60),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5485 u60 60),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z6313,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z395,Z3735,(R Z7368 u16 16),Z395⟩,⟨Z1139,(R Z5015 u32 32),Z1139,Z1139⟩,⟨Z1949,(R Z5731 u63 63),Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z6470,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4164 u78 78),Z7599,(R Z587 u16 16)⟩,⟨Z1306,(R (R (R Z5156 u32 32) u63 63) u78 78),Z1306,Z1306⟩,⟨Z2093,Z5982,Z2093,Z2093⟩,⟨(R u113 Z2924 113),Z6680,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z151,Z3376,Z6911,Z151⟩,⟨Z922,(R Z4733 u78 78),Z922,Z922⟩,⟨(R u62 Z1526 62),(R Z5360 u60 60),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u109 Z2321 109),Z6199,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3581,(R Z7184 u16 16),(R Z297 u78 78)⟩,⟨(R Z1064 u23 23),(R Z4910 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z1789 43),(R Z5605 u60 60),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z6352,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3825,Z7425,(R u65 Z446 65)⟩,⟨(R u95 (R u87 Z1182 87) 95),(R Z5057 u78 78),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1979,(R (R Z5763 u32 32) u48 48),Z1979,Z1979⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6510,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z618,(R Z4329 u32 32),Z7655,Z618⟩,⟨Z1322,Z5199,Z1322,Z1322⟩,⟨Z2173,Z6022,Z2173,Z2173⟩,⟨(R Z2994 u126 126),Z6739,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2999,Z6755,(R u1 Z9 1)⟩,⟨(R u45 Z634 45),Z4344,Z7678,(R u45 Z634 45)⟩,⟨Z1327,Z5213,Z1327,Z1327⟩,⟨Z2180,(R Z6040 u16 16),Z2180,Z2180⟩⟩,⟨⟨Z161,Z3388,(R Z6920 u16 16),Z161⟩,⟨Z930,(R Z4748 u60 60),Z930,Z930⟩,⟨(R u62 Z1538 62),(R Z5375 u32 32),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u109 Z2326 109),Z6216,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z307,Z3591,Z7196,Z307⟩,⟨(R u87 Z1071 87),(R (R Z4920 u63 63) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1827 107),(R Z5611 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6362 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,Z3842,(R Z7434 u92 92),Z466⟩,⟨(R u87 Z1187 87),(R Z5067 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1985,(R (R Z5771 u32 32) u60 60),Z1985,Z1985⟩,⟨(R u62 Z2754 62),Z6522,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3103 u92 92) u128 128),(R Z6796 u92 92),(R u65 Z31 65)⟩,⟨Z696,(R Z4514 u32 32),Z7776,Z696⟩,⟨(R Z1357 u92 92),Z5260,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2228 107),Z6082,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z184,Z3439,Z6962,Z184⟩,⟨(R u87 Z980 87),(R Z4794 u48 48),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u95 Z1602 95),Z5434,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6256 u16 16) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z353,Z3654,Z7261,Z353⟩,⟨Z1106,Z4953,Z1106,Z1106⟩,⟨Z1869,Z5655,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6402,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z505,Z3976,Z7475,Z505⟩,⟨(R u87 Z1229 87),(R Z5094 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2021,(R Z5822 u63 63),Z2021,Z2021⟩,⟨Z2830,(R Z6564 u92 92),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 (R u62 Z3171 62) 64),(R Z6842 u92 92),(R u65 Z64 65)⟩,⟨Z812,(R (R Z4569 u32 32) u48 48),Z7849,Z812⟩,⟨(R (R Z1435 u32 32) u60 60),Z5292,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u43 Z2251 43),Z6124,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3493,(R Z6997 u92 92),(R u65 Z225 65)⟩,⟨Z1002,(R Z4839 u32 32),Z1002,Z1002⟩,⟨(R u95 (R u87 Z1618 87) 95),(R Z5465 u32 32),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u49 Z2499 49),(R Z6288 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z381,Z3708,(R (R Z7333 u16 16) u92 92),Z381⟩,⟨Z1128,(R Z4992 u32 32),Z1128,Z1128⟩,⟨(R u45 Z1892 45),(R (R Z5706 u60 60) u63 63),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z6440,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z554 107),Z4092,Z7536,(R u107 Z554 107)⟩,⟨Z1278,(R (R Z5137 u63 63) u78 78),Z1278,Z1278⟩,⟨(R u56 Z2065 56),Z5956,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6642,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,Z6878,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4648 u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1497,(R Z5326 u63 63),Z1497,Z1497⟩,⟨(R u45 Z2309 45),Z6176,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z270,Z3546,Z7086,Z270⟩,⟨Z1034,Z4876,Z1034,Z1034⟩,⟨Z1755,(R Z5494 u48 48),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6326,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z400,Z3756,(R Z7393 u16 16),Z400⟩,⟨Z1144,(R Z5028 u63 63),Z1144,Z1144⟩,⟨Z1962,(R (R Z5744 u48 48) u60 60),Z1962,Z1962⟩,⟨(R u113 Z2712 113),Z6480,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z592,(R Z4213 u32 32),Z7614,Z592⟩,⟨Z1311,(R (R Z5171 u63 63) u78 78),Z1311,Z1311⟩,⟨(R Z2100 u120 120),(R Z5992 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u62 Z2952 62),Z6694,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3033 107),Z6761,(R u65 Z19 65)⟩,⟨(R u109 Z663 109),(R Z4431 u32 32),(R Z7688 u92 92),(R u109 Z663 109)⟩,⟨Z1339,(R Z5217 u48 48),Z1339,Z1339⟩,⟨Z2204,Z6048,Z2204,Z2204⟩⟩,⟨⟨Z165,Z3395,(R Z6930 u16 16),Z165⟩,⟨Z934,(R Z4753 u78 78),Z934,Z934⟩,⟨Z1547,(R (R Z5381 u32 32) u63 63),Z1547,Z1547⟩,⟨(R u45 Z2334 45),Z6226,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z326 u23 23),Z3601,Z7218,(R Z326 u23 23)⟩,⟨Z1093,(R Z4927 u32 32),Z1093,Z1093⟩,⟨Z1841,(R Z5622 u60 60),Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z6374,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z477,Z3854,Z7442,Z477⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z5075 u78 78),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1989,(R (R Z5778 u32 32) u63 63),Z1989,Z1989⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6536 u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3143 109),Z6802,(R u1 Z36 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4544 u60 60),Z7783,(R (R Z747 u16 16) u31 31)⟩,⟨Z1364,(R Z5267 u63 63),Z1364,Z1364⟩,⟨(R u107 Z2233 107),Z6092,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z188,Z3455,Z6967,Z188⟩,⟨Z990,Z4801,Z990,Z990⟩,⟨(R u95 (R u87 Z1606 87) 95),Z5443,(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨Z2479,(R Z6266 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z359,Z3665,Z7287,Z359⟩,⟨Z1110,Z4957,Z1110,Z1110⟩,⟨Z1877,(R Z5665 u32 32),Z1877,Z1877⟩,⟨(R u113 Z2612 113),(R Z6412 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z509,Z4008,Z7492,Z509⟩,⟨(R u87 Z1235 87),(R (R Z5099 u60 60) u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2044,(R Z5842 u63 63),Z2044,Z2044⟩,⟨(R u56 Z2841 56),Z6584,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u62 Z3183 62),Z6850,(R u65 Z68 65)⟩,⟨Z822,(R (R Z4577 u32 32) u60 60),Z822,Z822⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5302 u63 63),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u107 Z2272 107),Z6134,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,Z7005,(R u65 Z237 65)⟩,⟨Z1006,(R Z4856 u60 60),Z1006,Z1006⟩,⟨(R u95 Z1659 95),(R (R Z5470 u32 32) u60 60),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u113 Z2507 113),Z6300,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z387,Z3715,(R (R Z7353 u16 16) u92 92),Z387⟩,⟨Z1132,(R Z5002 u32 32),Z1132,Z1132⟩,⟨(R u109 Z1918 109),(R Z5711 u32 32),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2674,(R Z6454 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z559,(R Z4120 u63 63),Z7572,Z559⟩,⟨Z1286,(R (R Z5147 u63 63) u78 78),Z1286,Z1286⟩,⟨Z2079,(R Z5966 u16 16),Z2079,Z2079⟩,⟨(R u56 Z2859 56),Z6660,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3352,Z6902,(R u65 Z128 65)⟩,⟨Z904,(R Z4672 u63 63),Z904,Z904⟩,⟨(R u95 Z1504 95),Z5346,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2313 109),Z6184,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z283,Z3555,Z7139,Z283⟩,⟨(R Z1039 u92 92),(R Z4891 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1775,(R (R Z5502 u48 48) u63 63),Z1775,Z1775⟩,⟨(R u49 Z2523 49),Z6334,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,Z7407,(R u1 Z414 1)⟩,⟨(R u87 Z1175 87),(R Z5039 u60 60),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1967,(R Z5754 u32 32),Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6488,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z609,Z4220,(R Z7633 u92 92),Z609⟩,⟨Z1315,(R (R Z5180 u60 60) u78 78),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6006,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2975,Z6714,Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3044 107),(R Z6775 u16 16),(R u65 Z23 65)⟩,⟨Z677,(R Z4466 u63 63),Z7702,Z677⟩,⟨Z1343,Z5239,Z1343,Z1343⟩,⟨(R u43 Z2213 43),Z6056,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z173,Z3415,(R Z6936 u92 92),Z173⟩,⟨(R Z959 u23 23),(R (R Z4767 u63 63) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1567 u126 126),(R Z5394 u60 60),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u45 Z2338 45),(R Z6240 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u87 Z332 87),Z3632,Z7234,(R u87 Z332 87)⟩,⟨Z1098,Z4937,Z1098,Z1098⟩,⟨Z1853,(R Z5635 u60 60),Z1853,Z1853⟩,⟨Z2574,Z6382,Z2574,Z2574⟩⟩,⟨⟨Z484,Z3873,(R Z7449 u92 92),Z484⟩,⟨(R u87 Z1197 87),(R Z5080 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1993,Z5789,Z1993,Z1993⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6548 u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3151 109),Z6820,(R u1 Z40 1)⟩,⟨(R u95 Z753 95),(R Z4555 u32 32),Z7791,(R u95 Z753 95)⟩,⟨(R Z1383 u31 31),(R Z5271 u32 32),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2237 107),(R Z6106 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z192,Z3462,Z6975,Z192⟩,⟨Z994,Z4807,Z994,Z994⟩,⟨(R u95 Z1610 95),(R Z5449 u48 48),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R Z2485 u128 128),(R Z6274 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z366,Z3675,(R Z7298 u16 16),Z366⟩,⟨Z1114,(R Z4961 u48 48),Z1114,Z1114⟩,⟨Z1883,(R (R Z5671 u32 32) u63 63),Z1883,Z1883⟩,⟨(R u113 Z2617 113),Z6424,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4024,Z7513,(R u43 Z519 43)⟩,⟨Z1244,(R Z5121 u78 78),Z1244,Z1244⟩,⟨Z2050,(R (R (R Z5867 u48 48) u60 60) u63 63),Z2050,Z2050⟩,⟨(R u56 Z2847 56),Z6590,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z6854,Z88⟩,⟨(R Z826 u78 78),(R (R Z4586 u32 32) u63 63),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1484,Z5315,Z1484,Z1484⟩,⟨(R u107 Z2276 107),Z6154,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z249,Z3506,Z7023,Z249⟩,⟨Z1016,(R Z4861 u32 32),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5478 u60 60),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),Z6308,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z392,Z3721,(R Z7365 u16 16),Z392⟩,⟨Z1136,(R Z5012 u32 32),Z1136,Z1136⟩,⟨(R u109 Z1931 109),(R Z5722 u60 60),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u120 120),Z6460,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z579,(R (R Z4150 u32 32) u78 78),Z7576,Z579⟩,⟨Z1302,(R (R Z5151 u32 32) u78 78),Z1302,Z1302⟩,⟨Z2086,Z5976,Z2086,Z2086⟩,⟨(R u49 Z2904 49),Z6674,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩⟩,⟨⟨⟨Z148,Z3372,Z6906,Z148⟩,⟨Z908,(R (R Z4706 u48 48) u63 63),Z908,Z908⟩,⟨Z1517,(R Z5353 u32 32),Z1517,Z1517⟩,⟨(R u109 Z2317 109),(R Z6194 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3566,(R Z7175 u16 16),(R Z294 u78 78)⟩,⟨Z1051,(R Z4905 u78 78),Z1051,Z1051⟩,⟨Z1781,(R Z5597 u63 63),Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z6342,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,Z7418,(R u65 Z437 65)⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z5046 u63 63),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1973,(R (R Z5760 u32 32) u63 63),Z1973,Z1973⟩,⟨Z2731,Z6498,Z2731,Z2731⟩⟩,⟨⟨(R Z615 u92 92),(R Z4244 u60 60),(R Z7648 u92 92),(R Z615 u92 92)⟩,⟨Z1319,(R (R (R Z5191 u60 60) u63 63) u78 78),Z1319,Z1319⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨Z2988,Z6725,Z2988,Z2988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3099 u128 128),Z6784,(R u65 Z27 65)⟩,⟨(R Z692 u16 16),Z4484,(R Z7736 u92 92),(R Z692 u16 16)⟩,⟨Z1353,(R Z5248 u32 32),Z1353,Z1353⟩,⟨(R u43 Z2224 43),(R Z6064 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z177,Z3432,Z6942,Z177⟩,⟨(R u87 Z968 87),(R Z4783 u63 63),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5407 u63 63),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u109 Z2360 109),(R Z6248 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z341,Z3639,Z7246,Z341⟩,⟨Z1102,Z4944,Z1102,Z1102⟩,⟨Z1861,(R Z5642 u63 63),Z1861,Z1861⟩,⟨(R u49 Z2587 49),Z6390,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z495,Z3877,Z7456,Z495⟩,⟨(R u56 Z1217 56),(R Z5090 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2006,(R Z5801 u63 63),Z2006,Z2006⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z6556 u92 92),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R u62 Z3162 62) 64),Z6826,(R u1 Z44 1)⟩,⟨Z808,(R Z4562 u32 32),Z7827,Z808⟩,⟨Z1416,(R Z5282 u60 60),Z1416,Z1416⟩,⟨(R u107 Z2241 107),Z6114,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3467,Z6979,(R u1 Z200 1)⟩,⟨Z998,Z4826,Z998,Z998⟩,⟨(R u95 Z1614 95),Z5455,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u49 Z2492 49),(R Z6282 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3683,(R Z7323 u16 16),(R Z377 u16 16)⟩,⟨Z1124,Z4982,Z1124,Z1124⟩,⟨Z1887,(R Z5692 u63 63),Z1887,Z1887⟩,⟨(R u56 Z2647 56),Z6432,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4052 u78 78),Z7532,(R u107 Z545 107)⟩,⟨Z1266,(R (R Z5128 u32 32) u78 78),Z1266,Z1266⟩,⟨Z2056,Z5903,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6630,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3322,Z6870,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4624,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1493 95),Z5319,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u45 Z2300 45),Z6162,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z262,Z3522,Z7032,Z262⟩,⟨Z1025,(R (R Z4867 u32 32) u63 63),Z1025,Z1025⟩,⟨Z1731,(R Z5487 u63 63),Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z6314,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z396,Z3737,(R Z7379 u16 16),Z396⟩,⟨Z1140,(R (R Z5016 u32 32) u48 48),Z1140,Z1140⟩,⟨Z1950,(R Z5735 u60 60),Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z6472,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4172 u48 48) u78 78),Z7600,(R Z588 u16 16)⟩,⟨Z1307,(R (R Z5162 u60 60) u78 78),Z1307,Z1307⟩,⟨(R Z2096 u120 120),Z5984,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2928 113),Z6682,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z156,Z3378,Z6912,Z156⟩,⟨Z923,Z4735,Z923,Z923⟩,⟨Z1527,(R Z5362 u63 63),Z1527,Z1527⟩,⟨(R u109 Z2322 109),Z6206,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3582,(R Z7186 u16 16),(R Z298 u78 78)⟩,⟨(R Z1065 u23 23),(R (R Z4911 u32 32) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z1792 43),(R Z5607 u63 63),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2531 49),Z6354,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,Z7428,(R u65 Z449 65)⟩,⟨(R u95 (R u87 Z1183 87) 95),(R Z5058 u78 78),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1981,(R (R Z5765 u32 32) u60 60),Z1981,Z1981⟩,⟨(R u56 Z2747 56),Z6514,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4330 u32 32),Z7656,(R u45 Z622 45)⟩,⟨Z1323,(R Z5207 u63 63),Z1323,Z1323⟩,⟨Z2175,Z6032,Z2175,Z2175⟩,⟨(R Z2995 u126 126),Z6742,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36988 ok36988)
