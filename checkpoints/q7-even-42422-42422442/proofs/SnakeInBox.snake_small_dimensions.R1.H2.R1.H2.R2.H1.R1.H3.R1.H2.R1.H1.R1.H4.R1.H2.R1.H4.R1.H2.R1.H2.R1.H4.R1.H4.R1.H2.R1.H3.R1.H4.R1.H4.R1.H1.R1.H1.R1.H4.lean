import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s19950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087260736) (lf 57349) (lf 57349)) (node (lf 1369155862660497452) (lf 116009885728810) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 680011) (lf 68727732084845)) (node (node (lf 13624270987) (lf 11543756844) (lf 13624270987) (lf 13624270987)) (node (lf 69823216672799) (lf 8707628892800135020558) (lf 69823216672799) (lf 69823216672799)) (lf 1990851) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 14228062292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302231115) (lf 9445777894319919530026) (lf 5302231115) (lf 5302231115)) (lf 16846250155) (lf 3473761)) (node (node (lf 1417261) (lf 8264979110216524578862) (lf 1417261) (lf 1417261)) (lf 132506252353743) (lf 62129454063665) (lf 12482797626))) (node (node (node (lf 1597587) (lf 123158389571680) (lf 1597587) (lf 1597587)) (node (lf 16443138197) (lf 1153044111965552688) (lf 16443138197) (lf 16443138197)) (lf 2056347) (lf 115457138711704186634747998)) (node (node (lf 113811198697611) (lf 14227767350) (lf 113811198697611) (lf 113811198697611)) (node (lf 1630403) (lf 8560054952304818077732) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3326259)) (node (node (lf 10773348923200854310916) (lf 837764092583575576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082885) (lf 9445777897618454413360) (lf 114912724082885) (lf 114912724082885)) (lf 110016824881924623227781164) (lf 3309933)) (node (node (lf 11879686309) (lf 131949449314368) (lf 11879686309) (lf 11879686309)) (lf 1728659) (lf 141303419347121) (lf 15033720928))) (node (node (node (lf 1006706695) (lf 14227767320) (lf 1006706695) (lf 1006706695)) (node (lf 138001260109995) (lf 1071984268823871592) (lf 138001260109995) (lf 138001260109995)) (lf 1810637) (lf 70926889590881)) (node (node (lf 14295408773) (lf 13422362688) (lf 14295408773) (lf 14295408773)) (node (lf 6912811079) (lf 1153011673150750756) (lf 6912811079) (lf 6912811079)) (lf 9076870068535266164902) (lf 3293511)) (node (node (lf 15637733541) (lf 138546787581976) (lf 15637733541) (lf 15637733541)) (node (lf 100949364644900102929465358) (lf 1098992666072973372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826572574827) (lf 3473785)) (node (node (lf 61026049810447) (lf 1080987064327864416) (lf 61026049810447) (lf 61026049810447)) (lf 581655) (lf 66528306159701) (lf 107212987154456))) (node (node (node (lf 1188963496369373188) (lf 131951999451166) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35738356244511) (lf 936823494652952584) (lf 35738356244511) (lf 35738356244511)) (lf 843877) (lf 3547567)) (node (node (lf 1532059) (lf 13422805064) (lf 1532059) (lf 1532059)) (node (lf 57729259970569) (lf 7674638261661448142890) (lf 57729259970569) (lf 57729259970569)) (lf 16175145161) (lf 3424597)) (node (node (lf 1908873) (lf 1080950779504230430) (lf 1908873) (lf 1908873)) (node (lf 62127843434573) (lf 8781587035567761784900) (lf 62127843434573) (lf 62127843434573)) (lf 8855513644349823500462) (lf 3539327)) (node (node (lf 105015105904783) (lf 116008409333780) (lf 105015105904783) (lf 105015105904783)) (lf 8120901717) (lf 13872528070710259515496) (lf 107214866432054)))) (node (node (node (node (lf 1106053) (lf 109964250038344) (lf 1106053) (lf 1106053)) (node (lf 16174686383) (lf 1044951123436044330) (lf 16174686383) (lf 16174686383)) (lf 1827037) (lf 68727329366077)) (node (node (lf 1417349) (lf 109962840309806) (lf 1417349) (lf 1417349)) (node (lf 12819316894) (lf 7010555462912068419604) (lf 12819316894) (lf 12819316894)) (lf 7852597349) (lf 3309863)) (node (node (lf 6510092313) (lf 15033368672) (lf 6510092313) (lf 6510092313)) (node (lf 15772262603) (lf 855780690384879664) (lf 15772262603) (lf 15772262603)) (lf 62129722712141) (lf 3309923)) (node (node (lf 33538124898341) (lf 102258876825654) (lf 33538124898341) (lf 33538124898341)) (lf 132506252353737) (lf 132507192107241) (lf 548928))) (node (node (node (lf 2483200005) (lf 138551552344184) (lf 2483200005) (lf 2483200005)) (node (lf 134152365310100) (lf 129756532932668) (lf 134152365310100) (lf 134152365310100)) (lf 8389402717) (lf 2105473)) (node (node (lf 113811198828687) (lf 16912449590) (lf 113811198828687) (lf 113811198828687)) (node (lf 46734412128261) (lf 792723698397610020) (lf 46734412128261) (lf 46734412128261)) (lf 1892455) (lf 3178813)) (node (node (lf 1368103) (lf 8456159256) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1044939574134423612) (lf 121510062301381) (lf 121510062301381)) (lf 139104396091621) (lf 3342703)) (node (node (lf 1433647) (lf 8456699968) (lf 1433647) (lf 1433647)) (lf 102762089264516544363790356) (lf 132506789224625) (lf 16107044931))) (node (node (node (lf 2617368583) (lf 16912449560) (lf 2617368583) (lf 2617368583)) (node (lf 1126004372998013082) (lf 1153051261139943532) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1040479) (lf 70926621089889)) (node (node (lf 2080579607) (lf 15033172032) (lf 2080579607) (lf 2080579607)) (node (lf 13893181639) (lf 9445615761434799013924) (lf 13893181639) (lf 13893181639)) (lf 66528037642341) (lf 3457353)) (node (node (lf 1368201) (lf 783713200876404766) (lf 1368201) (lf 1368201)) (node (lf 114912858300559) (lf 1099005860212703292) (lf 114912858300559) (lf 114912858300559)) (lf 69826438324271) (lf 3219847)) (node (node (lf 97318524510375) (lf 131949852033136) (lf 97318524510375) (lf 97318524510375)) (lf 1827033) (lf 139104664576213) (lf 13087211544))) (node (node (node (lf 1188989885655097348) (lf 95669054717996) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 69823350956087) (lf 1152996279987961864) (lf 69823350956087) (lf 69823350956087)) (lf 1892581) (lf 3326217)) (node (node (lf 12550627467) (lf 131955086458956) (lf 12550627467) (lf 12550627467)) (node (lf 99135164195684672269221896) (lf 882798990016872490) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315742795) (lf 3359063)) (node (node (lf 90067113590792198824411146) (lf 9298077834343338311710) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 9445795942803289505896) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281) (lf 10940039198)) (node (node (lf 131404458746023) (lf 1004396186398179364) (lf 131404458746023) (lf 131404458746023)) (lf 6510288921) (lf 13872528070710125199448) (lf 900827140340645946)))) (node (node (node (node (lf 1597573) (lf 112163273293900) (lf 1597573) (lf 1597573)) (node (lf 11289920815357025861650) (lf 1153037514493132842) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1810587) (lf 141304224768245)) (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (node (lf 4362592305) (lf 6272640672762163413028) (lf 4362592305) (lf 4362592305)) (lf 7315693605) (lf 3244331)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 1098975073886765104) (lf 1679437) (lf 1679437)) (lf 68727060930637) (lf 3228009)) (node (node (lf 59926672416805) (lf 109959619084342) (lf 59926672416805) (lf 59926672416805)) (lf 1080987069898653896) (lf 141303419363561) (lf 13691543628))) (node (node (node (lf 10000343173) (lf 11543085080) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 140746078969916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305045) (lf 70927023841345)) (node (node (lf 10134659219) (lf 112162668904506) (lf 10134659219) (lf 10134659219)) (node (lf 117111747322053) (lf 9445525689442251440164) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535) (lf 3408193)) (node (node (lf 10847144912192639614982) (lf 1008918473160097816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832738501) (lf 936856480001851452) (lf 14832738501) (lf 14832738501)) (lf 139104127590573) (lf 3457393)) (node (node (lf 61026184060971) (lf 9298239987019668127816) (lf 61026184060971) (lf 61026184060971)) (lf 8117540287063797563540) (lf 8892402629997261095088) (lf 1597560))) (node (node (node (lf 10134560903) (lf 10603642910) (lf 10134560903) (lf 10134560903)) (node (lf 68723839311931) (lf 6272631650169745866760) (lf 68723839311931) (lf 68723839311931)) (lf 1826975) (lf 141304224686305)) (node (node (lf 10671546503) (lf 1032256) (lf 10671546503) (lf 10671546503)) (node (lf 13893165191) (lf 8781713118765142343716) (lf 13893165191) (lf 13893165191)) (lf 13282160193960349040712) (lf 3457357)) (node (node (lf 11879620745) (lf 954849988058726430) (lf 11879620745) (lf 11879620745)) (node (lf 8781650092566125297862) (lf 1153051255569743932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 110621361578709332567834670) (lf 3441021)) (node (node (lf 97318524477583) (lf 950340894765252622) (lf 97318524477583) (lf 97318524477583)) (lf 1728663) (lf 16443547861) (lf 954870333990141982))) (node (node (node (lf 2885804043) (lf 109962706092076) (lf 2885804043) (lf 2885804043)) (node (lf 34638576148527) (lf 9445615746041636225032) (lf 34638576148527) (lf 34638576148527)) (lf 1876131) (lf 3293455)) (node (node (lf 1302559) (lf 116562057658446) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 1071950177185005610) (lf 128106595131529) (lf 128106595131529)) (lf 109412288176133265261412394) (lf 3539287)) (node (node (lf 129205167038635) (lf 1080950780444147742) (lf 129205167038635) (lf 129205167038635)) (lf 12396716465226540220488) (lf 70926084202601) (lf 11543273516)) (node (node (lf 8781505959783715651750) (lf 122606552842276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101272277) (lf 8523833403) (lf 107214866989114)))) (node (node (node (node (lf 1597575) (lf 116559172321364) (lf 1597575) (lf 1597575)) (node (lf 1466533) (lf 1044951123838697520) (lf 1466533) (lf 1466533)) (lf 2056403) (lf 1153060609606975708)) (node (node (lf 9961593105864873598982) (lf 12482723894) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11806492703664705601584) (lf 765702100633337892) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16443580645) (lf 3178801)) (node (node (lf 1466531) (lf 16912466044) (lf 1466531) (lf 1466531)) (node (lf 12249052440094493458500) (lf 9002893910262034235440) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 68726792233005) (lf 3457387)) (node (node (lf 11879686315) (lf 1080973869248479296) (lf 11879686315) (lf 11879686315)) (lf 679955) (lf 132507191877809) (lf 14227767331))) (node (node (node (lf 1613957) (lf 524312) (lf 1613957) (lf 1613957)) (node (lf 32439015923739) (lf 1153044112905076798) (lf 32439015923739) (lf 32439015923739)) (lf 14832804045) (lf 70927023743073)) (node (node (lf 46730922074117) (lf 131953878499386) (lf 46730922074117) (lf 46730922074117)) (node (lf 8412634141899923931268) (lf 1044925280483246116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6912794663) (lf 3195205)) (node (node (lf 1035923583015338118) (lf 116556286296088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1153029265336860732) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476) (lf 3375481)) (node (node (lf 61026184060943) (lf 1008922873220038740) (lf 61026184060943) (lf 61026184060943)) (lf 729159) (lf 7852679219) (lf 1032227))) (node (node (node (lf 13355835527) (lf 112160789856286) (lf 13355835527) (lf 13355835527)) (node (lf 1423205656265465900) (lf 765686707470549000) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 9445746397716005191888) (lf 141304157569248)) (node (node (lf 3959676955) (lf 123158724870216) (lf 3959676955) (lf 3959676955)) (node (lf 57729259986953) (lf 9445498668943998795814) (lf 57729259986953) (lf 57729259986953)) (lf 16175145191) (lf 3457359)) (node (node (lf 15637717129) (lf 837756400565698590) (lf 15637717129) (lf 15637717129)) (node (lf 8781650092016033906830) (lf 8560172060188781084734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192058031) (lf 3408255)) (node (node (lf 131403519221903) (lf 1062965520066510862) (lf 131403519221903) (lf 131403519221903)) (lf 9076798002143725928598) (lf 8523800631) (lf 918841537910636588))) (node (node (node (lf 1269899) (lf 123156845821996) (lf 1269899) (lf 1269899)) (node (lf 69823216705583) (lf 6272631653468280750094) (lf 69823216705583) (lf 69823216705583)) (lf 1892515) (lf 3178789)) (node (node (lf 999886538786652302) (lf 138552290541646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560226109437932765320) (lf 8707746001783609655338) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726059) (lf 3318163)) (node (node (lf 8633913991695816810658) (lf 8855392013067104190508) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 123709085573325) (lf 70926084186217) (lf 1335350)) (node (node (lf 35737416622125) (lf 1153037514090479652) (lf 35737416622125) (lf 35737416622125)) (lf 761939) (lf 16846315707) (lf 123158389325888))))) (node (node (node (node (node (lf 90117) (lf 918844288233209928) (lf 90117) (lf 90117)) (node (lf 1369155863667154990) (lf 122606955495466) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1007699) (lf 70926889558125)) (node (node (lf 13624500363) (lf 11677384750) (lf 13624500363) (lf 13624500363)) (node (lf 69823216607263) (lf 1062927584633257998) (lf 69823216607263) (lf 69823216607263)) (lf 1597603) (lf 3162407)) (node (node (lf 4362330137) (lf 138552693194836) (lf 4362330137) (lf 4362330137)) (node (lf 7181279307) (lf 8781713122063677227050) (lf 7181279307) (lf 7181279307)) (lf 15772246187) (lf 3490145)) (node (node (lf 26941055131685) (lf 1008901980485582894) (lf 26941055131685) (lf 26941055131685)) (lf 123709085556937) (lf 111225898279995991998988336) (lf 13087752250))) (node (node (node (lf 7158066364012550996100) (lf 131954482544752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351829) (lf 116011227922492) (lf 1351829) (lf 1351829)) (lf 9224371956932425629850) (lf 115457138711704186634616894)) (node (node (lf 96217938911367) (lf 15033172022) (lf 96217938911367) (lf 96217938911367)) (node (lf 1663171) (lf 8707628904894762926116) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3359031)) (node (node (lf 1315106069256880132) (lf 1008900880973791256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14027432139) (lf 9003074054247129382960) (lf 14027432139) (lf 14027432139)) (lf 139104396091627) (lf 3342701)) (node (node (lf 15906250925) (lf 1135039055815114816) (lf 15906250925) (lf 15906250925)) (lf 1744981) (lf 132507057660081) (lf 15033172035))) (node (node (node (lf 1543577607) (lf 15033171992) (lf 1543577607) (lf 1543577607)) (node (lf 855786745484361882) (lf 1071986467847127148) (lf 855786745484361882) (lf 855786745484361882)) (lf 2072797) (lf 70926889590849)) (node (node (lf 1745045) (lf 13690830912) (lf 1745045) (lf 1745045)) (node (lf 4899528711) (lf 8707718976887310499876) (lf 4899528711) (lf 4899528711)) (lf 1908841) (lf 3342663)) (node (node (lf 1450151) (lf 774706005782396958) (lf 1450151) (lf 1450151)) (node (lf 100949364644900102929432590) (lf 1153035862406725692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826572574799) (lf 3506553)) (node (node (lf 61027123585063) (lf 1135030259722158176) (lf 61027123585063) (lf 61027123585063)) (lf 974871) (lf 68727597867093) (lf 107213926793240))) (node (node (node (lf 1188989884648439812) (lf 10604183582) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 69823350956091) (lf 1044909887320457224) (lf 69823350956091) (lf 69823350956091)) (lf 876645) (lf 3178761)) (node (node (lf 10671579283) (lf 113263388508236) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 8707655929791062081578) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110461640) (lf 3473749)) (node (node (lf 1044931881714614408) (lf 86869874835486) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 53331750412361) (lf 9445831951809099235396) (lf 53331750412361) (lf 53331750412361)) (lf 1080995317913600174) (lf 1335320)) (node (node (lf 131404458746027) (lf 1062965520469164052) (lf 131404458746027) (lf 131404458746027)) (lf 5973385241) (lf 13872528070710259515480) (lf 112163272884278)))) (node (node (node (node (lf 1138821) (lf 1080976073842098252) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 1062965521945559082) (lf 16174686381) (lf 16174686381)) (lf 1810643) (lf 114852675792889672658419804)) (node (node (lf 1679493) (lf 112161863598126) (lf 1679493) (lf 1679493)) (node (lf 105015844126878) (lf 855765297222090772) (lf 105015844126878) (lf 105015844126878)) (lf 7047258181) (lf 3326247)) (node (node (lf 303139) (lf 138553498501216) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 882802288551755824) (lf 15772278987) (lf 15772278987)) (lf 68726792478797) (lf 3342691)) (node (node (lf 59926403964965) (lf 1008908577555300406) (lf 59926403964965) (lf 59926403964965)) (lf 1008921229322191048) (lf 141303419363565) (lf 1597504))) (node (node (node (lf 4630683653) (lf 13087260792) (lf 4630683653) (lf 4630683653)) (node (lf 34638307581975) (lf 129757338239036) (lf 34638307581975) (lf 34638307581975)) (lf 6241820749) (lf 70927023841401)) (node (node (lf 783713206178758790) (lf 1032246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97926681079912863791333380) (lf 7674638258362913259556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944167) (lf 3244349)) (node (node (lf 10846928735012479320070) (lf 123151745286168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027432133) (lf 1062953972912341052) (lf 14027432133) (lf 14027432133)) (lf 139104396091597) (lf 3375473)) (node (node (lf 26941189349415) (lf 138546921832512) (lf 26941189349415) (lf 26941189349415)) (lf 102762974726248130400632852) (lf 141303419117745) (lf 16107724912))) (node (node (node (lf 4764852231) (lf 1032216) (lf 4764852231) (lf 4764852231)) (node (lf 1126002723126591642) (lf 1153051261945249900) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 778271) (lf 70926621089857)) (node (node (lf 1677910023) (lf 16107044928) (lf 1677910023) (lf 1677910023)) (node (lf 15503794375) (lf 8707800041680603316260) (lf 15503794375) (lf 15503794375)) (lf 66527500738633) (lf 3375437)) (node (node (lf 1908903) (lf 837756396002263070) (lf 1908903) (lf 1908903)) (node (lf 131405666967695) (lf 1153049056546455612) (lf 131405666967695) (lf 131405666967695)) (lf 61030076637231) (lf 3375485)) (node (node (lf 105015240155307) (lf 138546921832568) (lf 105015240155307) (lf 105015240155307)) (lf 1777863) (lf 16980549875) (lf 138551552344088))) (node (node (node (lf 13490004103) (lf 11543167020) (lf 13490004103) (lf 13490004103)) (node (lf 35738356146207) (lf 7231979435594699227144) (lf 35738356146207) (lf 35738356146207)) (lf 1925349) (lf 3162383)) (node (node (lf 1269909) (lf 13691191372) (lf 1269909) (lf 1269909)) (node (lf 99135754527527676485861384) (lf 936842186350624810) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7315742763) (lf 3424599)) (node (node (lf 90068884532267570048622626) (lf 8855392005370522796062) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843418185) (lf 9445831971600308535400) (lf 62127843418185) (lf 62127843418185)) (lf 70926084202605) (lf 10603749406)) (node (node (lf 131403384938639) (lf 950356289404665892) (lf 131403384938639) (lf 131403384938639)) (lf 8120901705) (lf 2056315) (lf 918841538850160698)))) (node (node (node (node (lf 1138823) (lf 1008922877850550356) (lf 1138823) (lf 1138823)) (node (lf 12550824083) (lf 116010288382000) (lf 12550824083) (lf 12550824083)) (lf 2056415) (lf 141304224768237)) (node (node (lf 43433863667727) (lf 131953073193006) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362575921) (lf 747687702123823140) (lf 4362575921) (lf 4362575921)) (lf 7852564517) (lf 3309867)) (node (node (lf 1351843) (lf 16107159664) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 1153018270220517424) (lf 59928551710789) (lf 59928551710789)) (lf 68727060930605) (lf 3309929)) (node (node (lf 59927477755949) (lf 123153758814262) (lf 59927477755949) (lf 59927477755949)) (lf 1728595) (lf 132507192074449) (lf 13691805772))) (node (node (node (lf 13221568645) (lf 11677319192) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503480342) (lf 140751649374268) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101305037) (lf 70927023808625)) (node (node (lf 7748434236364146507923) (lf 113262180548666) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111478853765) (lf 855774093315112996) (lf 117111478853765) (lf 117111478853765)) (lf 7449927751) (lf 3440961)) (node (node (lf 88859811120685952352403462) (lf 112158239719448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480325) (lf 1044942872669356092) (lf 15906480325) (lf 15906480325)) (lf 9298240007368016167116) (lf 3482023)) (node (node (lf 26941189316623) (lf 8855446073854818779212) (lf 26941189316623) (lf 26941189316623)) (lf 9003002018649834406036) (lf 9445818464107209818288) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 102265185058846) (lf 11208302727) (lf 11208302727)) (node (lf 68723570860077) (lf 738665109706276872) (lf 68723570860077) (lf 68723570860077)) (lf 1843297) (lf 17249042672)) (node (node (lf 13745439023113) (lf 112163608428616) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 9003074047650059616292) (lf 1646665) (lf 1646665)) (lf 13282196226605860044872) (lf 3490125)) (node (node (lf 15637815461) (lf 86869874753566) (lf 15637815461) (lf 15637815461)) (node (lf 8191291231262545068174) (lf 1153052355081388092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 110620845065368920025317422) (lf 3506557)) (node (node (lf 131403519221927) (lf 950349690858405902) (lf 131403519221927) (lf 131403519221927)) (lf 1827015) (lf 1135041812513980628) (lf 1134996726899245086))) (node (node (node (lf 5033287691) (lf 112161729380396) (lf 5033287691) (lf 5033287691)) (node (lf 34638576148511) (lf 9003074032256896827400) (lf 34638576148511) (lf 34638576148511)) (lf 1925351) (lf 3375385)) (node (node (lf 4228112399) (lf 123159127523406) (lf 4228112399) (lf 4228112399)) (node (lf 128107132035209) (lf 1098971775351881770) (lf 128107132035209) (lf 128107132035209)) (lf 16040960235) (lf 3359067)) (node (node (lf 102816082649227) (lf 94566456148012) (lf 102816082649227) (lf 102816082649227)) (lf 12396716473473078771784) (lf 62129856913489) (lf 11678277678)) (node (node (lf 8781442908838841073806) (lf 950363985986175012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564368585) (lf 16980599027) (lf 109964249595968)))) (node (node (node (node (lf 1204363) (lf 116561319805012) (lf 1204363) (lf 1204363)) (node (lf 1466517) (lf 1062965522348212272) (lf 1466517) (lf 1466517)) (lf 1728667) (lf 1153060609606910172)) (node (node (lf 81605370723245044522893318) (lf 524342) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 565315) (lf 7010528450110397169700) (lf 565315) (lf 565315)) (lf 15638241477) (lf 3211569)) (node (node (lf 1351717) (lf 774706000279355416) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 9445615768031868780592) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 110016824881924623630630988) (lf 3178861)) (node (node (lf 130304007577771) (lf 1080987063388209216) (lf 130304007577771) (lf 130304007577771)) (lf 1745107) (lf 132507057856721) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 13422362648) (lf 13221666949) (lf 13221666949)) (node (lf 105015911276715) (lf 1062965523690389572) (lf 105015911276715) (lf 105015911276715)) (lf 16980353237) (lf 70927023743041)) (node (node (lf 1220755) (lf 12483231802) (lf 1220755) (lf 1220755)) (node (lf 8412670170696942895236) (lf 1062939679261163556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 3227973)) (node (node (lf 11879637157) (lf 123153356161048) (lf 11879637157) (lf 11879637157)) (node (lf 61028331806735) (lf 1044949469739221052) (lf 61028331806735) (lf 61028331806735)) (lf 9298226494919463764140) (lf 3408249)) (node (node (lf 25841409253391) (lf 9298239993616737894484) (lf 25841409253391) (lf 25841409253391)) (lf 974937) (lf 16846332147) (lf 1335422))) (node (node (node (lf 1122313) (lf 113260301500446) (lf 1122313) (lf 1122313)) (node (lf 1564735) (lf 8707628889501600137224) (lf 1564735) (lf 1564735)) (lf 1013431976714764496) (lf 3252619)) (node (node (lf 1302683) (lf 131954818023496) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 1062940778772791334) (lf 57729796874309) (lf 57729796874309)) (lf 15638257865) (lf 3293521)) (node (node (lf 1450121) (lf 900806791725056030) (lf 1450121) (lf 1450121)) (node (lf 1712209) (lf 9445615775728450175038) (lf 1712209) (lf 1712209)) (lf 132507191861423) (lf 3441023)) (node (node (lf 105015105904807) (lf 1071972719321268238) (lf 105015105904807) (lf 105015105904807)) (lf 1777753) (lf 16577872102) (lf 1080971124496269356))) (node (node (node (lf 1400971) (lf 131952938975276) (lf 1400971) (lf 1400971)) (node (lf 69823216705567) (lf 738668408241160206) (lf 69823216705567) (lf 69823216705567)) (lf 1990891) (lf 3195173)) (node (node (lf 999903581552459926) (lf 13825458254) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262138234951729288) (lf 9445615764733333897258) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846282987) (lf 3375457)) (node (node (lf 8633859947400709554314) (lf 8855446056262632734764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 132505178595533) (lf 62129722695761) (lf 548918)) (node (node (lf 62126769446959) (lf 950352991003951142) (lf 62126769446959) (lf 62126769446959)) (lf 761931) (lf 16846250171) (lf 131954482479168))))) (node (node (node (node (node (lf 90119) (lf 954873085252239432) (lf 90119) (lf 90119)) (node (lf 1369155863667154988) (lf 950367284923760682) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1007691) (lf 70926889558077)) (node (node (lf 1417355) (lf 102266258800686) (lf 1417355) (lf 1417355)) (node (lf 105015911243935) (lf 1152999578522845198) (lf 105015911243935) (lf 105015911243935)) (lf 8929278100447367282850) (lf 3211559)) (node (node (lf 6509813785) (lf 14228111444) (lf 6509813785) (lf 6509813785)) (node (lf 5167996939) (lf 9445795908718429044778) (lf 5167996939) (lf 5167996939)) (lf 9224444023324234301610) (lf 3514795)) (node (node (lf 33538393350187) (lf 95665967857710) (lf 33538393350187) (lf 33538393350187)) (lf 132505178579145) (lf 111225898279995991730552880) (lf 524323))) (node (node (node (lf 2483101701) (lf 1135039060579942512) (lf 2483101701) (lf 2483101701)) (node (lf 2007205) (lf 122608297689148) (lf 2007205) (lf 2007205)) (lf 6510321749) (lf 115457138711704186097745982)) (node (node (lf 113810124955783) (lf 16107044918) (lf 113810124955783) (lf 113810124955783)) (node (lf 1613893) (lf 8781415881189735350308) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3424567)) (node (node (lf 10773348923200854310916) (lf 94566456066072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980293) (lf 9445831940813982957616) (lf 13758980293) (lf 13758980293)) (lf 139104127639757) (lf 3162479)) (node (node (lf 15906218149) (lf 131949851967552) (lf 15906218149) (lf 15906218149)) (lf 64327135043605) (lf 141303419314385) (lf 15033983072))) (node (node (node (lf 2617319431) (lf 16107044888) (lf 2617319431) (lf 2617319431)) (node (lf 1126004372998078634) (lf 1099008065611399276) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 794719) (lf 70926889525313)) (node (node (lf 14295408773) (lf 13825065024) (lf 14295408773) (lf 14295408773)) (node (lf 5302181895) (lf 9445588739837034741796) (lf 5302181895) (lf 5302181895)) (lf 66528037642343) (lf 3375433)) (node (node (lf 11879637129) (lf 783713200205316126) (lf 11879637129) (lf 11879637129)) (node (lf 100949364644899552838074382) (lf 1062977062656868412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574767) (lf 3539321)) (node (node (lf 61026049777679) (lf 123153759010912) (lf 61026049777679) (lf 61026049777679)) (lf 103367511432038938879508502) (lf 66528306045013) (lf 107214866432024))) (node (node (node (lf 9740205143286557491204) (lf 138549069316126) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35738356211759) (lf 1062924286098374664) (lf 35738356211759) (lf 35738356211759)) (lf 876647) (lf 3227913)) (node (node (lf 12550660251) (lf 116561923440716) (lf 12550660251) (lf 12550660251)) (node (lf 57730333745161) (lf 9445525692740786323498) (lf 57730333745161) (lf 57730333745161)) (lf 1925227) (lf 3490133)) (node (node (lf 32438747504683) (lf 8855337962174994251806) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434569) (lf 9445804936808404729936) (lf 62127843434569) (lf 62127843434569)) (lf 1080995317645164718) (lf 548888)) (node (node (lf 131403384971407) (lf 1153037513016737812) (lf 131403384971407) (lf 131403384971407)) (lf 6510288969) (lf 13872496543863466164312) (lf 123158389325878)))) (node (node (node (node (lf 1204357) (lf 112163273244748) (lf 1204357) (lf 1204357)) (node (lf 131953275027628) (lf 1071972721200316458) (lf 131953275027628) (lf 131953275027628)) (lf 1810635) (lf 114852675792889672658288700)) (node (node (lf 1679533) (lf 113261375242286) (lf 1679533) (lf 1679533)) (node (lf 12819218590) (lf 1062930883168141332) (lf 12819218590) (lf 12819218590)) (lf 7047258149) (lf 3162411)) (node (node (lf 319523) (lf 15033417824) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 936845484885508144) (lf 13893197963) (lf 13893197963)) (lf 68726792478765) (lf 3178857)) (node (node (lf 59927477723179) (lf 102263037575222) (lf 59927477723179) (lf 59927477723179)) (lf 1080978823360118984) (lf 132507192107217) (lf 13423108168))) (node (node (node (lf 4630814725) (lf 138551552360572) (lf 4630814725) (lf 4630814725)) (node (lf 11437260579116744491030) (lf 134154579509308) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8389369941) (lf 70927023841393)) (node (node (lf 927828394254614662) (lf 12482773050) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97926681115941660810297348) (lf 8707655926492527198244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986815079) (lf 3350935)) (node (node (lf 10847144912193109418018) (lf 954873077803057176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14832771277) (lf 1098982770468175932) (lf 14832771277) (lf 14832771277)) (lf 139104396091565) (lf 3408241)) (node (node (lf 34637904994347) (lf 8855355999663247949896) (lf 34637904994347) (lf 34637904994347)) (lf 102762974708232082422267924) (lf 9445818464107210014928) (lf 1335416))) (node (node (node (lf 4765048839) (lf 94568603549726) (lf 4765048839) (lf 4765048839)) (node (lf 9224227823600260169882) (lf 1153055659186454644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1843423) (lf 70926620958785)) (node (node (lf 3691192343) (lf 983104) (lf 3691192343) (lf 3691192343)) (node (lf 13490512007) (lf 8707908128071660404772) (lf 13490512007) (lf 13490512007)) (lf 66528037642313) (lf 3391821)) (node (node (lf 15637733513) (lf 86865714003998) (lf 15637733513) (lf 15637733513)) (node (lf 113813078204559) (lf 1071986461069115452) (lf 113813078204559) (lf 113813078204559)) (lf 69826438094895) (lf 3391869)) (node (node (lf 97318524510351) (lf 116009886015530) (lf 97318524510351) (lf 97318524510351)) (lf 1777815) (lf 16980549861) (lf 878296495940796446))) (node (node (node (lf 109960357789828) (lf 102266124582956) (lf 109960357789828) (lf 109960357789828)) (node (lf 69823350956079) (lf 7674701293364533772296) (lf 69823350956079) (lf 69823350956079)) (lf 1990885) (lf 3211535)) (node (node (lf 1810581) (lf 138552156323916) (lf 1810581) (lf 1810581)) (node (lf 128107132035269) (lf 1044928579018129450) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491) (lf 3473751)) (node (node (lf 90068884478223274941366282) (lf 1080950780041494558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 9445831973799331790956) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946257) (lf 13087522846)) (node (node (lf 131404458745999) (lf 1004399484933111844) (lf 131404458745999) (lf 131404458745999)) (lf 5973286937) (lf 8523849851) (lf 1008913531397734458)))) (node (node (node (node (lf 1204359) (lf 1080980471888609364) (lf 1204359) (lf 1204359)) (node (lf 16308986035) (lf 122607358148656) (lf 16308986035) (lf 16308986035)) (lf 1826971) (lf 141304224719085)) (node (node (lf 9961448981879698046982) (lf 11677925422) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8657575997) (lf 9445480653445977653284) (lf 8657575997) (lf 8657575997)) (lf 6778560549) (lf 3326251)) (node (node (lf 1368227) (lf 16912449656) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 7231979457584931782704) (lf 59928820162629) (lf 59928820162629)) (lf 62129722466349) (lf 3342697)) (node (node (lf 59927477723173) (lf 102263037624378) (lf 59927477723173) (lf 59927477723173)) (lf 696403) (lf 141303419363537) (lf 13825761358))) (node (node (node (lf 1220741) (lf 442392) (lf 1220741) (lf 1220741)) (node (lf 1531963) (lf 140746079068220) (lf 1531963) (lf 1531963)) (lf 16980386013) (lf 70927023808609)) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 882795691481989156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927719) (lf 3522881)) (node (node (lf 11745419399) (lf 1135019264605519896) (lf 11745419399) (lf 11745419399)) (node (lf 15906611405) (lf 1062957271447273532) (lf 15906611405) (lf 15906611405)) (lf 9298240007368016167084) (lf 3195253)) (node (node (lf 61026184060967) (lf 9298167931624653324364) (lf 61026184060967) (lf 61026184060967)) (lf 9003002017000365523092) (lf 9445818464106941382832) (lf 16912449603))) (node (node (node (lf 13355786375) (lf 10603724830) (lf 13355786375) (lf 13355786375)) (node (lf 68723839311917) (lf 8707601867903835865096) (lf 68723839311917) (lf 68723839311917)) (lf 106390194929471084095537232) (lf 17249042656)) (node (node (lf 1677893641) (lf 113263120072776) (lf 1677893641) (lf 1677893641)) (node (lf 57729259987013) (lf 9445795905419894161444) (lf 57729259987013) (lf 57729259987013)) (lf 13282196226605860028488) (lf 3359055)) (node (node (lf 1351817) (lf 837756396404949022) (lf 1351817) (lf 1351817)) (node (lf 8781650092566125297806) (lf 1153055653616320572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192090831) (lf 3359103)) (node (node (lf 105015240155279) (lf 950352989393338382) (lf 105015240155279) (lf 105015240155279)) (lf 1630359) (lf 8523817079) (lf 1135014319085289502))) (node (node (node (lf 2885902347) (lf 113261241024556) (lf 2885902347) (lf 2885902347)) (node (lf 69823216705591) (lf 9445795890026731372552) (lf 69823216705591) (lf 69823216705591)) (lf 1990887) (lf 3424537)) (node (node (lf 105014032031887) (lf 131955220676686) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443769540) (lf 1153014971685634090) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846266603) (lf 3391835)) (node (node (lf 129205167055019) (lf 837764097147093036) (lf 129205167055019) (lf 129205167055019)) (lf 12396716473473078755400) (lf 62129856913457) (lf 11677491246)) (node (node (lf 8781505959783715618958) (lf 1062965521542905892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101272265) (lf 16980599019) (lf 112163272884288)))) (node (node (node (node (lf 1335435) (lf 123158389522528) (lf 1335435) (lf 1335435)) (node (lf 2007219) (lf 1062972119417978928) (lf 2007219) (lf 2007219)) (lf 2056395) (lf 1139548161054703836)) (node (node (lf 96217938911371) (lf 13690830902) (lf 96217938911371) (lf 96217938911371)) (node (lf 581699) (lf 7231889378995314442276) (lf 581699) (lf 581699)) (lf 15638241445) (lf 3244337)) (node (node (lf 1315075282931302404) (lf 1080950779503951896) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12249124504285802504266) (lf 8707800048277673082928) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 110016824881924623630630956) (lf 3195245)) (node (node (lf 11611234469) (lf 123153356161088) (lf 11611234469) (lf 11611234469)) (lf 1728707) (lf 132507057856689) (lf 14227767363))) (node (node (node (lf 13221798021) (lf 13690830872) (lf 13221798021) (lf 13221798021)) (node (lf 105015911211163) (lf 1153037516237963332) (lf 105015911211163) (lf 105015911211163)) (lf 1810645) (lf 70927023611969)) (node (node (lf 14295408787) (lf 138550948364346) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172895966150788) (lf 1071946878650122276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3293509)) (node (node (lf 1368229) (lf 1135030259721961496) (lf 1368229) (lf 1368229)) (node (lf 100949364644900102929465414) (lf 1062963868517138492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298240007367613317292) (lf 3424633)) (node (node (lf 61026049810471) (lf 1080987063925211232) (lf 61026049810471) (lf 61026049810471)) (lf 680007) (lf 16846315699) (lf 1032259))) (node (node (node (lf 40133852209159) (lf 116558836432926) (lf 40133852209159) (lf 40133852209159)) (node (lf 35738356244535) (lf 9445498652451324379144) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214564942040) (lf 3293443)) (node (node (lf 1269907) (lf 13422755912) (lf 1269907) (lf 1269907)) (node (lf 44535120437257) (lf 1153012772662378534) (lf 44535120437257) (lf 44535120437257)) (lf 16175145189) (lf 3375445)) (node (node (lf 1908913) (lf 918821190502973470) (lf 1908913) (lf 1908913)) (node (lf 44535523156041) (lf 8560226103384309628990) (lf 44535523156041) (lf 44535523156041)) (lf 1080995317913796814) (lf 3473791)) (node (node (lf 96218744414351) (lf 1153037512614084622) (lf 96218744414351) (lf 96218744414351)) (lf 6510288981) (lf 66528440393833) (lf 107213927415852))) (node (node (node (lf 1663115) (lf 11543707692) (lf 1663115) (lf 1663115)) (node (lf 34638307647519) (lf 8707601871202370748430) (lf 34638307647519) (lf 34638307647519)) (lf 1925315) (lf 3227941)) (node (node (lf 999903581552459918) (lf 123159530176596) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262142083443769480) (lf 8707800044979138199594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943819) (lf 3408225)) (node (node (lf 8633913990596238000266) (lf 837765192095285294) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 123709085573321) (lf 62129722695729) (lf 1597494)) (node (node (lf 62126769446957) (lf 950356289807319082) (lf 62126769446957) (lf 62126769446957)) (lf 1007709) (lf 1135045111048913082) (lf 13087211584))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135017070347386952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 950373881993625642) (lf 11879702701) (lf 11879702701)) (lf 104576584825608356753915930) (lf 70926889492541)) (node (node (lf 1679499) (lf 11677466670) (lf 1679499) (lf 1679499)) (node (lf 12819316910) (lf 792714902304587796) (lf 12819316910) (lf 12819316910)) (lf 7315726437) (lf 3227943)) (node (node (lf 6510092319) (lf 131956428636256) (lf 6510092319) (lf 6510092319)) (node (lf 13893214411) (lf 9445831937515448074282) (lf 13893214411) (lf 13893214411)) (lf 1941613) (lf 3195235)) (node (node (lf 59926672416811) (lf 1008901982499110958) (lf 59926672416811) (lf 59926672416811)) (lf 132506252353741) (lf 111225898279994892218925104) (lf 1335360))) (node (node (node (lf 4630585349) (lf 131954482593904) (lf 4630585349) (lf 4630585349)) (node (lf 2007189) (lf 116011630624828) (lf 2007189) (lf 2007189)) (lf 6510321741) (lf 115457138711701987074490430)) (node (node (lf 113811198697607) (lf 983094) (lf 113811198697607) (lf 113811198697607)) (node (lf 46734412161093) (lf 9445498667844487168036) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3522871)) (node (node (lf 1417381) (lf 8053506072) (lf 1417381) (lf 1417381)) (node (lf 15906480331) (lf 882809985133166652) (lf 15906480331) (lf 15906480331)) (lf 139104127639725) (lf 3244399)) (node (node (lf 1062946280693907620) (lf 138546787582016) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 102762974726248130400632900) (lf 141303419314353) (lf 16107462768))) (node (node (node (lf 4764803079) (lf 983064) (lf 4764803079) (lf 4764803079)) (node (lf 1126004372998078618) (lf 1099008066416705644) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 778319) (lf 70926889394241)) (node (node (lf 1237015) (lf 14227767360) (lf 1237015) (lf 1237015)) (node (lf 98531217785703672605851654) (lf 8707745998485074772004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755017) (lf 3408201)) (node (node (lf 15637815463) (lf 6862972508620426952734) (lf 15637815463) (lf 15637815463)) (node (lf 131405666967755) (lf 1071984262045827132) (lf 131405666967755) (lf 131405666967755)) (lf 62129856700463) (lf 3187075)) (node (node (lf 91277957943850287122169870) (lf 1135030259856408672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1777875) (lf 13724936101522781798484) (lf 123158389325848))) (node (node (node (lf 1188989885655097350) (lf 10604232734) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 35738356211743) (lf 1098953083654209544) (lf 35738356211743) (lf 35738356211743)) (lf 106994141370981130044981282) (lf 3293449)) (node (node (lf 12550627475) (lf 123158993305676) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485877828) (lf 855777391849996330) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976939) (lf 3539285)) (node (node (lf 58826892337163) (lf 918821193455861790) (lf 58826892337163) (lf 58826892337163)) (node (lf 62128917192783) (lf 9445831958406169002064) (lf 62128917192783) (lf 62128917192783)) (lf 1974385) (lf 1597464)) (node (node (lf 105015105872015) (lf 950352990869733412) (lf 105015105872015) (lf 105015105872015)) (lf 8120967257) (lf 13872528070710259417176) (lf 107214866481210)))) (node (node (node (node (lf 1335429) (lf 1135019269370642508) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1098994318964588586) (lf 1466419) (lf 1466419)) (lf 2056413) (lf 114852675792889672121417788)) (node (node (lf 112161729888388) (lf 116559910174766) (lf 112161729888388) (lf 112161729888388)) (node (lf 4362592317) (lf 1153002877057728532) (lf 4362592317) (lf 4362592317)) (lf 7315693637) (lf 3195179)) (node (node (lf 352291) (lf 16107110512) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 1062946276330930224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722662989) (lf 3211625)) (node (node (lf 33538393350181) (lf 8456241206) (lf 33538393350181) (lf 33538393350181)) (lf 1080987069898670284) (lf 132507192107185) (lf 13423370312))) (node (node (node (lf 1122437) (lf 10603446296) (lf 1122437) (lf 1122437)) (node (lf 11437512784544503578662) (lf 134155384815676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8389369933) (lf 70927023841377)) (node (node (lf 927837190347636870) (lf 109963645616186) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97926681115943859833552900) (lf 9002803831672416895012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274567) (lf 3375425)) (node (node (lf 10847144907794593103878) (lf 1080973869248479256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513101) (lf 1153025966801928252) (lf 15906513101) (lf 15906513101)) (lf 132507057627309) (lf 3441009)) (node (node (lf 26941189349391) (lf 1080973869785677896) (lf 26941189349391) (lf 26941189349391)) (lf 9003002018649834406084) (lf 9445818464107210014896) (lf 983107))) (node (node (node (lf 9597689991) (lf 95668115193886) (lf 9597689991) (lf 9597689991)) (node (lf 35738222026797) (lf 1153055659991761012) (lf 35738222026797) (lf 35738222026797)) (lf 1827023) (lf 70926084087873)) (node (node (lf 10671546515) (lf 16912449600) (lf 10671546515) (lf 10671546515)) (node (lf 15503843527) (lf 9445777891021384646692) (lf 15503843527) (lf 15503843527)) (lf 13282196226605860044900) (lf 3440973)) (node (node (lf 1450149) (lf 918821190502891550) (lf 1450149) (lf 1450149)) (node (lf 131405532717199) (lf 1099008059235991612) (lf 131405532717199) (lf 131405532717199)) (lf 110621361578709332567834702) (lf 3416479)) (node (node (lf 131403519221931) (lf 950352988990685192) (lf 131403519221931) (lf 131403519221931)) (lf 1728711) (lf 16980549845) (lf 918841536971112478))) (node (node (node (lf 1138699) (lf 11543248940) (lf 1138699) (lf 1138699)) (node (lf 69823350956063) (lf 8560145008904202862600) (lf 69823350956063) (lf 69823350956063)) (lf 1876163) (lf 3244303)) (node (node (lf 14765211796) (lf 13691240524) (lf 14765211796) (lf 14765211796)) (node (lf 114912455598217) (lf 1062942977796046890) (lf 114912455598217) (lf 114912455598217)) (lf 7181262891) (lf 3490135)) (node (node (lf 102816082665643) (lf 9298239963929923944478) (lf 102816082665643) (lf 102816082665643)) (lf 62128917192777) (lf 62129856946225) (lf 11543085091)) (node (node (lf 7010555477762724118670) (lf 116009483075620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8120901657) (lf 8389615675) (lf 1080971125435793466)))) (node (node (node (node (lf 1335431) (lf 1135023667417153620) (lf 1335431) (lf 1335431)) (node (lf 1089973376418857106) (lf 1004407182319927344) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1728715) (lf 1153060609606975724)) (node (node (lf 9961593105863866925062) (lf 138550143057966) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8657575985) (lf 6494019616045590200356) (lf 8657575985) (lf 8657575985)) (lf 15906709733) (lf 3457327)) (node (node (lf 1400995) (lf 1032312) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 9002866888664269963312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792429645) (lf 3391851)) (node (node (lf 97318390292645) (lf 1008908579568877626) (lf 97318390292645) (lf 97318390292645)) (lf 680003) (lf 141303419363505) (lf 13826023502))) (node (node (node (lf 1351813) (lf 12482723864) (lf 1351813) (lf 1351813)) (node (lf 33539064487963) (lf 140752454680636) (lf 33539064487963) (lf 33539064487963)) (lf 1843421) (lf 70927023808577)) (node (node (lf 46730922074131) (lf 123157785346106) (lf 46730922074131) (lf 46730922074131)) (node (lf 7822338331541218279556) (lf 936838887815741476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986798631) (lf 3547567)) (node (node (lf 15503581351) (lf 1008922871206674456) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 1098986069003108412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8855504637150434525356) (lf 3252619)) (node (node (lf 34637904994319) (lf 1008922872817385556) (lf 34637904994319) (lf 34637904994319)) (lf 778329) (lf 9445818463007429755056) (lf 16913031292))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (node (lf 1423172670715281452) (lf 9445471630853560107016) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 141302345441489) (lf 17248944352)) (node (node (lf 10330573011789929414664) (lf 116561655005256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 40136939708425) (lf 765703200144965670) (lf 40136939708425) (lf 40136939708425)) (lf 132506789404873) (lf 3440975)) (node (node (lf 1908901) (lf 8855274911780210950174) (lf 1908901) (lf 1908901)) (node (lf 8781650092566125265038) (lf 7674728344649111994430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192090799) (lf 3383707)) (node (node (lf 131404458762415) (lf 116008006680590) (lf 131404458762415) (lf 131404458762415)) (lf 2023575) (lf 8121147447) (lf 107212987940894))) (node (node (node (lf 1171595) (lf 116559775957036) (lf 1171595) (lf 1171595)) (node (lf 34638576082975) (lf 9445831918823750402056) (lf 34638576082975) (lf 34638576082975)) (lf 1892547) (lf 3522841)) (node (node (lf 105014031999119) (lf 13825409102) (lf 105014031999119) (lf 105014031999119)) (node (lf 7969930299079227113608) (lf 8707718980185845383210) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726091) (lf 3490139)) (node (node (lf 6862972516324592599178) (lf 8265060173910305767468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 114912858317001) (lf 62129856716849) (lf 13087653934)) (node (node (lf 1450033) (lf 1062972118612672548) (lf 1450033) (lf 1450033)) (lf 778333) (lf 16980598971) (lf 116561319460928)))) (node (node (node (node (lf 1597579) (lf 1135030264486920288) (lf 1597579) (lf 1597579)) (node (lf 12013838485) (lf 1071972721602969648) (lf 12013838485) (lf 12013838485)) (lf 1663131) (lf 1153060609204256988)) (node (node (lf 113810124955787) (lf 13825065014) (lf 113810124955787) (lf 113810124955787)) (node (lf 1614019) (lf 7674611236765148987428) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3309875)) (node (node (lf 1315106069726666786) (lf 1134993975837704216) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12249124504285802504260) (lf 9445669811227397324848) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 110016382146554406048989228) (lf 3244397)) (node (node (lf 15906218155) (lf 123153758814272) (lf 15906218155) (lf 15906218155)) (lf 1990867) (lf 141303419347153) (lf 14228676692))) (node (node (node (lf 1105927) (lf 13825064984) (lf 1105927) (lf 1105927)) (node (lf 138001528610987) (lf 1062977069569114216) (lf 138001528610987) (lf 138001528610987)) (lf 16980353229) (lf 70926889590897)) (node (node (lf 1220741) (lf 12483280954) (lf 1220741) (lf 1220741)) (node (lf 5302198343) (lf 1098968476816998436) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 3342661)) (node (node (lf 11208532105) (lf 131949449314328) (lf 11208532105) (lf 11208532105)) (node (lf 100948774286038799349235726) (lf 1071971067906097212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1957999) (lf 3449251)) (node (node (lf 61027123585067) (lf 9298240000213807661152) (lf 61027123585067) (lf 61027123585067)) (lf 974919) (lf 2007157) (lf 1597566))) (node (node (node (lf 40133852209157) (lf 123155906297886) (lf 40133852209157) (lf 40133852209157)) (node (lf 35738356244527) (lf 882780298319200264) (lf 35738356244527) (lf 35738356244527)) (lf 1153045214564942032) (lf 3350935)) (node (node (lf 1269899) (lf 138551887888456) (lf 1269899) (lf 1269899)) (node (lf 48933166948361) (lf 792726996932493354) (lf 48933166948361) (lf 48933166948361)) (lf 15638241481) (lf 3391829)) (node (node (lf 15637815433) (lf 954849988058808350) (lf 15637815433) (lf 15637815433)) (node (lf 53331750412365) (lf 9445795919713545322558) (lf 53331750412365) (lf 53331750412365)) (lf 1080995317913796782) (lf 3506559)) (node (node (lf 131403384971431) (lf 950352989795991572) (lf 131403384971431) (lf 131403384971431)) (lf 5973385289) (lf 113643749955258445950943320) (lf 1135014320024813612))) (node (node (node (lf 11476787339) (lf 138550008840236) (lf 11476787339) (lf 11476787339)) (node (lf 69823216672815) (lf 765690006005432334) (lf 69823216672815) (lf 69823216672815)) (lf 1925283) (lf 3309861)) (node (node (lf 999903581552427150) (lf 131955623329876) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8560262142083443753096) (lf 8707908131370195288106) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943787) (lf 3440993)) (node (node (lf 8633913991695749628042) (lf 837765192497971246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 132505178595529) (lf 62129722499121) (lf 12483584058)) (node (node (lf 1369129474381430828) (lf 1004399485335765034) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 778315) (lf 2072701) (lf 138551552344128))))))
set_option maxRecDepth 524288 in
private def p19950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a383c6ad0e511be635687148d7f1ab435f42c78df20b1a36dc6f90db519c637c86708ccf1be433346f78e8e1c92335c7470cd513c638c84f08deb1c5c27844678e12119a379c70708cd101e37b84068de31bcc20346ed8dea101a1e2c6ed07891bbe37883c48dd71bac1e246c18dde0f12163c6c1058d1b0e36182c6887312c4098c10d02610ac61f984390561189e224862698c3175c5ba4bf587362fd225ec11509792f7e08b8bde9747045c5d14b9588a22e522fdc1170bf52e362278b8c8acb045c2b242b5853e0ad215dc29f057502ce1d080b28273045409c4177822e05da22fc44d08bd116e226845a88b3113422c43b587360ed21d8c39b07610c3e151830e856f0a7c15b42b9853e0ae21a9c44f06a505fe08b817e82f3045c0bc417d822e05f20bdc11702f50d56227835486a3113c1a84357889e0d5a1acc44f06b1085e08c821681ff114407f40f988a203e207dc45101f50e0e1fa838297d3045c5f44ba5822e2e9262fc43708bb11341fa845c98bb10dc22683f50712116a080c45102012dc62288b7098b7039414280fd88a203f262ccc290bc5315e02d80d6986f10a42f685d5186d31560668232876710f41cd80c30765187e29485cd0c3d0e0e22683828da71c143694c538dca1d4a363c2bf171e0ba436386cc98033004173438388660e0c22d4c3787ce190461b4c518e9a1832627c43306f20cda61bcc370c19313639d85de97332e6414c4c4b97f60a62624c5f50be61212208c411188f108430e4c3f886a30fa622c44d086a194422e4c438bce1ce43aac75708921d543114c418be2112413a85d90c451cbe2eb85e68d8b1b5436243a9872a0ea232ec44d08b9161e2c3873d0e7e1cba003c0070df21972372c7050dc91b563ab86d4987b11242ea8c3c9823045c6084c3f8ca21ada61ec5450b0a189c606872a85630e6c15847318e661cc261dc5cd0c392dde2288b768d2f1d743998696986f178c3a6cc370e99306e61985e297db02ec5f640c5818a306a61cc30708451b7e21686de986f1d3c39d46df8bda17541ca83e10b861b7a61ac3950b860eaa1d9c5cf07651b7e1d586df0dca1d3c382873b0eb21d4c2ef86210ad2182a619c4d50e7530c62ea8bf8975b0e6c5d64c2f805e023a351c7570d4530b611380ee985703845ec4c29981a1ce2613c2bf0dd31d5c37483c48d6f11341c483f508b11ad635b86b4984b02d40774c238eba1b6639986d898430fac26685e6983f0e7c2114be387362f8a352c73f0d4919d639f8674983b14445b64c1b817a008a60cc4430bee18625fdcbfb0ea90ebe1cd83b285630ac41d74c17892e14d260ac39b075d1c0e3828702982717bc128860c8d4f1adc3534bff97fe1b7a608c4f902f5303e37d8c0d8eae1d52605c43f0a56186a604c4490bb209a43114c07889217641408622980b0b2417e4c038e9e1d32600c6df0d8f1d3c36346e18e7e1b825fcc4490bda18c45fc86230e9a2ffe3a7875897fb1c0c382874297f71d5c3574bf98c622fde2f6860c8a7b113429e4121805a04825fac3f3087a0ec25d1c07b03be2e8a5f9c0630d071a0c3a3866297e301c404a4bef892e14da091c10b02452fb601a802297d313e403d819f02f91c8e391867a897b12f45f44bab80f62eaa5e7c119179d2f0e004808e8cfb2f0c33e4beb83b208325f4c05702712f9e25d855e97cb01c40dd816c823b042c08e4be388620eca5efc07f17bd2f8622186188d7b1be435e4bdf839a05ea5eec6870cf12f6e193833508452f6622180ee97af0c942114bd5859a008a5e9c29b074a0ab25e8c11908e611ec09c8015042d2f3e009801b027211d410b41258216123409247118d3a03a639b871081cf03a40738022979b1a4432d8ba09797077402b817b08e604e25e4c0e7048d2f1e25d85910abd2f1634187470d3207fa5e1c7370d5519de280842284072ed41014661977214ea15ec29f06660af230bc6610ced103e30b840f0c3d2f0614f82bc977f1c74391c7490d35197e32f87228d0f1d1c341465b8cb61a1a385c4670cbe1c2a5dec4eb02d52eee2998bb989ea13dc2114bb789e6157a5dac6830e8e1a625d9c69904011a3e3a4868e976307541064baf853e00f425382b88d1b1d1c3464bad87e610f41d946bb8e6e1aea5d5c1cb02ed2ea638f8ba78e6e19f25d2c503010605f25d1c4ff02f514f621883f108b514e629c846b0a792e860878049037604ba471cba111c60dac1ae88f49743238c46d836111a9238e47188e906ca234a5cfc045096204ba5cec10310ad2e6e041842297331cf439f86b28d931ccc3644b97889a0de41838352972b036c07c4b89889e2e22548c10d0216043c54845fb8a0205ea2fcc4fb0ab90bfe2fd85f909090be617f83cb05f113f614f832b094e030c15e44fb89fa13ec2114b9381ba037c0114b918dfa13563a786de89a7135423084d2971f0c0418c4b8d861a0d625c5c5f702de09225c4c2c906ad2e1e164844d06fa0d4a5c2c5f70c392e0e18383368acb13fc0bf45638aca11cc2b1424582ee05ec07085010a06108a121c2450842090a5c0c4eb0a392dfe25584ed0aa52df60f5813896f712642714b798a4e14c42424b7781ca03ea5bac3ef0bc52dce2b9856d16890fde4668909020e218a1dbc395076e0fdc1d54b7181b603ea03cc07900fa108a5b7c10b0241) (ReplayFast.packedGroup 6 0x35126acc2731329355e34d8200826301140984d558c9a190c4e34d53889a195a6a8c4ed02d9353e2ba8d4d895613426a5c23b0511352602481c51a8915ae273856b0c0e14726a3cba7023d2ece3438bb29a8b12d409740ad80ee02b25dac0491769350e0978d4189a20f0e37c868a845f013c056422d845e0f0c1164d3f80fe07740bd4d3d804a2dba2b0c4f3097e16341a585609a7713b40d8820117ea05b269bc0491a6d34e60f2817a9a6f12c45dac1b304022ed40974d3588c2119428f4d3380c61afc3344d318baa18cc3104d2f89e614ca5d5c62b17550d8e1f28363088933062f88cc09a5b1d743af86d90e060cf41dc84449a5701ec0bf42f18066126c17882b89a53073c0bd47018e621c02693c4a1094a103a692c4ff19912b3e5808189159d348e0e784ff02f1115625f8454925310c41f8865c876f24a41db4d21908a0db441e4d1f85ea058417b473d8baa1cf268ec4270889346e213836d0889346621383690889027e052809f0045345e1c58d158b6e0d2c2d74c3d987a1342689c1150226058a600cc010df93446200833c9a1f101419e4cb38602150c18e8cb30c4113060b781a6826f04dc2604d0d861a008a685c3f305f932b601a8cac9a130cfc36c83c49a0f01dc0574d0582461344681c6f90d01340606d844101dd293e2ea8a4e99ff038c06780fa99fb17641184cfb99720aaa059c0e3016533e62218cf781b603ba67ac4d100c633ce333871299e30d2c1c74cef86020d02676c52d0c3533ae0b7824299d317dc1234bbd81a22ef21ecc36b06020afc1ec492d87c20fac49642b38bae0aca3a1c7430bcd339e0178c76984f111c6134cd58866335249bc5ef0a22183a493c0dd061e108a3a2c0e101dd1c9628c860e8dcf060c0c8818f15dd19ce0c4818b161d185e26687248bcb0f9c49b42d5872a0b5436e86e709aa1ba430b873b01ae0b642f243b78bb2249a159c63305650eb63138c290bcd0b561ca83b7075a339c06b86730c2e1ba43a282d499cf0b5c17086e90e721792607cc0f088924de1f083ef126d339621583aa936f15740f9493992720fa44db4a4f8c6a293a087c10f0306048233ec189031e2b9212cc67d04b1338e295852d011d1d563aa844499bf175466f4a4f884a323a525ca4b0c12293a670c2a70751314e6298bf699bf175c4554cdd8bda31643114bfd8bc62ff422249298baa175c4944cdb8baa175c4c94be5854e2f9266cc38108bd30460cf8c1099af0f842e1842d191d33561c3845e998b30a46204bf58d1e1a6a159cc591881030615980c117e931c666282f4981730fc21a83870a5631c46054b838a562e0a3aac7550df5334e2e185e28017002c0364cd18a8a189a38ec07f0e39333e0548358999b13fc0ef817a9997168c22c4cc980f605ea663c37b06a933160198bc099870a8c21142d585aa1792660c27918e5137e26d84df090932fe27984848ac307ac2b04cbd8bda175430585df0ad2188265dcb6f19731afc3404cb789420ae265ac4370cb92f962158b8f17ca0e9a659c6d30ebd30ce1d38c330bbd1b0e2f786c28e871b043a14cb18bb232be375875a995b00e41d84cab85920d42654c039056d329e25282ba994b0404651c09d0146008a22ac05708a9311e6238bd8994311045c980ee97070dec5c14b7d8bb22df264fc5bf183132762538bc09937102c0774c99880a0c7264bc4f30a6d32562958385066e107430e4c9387e20eca648c6d90eba189a647cc1b0755323606183b0991700e415c4c8998a6182a643c449019a1764360875f0c41321619e8c230c41320e0528b94990301dc0474c7f86fe319263ec43707ea116a63dc03300d931e602d82fa89ef03842fb84f698ef013c0364c758eb6033437544f78c361864211849f09ee14da639c5450c49187e2958c0b0c3e31c620e8c6f866e00e415d4c6d880a1882635c079011d1c26384870e980f17b42ea862096f7301c6148c60893312645bd84750ba531a6017808f002601b2633c5f10baa18d4311434f89f60d3c1874c6585920d4a631c2bf067d30f6379870e97232e441d34c018d9a0c725f2c6d10dc52f2e21582a718020ea2203c4070ebd2ef60678022975717545bec5ed0c451d5e1e68b948e9f129415c4749860e0d423a3c43708b51cfe2eb83e3072a170c2168c610e721cec37484d505ae0e9a391cb6f0e460812059c0cf0165119e00384668e7b17c4311473789360ae239ac4e105f10b9e2ef83bf05cd1cce180833c807700ec15c47298a8a09fc31343d98a860cf202ac05507b11c963198c3c848b045c12246df8c661b7a27ec03709f9048624a81208e3b045c5e5471983322eaa38bc10d17c91c160878bbc825704340954455822a2df2108c111042104be086812e82670434099412d821a04b20b6c10f02d905a6087816882d7043c0b542ab85360aaa156c29b05590abe14d82ae875b0e541d6411f8216047a19fc447067d0eae1ca83aa874f0e541d34445888a1152311c4490c45189622486248c4311243104345888e0d121a1c44706850cf6223833c8683111c1a044078e0a101a360c7050d81199639b86648de71d2437947158e921cd235cc7490d7119ee3a4867a8e131d2438e44f18e6613c2368c7330da11bae39f86ea8deb1cfc39e46f18e9e1bd2376c74f0dd91b363a786cc8d871d5c37846ad8d5a)) (q (ReplayFast.packedGroup 6 0x36b46bc892a80d30c040344253885e094a6d6c103119136ae1468248880f17c42038d289b531b6437149b7822a26da6b3c48108fa0a8c6b34da787c2323a055c0770155101620283188767112c06c85ef076536960cd85388157013c0554c9d981a189a01ec03d1939368e1ca842b0602101c6b942b59a4e0ad205bc5f104f635cc3ac875b09aa02da6d0c5d50be209ec6214ce597fe33926cfc07b02f9367603b80aa88db11ac23685fc8d5310f41da8bad0d52322a6cdcb4f1646063c5694d9987e22f8c3a783b09adb03ac2114d2d8a2a21fa1fdc08302fd0c7e27c817c86370c6c1fd831e8e6f30a461042ed85da1cda61ac3e11869347635e867f024501ae166806b05f51d462f6875097ef066414145df8bbe36623a8cd6d17551aae0d1853887930f2421146a9893e12841da45df88da11ec299451786020d7c2a68d2d0c4d142e27c817889670d7c68e428380f6023a12bc5ed0baa10bc06483ef08960e542e18c35143a1b7426a86e10a2e14642858c0d0dd21cec3a88bab0c4212cc2ef8bf70506095c35586a901d21bdc26882bf0aa5366624f85d295cb2bd4572818f154d365e21e84229a2701fc0fa40a7814e008a64cc43d07692e460d3808e84a717bc129472584f61cf2129c2530e492d961bf8d96965b00dc6b74b27818610f467b40b181b602c45b84b1786be15345b240b181fa01dc0584b158bda1d52585c0b9057a0be21d9cc0309aa10bc1f085c3074e0ecc034495986d20a9c5c8844488cf0d541ac82c907210ece189860a86070da446d40b987e60eca05bc3a9017202dc03486eb074e0c0c18282c3058217142e0846692a726344a989588a8f151c677497f87ea0df460245878b0e179a396c0e10bee25fa287c72b0e5a3034366862307fa3262284c50f0a121bca571c3ef0bcd1d363a6860a95030dac4604a43955a19cc5714a3f943628fc2ba8a4294fb2a0c53e8189150126de23c811708fe26da493c01b0742249a545c5150b052a26238847909c6344a543ca8905220a3c5858b11074a2a1a544ca8b05262c5c54483a516292a2e5458b27074a2cb24a9c26112a50bf617e82f709362f022f4c36d06c223ca2f0c65d08b60e243294069872a10ac376406780ce000403443bb8bc20eec2f44d978ab632aa6cac5d51847150c3138c2319dd28761f08a1c971b02845c64d9384c2099c44c47d38fa61f540114bf984c609445fc4bed850a2dda175c36b05d52f665f68bd89b2310f40708741818603ba175c42b054e0fbc61084cd0e761d0426a86c9075203541754d8f849e07f414c4d89985600d46c44bf98baa10ac2e18bf89b1b0fd41be845a9b1710bc1538c1a9b1317dc5c5824902e6023a6c3c5bf075f10dc1d74d858796116a1d7c3f101860eba6becd7d117e09a444c4d838a860d842c14d81889230343748403880635ca6bfc42b19c102c606880b1004535f612e82631155254e12e826312a535ee4178d79820e210a527c3e7149d302e3288c0a992b10fc64a4bcb87be2f2a13ac26904e91ca62ec8728819f033c07c4673830619ca49cc5e5127135d61f7872e8d5b0a7435642c7853a0b1a694c6371ae928962128a24942b17b450a492d89fe34a2090c3ef1259042e08581208e33045c38c4d7788921b7a1d8c3f1076135d62f882631ae717543114d0d86ae0d541688d0c9837170c60d83a6869f108c040834e9ae3039407c4937926e191c32087fc926f1ffc32688288fb7094449b47d98fb2144428c87da8fb3202c28987d89adf049c0474d6d8eb2300c3054cb386c232ca6b5c3830f25313e14f82a3189d30561fa837d0e8d10c61f88431182935a614f8c8d87e210c46464d678bfa108a50ec5c31439311e22180c30b9e311a6b2c44f1989358e3d281050ecd10862108bd8847b08f42114d2b9a56069a69cc5f70c35331622182a3073a32260708c118bee108a5cfc0db084520ae5cf864d0c7a20aa5cfc7fd0c6a200251cc81110120a9c40d430d861a0d4a512c3dd088928762168c8907550ec621883b0942b18c46044a038a26160a4ffc07f09fe34e24f8c3ef198a1cba4f6c2bb066d27a64f689f11406063c4f449f1830a27c24f6ca1513da06244ff4a178436091a4fbc0090026023a4b1ca1712c6063c0ca8a1c92c727b40c989f6857b00e425082bc8aaf15642ab84848397072c22888550396113446481051071104e10f8246881301ec60842978232045c12541cb8396258c20a8413089a102461680ef052e00d410d86570caa092c30e807b19c528860868b9e8397258c20a841308a2102407781cb04360a3412341cb882a104c20480ef0436091c0e5824a93e3060c4f8496388a20a244b14297852e0a4c14a8a20852f285414b8a36942f28ac50a819113e1258e50b89631449285e20a8413089a10244b18a17052a28e432a86570b4230b430e4d59829616c24c7c07b02ed2616333867e92bf11cc29b495b92be0a9c4ad496388a226144c782751ab2258a4c7c98508a225344c78d6184f62622525c4eb02d9086610c8246948f139c28f4a2f948e28bc51b86031455291e52586070c0a291a6afc04100c535765ee8d48942f285c1498a24930b11444c2898d84de09a4131894a930b11444c2898d04c2254a4c2c45104ba099c4ac497f82de092a13ac28104ea25524a4c97f129209ec4c24d5b808a) (q (ReplayFast.packedGroup 6 0x158a4cdc49b0575193e18a82dd055515ae014856a86e315b419d83708c93193c4e0899b0c9218cc4cf456b892206542b58ba916dd24de49b8ddd8ff2207c321881c9abb35740914ddb8c8604826eccdd90c6a190448c4dd9921a18ac4854dd78ade291a6eac56d148d374e249802902452616013898500c5374624681228d2b1a2c34a8dcf825e00140b64dcd8c62183a6e5c0e31b520cfa6e4c04f1a0d308e1b08c229b8f20c4081884c9af735ec41c4dc594d20b8459c4dc3803e004404749c9803a003c04749bd805a19ec35c810b0a2a0aaa4d4c58105c6236a327c9a9137a18ec32789c4937b26f431e89c8933727044d286351335270631b864b0c9a27024d4c9a9133936561b08d94930b2614085417780fe05da6c9c48709620b8c2bd84d09b0f122c5108d7f85561ae43424d13892a361a0bcc1791a2605f23a0c43d0e8133de21b8cf69a7314040be4cc388a2036c66143438daa30341a14cd1809206cc0974cbd81b603f2636c5d9046530ee2218d38985309b4668434386860d041df8c6c97a30b84155416980e205a24e5c50302f5191e6148a1486a70d4c32389ca8a8f0d842a349539b26254a282c6450a09038e1ef8d7e819f038c06743fb8a060fea5e7c1db04762f3c5e8817e85ab0fb416a47db8c5632f227bc44309ed1cfe066873e8c3f110c30f46c786ba1b1a282c42f0fb50c2618485049397269c31e89ca8c1f17b430749a9935218e44d04353935218bc4d342cf859e0d4a252c4a5066d262601c8c3a84ef09dc4c44cc3873a330a6e0c30706a936fe12a851316a10bd627082f4998f0c1c6634c39889e30e26dec09311f1029e5ed861c814302840534dbb9a660aaa6dcc4d1055636de35c870e983f0c1c1bb8caa85ff121417f8c1e8d53173c06186a9081d145e213851698772f0461d8db589422f0214bc0e1052d09ae133826a9b4710fc6d14db387960d4a383c7070d15310e2ea8c429b4714ac5c24d878cf6048a62cc5d518b234a26bcc0c51759090e08c81170485323e06185cf0d52311a174c2bf06ba0ba218bc5d5062d1d0e1f785d70e85130609384c097fb2eac5ff8c32875f013c0114121820e03646bc8d87191e1d6c37a85d5020620f41d7838317fa04842f14cd387c2334a6bcc1031af10b9e2e182e69b170fac6c543af8b7e170c1d788409b0f040c4254d85804a048a6b0c90311be0a9c4764ced912e07ec4884ce183f2225a609c32b195125f62e18c1284d709ac4be4cad88660e1c22d4c91886e1d12638c0b519ad30d605a8c33885a30d25fec53d12520e1c3294bfb87d6133415f83950e851d2621983791b0a1d22501c37908b524ae38386808da70f9c5fe46c990760d9441f469783fa280a173c36b05cd188e1408d608b9b03846c445cb8d921872225c2a708950b9e21582a7099a0b9a225c3e108560e9a202c6dd0dc6303436884050c45101e0ce828285cf0fac17343d99a520ef65fd8d8e877317342e58484838f1a5c0e3431787c230ca06cc92b18e202dc656883f06021b4c21b884b0baa09bc18b883b187e21141b085430c4e1d7436c8733077a33b4420842b01b220dc420842b06c2150c2ea86270eba1b6439983b90eb61bd43ac86cd0602178c2df86c917090c5e13785d5107e0c5c422854319220f6218bc83f06ba0fac18084370ca23384420839508560a9c06c88370bee30642df83a70c361b8c28386d1062d036622580d9080d33863288928951707f45454cad8da602dc656884519c220dc676884107c210dc6c68c2b107602d44bfc36b12fd33b664986d299c3212c2ea8d290eb61bd421b8d8d184220ea656c6d3193f10dc64ec65119b131c6638892a8da702dc3698848982b0fd41be84588d93141c18e42e7874e1b8c26a86c90e760b9a5f1c503061d1b4e63880b70da621042e183e11096175462c8c8e8da72f8c63880b7182a20fc6c38c5d108a1b4c6c888368da70d842888301085e1b4c6094c15982a2f8a647c26f17552f8e2178c71016e2f8c0908841109620ec15385c304de2eac5ff83a698e302dc41c4be386220eca369c7530da60c725eac4cd1ae92f2e2888d2c95030fc45f142f787ea0b241be82f68dbf0a845ea40b7820602da356c225031e2b222f0c65119d9174609782578d5a1a2a05bc6df0ba2095c1fa80b701c20fbc21b88d11b1a03bc2f0845b118e23142ea80b506b610ac1808543191e16fc5c28507063a226c365828119392656152831a8dbf364405b45d184ae0fd421b85d10bc1095e18880b7076610dc12b86df15020fbc61580b5118e23044bfc42b099a33845e584d5077e1cec61046df88961d1405a88c711a21b7c46747858446058a12bc0b704ae1e1405a8c2a8f0b095c05b83110766231c46080c907de112c46888cb0baa194464f82d484af02dc18883b3086e038407780b5119e08d4463825711a10ece061843707e232b46cc40b7820602da13dc37d05920fd4638897e816f22b41d98437192602dc06c844b11a2363446385f104f6368c46245d1987e232a05bc8d111821e243c280b7118d0ece08183b3119d02de153842b072a036406483ef0896175405b43b38ba2265445688d10766231a2e8c311191a0ebc2e883f1086e178464543b3876609ec3ac8d729b63060c56049958bda17bc4ca4b9b973609126d7c5d70bc536b624b84e29257) (ReplayFast.packedGroup 6 0x1e2c08487669057030c64c481d8f162e6c415881c9737193431b88208c1b170c3fb43898c1a300c62642f5853e0a841fa838905e907ae0f580ae92b30f744ac4b8b820e1db25c1c1030ed92df60668cb11881189662088a50be2150c3124b73853e0a8c2208336938b1754669499f889a3312440c4e7092214745d48d3c90db13e469f486b930e097c4cb484d909a0d4c4e2484d9aaa26ac320899e8fbf0b8c033402b89120b840154771816a33da173c63f05cd1dbe15f8cae8d8b01dc5e18d0685d30afc153830105d21b1419f46c7964e001a2e5c62b0fbd0d9e1b385431081145e13f851686871334621423390fe172c43586c7058a21bc3288a03046621f4440887b04d20ff429f85430e9221d2119c2c50ca210d4229883110de280c1f6887d110221ec4398269099a0ff41b58c430a8a08cc2f88869068621b2363c87f0b9621ac21a8a03106221f465a80cd0bae0fbc162892908be0f340038b95072a0244363887b099a1dbc1bc8875088e0afc3a1476f996a0f345b88b95078e10d422f845d089a0e3427b873781520a1a363c929000e0e5421a845f06b60b1464e8cd510ea21cc22382bf060234222e5cdc710dd171615f83650a86343c69844f188561b1a1fec5d50e6e1cca129c26d04a508461b085110bda37342a182110e950f061c4853c858b0b1443843438152316a162c8310b8a0e0c1fa8453086e363422d835b16e608ce501887310ea21f444080d90baa150c4268233181a0d0c313809104b632f2119c8810baa0c0450187390d961cac5718b750b7e08cc1fe85eb0b9508ce2df84c9098a21bc4408543140621342ea83010ee21dbc6988c850eb61d741e082c50d4a1b646778091197a096c4358233046216e427885070a121a140978b8503520a1a278c5430602360c0fd8cd10d0a1a24379867117e213c25b9c3f5086e116c1ad8d8d070621bc501887f10e62f2c43a842f110217b42a182110e561d2c6c182931b99171662e887a8b8317142e08c3c968f21cc1b48870967f0bcc1c84adf887e2e0a3cec0270f392aa62c48c9695330dfc65546c7854e1b1a545c35b148310dc22f4a0390fa21bc31b888092f306ec0248ba1012a252e3388688928f13cc2c7853685db0cac17649458936322a482c4ab09a21c3434381bd1441240e25884d107862e82480c03917ae31aa47fc6f70aa523f625882e1004e123c6c38a210a2a3502015c02b17a523c6022843891cb12c40248d4289970b84012849105561af433f84ca857300e415c8bad1781235e2ce8bee918f344c3874033806632da03cc5390a6e110c2fa8078916b0fd462e88a18ca632d2156c495055a223e65c810a90ef00bc036485d8c96036218dc519063521066f38a248fbf170c2ea8cdc8fbb15bc2be8a408f9b0c046e546a98886173c06183b50d520ccc207479f87d6170c5f2479d89162f423cdc4b509da06f46e747998d0e1a345d084650e2d1cce31b85d50c4d0eb6136854d0c6e17541d6470b96a62bd40de8adc8de310b42e18c308d8317fc6ed46a19946078467f469f854e0c6a00ec017003a02ba126c119022e0932339c5d718e118862158da68c2f1f743ef8ddb0f99152648788611bb62442286c85504d703644614081810202ba130c26104d6252c12f894484d70974132894684c3098413544cb89263612263c5ab04191296070823f1735100e2018b73167615a459e4403967e2d1c2bd8b4c87f30fe4373867315bd0fe65548abb030e2a62098c02502620efe5ee8b6e873306d42a942118daa303439983bf0c41059e28c851112f104862198a02800f001c46340b1817e02c202fc5ed18e50176072805c800f23f40038de110b901761428b8a800f001c02f88d6800f240400388ff0c96036c21b88a10f3e1e6c1c183f508ba3634472845b11e20d6c0908903120a09a402e85431b2a1d74048873101f22a2c0688877010a2f62090c5ff0ca5017e480800711fe192c45085d718421ce4606890500bb192c06d85d704d230a45be8d29111e240c45a8285094a3622003c437120222842eb879f0f321e743cd8c5d11ae0fac20189030c862414090844904d217b45be88b51082310c3ac875b0ebe033426584c70d9a1bd433a86a504621d142f185b9016a02fc06b80b100ba017c17182d905c20a14360888f07f210041cc83190422239434f86a1011a001c38588770a1a15240b386f08807240462e88d707d610dc45085d7094a311464e88e5079a23c41ae8b71172a210422382bf0602096c04880cd067e241436b86d90c6e1bac3ae840284a707ec30b4121920a210412888a104ba24045be87610d6a0a640fb85ff024221743ad86a50cea1bd43ac8c030ebe11242eb88fd019a0fbc6ba8c6d098604a421b80db181621dc0fe81f904a623fc44788e518ba32b41c388d7079a2dc45ca81ed015216c44788507057e37341fc86c09817049c0778163016a315a47ecc0b11f9379e1a186fa9bcb17dc0708de6894b210448289010baa129447f88c70c761e7c3cd8109020623f442e838311ae308439c8c0d1a5230a445a888f050a37946154de9850a091a1dec3bd1881379e5ed8c3a9bcb022c0584de396a22b040c58af4894b129447e8c0b118d378608188409817042442044a5870e14ac32884350c36103c605841d0949377e1a58562979b2f3438b49c183da)))) (q (q (ReplayFast.packedGroup 6 0x19a007c9cf068a281c012811d0cfe199c1cd84bb05fa0e7408a800f13f6011403182d305ba266c50242fd939e0d145038025023a19fc35e829507360f3c1e38a0b0c9e281424d80390576023417e4345939e0dcc169841914120d142c981f7052a046c0d38a09097636b21a2c9cf06e610641a28a0886e7273c012811d0cfe199c6af89d506e60dd450486d7109a26762c98cf0909b28244e78345804a047433c868706891b5e14a818110990dd6012811d0cfe199c6af89d50d021be42468d4f141a07ac4ce4373939e009408d881313fa047433f86810cce1be41ba83731412123420c8d5f13aa058c0f58d4f14190dce36b8372868b0d14506499d93f60114031484d86220cac3e78a048daf0b4c4fe83750dae283425d85931b5a0a5408d81a68daf009408e86790d0e0d161a284af836a356a1bac025023a1a0437c867f0db6199c22989cd07260e6c50380cb14120dcc16982dd140a00e44cd4373804a047433f866700c601141a2c14b13f5032e012848d0b020b8c6af84d109a60dcc031806706ea12ac25784ad07de0c0406586eb0dae0d12409c9cf02ba050c50489fb008a009408e867f0cce1064031411d852a060408e44938d0a19ec6e8441987362f2a14ac29517ca124c5eb8813139e00940ae8a090832048c34086f9109a2f5c0a189fb02ba282440989cf17ca124c01281230cf21a1c51081a9041921362b38bd09027056c5eb44198962050c4fd43539bb221341a9899c852b0a54500440b85c2204a14aca1114062f942df8bd70832102c1e386051752186414a8be308b20cbc35542958832102c30c8a11052a37644d34be5941e106c2058c2c97c7102c1e385a119952f5e4fe8a01031e0a4c437439d873e0e7424b8cbe976f12fc5db4bd3873600b415e8a0497a313442d582e3140d2f2e16982e105c628146098a06875f00bc1ce83a100ee0eba5e1cba913ea06344f34ba9832a062450543c9878e0f225c1c4b51a921c1c2a94ae18676025e6a486890ce2025a4e5c46908d6157a4e1c39b1b2d113e469836d11b10d3622783cf069a108a426c84d0c7a18dc31889c2937b24543188916933f13b40de816a847b08fc11e497f912207ec483495985b61f3a4a4cdbd112d22d621483e7181e1fba225c5c3089521763c587ab03f61dda12cc25916dd20b62ce86aa904b08cc43d851110e507ae03b834b00ae07aa410c59919e1207e13089489027009c6c34807892a26f23f2c42d0fc91f3e01687ce855b00b4156464f891e193a3fcc63b18511fc62138958855f125415747c5830e1f123f7c62b180d020e0418be28fdb020c4e547eb989e0bd23f4c3e112fd1f9e2ea8d808fcb0f8460d461f8d52187a34bc6450d2d1b2636488448ea318ac3a847e18c6636522f0c4350bc1188e1378622855f00b415747d3888210f45e047cf892a33ec08547cb80720af41998d0b196d1f1e2488b6e8f8b06bc0388a4a8f2f0d7c47a47479a42210a3a2c4911a7913060ff869d174e196c5b7846119a1017e322826d00bd0cfe10384c085eb1e2c19f82f50f62376c3db45e38a5a30ea210c4350bee17821fec43508bd0cfe19f8d6305e90cfe4cf87ce85eb1ec419f82f50f8a1f9c3b68b9b0fda10dc66185eb01b60fbc2288797053e0e7415087f11ace18dc2f183cd018e31143f084210fde09a460480b50a86310c3ad83fd098619d43e587e88bc70cfc17a87e70f621fc431b85d5073a1db422880db17361fb421b8d67198617ac3cb8b7101f2096c0488d730eb61bd42f186510fde30846ca87e907061faa2f1c76d01b60cfc5cd82f50fda10dc1ce84511ace1ec43e287e70fe218dc66185eb16e2096c6b9875b0dea0fbc2ea85e30b7e310c008801f08ba103c3f48ce30c8f13343d542f585ea2e6c3b68451198a207c3d887c707de1fe46ee87e50bae1d143a388130c8e334a3a3c451198a207c14f843d076a16fc6d786478c8e20823a2c7e50bae377440f80b519ae030c40942f58eda03943e98807079a228465a82f5195a004423b80190e8e10dc22d85a500da1d1411181631b8604e42cf84c08e8f16ac3a3480f8c562002403c76d003e00645f680af1ae1201636b875b0b891f8e2eb80cd0dd11f5e2a6826d0c4d1df63be88048fab300425947d3889a0a8c1ce843518211f462a1863b0c4d1f3e19f87828f93206c2e1882c8f8320542e188248efb170c403462595d62b840c78a9e8a6b023429a433f8f160cfc3d887c117361f243cb87ab0c961e943b6877d04ba1d9c3be80cd07de10dc66185eb07ea0a7c15088b50f7e18942108c430eb602d426186750f9731e406b47c98f5621746b587a48f830cfc5cd8c5d0f490e262e183888e8703343a1433f867e1e2c3d887ab0f2e1efc13185430c960ff43c7461782061d9a19fc78b17521e3c19f86290ca235a430b87b1086e120411a847d0bfa330c22980110042007c00c87c1101e03643e947c1886e120411a847d0bfa330c6ed87cf0fae2fe43e84617886e120411a847d0bfa330c6b4808d0c2e1f543e587c91bb61f023eac24f0f62040c3ea87d717961f4219fccd50ece0cfc5c144018c6e036219fc4370f2e32d422f83cd06b62e5404887b107da0afc2238bc3067e100418088110fc618dc5be4bc38db21d745e14bcb84c61bc25e1cd290f7d2eb657a8b13030e2d425d4c7a51737) (ReplayFast.packedGroup 6 0x2d2a025c16701b6012c65a83cd07ea2dc407c873709310b0e0d8888b000e0a9c44442c1830206840d18ac116a21d142b4867916961a1c34681470bbd012e2f4804b02cd09e62ec8c410eb61a943758c6d05820b0c668894b0131012e48382791686232413880a903520ce406d804b06d6239a063c9a7018e265a13cc39105a609c446480a903520ce406d804a818f09744c9404b950a28c451a80fd01f2242412d80c719b6210c1f788b7121a228c694875b0dea1a94375804b019a35d463684c50ba109c61438b2f10d609c413c89828c1f05740ad814f02862d2c5348ac115ba123469e8d0306e517a6483838f168617a44734271932e264c138898682cf183c0b3495b90aa221c04988c48c1f183c62e892919522ce440c826b84d6256a40cc92919522ce440c89608517038c003416782ce266c145826b1033040c4ae426b84d62332145c8190515258642c8007054e215a145c4351252117415a828a92bb211c06c883c92af215c43184cd10c124fe06c88ee909b051456e4825835606bc0d889c68c1f217c1fb85fd81b2239a2efc79b15b9130629c85fd16a11266471838d16850a2e4ad8b3884c310bc3074167933609844948c5f19522ce414581670bbe2d540038d610b86077e47582a711b9059e21b865d1252317c6548b3908be2d440ef8166851723a4145896112e225bc4b6895717f225aa145c0d91342040c49f41df83022d441c68b39162615f42b78b4b16a612ec24c84e3109a0d1c236849d13962a141e48ac1034e06a4075802d03c6077c0038a87098109864cd82610d562d42130c92918be32a459c8167040e0a2c1308b2e82cf20944748167054e26c428c8167054e0b12412cd610a262092260c4c115b919de0d38d2b07f70fec33b45fd8bfa26fc69689b48bfb262c4bd851112ed140628085fc871317542f6838892b7256c4ae49b383022e1430e8d3907f1262e289851913650d862a1836084f309e413f898a93bf23041c188c293ab049c1058162938f2d4c20c8a848aa314b45c241bd89da011425a81bd025e1c1c2a847d187c2271c1a987d0939f07e444847d18b8625f21fec651070e0ff21cec9cb0739161613487d086cb0d942668584939b0afc375880492fb2e646d7472b892a048a2e2c1fb0ff209b462545858a86161439586d5181a17120e3c1fb0ff215140e34211885e08421ccc4b5073124ee1a88d0c916b121c49d46418c8222d22e5c42d12f90a861f085ca849b0a8412648c7804a0492327c0270c9d0bb601c82ec80f3021403c488f848602c2014c029118d084631882108fc70fbc3f1486b911e21aa4bec64312f9271631589c492f301c44bc48e5891a23923cfc35d0f3d1a8608b86a093032124360882e90ff0cec0e28b8287272ef41c945f3922e18ec48744dd860221fa126c46f0902260210cc24d043213742f9435985420a8c1ac49bb9252001a43fc35d18c520661448953165d059e40c816710fd0e4e0728285049a0e4a174c3df06ba0ba24d3c26904c6262a4c0c5570546333c17a47cd857e0d743e6488f84da098c4c0439d88660e721d5cc530755206e0fd8894865b0c8c1968422884317fc210823281030f1c040436186c233ba3a1c4470bae13341b28c21057e1ce43a186d51a2120660b385151375145e2ec85168dcf206c40c802286b30d6417a42198432058a1e7c08304790d360418422810310cc61c405980b20f3c211834d01010abe44782ae8c4b18944d381890dcd269e4d38ab6938301142588cf48aa717dc125446188c2118c2a949a78c4a061455546e795d6060c586467d95ca19f46d88b128cfb19f40c28ab086a30a84151835105e90fe61fc86e7134e06140c98aa2934f2ab40c68a968dcf0fe43738195148525561098bc88c372fa469c861a8be7136424245c9805a12546ae443b887617cc2e486188aaf156c17a85568d3f0dac34f481f89e616245f3427d8ca6117a13bc42d0bda18c42ea85c318a2334a130c261103e09dc138827d12a909de13b894c934b110c5c249a381b62ef46418bd888630ee46248be0807710c401d8a80933735ec4cd81090206217a4cdc8c9020a21524afc1e5009e0d2c49c493b8ad2291a49cc07f015d21361a5838c80c301843418d5a88d311a44af4813886a36320c3c187035e1f145fa82008bcb24e42f283dd07c624ea390c4b11799180e5338a690c06299236bc115022e07c222ac25d165d106622a8adc875f359417a439d86f20c1c6374393850a32921a2c1e102ed0bf64d289a30c562682096c1b502590a560dc820084b3278c52283a51475089e1a58595138104b625a812c823b06c46a8411b8d7a1c843898d3509a1032e6db84d0801f003c4f38223019500c625781b51789003e007815b05fa277c00780310736089c5078a01068a282424682950302046c1e783c713fa069c0468bd3057a0a4c12c85ff0c0a284408e89d518ee0ebc68f847108fe167c299411d801e0a5408d81a717a60d1450489fd023a19e43438375029227ea1bac4b119a10dce24684b109a10d160b0800e85fb02d4065c41b1935003e007881313f9003e4e78025023a19e434086870df20d14503800f141a12bc4fd814b141212341718d4e801f273c1a28a07004a047433d869b0d021be433f86db0cce0a540c089cd0726003c504858105c6032c102c2050212)) (q (ReplayFast.packedGroup 6 0x1dc047819d15ea13ac0df8add03d62d4c2d78d4f095606c41c7870d067223fa0dfc1ab0962134437c8694836f2c4c5a881bf015f345c1c84043962600dc5a88043168615fc05781b7150902be03b8b2c80eb2ebc09c8b39062a234a021cb13006e29a422982ed1672009c02182d300ea2a146af86630d1a1f14057407588a629a402182d305da2ce4013899d16a601d4102c04517e612ba021c043037f2a1401b83910ace06de0c380af880e2bd2021c391071626742b3833916a6139c021807582822b72021c4af0e0e0e62014ca6916a2012c5608025092200a458981910e8a19fc34086670df2010c1698d5f150a01d45a5857d1a9e0dcc20c8b5280eb00940c887450cfe199c169849100ea2d0c2bf806702121c8a03ac02503221d1433f866705a6357c54286790d1a114c5188a3506b60bb459c87cf055a109c1898a250df626745a9856f110202bc57a811d036201d43618704815f00940c887450cfe199c1698d5f150a19e434384af15ba077425e404394d22d44560804b00522c4c0c887450cf61a6c34086f90cfe199c248802508a6010c0578b4b0afa06dc6e28d5f1a9e0dcc5428b5303d62b720dbcb5115822c4c0c887450cf61a6c33c868d007206dc57a81a70f8a320454241b780720adc21e807b16262d445a5857d146628dc1c8838b0b5e34541a3855b0aca2a1411e8b2f036e0802057c04b15822c4c5a881910e8a19fc333867b0d36010c58981910e8a19e4343804b08a60e442c98b53095e052c56e404396262d445a1857f02720812014cb511582010c0c58af500f606044968b53092229a422980af05a606fc5a18bf7006a00e45478b3905b22d2c014804685b32fdc01c8b3905a601ec4968b530b520e3c19c820d09ce06a40e681c9150a2b745c18d49100e1a120dfc2d303162bd403d8181125a2d4c248802506b606fc542804100c6198c33486870df235240238add028e2d2a0dfc07b125a2f7c0e6850319561b12057cb510922114c0578b4317ee0e4401a8039151e2ce401482e4815f01ec49680af167200e45fb40af82722d4c5a8856d06b60c544d6815d0b59010e560849114d2009422982d916861d1402186790cfe1a0417680390dee199c32f86f916962fdc57a80af05a6011c5a988211abe2a12057c4eb1686114c3a7839107162d542b3859906722e045a984290c0212ac0238b7f099e153c1f281bf0bba1d52023c5691a99010e59c8b4308a629a4248810b0d021be4172839105a60ab451286fb07ba28c451a80af169626140218041008e2a143748821095a2d4c2b484d0815f261402280ae85cb159c2d4859916962d4c1708d4c85b32b0416c8b3906b629a401287450cfe199c172849b16960b8c2bd860e85cb00e45348c8b17820b4c1f98063007e01040228a8515ba051c0e88c051a0d0b66560849114d2009465d864e85870b0c100869d0d3203a4346816d08c6119426842c383560b0609f8adc84f316346784271904205145428add0f3219e4085419b8336369427b8d230a162e3418f426b81d219946a780631abe2d4c0228a850ac22b7211cc2db055508d60ac8d1483cf079c1b6830283cf23a41b788d282cf1284645413985c60b745a58945167104a629b84f90cf902be0a38adc813b0b4c0af814505de2d2c56e8b430af60dca04dc0771509012e04d804b015e027462f8929195209ac59c40af813a317c40c409d886e03845198a37196a29041e683f107ea03bc6548b771ae22fb403b803518ee023c04e8381041602bc1e7805713aa049c2cd81a6813b06045348b39046a28cc51b838d1bbe02941a48b53047a2bd41618b1303420b045608495021619e4340868d0df2267c56e814702722d2c2548dc509a1026e4cd804b013623241428b2f121a09a4451409b9192026c0258567013a04a458989cf10f104a65188a3503ee056c0a7815d028629a45608b4b15ba0114012848d0962374433c86810d0e1be421c8a21099e134413282e505c20b8c16c829912fa1abc35885bf0fc61b3460c8931127a0c6c491409d8bc6082c5898d9112120a44486890b0de2001a04dc04b133602742f48129067206040788235035202a40b78a8515ea05a403886910d262e9c338809b000201040248a6915ba05345a58127024a2b02094c8c912fe02740938ac1162606040ad815d028629a45a58add118e12c4246867902621a1c510826505321abc60682651b2224242f2897d0b7e30640948729175626fa094c7d11371031e25c804d025d028e1ba8adc813b28cc51b84f70981012e025856702ce036c04e8cb5148210dc62e83cd07e20e040778b71172a32a403b803518ee023c5348181014606a40f681d503ce2d4c5898add176612ba051c18101de00d463b8a69167228cc51b8d07007e015c56e80a304462b0433b89850b361262051ca691672159c2d485990e322d2c5a98af51b8a122c482409d84e2059c06d804b146228d446480c7165e04a404e80a90146078417a8af511ce22dc3d088a3121a210c47985f11882176406683010eb21d6c3528bd90462242c11c842f0dd904a646480c704122c4c0d480f1146228d454288b7114624344218c410bb203343ad86a518da04a446c83ed0dd60afc13c41298252210c2ef8a6901aa2a3c27087848bbf0b4c2b384e102aa2d2c4728ac08ba3060404744999b8a) (q (ReplayFast.packedGroup 6 0x114c1ad80650506023c57a867d00de01dc0158a8516a606bc2c68c97072214e469382d3007d0196229835b0a0e06040cf8af500562d4c2c68cf107222a1416982ef035e01c401fcb39021e0ab43e78679084a289434686fd02da1b34277831c805700ac5a5848d007e0b4c1778d4f16721c3c33d810e807f06c40158b4b0aea0e2c019833916722dfc495810e8057166c59f4005946628dc00281a3005600dc0a984a302762d2c4a38b53007a2d0c2b98b5315ba00dc203808f15ea1c2c03b84ed150a0cec5c1403d8346168c03c808e80572b0401e8b4b091a00ac5a18a69000a068c5198a371b86272401f82f9007212843e587d318d60b2c27a8c490a7500fe171845303ce113c2c78b5309561344389866700ce0424460403d80562d0c5348005034628cc51b859d105a235c2218bb901d62a3c06a8d20805729a45608025000a068c0fb850708a628cc51b835b0b460e441c786ab08d20b4c164819b08862bd401e8b4b091a00ac29f882109e6251c5428d2716720bec1ed855f0352074c56e89030816160c3808d1a805729a401282d3059228dc519819b0d56110c01e8b4b034600fc24f8d2716aa186459c841d08ce01dc0478035151e374c65c802a807f1aac22181a3146628dc29b8bb901b6266a01ec1a3146628dc24b8aa911ae2d4c5dc80eb028e2a3c56e870b01aa01146ad868300c900162298005094600dc0d28113162629a45198a37080e370c0478af501be01dc03c8a85035e00f45a1803f169616d417184f30a762c2c2188559111100fe5898037080e2bd40d2808f00ee2a140d781410b1213840f98139111100f60d78a690ace128c5198a370b1a166c5a98b4b007e0b4c03a8b39007a1f4c05c866080eb009c2458d5f19e6353a01fca69175e0e2c59c8dc50672009c245826b0e4e2dfa002ca6916262b040128a33146e01d45a1800516961604171848d13822b7408a803f05f20a7c01c82bd09421f2c21e82cb05920b345c98bb9090a10ec29d80850dbe35e42dd8926807f2d2c5898a6916860b8c0f388d30b6a0d7c46a855b081222244128af4800b2c4c5608497013600140c0867d1392370c03d84f9063e14dc29d8c1909ae0ee2002c2d3092e2d0c27084db000a325c6978089007e2ce414f8bc108762de43c8836d0f4d00fe2218a33146e1f3c4c2836d007e01043d387ab17262a14624834e800b2d0c27082d3092e130c5198a3716a60d442bb87a7033a23a443d890f1956109c0cf840d083a107c1858af51776137c69d86190876001448985bf000e261418b409b892e2c4c5a18ac103ce251409c858916722d4c04d81810cfa0a0c03d84f9063e00d4615853a8137125469e898510e219e4002819f0d1a047457a407594d22c4c560802508a601d45a5848d01360b4c091848d004a19fc34086670df2357c6a78a8504f22d4a04dcac1091a29a45898025072216345a98167167237146a7870d0e1e1c4c343867b0cce042c6af81810cfa2a1443684af15b901d65608b13092e166c03a8181025101d61768b39092a114c2cd839105a60d6c01285071a7a0ab43e786790cfe109451286870d1a199c37e8d5f0d9a2a1418e8279060a2d4c08e84af15ea2b740ee84088053012c014807502a22b045a8802f17ee2bd40c58453013602bc04d8b43005e2fdc57a818b05a603fc59c8491013a1c3c33d811e815f2d0c5a3820b03cd026e0178bf715ea062c24884eb01462d2c04d82d305de2ce4138810b16a61a0437c80468137028c5a583910b322d4c255802f17ee2bd40a2820b15ba023c5e6809a814716a459f40758052012c03a8b511626114c0518b430afe00bc2038af5175a13ac05782d302b22d2c24381bf058102be22980a31686079c0ac85b681472c4c0178b51080e2bd45d680a305a60bcc16c8b4b150a15f403882c2814700bc2038af516262d441c8838b046a2a140ac87c516961a4432d813f014501d65a88b13158200a40258075015e2d445608b13032201d41698b4301fe2ce417885b708a61d1c5898b430afe042446540ff862a1f3a057c2d3032212441ad82ef05e62ce45a5810b055a15f43408a250cbe1be437f84d109a61bd423284ad19a6147203acb5116262b040c88075168615fc05785b703cd02be24884c305e22ce408583150d021f3c157865f07ca109429088eb071223ba03acc6908a60e441c58b51005e2c4c560833900ea16bc2aa83470ab602bc5198a37034e34ac0c38b39056e10f4036823d00a203fc4cd4187950a2d2c5a88b131582064408586790d0e0dd40a48adc80eb159c0c882f10b262ce45a9810b09ce19e437b83990087053456e4029809600a40218a6908a62d4403a82d302a62d2c24381a1006e2fdc0478af500ee13ac542818702762b7448181bb11fa2ce40db857b168506de25380370fa6023c06f84fd01dd061e09d872115b901d65d78b3902a62d2c24381a1006e2fdc0478af500ee13ac5428041030e01d45a1418787220e2c2b3859905ca0ce45a9870d0956070447f40438052012c01b804303020a0c5d64075975e04e459c80271a66193a021cb1314d22d442298043169615f40c38b430b6e01d417c803d07e630140cec79711d1061e5a88b4b090e2c4c2be81b705a60b645428d37030e2b7457a807b033a33345a98d4f0e220a5216ccb511696121c589857d006e) (ReplayFast.packedGroup 6 0xae0158029000a2d440198b4b007a053c560403d807a2bd427583110316012c534814515ba12c401e8af5031613ac2438bcd150a07640278d0706962d0c2bd851f1a8e1c7a025c4870622231c33f86810d7a197c3ce851f167215ec1958b42807b073c27f8066805700a40028b53005600f40a8804b169612ac5348311065e0ccc5a18b391b8a15cc24580cb0f39012e0148153007900fe2468311065e0ccc5a18b39005a08e201ecb53007a2d2c2558ac1091a00ac0028311065e0ccc5a18b390ae600b416d8db8807b2b040158b5300520014188814715ba00f4385832f06662d0c59c804b092a00b402282dd1afe351201ec0290056167401e8005146628dc27c8c171bca2fa201ec02b034600a2015cb53005200145a8806f005600fc57a818b007900fe0a8818116a2139c5198a371582124403d8441048a07340e48a8515ba057c5a5856900e62ce40168d5c805701bc0c08b5316a200a4002831114d200ac03c8af502a62d2c2438569007e054c5a5832b02762d0c56e82e3120901e65a884e700520014188813b15ba01e45a584870ad200fc039ca33146e01ca03cc153005100ae037818116a62d442738029000a0c445198a37158212440c58af500562b740198b4b0ad200fc039c32b00e62d0c43f8a8480e7073403d807280572d440378ac103162bd403d849103022d4c0148005062228cc51b81c900562d2c039803f94d200fc59c407386620912037cb51005200cc5a5806f00e60544534407380de2d4c0028311116a1c7c35d80e90e361a1c0148a33146e1e7459c807315ba364c5108d49168606a438581c3150a0c841948197165e08f40bb4073827600a2037cb53000a0c4445a871f174e2b044638a6901d21c6c343856900de2b741b98d4902160b4c5428b39009e31ea037cac1118e29a40a2802880cf0664664404b82be29a2019c15d005100ae0a38029806600a2000c70d0e1e1a1c35c812f00020aaa014c02b00962d0c0148b13000a2b040338b4b0b0201bc0c0867d174627fc199840915ba2a1459c81a905b62392015c04b168600a4015800506a201cc0aa818116a62c4c1888a33146e2b0433e8333167200b424a807916960b6c1558db71a9d01e619a832717d208f427c8117081200bc24b814d03ea013c0738bdb05fe17dc26c8c1680e700cc037c04b168600a400283111582019c5a5833312b22ce2033c1610055012e0218029805200ce0aa802a80532b0401480330b6e2d445898b430afe0644025402996a22c4c0198b430afe0014560819109220c440338add00de2d4c0398a8500522bd427581ab0a3e1c6c38f868d174e292c00187c6805300a44ff40738afe06cc5da8201177e34d2037c191092237540da871b0e3e1a1c5d38d4500021f1a033c14d0055012e002808d10f500ce5a88b1315820644248802b000a0c44017832b167200b40b08b4b0afa1f1c3e786790d020b4c343865f116a147c5a984eb15ea257c542837515ba014c036402b96260014534802b0066010c5a183331672009c16e81571696160424589c1027a2b72021c32f000900ce5a8802b14d22c4c0198181175a010c5a1804b1a4a2e8c0d48add02ae2d2c51083c31b25012e5348043168600141888b5302ae2d2c24382e3008e1c3438986870db612bc1b88add0e3a2a12021ca69000a0c441958b3900862d4c6928ba303522b7420581571695010e59c848f14d200141888157169600fe6e2879d1b6e011a019cb51162600cc5a1857f005221ec2db8157005500ce5a8802b14d22c4c002831106562ce42478157169615f46e2811b0f3900ae534800500562b040128311065e0ccc5a18b39092a0b743e782ab030219f435f86691abe018c542804510da2b72015c00506222c4c5a88ac10922064453480250f8e1a0432f8dd716a619ec34d802b168615fc28f820109d606a457a808d1a4900ae002831116262d445608491032229a401287c70d02197c6eb8b530cf61a6c33f86bd0cf219ac3468687146228d41ad832b16720aac16f82d7005200ac54280410f8a2bd45d18d2515ba06a40f18cd1025607fc59784b70456099c1e2809501321b64039833c80572b04589819114d200943e386790d1a1a1c4ff81eb15ea2b742758045035605ac434812b10de07b422a4029811a00160258029000a00ac019803d82a22b02019ca37146600ac0d18005005e023c01e8b4b00fa01dc06f8bf715ea00cc5a1803f0b1e1aac0f38469088631942fc403f96862a145a98573067613b40e08b83109900f62ce849700f100ce01581a3000a00bc0478077150a2fdc57a8453146628dc2d180a3007a1aac5a58d27167205140168add0962124c5d0402b800a0554002802b168600bc0198283011e19f403b807d168e21cc1af836d10ea31fc43d4033800a00ac5a18ac1162600bc0c0819f010a2bd401f8b4b0b0200cc169804316720a7c15e84a10fa601bc0338adc80df06ac0324067822a014c5c980c501dd019624684b106e61c3438786870cf604bc0008b6e80872c4c4128042806712342c0802f03ce00cc6718b39005a0b6c08782ad00861a041d181ad0df2358439184d30de2238201fc19f15ea06041788b39007e2d4c2c481e705a60bc459c87cf06da053402181ab15b9010e087867b1aad00fe08786790d0e1a343cd804280572b04589802f0a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x93419b81cd0f4a08b41668937090211bc2e9829f08fa14cc32c826d1046205419e880b07ce2d8c5b68315088a1bfc37a89c5104d09b6166865908de073423e8533066e24dc24085d304da2db4288879284db09b4166865908de073423e8533066e00843bb893705ae144415e42d78392203215ecb5104a20cfc3c1426d859a196423781cd08fa14cc19b893704661f6412a8b50849b1e941268b8a80430b343db81cd0f260af43d287b107ce08b4166893705ea0a8c16b835115320d6c22286fb181a09b43d282cd126e0044010801f00321b9c3e487f1101109b61368baa85af0af43d882cd0a7e19540e481ad839a1e941668937090211bc2e982f5053e2d8c0d68b670c820dfc51c41ad853e0b3449b848108de174c5b181a90f4a08b418a8b6d08120b5c58381ad0ea21efa15ec1a908fa11dc2af82cd0f6e0b3449b87a5045a1ec432c846f039a11f429984810ba6001c1f3835106b6111437d8c0d0b862db415e880b00be204215ec5110f5507363d881cd057a1ddc0468233068607e43c5434385ea0734046823306f60d445b985890b1e0af414f82a308820b641668655126e0b5c58f8b2116360b6c3be867d02aa0be20e6c47d08de0b3429a81cc845b0b342128429102d07361668659126e0bd423b846f068e0cf40468b7304660ddc27181cd068620a46df87fc839b08cc1168b6916422d2c106818d039a2c021a3c2cd0cb224dc240846f0ba62db40468233045a2c9410681cd160e06345aa42d7859a24dc240846f0ba6195416b8b2486870b34266877c867b0b343e08822866f1edc166c78b0c2e1db41d7833705ea1ec43df87830baa0cf439e875b0dea1e2c3b3810915c61e941668c9f0c8e1e3a19ec2630f150b3617a8011054600842418c3f06fa0b345c34337866e18a417a844319b2207219bc7ab0f16192c3d8433587ca3462190c2db14dd0b3615682cc85af168c2c78350857b0bd41bd855b06a108b63d581fd0f15044622182a507520e9c05a85bf01de0af4208410d821a04441164233846621bc084883085971bfc37a86fd18061bec60682d6846721bc119887c858b33fc1568cbc84670c84165897501c221e416284370466280c077867312e50b2e19082cb10f20b1421b82330206172c4a1875301b61b9461a80ee864321e411982c504ee0a3c15042cb90f208cc19089250d821f0c07082c5086e08cc48d80ef0596223a190c87904662494490826304a20c82194c42916290c8611986f1058905ce0b98392858b001c16282d303550c7e29e832b07610c766f1831d15aa0634553431d83120654582431b831a29e20e6c1cf039a0d6218bc40501c50b7e16f891682ff0fec0bf4313949a28f41d289e4861718cc6d043058bfa217a181c12916950bfe3038a7285fb17543158cd685e711346c6834c85e317542f6862b0b861d3466942e590a2036444e42df927e219a16cc409066d0b5e2e187da859b11dc23e855f06a10b2e12d80b517f906be31981ae83d726340f541c784da071a161c63b0b890b0631c8366832f18ac0cb40dd87420372023c487008d0abe3198364823f077408f411b83a2046a126c483049901661e98058855b02a417a8ca2855704a4589427986d2230213ac8490212233a0ddc62d037509ae1ef84f0805300a4135809c84e3192c31f8633135509ae014863b0c8a2462133c953040508e60618006811f08e44a04017820624ca005c08f18d601dc1e88b948013002400c8876801321dc0058009002e013c04d426188922df211cc91f01b224d211ac0b51aed08ae5de8b7083b7076c0ee8cbc84171434466420391a207ae31181ea84030fac1a141f3888e2fea0f5c2751299079e2eb8c548393170c00341ab83560eca0e1c981108d06fe0d2884a8377144413041b3836e06cc48e41b7820621120d9c10310c106c6180842b063906be13183d883573234195853c834b040c43341a3870e1fac0d0c58b06a1067622485d918ea28520cdc10310c9065e1f085c3085a0eaa0c3c43716e20f3422d416d886e1d5c22d416b908e059e081886282a7257441741518a7a001a0a6c36d118500160948004828f043c0a340dd888603742114147967629840a0c2e11661002e009800a8273110c6444129825204e431b864d121904fe11e81f4827701ec6174139922e18f4484412b912623d42a6891280ab06d410184ae80a3014402a4129919a234431a88c8824715c42bc8b4c823f015c49c411d957a062c578411b80ae341a087c10f16660b8c52f410f85b60b7453140e981d22d12080ca5314ca062c52c40af815e2cf207fcae71566062c59540a381462b6a074cab903162bb206fca7b031629fa065c40d01dd02e655a818b15d102be575818b156d028e549818b15ad01e603c89bd0c8618dc48c409d91a218b4467409b977a2e5204ccbbd020101e646888cf0c562332014c02905f901d65168a27074a2782039c68d0f3500a6014891080df06d46a2404b9a06042a021c441048900fe1708074807b0b8c24688c71a06353a019c2d305ba251459a402b895e06d45d940298c62244a002c029029e00ac0148005006629a4560833316721254016815f1696347401f4033958200ac002803d15ba00cc5a18045004a0c441998b39092a0b746dd403d958200940158029000a051c5a5803f0d7a19fc6e840338086) (ReplayFast.packedGroup 6 0x43e07b8167032d03de0e1819707fa069c1c380f7021e040c432827702a1043e12a819a81ef070c2ea819707de11241fe8079034e10cc1c38cf702da061c62e853d195a02d401a80f704b6001c1ca8bfd0f66237c087824f117a2fb405d88a9112e027c06688f90ede1f5a087c25b016a001c5fe88df0f660e5407b80350012036c2ea83ef00f2043c5f688a919c2033414c86af0176309c0a0c09f11f1043e46f88bd039a17c462184c3045a043c0a041c387fa01e41c389171232070c67b853d016a001c66f8cd6838706940cbc1a707fa20e41c3884b1092211c12a81c319ee14f405a8197000d073619281cd05750f661c982d508d627b21e9c2410a010f461e889eb13ea064c4f743d187a2063c0ca8a1a87a328a40c88a1283172f0c0078a29031627ba17fc60307a20bfc53b43d18c0a182453a43cb8796048205bc0b7122d0f3e1e78b1c817f02fc05d8022818b03146cc43cf832a2aaa1d8c4a307610eb603b80570045092e01383ac81cf039c12540a78bee029a1e2c451173d0f0e156809a84f309e4464436d91920db446542e983fa218206ac3e308560ba415384dd01aa36a41d443b989fe05f204cc17d01ca02621d9c0e5050a33a21d8c49d0b610b5e16b861c875f04a451943ad89160b6c2558db88757122c17089c08103020409043a780420e9604d80bb05590e8632b86a88303114c0424179830205e219fc181067d0e660c0861a872706046cf433d83020cf2005c181001508ce6758232871f0604640438b830227da09dc1810275010e0c0804287131544119437f8302263a1a2c18106890df60c086c486f706044a34373830224021b8c18117d50dbe0c084a486d30604263405d80ba08ca1b3c1811a7105de0c0817686cb06043f64359830227221a8c5e104650a0e0c08282869b1cb4119430f830227fa17dc1810e390b560c08ba4855306042fd426b8a4e08ca0cfc19f04650226044823283330664119417182e208ca093c127046508360c0820c848b060429c4207830214ea0bec18102f905ee0c0817a836f14c4119416f83020912095c207046502360b78232810b007c46589130c6e243a02cc5d501a5007e483834d121e007c4658913117234a43ad86f50baa21145718b750912232c48988b91a522114081886119ee02d41f7875b0d4a19d43ac84d504c6324c003805911d210ac07183a9055222940f380cd1382035a02cc8cb108a040c4308cf7006a1e9c05880db09860e0c04680870012026c1518bb100ae1e1200fc34d1196244c48785d508921e9c4838435089a03842fb8c2b016a00d40db8861016222941428893108a0334649800700b20e0c046808711b608cc10682f505aa07e409585630b7e287c00f4059800e0fbc3d38c2b01620a144498035016a17dc07085d511d226240058621010a16fc04d82a305ea269402c804f11ea149c06983ad061e236c26183c905f5034e1ae82a708560e541358b8f0d961b3c61386e101a6038a1a6c9071222194c4658913121e17544878549125233dc6388006869700bc01a8a6501aa2a320f8c0b119f105e60bc81f0868f09a467e4185925e266408189648307003c1a38185030627ba1a3ca13031227aa1a1c9b300f6068219fc03501d62f6c63540738d0e01ca19ec07b008627da19bc12916a10bde0768d6c82e72cf455b819116190046008817281430044050409f8022027a04dc0110135026600880988433004410c42f58022268a173c01108610b660088ca485af00441dc42cd80222ef215ec0110d4102c600880b0818b004406242a380222f62073c01101cd0a7e00884de852f0044650427b80223122136c0111725008e0088022849b1b3434f422d821e2982115c22b159a062457f422b832a063455041e5957e2b4c0c98aae839b11b41e441c9802208aa0d6c52d0465069e046823283470f2422d41a1834e0fe411941598bee0a5a010c0850465007e5ed89a4803304a45974011973600446b487a48023007c0d08011066e191432188228023004416681c880230bd401081590022006421b8c1500da11bc23b81a109c6120416685d3053e2dac53b8b6305c21e3a0d0c2f500420e04520815980420bd40d18159070206820d1c2cd0ca600843f5801f090211bc16685d305ea0a7c1c083510b2e164413d81ad066e068c003878f0f260a9c1498b18835b0bd4010838106a2164416681ad0393068c3db41ad88de00843f582f504f6120416685d3053e2d045a48b3705b6200c18a8b4e834707243d84159859a194a00fc2cd0ffe007c30687fc803f0084240846f059a174c17a829f0546007c0ac81ad07020d442ad87f50866068c3f582d916aa2c1c297858f0466061459241ad803e1fd401082cd05ea057e219837904f9056640787fc803f0c440d6815f039a11bc166847d0a66008417a829f00220a8c00f82f706fa2e1c13d835103b207940ac8b9082bf11bc166831108fa06b429980210902174c17a829f0ff6073428882f704f621740af8b22839b1ff43fb87f305ce1fea0d6c02105ea0e041a8853f035a1ff43fb88010fe61fbc5ff844a835b3174010c2cd05ea0a8c49b87a5039a00843ff87fd0fee1fd42e187f10fe608b45b28a990eee195429f81ac845b0b3401087ff0ffa1fdc2e181cd0fea24dc240846f0ba611f42998659183a1fea010c0210eee)) (q (ReplayFast.packedGroup 6 0x424083411d823a070a14dc35306390a3e2218c3b073109862ea84250c6a1b4a126c26713e506ee197845e816f02dc477415f8206054e4258839106a054c4248a150eba1cc40dd8079020e210c02c8845086e057c41f854304fa069c1ad8696837701e40a98849020e210c02c8845086e17b441e842f0a2206ec6c88007106a176450a8cb30eb220fc1268d8d107506ee0a98849106e09440a9884900f2041c4218059108a20f40dd874b181a285441a41539096044641c815308a604444cd424b8042022417a4153849620bc03c884300b2007c4238153070620ec26683eb04c2368441b42619086092c03c8153070620ec4238059003e03842fb81a7010207f4157883e849701e44218059003e10dc226876319ee02c401a8835108e0edc12588370bee0a1441987290eb61d7437a86d9184220ec6c68383107e20f400585470042024404d424b80f2210c02c801f106a211c3b18cf70162096c01a84370be231040d780fb0eba00840d3883b0db2026c41e8d8d01220d8441f411181b6054442381071092110c06d80ef016a00d43b180b108a602ec52785bf022208b441b8287049e0ab4010809a845b114422185f70459044608388490886036c07780b5108e293c2df8453106a092c3ac84d50221092e423844301b603bc01a845100f234a460488370bd608b660c86571b46002c1c44111884a041c424844301b603bc05a83e707520e8c0888835149e16fc05d87630162096c01a80790eb61d7c3b086f50e061ad43978a250532160416d835b108a20ec64a883d096620fc17a82c9013e0c32083c107105e036c4238741000e0a842e1828f186d08ae027802281a7096c162888680f304a422980d3010a005c03c883881a718ec31988cc80f301e4314801701ee30fc46688c311821754354800704560e0406988c4845718a4520420f841e1e240848764841f1ebc10785d70ef5083e3c4820f0f6a190c3d1829b0fca001c115876b018633da115c789041e1b043da420f8eca1e8c3c487bd002e1ea431b84490ef6175c1cb829d019a0fbc13086ef0dd61e04353875b068e1fe4107877502060ecc3b5422388b6266a101c3790e9214f41ce4201929221920e6c5730495066e1b3842281ff066c07f40df94fa037c0ca81cc815f02bc100818d032a2a7a100cafd03122b2a0f5ca51031a29520e6c31b14f9070e5818b4d03122b420d5c0b119ed03a611580e8833b006c00685d08337066c0c681891585066e54d819515ed05b60778035050505062ec8584822b324c1d040d387da034a008c1170021043e317832881f718cc10040e3804e0eaa06cc42d05e103562de83d2811f04541d6401780b218dc00b80d480b3023c00b805901b2066c00b80d9086e1adc02c8b9d002e26ec00b80d90206005c21b86b701ee0e8c15a805908a6216443182a716720b941348b5b051a0a24104842118321ab458d40d980b203dc229815281ab01640b5408f802e01640b58631002e10dc35b805901ee114c2ea81530206216442b8d8b1375005e2298629002e035406c8651017e219405f808f01aa03ec00b84530c52036407180bf04d225440618c9081f7035407180e1086e309417e409391ee218c049889481c702fc0f5808f802e1944314845302d6317406c81ab10ca0a840034017817e03dc07180070ca2005c4b38969054209a44a7401781ee038c00386510c52114c00b826f0542040c047401781ee005a071c3c1035503560b580bf817e317446e80d5017e2c9c02c862918ba001c67b80b50b8630cc1f084d50e7636bc17e899081ab02fc02c865118ba237a05fcb2700b219443148cf7006a02d462e80f7017e001c3d98d6111da245448c80b10856038c2ea825b080a0d6c1ae80bb028205b205fc05919ee02fc03b807b02da167c2d58223034102fe36380f719ee02d407d816d030e024412d80d5014a02fc3d68bfd0f75035608788eb108e035447b410f97fa23bc3cf88fa81f7016467b803501ee16941c0859f0b5603ec0d0811701360af408f8dc902c503ee67b80351add01664948007021e036c21b865d079a03ec12d8cf7016a31740ce805911be2ff4470405981ee31740ce805919ee00d421b865d079a2e541c7810f11a6036c07d825b07b602d44708637035a0d4420785eb0b7e33946b9419d821e03dc67b8035086e19741e68b95071e0f6c02c819d038623b40d68421081e23bc45885bf0c6e31620e1c43701b619741e680fb04b633dc05a8bfd11dd067608784370cba0f345ca809118ba002422f835b01ee33dc01a8929056e336402c80b501c60a9c21586dd0dc61b5460686d109ba0c6441f83ff033a23e43218a710e7e227a0cec10f01ee33dc01a84370cba0f345ca838f19b2016421088fb1a5222ca087c0f718ba10dc66c8929086e19741e68b950122001c67b80b511ba23ac3e688f680b3317407b88c3119a23041f5810f119e194464f8929107223144688059000d043e67b87870162096c46680b501b6043c0a8c741000d043e5fe88d081ef0ff41c380f7119e2334468810f19ee061c29e80b504b62ff4003410f870e043c0a8419791a2080c150410f832e03dc46888cd07fa01e446785ed10aa170c5bd889a81ef0ff40cb8387038603dc48a87ad021e33dc0b68c5d0a7a32b401a88dd000e0f6c1ca80bb013e23dc15f819d114d) (q (ReplayFast.packedGroup 6 0x82402c806708d601ec154836500260ad402182f705720574006825516aa2d4459c8ac1060614642654083881e004c0f740758452072c17b4059881e0a6c009c059151603dc21b80590d6e24a4654838b017e0afc2268013041207246ce800700ea02bc1c0809280eb01ec141816f006a01d4189860704b1004e00983810105072621b844d04120724057845900f60f1c0b741c9817e03dc1c582091b3a10dc22683810b32080406f807b050605bc01a89d113ae27644ed89d30ad62772049c0df063a256c3218092810710dc07b819d057e11340d083d100f60a0c04180350452035421180e103910166314805883df09d448541e58476072610b847b02f906ee14882aa83370b346b84197805e01dc1154193865600e4141418f831e29b45ab82e116b9063e0c78a6b05c62d620c7c2dd064101460178117027611040c7829701de340420d841501c22fa41c9847308f6266c1c1831f07b2115c2ed8050831f056c0c7419185aa066a0c7c02f00f603ac09d8441022e063c0c881cb02aa0f440cb819303c20c8c183809b0026266c07b81b387061b240068103034a0ba40d9816b035b215c157885a832708f40cd419181d604ec2208327065e2fa4204823b047e37a40c9418f805e01ec09d8117039206b40c8818f00d906b6075807b08120dfc1548413032f258c1e8804283270f241114191805e01ec09d81170392043c075899b01ee194c2fb8a16831f0e0c4cd4173947e1f7450c8569143d05465878b450aea2d3202bc0571b3904de09b8d9a829b110c1a1413783ca06540c88b10804f009c170804517e623c2008c0e5050a25540088248822b0b3416c410f809e014c0f783b903e904161468246813b159c08285f30ace006c04e41058c9618cc46840f9886a06ea073cb2b0afa2ca2069c189144503060fe800c80fb044c08b81a0802b0cbc122401382e60f3c0c9818f1595003600980db001a0542009c8cd10aa0054060807c801b003446688cf01a60054009819681a7233c46682b711a2034c02c8cf7046a232a069c8cf056e234446482c51a02226c13088c281a310ac18b40c981221f82060c8cd01e2114c15e8383118203dc46588d10baa0adc06086f5184103062198567089a0adc468875b100a1c9446288ad060e04841bc83c7027209f203ec20b003704540068006802b0adc02c899a8027054c42a80c911a217541f18449072a232c4cd810501c210dc15e80ef070602d44608d77119e17dc04089cd118900360a988cd0886226c15b88d10f0e030442a80db03e203bc12d8035001a0344009801501f20bd41e18091118a006c44380590a9a232c3a187e113bd003622180c110aa036c07780b5006a23340a983e111a21e1c07388c9084a293c2df82a3045a021c0108077001a232c069807c81cf030442a878703e2096c06d88cd088623442ec82b700b2232c07388ad0be203ec46082a30706363401088c3118a14542158cb281cf110c06d80ef006a1e1c22885f70546021c0058020818323340a980cd07c223442ec82b701e2041414088c9057a01641c188cb1182133407d81f3061617ac46288ad01c20202006c8c9115a1e1c46882b70be2041442a81f1001a030412d889b050e17641e18755010e053203ec443118623241f382b702da17441c5807d01ce12cc19a88c518fe2302073c44311921e1c37d8c0d021e22b42fb80e704422e12087c2b711a21e1c3928c6710aa096c0f840d3858a00d446483e7056e1e1c28381ad0a56230c0ce838f084e034c2c5859f1276043a069c443035a14ac0b68035071e06742948523056e23243c380d30cfa081c10f899b08ea13642a981f1172a0a1c1ea83d70aae04da069c8c3056e23443c3820906f6168c443893b162e231200dc091110e231444d88c911a20adc28b88c31a0237240a9888704fe15342ec86270ebe1c0c3ac84d5016a23241f48239084a0b0442083630752232c1ad88c1054a1cd2006c01b002a036c3c382a301b602ec07788cf113600344648441087a230c00383dd04f2034c462427999fe1cdc06740c19192036c04588c3084e0adc1f48035011203bc22188cf0a32226c060810f918a0d7c18087d4818323442f688c90116230c21382b707d2176408780c10ea9043e12d827f197a02a444340c1856e234446482790182001c13088cc81a723442ec82b70f0e0d7c28b80d3021d09862ec85c301b21f9418a8260858b08e405a8353119e170c61984d50e76054c630889a8417232c162820b11860b24680899a859302d446582c50416230c4568353119e08e42f78a1d0a26069a162c8cb119e364400382c9016a0b12164c8c9119e0d4c4658d91000e10a41f382c91a36266c68088c285930b2c46842c59aee2342105c8cf085e144431f88ad0bde159c0a983ef041623241b68d1b0dfa1b34601860b0b7e170c003843d018626541da420b919e1444188863f115a114c10582c5047233da162c5ef0ee2287215fc651081d070e01b838e823b070c08e818d032a2a920f5c0af01d20b8c05bc83b0212236202cc0bf01ee114c0a982bd00b202dc4334101820207ac0ca818914b5081e1738206857b082c15bc07911a10ad61d789f9032a2922123c22101d6091a156c8cd04aa245214ec443134a187413382890bea0e4c07f428f80f60a3c1a94019958a00640ca8b5e820f) (ReplayFast.packedGroup 6 0xb5a01cc07f03c20d141b2889302de04e42d984370ca900ce0168a6515b600ac0178b3d161e15dc0188a8310fe043c276800300a62bba018c127000100be015802d14ca2c3c000853f02ae04f40a88adb036a020a016c155000100ae0a7800180660684000803f145228ac015802d005e2b6c0188089011d00c608f834900ae33fc5e7803901da02ca017c02d005600fc0188a65005e02aa018c033161e000455d84af17ba0142017c033005600b401f807d161e00bc59581a1000228a451581971b920d2401c80ed016608ec143402f84b60a440188a65032e33fc055402d805600cc0d08b0f00fa00fc0d481dd03c2023456d8b2b052200c4532819719fe2c3c14881ff10aa22b434e82730cb604b2015c03f00660684587807d000200ac0ee81e115b62cac148802d14ca030402a402d809e065c09d802f19fe02b41bb8c7680572aec01f800100562cd4016807703422c3c5148a2b02ee0aa419e8d9d01ca0cb417d838f02762b6c1a5806114c900e603f80f5047a05fa019c03302b62994000803f157600e402881990cf22bbc03980d4807308341b4833701ee0e041be40339576056c5328025000200fc0d481d115b6356c342867b00a20104015c32b00720e3a000c02b14ca056c0158a65013200fc59e802b14ca14fc58785770342058455d8b45091a01f40cb802f00ee013c5148a2b036a31dc16980650ba209b40218311183e11040c881e1000208bc59a80b1016609041b9402b80562c3c0ae8abb004a2cf429f8b450806123425582e31a0900ae02d8b3d007e14fc0fb81a1005600cc5a285b11352058c0ee811f06ca32aa019c02b007e07dc0d0803305f62b6a019c02b007e07dc03b81a115762cf42bb8025145228ac102805505ba00cc59a833102de0784049402b95762cf42bb803d168a052c015403f95762a0c04b8b0f034206e40258a65004a00fc59e833b0aee014c14a869d0d322e9c37b84611a79014e5878b3d0aee2a0c03d853f145228ac0298adb040a21fc17182dd09ca2d1459a817d02f600cc1988325027d014e5878b3d0aee2a0c19d853f00a60d546e0840d083e05b2029cd5911e901063958b34807f2a0c04b804b14ca2aec01281a10082064c59a849501fe025c5878a83009629940d08193166a00fc0a58b4480832c3c020853f00a219e433d86870d3601bc14a8adb02960542028c8c702162d141768b348097025c5878a8301d6159c025805315b612d45da802f034201ec2e880f700a20cda025c11b01d600bc04b81a1161e2aec0b08b4500da1234169838505de353c09d804b1669046e07580970a7e16c408d8a83012e2c3c29f81a101d616cc2b3805315b612d40288bb4823700bc270806c81d700bc04b8b0f150614fc0758b3d067615dc47a8b8906ae0b4403640eb8292025c0d08b0f15062aec29f8adb009201bc25a86850cf603ac587810b166a0bb40a88bb481d7064c2e48b34812f025c0ad8a64812f2aec541811b012e009429f815d02862d140758adb091a0da41df8d48812f0094020853f03520824095815d02862d140758adb14421a24333806305a60b8459a819306562bbc1c680710672025a08dc53f16a20cdc5208c5f1252304c59a815d02862d1456d812301c5025e02481c5012d043e02481c515c103fe6ae8ada81072d140718b350656020a00fc62901fe007a030c045036a018207fc109108903ae59e8b4508060b8c24689c101ab050c56d409982922b6a049c2911655020e5a284b101c6288459a868b175e1be4169822509a212245a7402b80562b6a03ac0911845019e4f48183067d01662048daa803303ac0d140018962000426840138026006402c820900ea019c1bf4075803201642d580af0b4e03a403a85970412004c04c80df00ce020c1838a99050e03fc0498ce705c60402041c013003201642cb8209001a020c08e80d5110a153445f40d58026006402c85a70b5601d404c80df0412372405780e902020b8c08d80831522083c2cb811d0956159c12780cb11b2224448482b10a96059400385c115e5032e08481528133006402c85ab015e165c08e80750412004c048833b198e223446281c1038a019c459824f02862b5a03ac01900b216ac2cb801306b2067403a8bf7071e047405780df12760cec041c8f3118a042441f407580b200642d585a70412004c01c802f05f201d41bf80830201024e44488af04be2302041c0af01d20b8c0f588c080eb00640098067934a195202cc0190026053432a4019803201640d0807b07a2258c03e840f00ea024c03380d5005e04ec2208083021e09b40c8408380b2068409d802f003201ec1e8896300fa004c0708175065a16cc1878099133501d600c8059034201ec1e8896303c2078c2d9807501c208fc11d832d045200d42e8407580f60d9c16a80751a96033c0f2406780b2068403d83d112c604dc207801301260354041839305aa0ee423d82f70b5e16cc176882b00ce33fc10b409380b201f400980930451020e02c807d0026020c049c0b11335020e07080cb00b20684120801902ea038403d83d112c604dc207801305ee108c4e184410ba200e403381db042a0862033c3f7000e170c54388ce803301640d0807b07a2258c207801306fe0d9415482f704520a3c11d801903de003412a81ba80b3056c02c801301060bfc1478083145e)))) (q (q (ReplayFast.packedGroup 6 0x229c2ec810310c606ac67b80db006a0ef445d8285112a0b0c15685f70016020401788f6804b005c3d688cd04b609bc0d588628037006c2ec88a68037006c431801701121eb4010809b0122069c4758cf7016a06ac12d80790056060421b8c2311ee027c6c680bd0022001c153836b01a1006e0a981031199005e46680cb1211004600888e0802b0914220801504f9004646e8011115e006c46c803d19ee02ec00b88c1035e00f40d380210036236467b80351182098c00b878d11a6009c04d40179182005c00dc8c108a602da008c01102220092008c03900360094615803502b2110c0e585f7118207c4008800b010e0bd446a802f1182042400bc8d9002e0212017c44301c2159c0fe8543041a158c50f836f014e08742a9401b804a30ac05d80351b22056422185f7034e00844c48033005e00e40f8801b01360bd412d88d50ac6238c46d854316c2234c003802703bd00be01280330042069c615803502b223040178391071a26b422989af05ea10044b240339182108405b402f804a00840d38c2b006a05642b3838d05ea00e2012c02f0ca623740128929007e00cc070843701de02d446f82fd000d00fe4608631025218ec00b89b0806700cc01ec15300732e74460403391be0094017843704fa114c4608085115e0944019800f834e0cbc0074033918209443c68453010a10dc13e838d11a61414288874b000230341228cc100262222012c8c1004a237a017c8c1002e02da013c091013e1f8446a4025820e236200dc28504860a1407082330426022401081148027008405480890135001608981170009003e2898000800b003c009865700360ccc0078013034e0c44324867d041a06a40ad814302ba00940028acf15f62b642058a5c804b19f410681a902b6050c0ae8005159e06245648a950816295a007c00f01f2006a007c01b087e184c007801f99ee0cbc1938018801f004c0d3801f001e083401981b30c49003e00d8613087e0cbc19381a300360ccc193832f001e007c30986150a4a004c0e581a7087e106c19f8027004a022c1368383026a099c144817903ee05740ad818f030a00bc0064025883604e2007c013003e006c2b18613034e009420d8183001e075c124826701a60932012c1a70396006c193861301ba004c292855d08ea185421f833f045204e410b401f8036184c29280130396069c18383790e92007c106881f0abe2edc23c803d01ba065c0b1401f860e006c30986150026072c0d3843f01ba0f2c5cb837100ce009c04580a080370684012801f0026195c00d40258036004c32b800d0342004c0d3843f0622324c043808b041a06a401f8b85008200941c183c302b605740a18471020203a415d8039049e1dfa020c03f053a069a01fc383087e00fc06d8c2c807f068422981f700260214017c15302d6069408181ac8037069c009831d0c9202740c04013834e03dc2958013015e00bc01f40138a56069c0d080f706b6006c0748013023a165c01fc1290639006e2d384e10c3d004e29f81a70a56006c1ad801301ee159c21f83110bfe130c2d68611007e121c273851b0e12011a01fc311000200fc08081cd00860c94020404383160f144cd403f82b6068200dc35b0a56069c00985cf01160684104856705a6187c65385970b4e2b7c08e80e905c60b6c080801b007e010657c8189158d00fe0ca818d153900f618382ce80730004051840b017100de043808b078500ce19781a0805f14ac2d581a0804f04641144025819e075467f401f870603dc1bc83070e92048410181d91b65006e00084e7028a372406f887f01450006000802b004900060008b4d003e006c0f181d7034200dc57781e915b607b45418b0f04b600942298085013a00340608153005e069c16f816707de175439981030eb625e437a84b10bcd006e013801b0ca600a45a84027804a007c21b8001169a28a451580270f5a243c40d8b0f041a272c2b1809d034e2d440b58cf701b63634010803509f6322c46e800901362f1c1138146804f00940a98453010a009c081803190ce213c2ea82c2804f00045a68563139600942298085086e28a451580db09f6157c6c684bb097e080c6458009168a2b6c59a8a65099a009c47088890bb20b0a00fc02508a60214595800d013a007a017c001169a075c03e8b0f013607f4010401f803e2d42015c00d002e02fc0df4025866e00045a6800d003e2cac01281d703da07a40f18b0f15062b6c57781a10cae16542c88b3d168a0dd4258868912f2199c08187df02aa2992012c3370caa0cdc006801f165600045a68025161e01f40948a29145600b4448890903f20224143802101c2069c015819b060900b6065800c805717dc22181a7069d00960008b4d066e165c32b401f80022d341488b0f0b2e007c106815d02b6050c0a78b4514ca2b6c55d84b1008a0094092848d0cf204c43438265025d007e1488b0f00022d340d481d903a6073c5418adb15de03cc0248071003e0254337866d0cb61a3c38b816908ca0974099401f80022d342cb8371150608340e78aef03a62b6c4bc84b102ba2d12000c01f027a000200fc02f167a2b6c0158b0f0aee00b45328055012600cc0178b3d15b600ac5878577005a299402a81b50062000429f8a29145600e457781bd038601e45a8801f0882044c2d883b109b2005c32a827b0612) (q (ReplayFast.packedGroup 5 0x114c0158085001a0a1c0f8818701fa1dcc00e835b04a6204c00840138002110c0108cf7006a02d400b81530bfe083c0d4800300361dfc009809b019222ca001c5d7019a0fbc69485f113e20acc3ad875d01f6132426286750d4a1b64398801101ae04340f3823107ea011451085b908b61a14344835b0e2a1bcc33386710b8e15040318395190e160c00182c709d202541a0400f82a6003400087bb034a22fc0f88cf7049e0a1c004c035074d00160068d7d0002054c00287bb034a22fc0f88cf7050e02d401a81a9074e1ee400080170bae054c066800d07de114c0158085013a083c6c781fd0d5e1ac4359897d0d461b3437a867503ce08c42f38bd501ae16e42628011144200bc4098c7d07061a1400388fb06b623bc28481b0800b00340a9801707de35f4229802b010a175c066809d0586003c00281fd05321abc35986a3181a1f9c37a81e7028212e402680c717aa095a002c001002e00ac0068453010a175c1618cf7006a0014143812b002a004c40980091511005600b802b001a35f422980850bae0b0c67b8035000a0a1c0958021034e02741d28453005602143c889b700ea1e52002c00101b607c407e847908fe00143b980a9071e157409586d6801f00346be81530002005c229802b010a0274226844305121da44298031165e27c40d7812b0986255c0448021161200bc07383f510260e0c1358db50c26249c03580228003054c000899b005600340818039002a009a000c00d0196000406d8039001e1d0413480070542005a00ac6531251003e0788039121a00941f88026800300a401c889b11321de412881530212228c015843703562294455828704fa003c44e82110a22227c0008015002500a601c889b0052041c45540298ef2226c01c88a3005610dc019827d00520214455888306b607ec2a2805f0eba1cc42c186970a22069c44e4039807a00e4454403d919e057c43240398f6600e401e88971232176403c88cf03de00ac21b8cf704fa2444676803506b61fe42a282c30eb21d7426a86d90e62160c01f81a7010e06340cd8091038d00fe67b80b5006a00ac4888437007224643d988ed0a2a00840cd809106c223e46c680a500220314145403d806607ba01cc1531152233c081886503de33dc01a802b12221ecc0d58919117a098c03c83bd074e0a1a019c285035500be2e78c4710560ccc64740278bfe005c00385c3004e33dc05a8c3309aa1cec21b802b08a6005c04282710ca60eec22e84cd0021009e003802b002e218442a886704ee036412a8511034e2162012c02b1141006e0d388b0802f245c00b81530056060421b844d0f5a233403c801b004a) (ReplayFast.packedGroup 4 0xbcc1cf829f02e5002e0cf821b0aa50016004800300020014000800301c2110c616400980060004221800901c230b2004c00301c2000422180ef006a17dc60c89a5001214ac2d0828300ce087c2a940098002000c60c86570012005c00180010886038407789a50bee30646a9833f0736001c1f084170a0e18a42298019010a054c006835b065e07f402c85cd05be040c66f825b10b2161c2878d8312ae204c42d40098006000422180e101de26942fb8c191aa600d4005801f0cad00162218c190712195a001c017005a054c0028079001a000c45b82630e7a1d6c35286750dea1d6426a87a10baa000422183ef15c6266c06d80ef006a02d406180bb000e002401b83c31146239c01080cd03ce10ac0d780d701c60ea2004c00100061e8414381f0800b000c00680cb1219000e00681530206000c4558003001a005c229802b010a21443bc889919ee00540d780088007054c0068001002e114c0158085013a03342eb8d7d000a003c224800310a634a42f889f10eb21d6c4ab86a5005e204c1c18231000e216c42c823700d1000e002800f001a0a4c6be8001002e175c229802b010a02740a9844d088617fc1078cf7016a00d400a81a90026000c3bf802f0176001c01b800b116217ac28a82eb0856004465988131165005606d8001002e))) (q (ReplayFast.packedGroup 2 0x14000800302b2003400b815301c2110c07780b508a600ac042809d001600440818009034e0e3400789a5036e00ec00387e904962162007c02101c2110c07780350bee0564110834d05ea0412005c0050002000c0ac84530056021400481a701c2110c07785f71026002c5c28221069a154c2b181710332) (q (ReplayFast.packedGroup 1 0xc07080ef016a00240d3800508a600ac0a98017001a021404e8cdf001600446108739181a040c007853d000e1fa44778859113a1ca402e888a801f) (ReplayFast.packedGroup 0 0x10886))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19950 : (runProg 6 (evenMask 217) (s19950,get4 s19950 0) p19950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h84 h90 h92 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u84 Z1441 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1450 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1453 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1454 84) 90) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4588 u96 96) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z6414 u94 94),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u45 Z2306 45),Z3163⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4812 u8 8) u72 72) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1591,Z7103,Z1591,Z1591⟩,(R u113 Z2518 113),Z3496⟩,⟨⟨Z776,(R (R (R Z4891 u8 8) u72 72) u124 124),Z776,Z776⟩,⟨(R u45 Z1892 45),Z7626,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2725 113),Z3761⟩,⟨⟨Z1095,Z5537,Z1095,Z1095⟩,Z2083,Z2859,(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4708 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1343 90),Z6492,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u109 Z2327 109),Z3232⟩,⟨⟨Z342,(R (R (R Z4843 u8 8) u72 72) u91 91),Z342,Z342⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7418,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2554 113),Z3561⟩,⟨⟨(R Z906 u20 20),(R Z4955 u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1970,Z7681,Z1970,Z1970⟩,Z2760,Z3816⟩,⟨⟨(R u70 Z1133 70),(R (R Z5783 u96 96) u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u109 (R u107 Z2141 107) 109),Z2881,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4745 u8 8) u72 72) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1510,Z6678,Z1510,Z1510⟩,(R u109 (R u78 Z2364 78) 109),Z3276⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4859 u8 8) u72 72) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u43 Z1792 43),(R Z7460 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2626,Z3649⟩,⟨⟨(R u84 Z1019 84),(R (R Z5054 u76 76) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2020,(R Z7785 u94 94),Z2020,Z2020⟩,Z2789,Z3862⟩,⟨⟨Z1164,(R Z5865 u127 127),Z1164,Z1164⟩,(R u43 Z2223 43),Z2949,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4780 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1575,(R Z6850 u94 94),Z1575,Z1575⟩,(R u49 Z2490 49),Z3339⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1853,Z7572,Z1853,Z1853⟩,(R u84 Z2673 84),Z3710⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R Z5273 u96 96),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2052,Z7820,Z2052,Z2052⟩,Z2836,Z3886⟩,⟨⟨Z1188,(R Z6198 u94 94),Z1188,Z1188⟩,(R u43 Z2245 43),(R Z3074 u28 28),(R Z4472 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4620 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1234 84),Z6430,(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u109 Z2313 109),Z3176⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4817 u8 8) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),Z7230,(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,(R u49 Z2524 49),Z3505⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4895 u8 8) u72 72) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u109 Z1924 109),(R Z7652 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2737,Z3773⟩,⟨⟨Z1100,(R (R Z5653 u91 91) u96 96),Z1100,Z1100⟩,Z2092,Z2867,(R (R (R Z4011 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4724 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6586 u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u45 Z2332 45),Z3264⟩,⟨⟨Z346,(R (R (R Z4847 u8 8) u72 72) u91 91),Z346,Z346⟩,⟨Z1749,(R Z7425 u94 94),Z1749,Z1749⟩,Z2575,Z3598⟩,⟨⟨Z936,(R (R (R Z5001 u76 76) u91 91) u127 127),Z936,Z936⟩,⟨Z1980,(R Z7771 u94 94),Z1980,Z1980⟩,Z2771,Z3825⟩,⟨⟨Z1148,(R (R (R Z5787 u96 96) u124 124) u127 127),Z1148,Z1148⟩,Z2177,Z2885,(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4749 u8 8) u72 72) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1516 u94 94),Z6698,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3281⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4863 u8 8) u72 72) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1815 107),Z7473,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2639,Z3656⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z5225 u96 96),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z2026,(R Z7789 u94 94),Z2026,Z2026⟩,Z2802,Z3868⟩,⟨⟨Z1175,(R (R Z5870 u124 124) u127 127),Z1175,Z1175⟩,(R u107 Z2227 107),Z2978,(R (R Z4112 u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4799 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1579,(R Z6855 u94 94),Z1579,Z1579⟩,(R u113 Z2506 113),Z3359⟩,⟨⟨(R u109 Z664 109),(R (R Z4879 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1859,(R Z7598 u94 94),Z1859,Z1859⟩,(R u49 Z2687 49),Z3716⟩,⟨⟨Z1063,Z5290,Z1063,Z1063⟩,⟨Z2060,Z7845,Z2060,Z2060⟩,Z2841,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1192,Z6300,Z1192,Z1192⟩,(R u43 Z2249 43),(R Z3078 u28 28),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4648 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1279 u26 26),Z6446,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2317 109),Z3185⟩,⟨⟨Z300,(R (R Z4821 u8 8) u72 72),Z300,Z300⟩,⟨(R u16 Z1633 16),Z7398,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u49 Z2529 49),Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4899 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z7658 u94 94),Z1943,Z1943⟩,Z2748,Z3795⟩,⟨⟨Z1108,(R (R Z5679 u91 91) u127 127),Z1108,Z1108⟩,(R Z2101 u72 72),Z2871,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4736 u8 8) u72 72) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1383 u28 28),(R Z6597 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2356 109),Z3268⟩,⟨⟨(R u65 Z434 65),(R (R Z4851 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1768,Z7433,Z1768,Z1768⟩,(R u49 Z2579 49),Z3615⟩,⟨⟨(R Z960 u20 20),(R Z5031 u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u70 Z1987 70),(R Z7776 u94 94),(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2778,Z3829⟩,⟨⟨Z1152,Z5812,Z1152,Z1152⟩,Z2203,Z2889,(R (R (R Z4040 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4772 u8 8) u72 72) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1523,Z6780,Z1523,Z1523⟩,(R u109 (R u107 Z2421 107) 109),Z3304⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z4867 u8 8) u72 72) u96 96) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1828 107),Z7483,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2651 u20 20),Z3675⟩,⟨⟨(R u84 Z1027 84),(R Z5252 u91 91),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2043,(R Z7793 u94 94),Z2043,Z2043⟩,Z2809,Z3876⟩,⟨⟨Z1180,Z6102,Z1180,Z1180⟩,(R u107 Z2234 107),(R u90 Z2992 90),Z4232⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4804 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1583,Z6868,Z1583,Z1583⟩,(R u113 Z2510 113),Z3388⟩,⟨⟨Z724,(R (R Z4883 u8 8) u72 72),Z724,Z724⟩,⟨Z1879,(R Z7602 u94 94),Z1879,Z1879⟩,Z2705,Z3724⟩,⟨⟨Z1077,(R Z5309 u127 127),Z1077,Z1077⟩,(R Z2072 u8 8),Z2845,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z1196,(R Z6316 u94 94),Z1196,Z1196⟩,(R u107 Z2269 107),(R u45 Z3121 45),(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4690 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z6474,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u109 Z2323 109),(R Z3207 u94 94)⟩,⟨⟨(R Z325 u8 8),(R (R (R Z4838 u8 8) u72 72) u91 91),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1647 u28 28),(R Z7414 u94 94),(R Z1647 u28 28),(R Z1647 u28 28)⟩,(R u113 Z2550 113),Z3545⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1965 u6 6),Z7671,(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2754,Z3806⟩,⟨⟨(R u70 Z1124 70),(R Z5757 u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u45 (R u43 Z2115 43) 45),Z2876,(R (R Z4025 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z4741 u8 8) u72 72) u76 76) u96 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1483,Z6628,Z1483,Z1483⟩,(R u109 Z2360 109),Z3272⟩,⟨⟨Z474,(R (R Z4855 u8 8) u72 72),Z474,Z474⟩,⟨Z1780,(R Z7456 u94 94),Z1780,Z1780⟩,(R u49 Z2591 49),Z3633⟩,⟨⟨(R Z988 u91 91),(R (R Z5044 u76 76) u124 124),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1996,(R Z7781 u94 94),Z1996,Z1996⟩,Z2784,Z3858⟩,⟨⟨Z1158,(R Z5856 u127 127),Z1158,Z1158⟩,(R u43 Z2212 43),(R u49 Z2902 49),(R (R (R Z4045 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4776 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z6809 u94 94),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,Z2482,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u45 Z634 45),(R (R Z4871 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1847,Z7500,Z1847,Z1847⟩,(R u84 Z2661 84),Z3684⟩,⟨⟨(R u84 Z1031 84),(R Z5267 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2048,Z7798,Z2048,Z2048⟩,Z2820,Z3882⟩,⟨⟨Z1184,Z6154,Z1184,Z1184⟩,(R u107 Z2241 107),(R u43 Z3018 43),Z4340⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4808 u8 8) u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1587,Z7069,Z1587,Z1587⟩,(R u113 Z2514 113),Z3488⟩,⟨⟨(R Z772 u80 80),(R (R Z4887 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1886,Z7614,Z1886,Z1886⟩,(R u113 Z2714 113),Z3756⟩,⟨⟨Z1090,Z5495,Z1090,Z1090⟩,Z2077,Z2851,(R (R (R Z4002 u8 8) u72 72) u91 91)⟩,⟨⟨Z1203,Z6346,Z1203,Z1203⟩,(R u45 Z2298 45),(R u109 Z3150 109),(R Z4572 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4592,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z6416 u94 94),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R u45 Z2307 45),Z3169⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4814 u8 8) u72 72) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1592,(R Z7141 u94 94),Z1592,Z1592⟩,(R u113 Z2520 113),Z3498⟩,⟨⟨(R u16 Z783 16),(R (R Z4892 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u45 Z1898 45),Z7627,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2726 113),Z3762⟩,⟨⟨Z1096,(R Z5546 u96 96),Z1096,Z1096⟩,Z2086,Z2864,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4712 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z6570 u94 94),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u109 Z2328 109),Z3234⟩,⟨⟨Z343,(R (R (R Z4844 u8 8) u72 72) u91 91),Z343,Z343⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7419,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2555 113),Z3572⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4961 u76 76),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u70 Z1973 70),Z7683,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2762,Z3817⟩,⟨⟨(R u70 Z1137 70),(R Z5784 u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2155,Z2882,(R (R Z4031 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4746 u8 8) u72 72) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1513 u94 94),Z6690,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u78 Z2365 78) 109),Z3277⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z4860 u8 8) u72 72) u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u43 Z1793 43),Z7464,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2628,Z3651⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z5221 u127 127),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2021,(R Z7786 u94 94),Z2021,Z2021⟩,Z2795,Z3863⟩,⟨⟨Z1166,(R Z5866 u124 124),Z1166,Z1166⟩,(R u43 Z2224 43),Z2958,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4781 u8 8) u72 72) u124 124),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1576,(R Z6851 u94 94),Z1576,Z1576⟩,(R u49 Z2491 49),Z3351⟩,⟨⟨(R u109 Z657 109),(R (R Z4876 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1856,Z7574,Z1856,Z1856⟩,(R Z2675 u124 124),Z3712⟩,⟨⟨(R u84 Z1038 84),(R (R Z5276 u96 96) u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2054,Z7832,Z2054,Z2054⟩,(R Z2837 u127 127),(R (R (R Z3974 u8 8) u72 72) u76 76)⟩,⟨⟨Z1189,Z6218,Z1189,Z1189⟩,(R u43 Z2246 43),(R Z3075 u28 28),(R Z4484 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4636,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1240 84),Z6434,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u109 Z2314 109),Z3179⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4818 u8 8) u72 72),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R Z1622 u96 96) u127 127),(R Z7257 u94 94),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,(R u49 Z2525 49),Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4896 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1930 109),(R Z7653 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2742,Z3774⟩,⟨⟨Z1102,(R Z5658 u91 91),Z1102,Z1102⟩,(R Z2097 u72 72),Z2868,(R (R (R Z4012 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4728 u124 124) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1377,(R Z6588 u94 94),Z1377,Z1377⟩,(R u45 Z2334 45),Z3265⟩,⟨⟨(R Z347 u72 72),(R (R (R (R Z4848 u8 8) u72 72) u91 91) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1754,Z7428,Z1754,Z1754⟩,(R u49 Z2576 49),Z3601⟩,⟨⟨(R Z957 u20 20),(R (R Z5016 u76 76) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u70 Z1982 70),(R Z7772 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2774,Z3826⟩,⟨⟨Z1149,(R (R Z5788 u96 96) u127 127),Z1149,Z1149⟩,Z2178,Z2886,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4750 u8 8) u72 72) u76 76) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1517 u94 94),Z6700,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3282⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4864 u8 8) u72 72) u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1818 107),Z7475,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2642,Z3671⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z5247 u91 91),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z2032,(R Z7790 u94 94),Z2032,Z2032⟩,Z2803,Z3873⟩,⟨⟨Z1176,(R (R Z5872 u124 124) u127 127),Z1176,Z1176⟩,(R u107 Z2228 107),(R u90 Z2979 90),(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R Z4801 u8 8) u72 72) u91 91),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1580,Z6856,Z1580,Z1580⟩,(R u113 Z2507 113),Z3382⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4880 u8 8) u72 72) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1863,(R Z7599 u94 94),Z1863,Z1863⟩,(R u49 Z2688 49),Z3719⟩,⟨⟨Z1064,Z5299,Z1064,Z1064⟩,⟨Z2061,Z7848,Z2061,Z2061⟩,Z2842,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z1193,Z6302,Z1193,Z1193⟩,(R u43 Z2250 43),Z3105,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4676,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1286 90),(R Z6458 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 Z2320 109),Z3186⟩,⟨⟨Z320,(R (R Z4822 u8 8) u72 72),Z320,Z320⟩,⟨(R u16 Z1639 16),(R Z7402 u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u49 Z2531 49),Z3524⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1949,(R Z7659 u94 94),Z1949,Z1949⟩,Z2749,Z3799⟩,⟨⟨Z1110,(R (R Z5701 u91 91) u127 127),Z1110,Z1110⟩,Z2102,Z2872,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4737 u8 8) u72 72) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1385 u28 28),(R Z6598 u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2357 109),Z3269⟩,⟨⟨Z455,(R (R Z4852 u8 8) u72 72),Z455,Z455⟩,⟨Z1772,(R Z7453 u94 94),Z1772,Z1772⟩,(R u49 Z2587 49),Z3616⟩,⟨⟨Z962,(R (R Z5033 u76 76) u124 124),Z962,Z962⟩,⟨(R u70 Z1988 70),(R Z7777 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2781,Z3830⟩,⟨⟨Z1154,Z5828,Z1154,Z1154⟩,Z2204,Z2890,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4773 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1528,(R Z6784 u94 94),Z1528,Z1528⟩,Z2435,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨Z567,(R (R Z4868 u8 8) u72 72),Z567,Z567⟩,⟨Z1837,Z7484,Z1837,Z1837⟩,(R Z2653 u20 20),Z3677⟩,⟨⟨(R u84 Z1028 84),(R (R Z5257 u91 91) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2044,(R Z7795 u94 94),Z2044,Z2044⟩,Z2810,Z3878⟩,⟨⟨Z1181,Z6110,Z1181,Z1181⟩,(R u107 Z2235 107),(R Z2993 u124 124),Z4246⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4805 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1584,Z6879,Z1584,Z1584⟩,(R u113 Z2511 113),Z3432⟩,⟨⟨(R u16 Z732 16),(R (R Z4884 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1882,(R Z7603 u94 94),Z1882,Z1882⟩,(R u113 Z2708 113),Z3733⟩,⟨⟨Z1082,(R (R Z5453 u91 91) u127 127),Z1082,Z1082⟩,(R Z2074 u8 8),Z2846,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z1197,Z6318,Z1197,Z1197⟩,(R u107 Z2270 107),(R u109 Z3137 109),(R Z4556 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4692 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z6478,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u109 Z2324 109),(R Z3208 u94 94)⟩,⟨⟨Z326,(R (R (R (R Z4839 u8 8) u72 72) u91 91) u96 96),Z326,Z326⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7415,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2551 113),Z3546⟩,⟨⟨Z883,(R Z4922 u76 76),Z883,Z883⟩,⟨(R Z1966 u6 6),Z7672,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2755,Z3810⟩,⟨⟨Z1125,(R Z5779 u96 96),Z1125,Z1125⟩,(R u109 (R u107 Z2129 107) 109),Z2878,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4742 u8 8) u72 72) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1503,Z6638,Z1503,Z1503⟩,(R u109 Z2361 109),Z3273⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1781,(R Z7457 u94 94),Z1781,Z1781⟩,(R u113 Z2602 113),Z3635⟩,⟨⟨(R u84 Z1016 84),(R (R Z5048 u76 76) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2006,(R Z7782 u94 94),Z2006,Z2006⟩,Z2785,Z3859⟩,⟨⟨Z1160,Z5858,Z1160,Z1160⟩,(R u43 Z2213 43),(R u113 Z2924 113),(R (R (R Z4046 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4777 u8 8) u72 72),Z141,Z141⟩,⟨Z1572,Z6814,Z1572,Z1572⟩,(R Z2483 u80 80),Z3322⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4872 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1849,(R Z7535 u94 94),Z1849,Z1849⟩,(R u84 Z2664 84),Z3694⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z5268 u96 96),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z2049,Z7802,Z2049,Z2049⟩,Z2823,Z3883⟩,⟨⟨Z1185,Z6158,Z1185,Z1185⟩,Z2242,(R (R (R Z3047 u91 91) u124 124) u127 127),Z4356⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4809 u8 8) u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1588,(R Z7073 u94 94),Z1588,Z1588⟩,(R u113 Z2515 113),Z3489⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4888 u8 8) u72 72) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1887,Z7617,Z1887,Z1887⟩,(R u113 Z2718 113),Z3758⟩,⟨⟨Z1091,Z5499,Z1091,Z1091⟩,Z2078,Z2852,(R (R (R Z4003 u8 8) u72 72) u91 91)⟩,⟨⟨Z1210,Z6350,Z1210,Z1210⟩,(R u45 Z2299 45),(R u109 Z3151 109),(R Z4576 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4600,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6422,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,(R u45 Z2309 45),Z3171⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4815 u8 8) u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1612,(R Z7144 u94 94),Z1612,Z1612⟩,(R u113 Z2521 113),Z3500⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u45 Z1899 45),Z7629,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2731,Z3763⟩,⟨⟨Z1097,(R (R Z5550 u96 96) u127 127),Z1097,Z1097⟩,Z2087,Z2865,(R (R (R Z4009 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z6572 u94 94),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u45 Z2330 45),Z3235⟩,⟨⟨Z344,(R (R (R Z4845 u8 8) u72 72) u91 91),Z344,Z344⟩,⟨Z1731,Z7420,Z1731,Z1731⟩,(R u113 Z2556 113),Z3575⟩,⟨⟨(R Z908 u26 26),(R (R Z4965 u76 76) u127 127),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u70 Z1976 70),Z7687,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2768,Z3818⟩,⟨⟨(R u70 Z1140 70),(R (R Z5785 u96 96) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2175,Z2883,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4747 u8 8) u72 72) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1514 u94 94),Z6694,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3279⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4861 u8 8) u72 72) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u43 Z1802 43),Z7467,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2633,Z3652⟩,⟨⟨(R u84 Z1021 84),(R Z5223 u91 91),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2022,(R Z7787 u94 94),Z2022,Z2022⟩,Z2796,Z3864⟩,⟨⟨Z1167,(R (R Z5867 u124 124) u127 127),Z1167,Z1167⟩,(R u43 Z2225 43),Z2960,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4782 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1577,(R Z6852 u94 94),Z1577,Z1577⟩,(R u49 Z2495 49),Z3353⟩,⟨⟨(R u109 Z660 109),(R (R Z4877 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1857,Z7577,Z1857,Z1857⟩,Z2681,Z3713⟩,⟨⟨Z1044,Z5281,Z1044,Z1044⟩,⟨Z2055,Z7841,Z2055,Z2055⟩,(R Z2838 u127 127),(R (R (R Z3975 u8 8) u72 72) u76 76)⟩,⟨⟨Z1190,Z6230,Z1190,Z1190⟩,(R u43 Z2247 43),(R Z3076 u28 28),(R Z4496 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4640 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z6438,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,(R u109 Z2315 109),Z3181⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4819 u8 8) u72 72),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R (R (R Z1623 u91 91) u96 96) u127 127),(R Z7261 u94 94),(R (R (R Z1623 u91 91) u96 96) u127 127),(R (R (R Z1623 u91 91) u96 96) u127 127)⟩,(R u49 Z2526 49),Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),(R Z7654 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2743,Z3793⟩,⟨⟨Z1104,(R (R Z5662 u91 91) u127 127),Z1104,Z1104⟩,(R Z2098 u72 72),Z2869,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4732 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1381 u28 28),(R Z6594 u94 94),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2335 45),Z3266⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4849 u8 8) u72 72) u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1755,Z7430,Z1755,Z1755⟩,(R u49 Z2577 49),Z3613⟩,⟨⟨(R Z958 u20 20),(R Z5023 u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u70 Z1984 70),(R Z7774 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2775,Z3827⟩,⟨⟨Z1150,Z5792,Z1150,Z1150⟩,Z2179,Z2887,(R (R (R Z4038 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4769 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1518,Z6710,Z1518,Z1518⟩,(R u109 (R u107 Z2409 107) 109),Z3283⟩,⟨⟨(R u43 Z522 43),(R (R (R (R Z4865 u8 8) u72 72) u96 96) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1819 107),Z7479,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2645,Z3672⟩,⟨⟨(R u84 Z1025 84),(R (R Z5248 u91 91) u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2035,(R Z7791 u94 94),Z2035,Z2035⟩,Z2807,Z3874⟩,⟨⟨Z1177,Z5903,Z1177,Z1177⟩,(R u107 Z2230 107),(R u90 Z2990 90),Z4196⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4802 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1581,Z6857,Z1581,Z1581⟩,(R u113 Z2508 113),Z3384⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4881 u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1875,(R Z7600 u94 94),Z1875,Z1875⟩,(R u49 Z2694 49),Z3721⟩,⟨⟨Z1065,(R Z5307 u124 124),Z1065,Z1065⟩,⟨Z2063,Z7851,Z2063,Z2063⟩,Z2843,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1194,Z6304,Z1194,Z1194⟩,(R u43 Z2251 43),(R u45 Z3108 45),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1287 90),(R Z6460 u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2321 109),Z3195⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4823 u8 8) u72 72) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u16 Z1641 16),Z7410,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u49 Z2532 49),Z3525⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4901 u8 8) u72 72) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,Z7660,Z1955,Z1955⟩,Z2750,Z3800⟩,⟨⟨Z1113,(R (R Z5716 u96 96) u127 127),Z1113,Z1113⟩,(R u45 (R u43 Z2103 43) 45),Z2874,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z4739 u8 8) u72 72) u76 76) u91 91),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1466,(R Z6599 u94 94),Z1466,Z1466⟩,(R u109 Z2358 109),Z3270⟩,⟨⟨Z459,(R (R Z4853 u8 8) u72 72),Z459,Z459⟩,⟨Z1778,(R Z7454 u94 94),Z1778,Z1778⟩,(R u49 Z2588 49),Z3619⟩,⟨⟨(R u84 Z968 84),(R Z5034 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u70 Z1989 70),(R Z7778 u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2782,Z3843⟩,⟨⟨Z1155,Z5830,Z1155,Z1155⟩,Z2206,Z2891,(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4774 u8 8) u72 72) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1534,Z6789,Z1534,Z1534⟩,Z2456,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨(R u16 Z576 16),(R (R Z4869 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1840,Z7485,Z1840,Z1840⟩,(R Z2654 u20 20),Z3680⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z5258 u96 96),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2046,(R Z7796 u94 94),Z2046,Z2046⟩,Z2816,Z3880⟩,⟨⟨Z1182,Z6118,Z1182,Z1182⟩,(R u107 Z2239 107),(R u43 Z3005 43),Z4248⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4806 u8 8) u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1585,Z6880,Z1585,Z1585⟩,(R u113 Z2512 113),Z3434⟩,⟨⟨Z764,(R (R Z4885 u8 8) u72 72),Z764,Z764⟩,⟨Z1884,(R Z7604 u94 94),Z1884,Z1884⟩,(R u113 Z2712 113),Z3735⟩,⟨⟨Z1083,(R Z5463 u127 127),Z1083,Z1083⟩,(R Z2075 u8 8),Z2847,(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z1199,Z6334,Z1199,Z1199⟩,(R u107 Z2273 107),(R u109 Z3139 109),(R Z4560 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4700 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z6480,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u109 Z2325 109),(R Z3209 u94 94)⟩,⟨⟨Z340,(R (R (R Z4841 u8 8) u72 72) u91 91),Z340,Z340⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7416,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2552 113),Z3547⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z4933 u76 76),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1967 u6 6),Z7674,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2756,Z3811⟩,⟨⟨(R u70 Z1127 70),(R (R Z5780 u96 96) u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u109 (R u107 Z2139 107) 109),Z2879,(R (R Z4027 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4743 u8 8) u72 72) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1506,Z6650,Z1506,Z1506⟩,(R u109 (R u78 Z2362 78) 109),Z3274⟩,⟨⟨(R u78 Z492 78),(R (R Z4857 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1782,(R Z7458 u94 94),Z1782,Z1782⟩,(R u113 Z2605 113),Z3639⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z5049 u76 76),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2017,(R Z7783 u94 94),Z2017,Z2017⟩,Z2786,Z3860⟩,⟨⟨Z1161,(R Z5863 u124 124),Z1161,Z1161⟩,(R u43 Z2216 43),(R u113 Z2937 113),(R (R (R Z4047 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨Z150,(R (R Z4778 u8 8) u72 72),Z150,Z150⟩,⟨Z1573,Z6817,Z1573,Z1573⟩,(R Z2484 u80 80),Z3325⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4873 u8 8) u72 72) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1850,(R Z7538 u94 94),Z1850,Z1850⟩,(R u84 Z2667 84),Z3707⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R Z5269 u96 96),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z2050,Z7803,Z2050,Z2050⟩,(R Z2834 u127 127),Z3884⟩,⟨⟨Z1186,Z6166,Z1186,Z1186⟩,(R u43 Z2243 43),Z3054,(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1589,Z7078,Z1589,Z1589⟩,(R u113 Z2516 113),Z3491⟩,⟨⟨(R Z774 u80 80),(R (R Z4889 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1888,Z7619,Z1888,Z1888⟩,(R u113 Z2719 113),Z3759⟩,⟨⟨Z1093,(R Z5521 u91 91),Z1093,Z1093⟩,Z2080,Z2853,(R (R (R Z4004 u8 8) u72 72) u91 91)⟩,⟨⟨Z1216,Z6402,Z1216,Z1216⟩,(R u45 Z2300 45),(R Z3153 u127 127),(R (R Z4580 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1228 84),Z6426,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u45 Z2312 45),Z3173⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (R Z4816 u8 8) u72 72) u96 96),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R (R Z1620 u91 91) u96 96) u127 127),(R Z7229 u94 94),(R (R (R Z1620 u91 91) u96 96) u127 127),(R (R (R Z1620 u91 91) u96 96) u127 127)⟩,(R u49 Z2523 49),Z3501⟩,⟨⟨(R u16 Z787 16),(R (R Z4894 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u109 Z1918 109),Z7632,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734,Z3767⟩,⟨⟨Z1099,(R Z5580 u127 127),Z1099,Z1099⟩,Z2089,Z2866,(R (R (R Z4010 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4720 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z6574 u94 94),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u45 Z2331 45),Z3236⟩,⟨⟨Z345,(R (R (R (R Z4846 u8 8) u72 72) u91 91) u124 124),Z345,Z345⟩,⟨Z1742,Z7422,Z1742,Z1742⟩,(R u113 Z2558 113),Z3579⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R (R Z4999 u76 76) u91 91) u124 124),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u70 Z1979 70),(R Z7769 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2769,Z3821⟩,⟨⟨(R Z1143 u94 94),(R (R Z5786 u96 96) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2176,Z2884,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4748 u8 8) u72 72) u76 76) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1515 u94 94),Z6696,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3280⟩,⟨⟨Z512,(R (R (R Z4862 u8 8) u72 72) u96 96),Z512,Z512⟩,⟨Z1807,Z7470,Z1807,Z1807⟩,Z2636,Z3653⟩,⟨⟨(R u84 Z1022 84),Z5224,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2025,(R Z7788 u94 94),Z2025,Z2025⟩,Z2797,Z3866⟩,⟨⟨Z1172,(R Z5868 u127 127),Z1172,Z1172⟩,(R u107 Z2226 107),(R Z2971 u26 26),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4783 u8 8) u72 72) u127 127),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1578,(R Z6854 u94 94),Z1578,Z1578⟩,(R u49 Z2505 49),Z3357⟩,⟨⟨(R u109 Z663 109),(R (R Z4878 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1858,(R Z7597 u94 94),Z1858,Z1858⟩,(R u49 Z2682 49),Z3715⟩,⟨⟨Z1052,(R Z5289 u124 124),Z1052,Z1052⟩,⟨Z2057,Z7842,Z2057,Z2057⟩,Z2840,(R (R (R Z3976 u8 8) u72 72) u76 76)⟩,⟨⟨Z1191,Z6298,Z1191,Z1191⟩,(R u43 Z2248 43),(R Z3077 u28 28),(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z6442,Z1254,Z1254⟩,(R u109 Z2316 109),Z3182⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4820 u8 8) u72 72),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u16 Z1628 16),(R Z7264 u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u49 Z2528 49),Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,(R Z7656 u94 94),Z1939,Z1939⟩,Z2746,Z3794⟩,⟨⟨Z1106,(R (R (R Z5671 u91 91) u96 96) u127 127),Z1106,Z1106⟩,(R Z2099 u72 72),Z2870,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z4734 u8 8) u72 72) u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1382 u28 28),(R Z6596 u94 94),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2337 45),Z3267⟩,⟨⟨(R Z349 u72 72),(R (R Z4850 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1756,Z7432,Z1756,Z1756⟩,(R u49 Z2578 49),Z3614⟩,⟨⟨(R Z959 u20 20),(R Z5025 u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u70 Z1985 70),(R Z7775 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2776,Z3828⟩,⟨⟨Z1151,(R Z5811 u124 124),Z1151,Z1151⟩,Z2202,Z2888,(R (R (R Z4039 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4770 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1521,Z6712,Z1521,Z1521⟩,(R u109 (R u107 Z2419 107) 109),Z3284⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4866 u8 8) u72 72) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1827 107),Z7482,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2650 u20 20),Z3674⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R Z5250 u91 91),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2038,(R Z7792 u94 94),Z2038,Z2038⟩,Z2808,Z3875⟩,⟨⟨Z1178,Z5978,Z1178,Z1178⟩,(R u107 Z2232 107),(R u90 Z2991 90),Z4224⟩⟩,⟨⟨⟨Z194,(R (R (R Z4803 u8 8) u72 72) u96 96),Z194,Z194⟩,⟨Z1582,Z6858,Z1582,Z1582⟩,(R u113 Z2509 113),Z3385⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z4882 u8 8) u72 72) u127 127),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1876,(R Z7601 u94 94),Z1876,Z1876⟩,(R u49 Z2700 49),Z3722⟩,⟨⟨Z1070,Z5308,Z1070,Z1070⟩,Z2066,Z2844,(R (R Z3989 u8 8) u72 72)⟩,⟨⟨Z1195,(R Z6314 u94 94),Z1195,Z1195⟩,(R u43 Z2252 43),(R u45 Z3115 45),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1306 u91 91),Z6464,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2322 109),(R Z3206 u94 94)⟩,⟨⟨(R Z323 u8 8),(R (R Z4824 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u16 Z1645 16),Z7411,(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u113 Z2549 113),Z3540⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z4902 u8 8) u72 72) u124 124) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1964,Z7665,Z1964,Z1964⟩,Z2751,Z3803⟩,⟨⟨Z1122,(R Z5746 u127 127),Z1122,Z1122⟩,(R u45 (R u43 Z2113 43) 45),Z2875,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z4740 u8 8) u72 72) u76 76),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1472,(R Z6600 u94 94),Z1472,Z1472⟩,(R u109 (R u78 Z2359 78) 109),Z3271⟩,⟨⟨Z463,(R (R Z4854 u8 8) u72 72),Z463,Z463⟩,⟨Z1779,(R Z7455 u94 94),Z1779,Z1779⟩,(R u49 Z2590 49),Z3620⟩,⟨⟨(R u84 Z969 84),(R Z5042 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1990,(R Z7780 u94 94),Z1990,Z1990⟩,Z2783,Z3854⟩,⟨⟨Z1156,(R Z5854 u124 124),Z1156,Z1156⟩,(R u43 Z2211 43),Z2892,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4775 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6792,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,Z2478,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨(R Z589 u28 28),(R (R Z4870 u8 8) u72 72),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1841,(R Z7492 u94 94),Z1841,Z1841⟩,Z2660,Z3683⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z5264,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z2047,Z7797,Z2047,Z2047⟩,Z2817,Z3881⟩,⟨⟨Z1183,(R Z6134 u94 94),Z1183,Z1183⟩,(R u107 Z2240 107),(R u43 Z3009 43),(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4807 u8 8) u72 72),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1586,Z6883,Z1586,Z1586⟩,(R u113 Z2513 113),Z3439⟩,⟨⟨Z767,(R (R (R Z4886 u8 8) u72 72) u124 124),Z767,Z767⟩,⟨Z1885,Z7608,Z1885,Z1885⟩,(R u113 Z2713 113),Z3739⟩,⟨⟨Z1089,Z5483,Z1089,Z1089⟩,Z2076,Z2850,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z1201,Z6336,Z1201,Z1201⟩,(R u45 Z2297 45),(R u109 Z3141 109),(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1341 90),Z6482,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u109 Z2326 109),(R Z3210 u94 94)⟩,⟨⟨Z341,(R (R (R Z4842 u8 8) u72 72) u91 91),Z341,Z341⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7417,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2553 113),Z3560⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4935 u76 76),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z1969 u6 6),Z7677,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2757,Z3813⟩,⟨⟨(R u70 Z1131 70),(R (R Z5782 u96 96) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u109 (R u107 Z2140 107) 109),Z2880,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4744 u8 8) u72 72) u76 76),Z88,Z88⟩,⟨Z1507,Z6674,Z1507,Z1507⟩,(R u109 Z2363 109),Z3275⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u43 Z1789 43),(R Z7459 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),Z3641⟩,⟨⟨(R u84 Z1018 84),(R (R Z5051 u76 76) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2018,(R Z7784 u94 94),Z2018,Z2018⟩,Z2787,Z3861⟩,⟨⟨Z1163,Z5864,Z1163,Z1163⟩,(R u43 Z2222 43),Z2946,(R (R (R Z4048 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨Z156,(R (R Z4779 u8 8) u72 72),Z156,Z156⟩,⟨Z1574,(R Z6849 u94 94),Z1574,Z1574⟩,(R Z2485 u80 80),Z3328⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4874 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1852,(R Z7569 u94 94),Z1852,Z1852⟩,(R u84 Z2670 84),Z3708⟩,⟨⟨(R u84 Z1034 84),(R Z5271 u96 96),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2051,Z7814,Z2051,Z2051⟩,(R Z2835 u127 127),Z3885⟩,⟨⟨Z1187,Z6182,Z1187,Z1187⟩,(R u43 Z2244 43),Z3073,Z4364⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4811 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1590,(R Z7098 u94 94),Z1590,Z1590⟩,(R u113 Z2517 113),Z3495⟩,⟨⟨(R Z775 u80 80),(R (R Z4890 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1889,Z7623,Z1889,Z1889⟩,(R u113 Z2720 113),Z3760⟩,⟨⟨Z1094,(R Z5532 u96 96),Z1094,Z1094⟩,Z2081,Z2856,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z1222 u8 8) u20 20),Z6404,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u45 Z2303 45),Z3158,(R Z4584 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19950 ok19950)
