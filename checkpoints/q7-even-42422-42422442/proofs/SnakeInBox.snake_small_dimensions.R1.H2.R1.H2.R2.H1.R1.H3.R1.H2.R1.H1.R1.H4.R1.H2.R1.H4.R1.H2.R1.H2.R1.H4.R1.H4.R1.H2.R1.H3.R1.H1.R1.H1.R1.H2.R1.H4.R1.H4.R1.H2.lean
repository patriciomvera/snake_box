import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s17847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94562295316508) (lf 57349) (lf 57349)) (node (lf 1368229) (lf 6494019602851450667020) (lf 1368229) (lf 1368229)) (lf 131405532717255) (lf 3219847)) (node (node (lf 10268844169) (lf 837756400565698590) (lf 10268844169) (lf 10268844169)) (node (lf 92487031319406406267060242) (lf 1044926383753330726) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 2023623) (lf 3424585)) (node (node (lf 97317584773263) (lf 927840484519837748) (lf 97317584773263) (lf 97317584773263)) (node (lf 9224227823600260169882) (lf 8560145027595900534826) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047258149) (lf 13087408144)) (node (node (lf 10268893333) (lf 1044951123838697520) (lf 10268893333) (lf 10268893333)) (lf 13893165191) (lf 62129856946281) (lf 900799095143366672))) (node (node (node (lf 1335443) (lf 927840484519739420) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383522) (lf 855771899660582926) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 62127843418129) (lf 3490073)) (node (node (lf 42334217805837) (lf 112162266251316) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 97867273175090) (lf 64324987412501) (lf 64324987412501)) (lf 761939) (lf 3359063)) (node (node (lf 3422773267) (lf 100064014368822) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244511) (lf 8781587024572645507120) (lf 35738356244511) (lf 35738356244511)) (lf 7047274567) (lf 10939727900)) (node (node (lf 12550627475) (lf 792721504474628104) (lf 12550627475) (lf 12550627475)) (lf 114912455614601) (lf 16443662515) (lf 7600869285471334072336))) (node (node (node (lf 11074183301) (lf 8053587996) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 1044923084413141012) (lf 3288703013) (lf 3288703013)) (lf 696403) (lf 3326245)) (node (node (lf 43432789794823) (lf 12483166266) (lf 43432789794823) (lf 43432789794823)) (node (lf 11437512784544503578646) (lf 1071984265401319528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6241820749) (lf 3195245)) (node (node (lf 99516071190661) (lf 954876376337989696) (lf 99516071190661) (lf 99516071190661)) (node (lf 175926223028272) (lf 9003056047545201262654) (lf 175926223028272) (lf 175926223028272)) (lf 13282160193960349040712) (lf 524323)) (node (node (lf 855771900802187414) (lf 8560081958509419560968) (lf 855771900802187414) (lf 855771900802187414)) (lf 15772278987) (lf 1103514964915290292) (lf 6641539518842936737816))) (node (node (node (lf 7305658333200028598407) (lf 109961766567966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96768634470540) (lf 9002812830075578630164) (lf 96768634470540) (lf 96768634470540)) (lf 1098997070630109332) (lf 3424567)) (node (node (lf 44531361898505) (lf 14228062292) (lf 44531361898505) (lf 44531361898505)) (node (lf 1531963) (lf 9002866882067200196644) (lf 1531963) (lf 1531963)) (lf 1925349) (lf 3449251)) (node (node (lf 10671562903) (lf 97867272970290) (lf 10671562903) (lf 10671562903)) (lf 117111478853765) (lf 62129722662989) (lf 109964249595968)) (node (node (lf 1351717) (lf 720654015100207116) (lf 1351717) (lf 1351717)) (lf 114362968260804) (lf 8523833451) (lf 810731504266543128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 524316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908903) (lf 8560081960708442816524) (lf 1908903) (lf 1908903)) (lf 936862535504150670) (lf 3350935)) (node (node (lf 2885804043) (lf 11543248940) (lf 2885804043) (lf 2885804043)) (node (lf 102816619585683) (lf 855777398426681386) (lf 102816619585683) (lf 102816619585683)) (lf 5973385289) (lf 3391821)) (node (node (lf 114909770817677) (lf 98964502741044) (lf 114909770817677) (lf 114909770817677)) (node (lf 3959857197) (lf 7010564485504485965872) (lf 3959857197) (lf 3959857197)) (lf 7852564517) (lf 107212048302096)) (node (node (lf 10268876937) (lf 1071984268823871592) (lf 10268876937) (lf 10268876937)) (lf 57729259987013) (lf 62129856913457) (lf 94567664025616))) (node (node (node (lf 872488965) (lf 918834384642424860) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 1098966279539032078) (lf 837764100167843978) (lf 837764100167843978)) (lf 12396716465226405969936) (lf 3440925)) (node (node (lf 95117487743109) (lf 12080578612) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170917) (lf 1044939577892864062) (lf 12148170917) (lf 12148170917)) (lf 679963) (lf 3359067)) (node (node (lf 12013723795) (lf 927843783054721082) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 9003056039848619868208) (lf 69823350956063) (lf 69823350956063)) (lf 16040927463) (lf 10603487262)) (node (node (lf 6241361941) (lf 1071944681372106760) (lf 6241361941) (lf 6241361941)) (lf 128107668906181) (lf 2007157) (lf 7600896307069098344464))) (node (node (node (lf 1105927) (lf 927853678659469340) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 6567779561946705330196) (lf 59926672416781) (lf 59926672416781)) (lf 1728707) (lf 3309863)) (node (node (lf 113809185431687) (lf 13690830912) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282388631) (lf 7010555471708161441828) (lf 12282388631) (lf 12282388631)) (lf 1040479) (lf 3285391)) (node (node (lf 810731505810817156) (lf 116556688949312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630403) (lf 8781695128555888640080) (lf 1630403) (lf 1630403)) (lf 128108541542600) (lf 1597552)) (node (node (lf 88521357598865) (lf 8560145008904202862600) (lf 88521357598865) (lf 88521357598865)) (lf 42336231399437) (lf 8523800631) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 10604118046) (lf 40133852274697) (lf 40133852274697)) (node (lf 62125695672337) (lf 9003056024455457079316) (lf 62125695672337) (lf 62125695672337)) (lf 729111) (lf 3195197)) (node (node (lf 44533509398541) (lf 7379517383576880857140) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638576115755) (lf 936838889694953508) (lf 34638576115755) (lf 34638576115755)) (lf 1925351) (lf 3187075)) (node (node (lf 12282159251) (lf 950357388916310052) (lf 12282159251) (lf 12282159251)) (lf 7822338331541218279556) (lf 13429720636300764741676) (lf 10939727936)) (node (node (lf 88255274414894044026257412) (lf 738678309214519308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 114362968211596) (lf 2056427) (lf 900803493190172696)))) (node (node (node (node (lf 1335429) (lf 14227767324) (lf 1335429) (lf 1335429)) (node (lf 1908901) (lf 882782500026875916) (lf 1908901) (lf 1908901)) (lf 1712209) (lf 3326217)) (node (node (lf 13624254603) (lf 116559775957036) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 855780696961564720) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 5973286937) (lf 3457359)) (node (node (lf 114910844690577) (lf 927840486801653812) (lf 114910844690577) (lf 114910844690577)) (node (lf 4362510365) (lf 8781505959779352690736) (lf 4362510365) (lf 4362510365)) (lf 15638241445) (lf 900827138058944536)) (node (node (lf 7969714099905612644488) (lf 6493884492663606050824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 44535120437257) (lf 62129722499121) (lf 102264245534736))) (node (node (node (lf 2483200005) (lf 100064014286876) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 8560226076996030562318) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 114912858284177) (lf 3473695)) (node (node (lf 774698310208405636) (lf 116560447045686) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 1044942876427747396) (lf 134702322573461) (lf 134702322573461)) (lf 104576584825608356753915930) (lf 3162467)) (node (node (lf 15944596496403) (lf 918836586081779770) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823216672799) (lf 1071954575231909938) (lf 69823216672799) (lf 69823216672799)) (lf 16040911047) (lf 810737553727979550)) (node (node (lf 10551960982613777399830) (lf 8560027915313891016712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8560262138234951729288) (lf 13724918087124272316468) (lf 837753097467166744))) (node (node (node (lf 4765048839) (lf 116556688949276) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 9002749779680795328532) (lf 7315234829) (lf 7315234829)) (lf 64327135043605) (lf 3326251)) (node (node (lf 927820697673220230) (lf 983104) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16577454263) (lf 792723701618835492) (lf 16577454263) (lf 16577454263)) (lf 1712289) (lf 3482023)) (node (node (lf 954862087049461892) (lf 950352988990685192) (lf 954862087049461892) (lf 954862087049461892)) (lf 55530505183301) (lf 8255299691) (lf 100066497396790)) (node (node (lf 88521290481808) (lf 7674728314962298044424) (lf 88521290481808) (lf 88521290481808)) (lf 100344827939109294114947140) (lf 66528440393833) (lf 116558433779736))) (node (node (node (lf 9740205143287027277828) (lf 7379508364282998194206) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11216124835161333661712) (lf 855774099891798052) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 974871) (lf 3375425)) (node (node (lf 10035389090457605750796) (lf 819754096684089396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 138001528610987) (lf 9003056033251550101540) (lf 138001528610987) (lf 138001528610987)) (lf 1925315) (lf 3359103)) (node (node (lf 1253401) (lf 950357389318963242) (lf 1253401) (lf 1253401)) (lf 1630279) (lf 62129856897103) (lf 13087260736)) (node (node (lf 99517413499013) (lf 1044923083876270092) (lf 99517413499013) (lf 99517413499013)) (lf 100948774286038799349235726) (lf 2056437) (lf 83570400428056)))) (node (node (node (node (lf 1597575) (lf 819754091852234780) (lf 1597575) (lf 1597575)) (node (lf 15637815433) (lf 1071933684510982156) (lf 15637815433) (lf 15637815433)) (lf 62127843434569) (lf 3375385)) (node (node (lf 11476885643) (lf 100067638165556) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 1071953479075741744) (lf 1482805) (lf 1482805)) (lf 14564368537) (lf 3391829)) (node (node (lf 7674638256168252850312) (lf 918834384642506806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1423172670513840156) (lf 882802291236175920) (lf 1423172670513840156) (lf 1423172670513840156)) (lf 1099005867796758692) (lf 1597468)) (node (node (lf 3959676955) (lf 6493893499862860808200) (lf 3959676955) (lf 3959676955)) (lf 99135164195684672269221896) (lf 13577312604388730732592) (lf 6715425569931664982032))) (node (node (node (lf 13221568645) (lf 109955995140124) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 765699907515662356) (lf 3020251173) (lf 3020251173)) (lf 14027432081) (lf 3195173)) (node (node (lf 918828891648401540) (lf 12482773050) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 114359947591760) (lf 134702322458773) (lf 134702322458773)) (lf 2056395) (lf 3342691)) (node (node (lf 46732801187861) (lf 109958679560256) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015844192414) (lf 936853183346114622) (lf 105015844192414) (lf 105015844192414)) (lf 9076870068535266164902) (lf 12482723875)) (node (node (lf 105014166282383) (lf 7674611221371986198536) (lf 105014166282383) (lf 105014166282383)) (lf 5302231115) (lf 16443547861) (lf 83570400133144))) (node (node (node (lf 10134610055) (lf 98966650126366) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 792714905525813268) (lf 97318390243469) (lf 97318390243469)) (lf 134704738771093) (lf 3162419)) (node (node (lf 9346855575561) (lf 116561923440716) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405017) (lf 9002812838871671652388) (lf 12282405017) (lf 12282405017)) (lf 942187) (lf 3252619)) (node (node (lf 1677910023) (lf 950349691261059092) (lf 1677910023) (lf 1677910023)) (lf 117111747322053) (lf 16040943787) (lf 954870335869190202)) (node (node (lf 417827) (lf 8781587002582412951560) (lf 417827) (lf 417827)) (lf 114912724082885) (lf 1693419988264484952) (lf 6862999526919656341528))) (node (node (node (lf 110511187370119) (lf 810734802801426462) (lf 110511187370119) (lf 110511187370119)) (node (lf 32439284441139) (lf 1098968479770247204) (lf 32439284441139) (lf 32439284441139)) (lf 2023641) (lf 3547567)) (node (node (lf 97316511015053) (lf 837768494254080052) (lf 97316511015053) (lf 97316511015053)) (node (lf 1126004372998078634) (lf 8781587019075087368230) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1876069) (lf 3473791)) (node (node (lf 10330573011789929414664) (lf 1044951123436044330) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 13893181639) (lf 16040935654) (lf 116561319805012)) (node (node (lf 1324114368157466630) (lf 6493992581253686394892) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 114912858300615) (lf 14093884496544365527102) (lf 10603446300))))) (node (node (node (node (node (lf 90117) (lf 12080021532) (lf 90117) (lf 90117)) (node (lf 1450151) (lf 765688909715030028) (lf 1450151) (lf 1450151)) (lf 113813078204559) (lf 3252619)) (node (node (lf 13490069641) (lf 98967589650476) (lf 13490069641) (lf 13490069641)) (node (lf 102816619602099) (lf 1071947981517602854) (lf 102816619602099) (lf 102816619602099)) (lf 1630359) (lf 3457353)) (node (node (lf 88520417976457) (lf 954862082686713908) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362559541) (lf 855777394937020458) (lf 4362559541) (lf 4362559541)) (lf 7315693637) (lf 878304191582781456)) (node (node (lf 10805780631) (lf 116010288775216) (lf 10805780631) (lf 10805780631)) (lf 15503777927) (lf 62129856946257) (lf 79172890492944))) (node (node (node (lf 1597587) (lf 98963563118620) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 936836692953399310) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 62127843385361) (lf 3522841)) (node (node (lf 95117487743115) (lf 113261777895476) (lf 95117487743115) (lf 95117487743115)) (node (lf 3557072917) (lf 1071954578587369522) (lf 3557072917) (lf 3557072917)) (lf 1007709) (lf 3424599)) (node (node (lf 10134659219) (lf 100064014762038) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 9002947953457562779696) (lf 69823350956091) (lf 69823350956091)) (lf 7047274535) (lf 10939777052)) (node (node (lf 12550627467) (lf 855771899257929736) (lf 12550627467) (lf 12550627467)) (lf 119311039013061) (lf 16577880243) (lf 810727105280507920))) (node (node (node (lf 13221666949) (lf 8456241180) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 1071944682177413140) (lf 59926672416805) (lf 59926672416805)) (lf 942163) (lf 3162407)) (node (node (lf 87420906365067) (lf 12483231802) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512780695877238806) (lf 130852622024812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6241820701) (lf 3244397)) (node (node (lf 117108257235077) (lf 113257214492736) (lf 117108257235077) (lf 117108257235077)) (node (lf 565315) (lf 1071961172301676606) (lf 565315) (lf 565315)) (lf 13282196226605860044872) (lf 1335360)) (node (node (lf 855771900802187406) (lf 792708308456046600) (lf 855771900802187406) (lf 855771900802187406)) (lf 13893197963) (lf 2023543) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 112160789856286) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 8560145015501272629268) (lf 95119165653132) (lf 95119165653132)) (lf 1098995421161226388) (lf 3506487)) (node (node (lf 44533509398543) (lf 14228111444) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228341811) (lf 8560172045895129923620) (lf 4228341811) (lf 4228341811)) (lf 1990885) (lf 3473785)) (node (node (lf 10268893319) (lf 116012436684880) (lf 10268893319) (lf 10268893319)) (lf 125908377247941) (lf 13429734148749317144652) (lf 113254932676643)) (node (node (lf 10773132750418740527108) (lf 6493893502061884063756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 936861435992506508) (lf 8523833403) (lf 819738699360550936)))) (node (node (node (node (lf 1106053) (lf 13422362652) (lf 1106053) (lf 1106053)) (node (lf 1450149) (lf 792710507479302156) (lf 1450149) (lf 1450149)) (lf 1071971074416656526) (lf 3547567)) (node (node (lf 9597722763) (lf 109962706092076) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 936842191719497770) (lf 133603213631667) (lf 133603213631667)) (lf 8120901717) (lf 3457357)) (node (node (lf 114910844559501) (lf 7600959377255090946100) (lf 114910844559501) (lf 114910844559501)) (node (lf 3959857181) (lf 7674647272159237783600) (lf 3959857181) (lf 3959857181)) (lf 6778560549) (lf 107212048416784)) (node (node (lf 14563877013) (lf 130856044576876) (lf 14563877013) (lf 14563877013)) (lf 40136939708425) (lf 62129856716849) (lf 7527046280379342618640))) (node (node (node (lf 2483101701) (lf 927841584031383580) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578930204834) (lf 8560027918612425900046) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912858317001) (lf 3522845)) (node (node (lf 112709673787525) (lf 12080627764) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170901) (lf 104464342941758) (lf 12148170901) (lf 12148170901)) (lf 1007691) (lf 3440987)) (node (node (lf 12013756563) (lf 102262098100282) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148511) (lf 1071953475720282160) (lf 34638576148511) (lf 34638576148511)) (lf 16577798375) (lf 10940039198)) (node (node (lf 10478164980977407000588) (lf 1098966279136378888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8560262142083443769540) (lf 66528306159701) (lf 837748703044780048))) (node (node (node (lf 1006706695) (lf 112158642372636) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 7010501419716539875348) (lf 3020201997) (lf 3020201997)) (lf 1990867) (lf 3326247)) (node (node (lf 113810124972175) (lf 13825065024) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388723) (lf 7231916400593078714404) (lf 16577388723) (lf 16577388723)) (lf 778271) (lf 3375473)) (node (node (lf 954846693886673028) (lf 8456634432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 1071971067906326608) (lf 1663171) (lf 1663171)) (lf 1925227) (lf 1597560)) (node (node (lf 10805829785) (lf 855758703239348232) (lf 10805829785) (lf 10805829785)) (lf 59928820162629) (lf 16577880247) (lf 10201071640))) (node (node (node (lf 9740205138888510980100) (lf 10604232734) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 765702107344224292) (lf 62126769446929) (lf 62126769446929)) (lf 680007) (lf 3244349)) (node (node (lf 44533509398537) (lf 7527091336166825705524) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015911276715) (lf 8781587017975575740452) (lf 105015911276715) (lf 105015911276715)) (lf 1990887) (lf 3219847)) (node (node (lf 10671546503) (lf 116009483468836) (lf 10671546503) (lf 10671546503)) (lf 8412634141899923931268) (lf 13429734148748914294828) (lf 8456241187)) (node (node (lf 12148121765) (lf 792721504743063564) (lf 12148121765) (lf 12148121765)) (lf 61028331806735) (lf 2056379) (lf 918817891968090136)))) (node (node (node (node (lf 1597573) (lf 917532) (lf 1597573) (lf 1597573)) (node (lf 15637717129) (lf 8560226075896518934540) (lf 15637717129) (lf 15637717129)) (lf 44535523156041) (lf 3375377)) (node (node (lf 10403045515) (lf 11543642156) (lf 10403045515) (lf 10403045515)) (node (lf 8929043885775664726162) (lf 936845490254381104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8120901657) (lf 3244369)) (node (node (lf 6493974569610265067656) (lf 98964503134260) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362444829) (lf 9002866888664269963312) (lf 4362444829) (lf 4362444829)) (lf 16443547845) (lf 107212585173016)) (node (node (lf 1269787) (lf 7674476113383164837896) (lf 1269787) (lf 1269787)) (lf 57729259970569) (lf 62129454063665) (lf 9664200720))) (node (node (node (lf 4630814725) (lf 102258876825628) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8781587005880947834894) (lf 1417261) (lf 1417261)) (lf 14027448465) (lf 3490079)) (node (node (lf 918813498284261508) (lf 12214730806) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148056213) (lf 107762877825092) (lf 12148056213) (lf 12148056213)) (lf 1728715) (lf 3195235)) (node (node (lf 29139004497941) (lf 927843786276061242) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911309471) (lf 7674728344649111994430) (lf 105015911309471) (lf 105015911309471)) (lf 16040911015) (lf 918828892922937388)) (node (node (lf 10551960982613777399822) (lf 738665112927502344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8560262142083443769480) (lf 13724918087123332661300) (lf 83567178907672))) (node (node (node (lf 9597689991) (lf 8456634396) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 8560036929110215540756) (lf 97318390292645) (lf 97318390292645)) (lf 102762974726248130400632900) (lf 3178801)) (node (node (lf 927828394321764490) (lf 1032256) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16577388711) (lf 8781442902787499622436) (lf 16577388711) (lf 16577388711)) (lf 14497218720) (lf 3506545)) (node (node (lf 954862087250813060) (lf 950373879711924232) (lf 954862087250813060) (lf 954862087250813060)) (lf 42336097181701) (lf 7449960523) (lf 102265520652346)) (node (node (lf 303139) (lf 882780301003620360) (lf 303139) (lf 303139)) (lf 100344237589254090412032012) (lf 13872496543863466164312) (lf 10201464856))) (node (node (node (lf 84122371432583) (lf 7600869293167915466782) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686289) (lf 936838893184614436) (lf 11879686289) (lf 11879686289)) (lf 103367511432038938879508502) (lf 3408193)) (node (node (lf 10035389090457605734408) (lf 837768491032854580) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816351084699) (lf 1071946878650515492) (lf 102816351084699) (lf 102816351084699)) (lf 1925283) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 950363986388828202) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 5302198343) (lf 69826572574799) (lf 918844288233209928)) (node (node (lf 8412526040113556504708) (lf 87970326347788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 100949364644900102929465358) (lf 2048244) (lf 83570937298968)))) (node (node (node (node (lf 1204363) (lf 837768490630152220) (lf 1204363) (lf 1204363)) (node (lf 1908873) (lf 8559955861018387841038) (lf 1908873) (lf 1908873)) (lf 44535523123217) (lf 3408153)) (node (node (lf 13624500363) (lf 102266661453876) (lf 13624500363) (lf 13624500363)) (node (lf 3557187621) (lf 1098975076840013872) (lf 3557187621) (lf 3557187621)) (lf 1777865) (lf 3424597)) (node (node (lf 7674638256168252833928) (lf 927841584031465526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1423169371576303644) (lf 8781532981377116962864) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 1892455) (lf 102265520603164)) (node (node (lf 10671579283) (lf 7674485120582419595272) (lf 10671579283) (lf 10671579283)) (lf 99135754527527676485877768) (lf 7852679219) (lf 6862999522521609830416))) (node (node (node (lf 10000375941) (lf 113254932676636) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 801728704534691860) (lf 59926403964965) (lf 59926403964965)) (lf 14027399313) (lf 3227941)) (node (node (lf 1171471) (lf 109963645616186) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 1071971071261786192) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1663131) (lf 3211625)) (node (node (lf 99516071190675) (lf 927853678659469376) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819316894) (lf 8781587032269226901566) (lf 12819316894) (lf 12819316894)) (lf 1908841) (lf 12483584058)) (node (node (lf 105014032031887) (lf 765686710691774472) (lf 105014032031887) (lf 105014032031887)) (lf 13893214411) (lf 16443547829) (lf 83570937004056))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (node (lf 792728653582860428) (lf 7010564470111323176980) (lf 792728653582860428) (lf 792728653582860428)) (lf 134704470204565) (lf 3195187)) (node (node (lf 26939175854093) (lf 13691240524) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499289) (lf 8560145024297365651492) (lf 1499289) (lf 1499289)) (lf 876611) (lf 3375481)) (node (node (lf 3691192343) (lf 950352989795991572) (lf 3691192343) (lf 3691192343)) (lf 125907840344261) (lf 16846250155) (lf 107214866874426)) (node (node (lf 1351843) (lf 9002947931467330224136) (lf 1351843) (lf 1351843)) (lf 114912724082829) (lf 1693419988130267224) (lf 810731500105793560))) (node (node (node (lf 13490004103) (lf 6863008537417445982238) (lf 13490004103) (lf 13490004103)) (node (lf 63225610018867) (lf 855775199403425830) (lf 63225610018867) (lf 63225610018867)) (lf 1777815) (lf 3227973)) (node (node (lf 114908697059469) (lf 837768495193604148) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004372998078618) (lf 7010555475006696325162) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315726437) (lf 3506559)) (node (node (lf 1261056275853262856) (lf 116009886122026) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 15503794375) (lf 131407344877774) (lf 13087260784)) (node (node (lf 10847144912192639614982) (lf 7674584201973245181964) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 114912858300559) (lf 14093884494345342271550) (lf 837756396002066460))))) (node (node (node (node (node (lf 90119) (lf 12214255644) (lf 90119) (lf 90119)) (node (lf 15637815463) (lf 7231916387398939181068) (lf 15637815463) (lf 15637815463)) (lf 131405532684431) (lf 3285391)) (node (node (lf 13490135177) (lf 100067101294636) (lf 13490135177) (lf 13490135177)) (node (lf 102816485367955) (lf 792727003643379754) (lf 102816485367955) (lf 102816485367955)) (lf 2023575) (lf 3490121)) (node (node (lf 97316510998665) (lf 98963563216948) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362559533) (lf 936842188229836842) (lf 4362559533) (lf 4362559533)) (lf 7315693605) (lf 107212047908880)) (node (node (lf 88520954912905) (lf 1071972721602969648) (lf 88520954912905) (lf 88520954912905)) (lf 8486430125394151096454) (lf 62129856946225) (lf 86871082516496))) (node (node (node (lf 7158066364012550996100) (lf 98964502642716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 1044923084010487822) (lf 102815948431499) (lf 102815948431499)) (lf 101553901283135817486237712) (lf 3375389)) (node (node (lf 112709673787531) (lf 116560312827956) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852171301) (lf 1098976176351641650) (lf 7852171301) (lf 7852171301)) (lf 680011) (lf 3490135)) (node (node (lf 10403094675) (lf 900822184887844922) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211743) (lf 1044931877821808688) (lf 35738356211743) (lf 35738356211743)) (lf 7449927719) (lf 8456265756)) (node (node (lf 837756402512576650) (lf 936836692550746120) (lf 837756402512576650) (lf 837756402512576650)) (lf 128107132035269) (lf 16846315699) (lf 810727106220032016))) (node (node (node (lf 13221798021) (lf 109959216431132) (lf 13221798021) (lf 13221798021)) (node (lf 3288702989) (lf 1098966279941685268) (lf 3288702989) (lf 3288702989)) (lf 679955) (lf 3211559)) (node (node (lf 113809185431691) (lf 12483280954) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544503480342) (lf 6494019616045590200356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6241755165) (lf 3342701)) (node (node (lf 117110136316053) (lf 113258154016832) (lf 117110136316053) (lf 117110136316053)) (node (lf 581699) (lf 1044942872938086468) (lf 581699) (lf 581699)) (lf 13282196226605860028488) (lf 1597504)) (node (node (lf 855771900802154638) (lf 7674647250169005228040) (lf 855771900802154638) (lf 855771900802154638)) (lf 8634004080183119200394) (lf 8523817079) (lf 98966247473176))) (node (node (node (lf 13745036271623) (lf 113260301500446) (lf 13745036271623) (lf 13745036271623)) (node (lf 96768634421388) (lf 8560226080294565445652) (lf 96768634421388) (lf 96768634421388)) (lf 729159) (lf 3522871)) (node (node (lf 26939175837705) (lf 1032304) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228341803) (lf 882795694166409252) (lf 4228341803) (lf 4228341803)) (lf 1876163) (lf 3506553)) (node (node (lf 12282175639) (lf 950352990869733412) (lf 12282175639) (lf 12282175639)) (lf 117111747289221) (lf 13429734148749317144620) (lf 113254932701248)) (node (node (lf 10773348927599370608674) (lf 7674485122781442850828) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 114362968260748) (lf 13946306040905086091322) (lf 837753097870065688)))) (node (node (node (node (lf 1138821) (lf 13690830876) (lf 1138821) (lf 1138821)) (node (lf 15637815461) (lf 8781442889593360089100) (lf 15637815461) (lf 15637815461)) (lf 1071971074416623758) (lf 3178761)) (node (node (lf 10403029131) (lf 112161729380396) (lf 10403029131) (lf 10403029131)) (node (lf 133603213598867) (lf 1044928582776586282) (lf 133603213598867) (lf 133603213598867)) (lf 5973385241) (lf 3359055)) (node (node (lf 97317584773257) (lf 900818889037381684) (lf 97317584773257) (lf 97317584773257)) (node (lf 3959791645) (lf 7674701315354766327856) (lf 3959791645) (lf 3959791645)) (lf 16443580645) (lf 878304192119652376)) (node (node (lf 10805780617) (lf 5239505895649074839560) (lf 10805780617) (lf 10805780617)) (lf 57729259986953) (lf 62129722695761) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 100063074762780) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 7674638246268285353998) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14027448525) (lf 3359007)) (node (node (lf 112711552868493) (lf 102266795671606) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443154611) (lf 1071961175657136190) (lf 16443154611) (lf 16443154611)) (lf 614427) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 102263037624378) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 1098975073887158320) (lf 69823216705591) (lf 69823216705591)) (lf 15638257863) (lf 10603749406)) (node (node (lf 1302559) (lf 6493992579054663139336) (lf 1302559) (lf 1302559)) (lf 7969930299079227113608) (lf 66528306045013) (lf 900799095143661584))) (node (node (node (lf 2617319431) (lf 113257214492700) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 7674584206371291693076) (lf 7315234853) (lf 7315234853)) (lf 1728659) (lf 3162411)) (node (node (lf 711647915559436422) (lf 14227767360) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819292327) (lf 7674638258362913259556) (lf 12819292327) (lf 12819292327)) (lf 1777873) (lf 3441009)) (node (node (lf 954862087250813074) (lf 116556689178708) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1613893) (lf 1071984262045859944) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 1597566)) (node (node (lf 10805829777) (lf 8781505937789120135176) (lf 10805829777) (lf 10805829777)) (lf 44535388872717) (lf 16577781943) (lf 109961363914776))) (node (node (node (lf 9740205143286557491204) (lf 6862999530218191224862) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369155863667154988) (lf 792723705108496420) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 974919) (lf 3277117)) (node (node (lf 10035244958226898321416) (lf 7600878312461798129716) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105015911276699) (lf 1044925280752042020) (lf 105015911276699) (lf 105015911276699)) (lf 1892547) (lf 3277179)) (node (node (lf 12282224791) (lf 950352991003951142) (lf 12282224791) (lf 12282224791)) (lf 8412670170696942895236) (lf 1957999) (lf 10939777088)) (node (node (lf 11611185285) (lf 855771899526365196) (lf 11611185285) (lf 11611185285)) (lf 61028197523471) (lf 16846315707) (lf 927825091357048856)))) (node (node (node (node (lf 1138823) (lf 983068) (lf 1138823) (lf 1138823)) (node (lf 1450121) (lf 936825695555420172) (lf 1450121) (lf 1450121)) (lf 62127843434573) (lf 3408145)) (node (node (lf 11476787339) (lf 11543707692) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 1044931881311469616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1777877) (lf 3293521)) (node (node (lf 7674566190327676371080) (lf 837769590544482358) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3557138461) (lf 7674728336952530599984) (lf 3557138461) (lf 3557138461)) (lf 16443547813) (lf 107212585287704)) (node (node (lf 2080612379) (lf 630578721870413832) (lf 2080612379) (lf 2080612379)) (lf 57729796874249) (lf 13577312605488510795824) (lf 116557896908816))) (node (node (node (lf 9463472261) (lf 102262634922012) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 738678309751390228) (lf 3288703019) (lf 3288703019)) (lf 14027432137) (lf 3522847)) (node (node (lf 918828891648401546) (lf 12214796342) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443154597) (lf 1071964474192019524) (lf 16443154597) (lf 16443154597)) (lf 2056403) (lf 3260771)) (node (node (lf 46731190542357) (lf 102263038017594) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015844192414) (lf 8781532989073698357310) (lf 105015844192414) (lf 105015844192414)) (lf 16577781927) (lf 94565516730412)) (node (node (lf 10551960982613777367054) (lf 7674593206973476683784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8560262142083443753096) (lf 16443662549) (lf 927825091356753944))) (node (node (node (lf 10134560903) (lf 8456699932) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292621) (lf 8560054943508725055508) (lf 97318390292621) (lf 97318390292621)) (lf 102762089264516544363790356) (lf 3211569)) (node (node (lf 927828394321764486) (lf 116561655005256) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9076653868811560468630) (lf 7010564478907416199204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 843877) (lf 3178869)) (node (node (lf 1237015) (lf 950352989259120652) (lf 1237015) (lf 1237015)) (lf 97926681079912863791333380) (lf 16846282987) (lf 900827140340645946)) (node (node (lf 319523) (lf 8560226073697495678984) (lf 319523) (lf 319523)) (lf 100344827939109294114947084) (lf 1693419988264583272) (lf 10201530392))) (node (node (node (lf 9731907719) (lf 810734801861902366) (lf 9731907719) (lf 9731907719)) (node (lf 11879678096) (lf 90170691780644) (lf 11879678096) (lf 11879678096)) (lf 1777875) (lf 3440961)) (node (node (lf 79724190736521) (lf 7379535397975390371892) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001260109995) (lf 8781505954281794551846) (lf 138001260109995) (lf 138001260109995)) (lf 1990851) (lf 3408255)) (node (node (lf 10330573011789929414664) (lf 950367284923760682) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 6912811079) (lf 13503584176538450182222) (lf 109964249923656)) (node (node (lf 1324087979878400006) (lf 1071944681640542220) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 100949364644900102929432590) (lf 14093884496544902529118) (lf 83571339952152)))) (node (node (node (node (lf 1335435) (lf 98960341893148) (lf 1335435) (lf 1335435)) (node (lf 1044931881714614408) (lf 792721504877281294) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 62127843434513) (lf 3424537)) (node (node (lf 1155085) (lf 12080119860) (lf 1155085) (lf 1155085)) (node (lf 3557187605) (lf 855781796473192498) (lf 3557187605) (lf 3557187605)) (lf 1777817) (lf 3473749)) (node (node (lf 1204243) (lf 954863182198341686) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8560226095687728234544) (lf 1564735) (lf 1564735)) (lf 7449944167) (lf 107214866432028)) (node (node (lf 10671579275) (lf 7674512142180183867400) (lf 10671579275) (lf 10671579275)) (lf 114912455614661) (lf 8255332403) (lf 810727102059282448))) (node (node (node (lf 11074117765) (lf 116553870213148) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 855771900063236116) (lf 3020251149) (lf 3020251149)) (lf 941365585509941392) (lf 3260709)) (node (node (lf 43432789811215) (lf 113262180548666) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 1098992669026058320) (lf 1499191) (lf 1499191)) (lf 2056347) (lf 3342697)) (node (node (lf 117108257235091) (lf 112157702848576) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819284126) (lf 1044939574403203134) (lf 12819284126) (lf 12819284126)) (lf 66528037642343) (lf 12482797626)) (node (node (lf 105014031999119) (lf 7231916385199915925512) (lf 105014031999119) (lf 105014031999119)) (lf 15772262603) (lf 16443416757) (lf 83571339657240))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (node (lf 96768634470564) (lf 7674647256766074994708) (lf 96768634470564) (lf 96768634470564)) (lf 1098997070630109380) (lf 3277107)) (node (node (lf 44531361898509) (lf 116562057658446) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482905) (lf 855774096402137124) (lf 1482905) (lf 1482905)) (lf 106994141370981130044981282) (lf 3408249)) (node (node (lf 3691241495) (lf 950357387842568212) (lf 3691241495) (lf 3691241495)) (lf 112713432342661) (lf 15772246187) (lf 102265521160250)) (node (node (lf 1400995) (lf 1044909887589253128) (lf 1400995) (lf 1400995)) (lf 112713566560397) (lf 2056315) (lf 7600869289869380583448))) (node (node (node (lf 84122371432581) (lf 819742002056183838) (lf 84122371432581) (lf 84122371432581)) (node (lf 63225878454323) (lf 882796797167697958) (lf 63225878454323) (lf 63225878454323)) (lf 1728711) (lf 3342661)) (node (node (lf 97316511015049) (lf 900818886352961588) (lf 97316511015049) (lf 97316511015049)) (node (lf 1126004372998013082) (lf 7674638261661448142890) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7852597349) (lf 3539327)) (node (node (lf 1261056275853246472) (lf 1098994318964588586) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 13490512007) (lf 16040935630) (lf 83572547584016)) (node (node (lf 12282290311) (lf 8560027917512914272268) (lf 12282290311) (lf 12282290311)) (lf 114912858267791) (lf 115457101795695841518534718) (lf 86865713807388))))) (node (node (node (node (node (lf 548871) (lf 12482723868) (lf 548871) (lf 548871)) (node (lf 1368201) (lf 7674638245168773726220) (lf 1368201) (lf 1368201)) (lf 1071971074416656582) (lf 3293443)) (node (node (lf 7379382255801213173892) (lf 102266124582956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133603213615283) (lf 801734202898137130) (lf 133603213615283) (lf 133603213615283)) (lf 1108004269683425430) (lf 3375437)) (node (node (lf 97317584773261) (lf 98964100087860) (lf 97317584773261) (lf 97317584773261)) (node (lf 4362559517) (lf 8781587021274110623786) (lf 4362559517) (lf 4362559517)) (lf 7852564549) (lf 900827137522073616)) (node (node (lf 10805780629) (lf 127557509677160) (lf 10805780629) (lf 10805780629)) (lf 1646665) (lf 62129856913489) (lf 6641539514444890226704))) (node (node (node (lf 1089541) (lf 100059853537308) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 1071944681774759950) (lf 129205167038635) (lf 129205167038635)) (lf 12396716465226540187664) (lf 3391773)) (node (node (lf 112711552835723) (lf 12080513076) (lf 112711552835723) (lf 112711552835723)) (node (lf 7852171285) (lf 936853186835775550) (lf 7852171285) (lf 7852171285)) (lf 1007699) (lf 3539287)) (node (node (lf 12013707411) (lf 918836583665762362) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 8781695110963702595632) (lf 69823350956087) (lf 69823350956087)) (lf 6912794663) (lf 13087260700)) (node (node (lf 1946329101) (lf 1044923083607834632) (lf 1946329101) (lf 1946329101)) (lf 114912455598217) (lf 9224480056519836713138) (lf 7527109330774125920272))) (node (node (node (lf 7231862348606289805445) (lf 109959619084316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315267629) (lf 6493992585651732906004) (lf 7315267629) (lf 7315267629)) (lf 1745107) (lf 3227943)) (node (node (lf 87420906365063) (lf 13422362688) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819292339) (lf 765702103854563364) (lf 12819292339) (lf 12819292339)) (lf 778319) (lf 3260783)) (node (node (lf 117110136283269) (lf 116555749425216) (lf 117110136283269) (lf 117110136283269)) (node (lf 1614019) (lf 1044949470007853136) (lf 1614019) (lf 1614019)) (lf 15638257865) (lf 13826023502)) (node (node (lf 855771350710796430) (lf 7674701293364533772296) (lf 855771350710796430) (lf 855771350710796430)) (lf 1679437) (lf 8121147447) (lf 100065759117336))) (node (node (node (lf 40133315338245) (lf 116558836432926) (lf 40133315338245) (lf 40133315338245)) (node (lf 1450033) (lf 8781587009179482718228) (lf 1450033) (lf 1450033)) (lf 974937) (lf 3178813)) (node (node (lf 44531361882121) (lf 1032312) (lf 44531361882121) (lf 44531361882121)) (node (lf 3959840811) (lf 8560226089090658467876) (lf 3959840811) (lf 3959840811)) (lf 1876131) (lf 3539321)) (node (node (lf 10671546515) (lf 950356289404665892) (lf 10671546515) (lf 10671546515)) (lf 8412670172896167502018) (lf 110016382146554406048989228) (lf 13087146048)) (node (node (lf 10773348923200854310916) (lf 7674512144379207122956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 112713499443340) (lf 2056435) (lf 837753102030815256)))) (node (node (node (node (lf 1204357) (lf 13825064988) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 7674701295563557027852) (lf 1351817) (lf 1351817)) (lf 1071970524325265550) (lf 3293449)) (node (node (lf 11476770955) (lf 113261241024556) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 93469226663978) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8120901705) (lf 3440975)) (node (node (lf 114909770817673) (lf 900818889976905780) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362510381) (lf 855780693471903792) (lf 4362510381) (lf 4362510381)) (lf 15638241477) (lf 89620398735384)) (node (node (lf 14563942553) (lf 720652915320127496) (lf 14563942553) (lf 14563942553)) (lf 57729796874309) (lf 62129722695729) (lf 100065222246416))) (node (node (node (lf 2483134469) (lf 100063611633692) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 8781505941087655018510) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14027448521) (lf 3440927)) (node (node (lf 112711552835717) (lf 12214337590) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 936856485370658884) (lf 134702322573477) (lf 134702322573477)) (lf 1007643) (lf 3514795)) (node (node (lf 1220629) (lf 900822188511789114) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 8781587025672157134898) (lf 69823216705567) (lf 69823216705567)) (lf 16577847527) (lf 13087522846)) (node (node (lf 10551960965571011592206) (lf 7231862342004387381256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8560226109437932765320) (lf 66528305913909) (lf 10200776728))) (node (node (node (lf 2617368583) (lf 113258154016796) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 8560027921910960783380) (lf 59926403915789) (lf 59926403915789)) (lf 1744981) (lf 3195179)) (node (node (lf 7600770206283894702214) (lf 917568) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292311) (lf 8560081973902582349860) (lf 12819292311) (lf 12819292311)) (lf 1777825) (lf 3457393)) (node (node (lf 7822230218758660702340) (lf 116009886015530) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 46734412161093) (lf 7315742763) (lf 878304193998700596)) (node (node (lf 10805780625) (lf 9002866866674037407752) (lf 10805780625) (lf 10805780625)) (lf 59928551661581) (lf 135805928259766) (lf 113259898847256))) (node (node (node (lf 9740205143287027277830) (lf 810734798640676894) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1369155862660481040) (lf 801730904363253796) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 581655) (lf 3350935)) (node (node (lf 10035389073414974177288) (lf 819754095744565300) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015911211163) (lf 8781695104366632828964) (lf 105015911211163) (lf 105015911211163)) (lf 1990891) (lf 3416479)) (node (node (lf 12282159239) (lf 950356289807319082) (lf 12282159239) (lf 12282159239)) (lf 8412670172895966150788) (lf 62129856929871) (lf 8456265792)) (node (node (lf 15369347237) (lf 936836692819181580) (lf 15369347237) (lf 15369347237)) (lf 100949364644900102929465414) (lf 16846250171) (lf 954846689523925016)))) (node (node (node (node (lf 1204359) (lf 1032220) (lf 1204359) (lf 1204359)) (node (lf 1908913) (lf 1044912086612508684) (lf 1908913) (lf 1908913)) (lf 44535523155985) (lf 3457297)) (node (node (lf 13624270987) (lf 11543756844) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 96767761547312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14564368585) (lf 3375445)) (node (node (lf 7674638247921714299016) (lf 837769594705231926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1423172670513905708) (lf 8560172052492199690288) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 15369543845) (lf 1335324)) (node (node (lf 3959660571) (lf 720654014831771656) (lf 3959660571) (lf 3959660571)) (lf 99135754527527676485877828) (lf 13577312605488242360368) (lf 9664708624))) (node (node (node (lf 10000343173) (lf 102263037575196) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 747685509006147604) (lf 59926672416811) (lf 59926672416811)) (lf 114912724066449) (lf 3178789)) (node (node (lf 918828891447050372) (lf 12214845494) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443154581) (lf 1044949473497514064) (lf 16443154581) (lf 16443154581)) (lf 1728667) (lf 3309923)) (node (node (lf 46732801155093) (lf 927851479636181056) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819316918) (lf 8560226103384309628990) (lf 12819316918) (lf 12819316918)) (lf 15503777959) (lf 13087703092)) (node (node (lf 105014166282395) (lf 6494019600652427411464) (lf 105014166282395) (lf 105014166282395)) (lf 1663051) (lf 16443662517) (lf 954846689523630104))) (node (node (node (lf 13355786375) (lf 94568603549726) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 7674638249566820237332) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400632852) (lf 3244337)) (node (node (lf 1187857) (lf 13422805064) (lf 1187857) (lf 1187857)) (node (lf 1499317) (lf 7674647265562168016932) (lf 1499317) (lf 1499317)) (lf 876647) (lf 3342709)) (node (node (lf 2080579607) (lf 950352989393338382) (lf 2080579607) (lf 2080579607)) (lf 97926681115943859833552900) (lf 16040943819) (lf 918841538850160698)) (node (node (lf 352291) (lf 936823496532164616) (lf 352291) (lf 352291)) (lf 100344827939107644646129676) (lf 1693419988264583256) (lf 10201579544))) (node (node (node (lf 10268778631) (lf 810734802398773278) (lf 10268778631) (lf 10268778631)) (node (lf 1466419) (lf 1071946882005975076) (lf 1466419) (lf 1466419)) (lf 1777863) (lf 3522881)) (node (node (lf 88520417992845) (lf 7600896326860307644468) (lf 88520417992845) (lf 88520417992845)) (node (lf 855786745484361882) (lf 9002866883166711824422) (lf 855786745484361882) (lf 855786745484361882)) (lf 8929278100447367282850) (lf 3441023)) (node (node (lf 1261056275853262868) (lf 950373881993625642) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 4899528711) (lf 131407344877774) (lf 109964250038344)) (node (node (lf 1324114369164140578) (lf 6272631652368769122316) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 100949364644899552838074382) (lf 14093884496544902398014) (lf 7600977376260437671960)))) (node (node (node (node (lf 1597579) (lf 918833285130780700) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 801728704132038670) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 62127843418185) (lf 3473689)) (node (node (lf 42333143965709) (lf 109963242962996) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171315) (lf 936846589766008882) (lf 7852171315) (lf 7852171315)) (lf 14564270233) (lf 3539285)) (node (node (lf 3422724115) (lf 100063074844726) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244535) (lf 936845486764720176) (lf 35738356244535) (lf 35738356244535)) (lf 7986815079) (lf 13087146012)) (node (node (lf 12550660251) (lf 8559955857719852957704) (lf 12550660251) (lf 12550660251)) (lf 128106595147973) (lf 16577896691) (lf 7379508356586416799760))) (node (node (node (lf 13221601413) (lf 7516717084) (lf 13221601413) (lf 13221601413)) (node (lf 7315234859) (lf 936836693356052500) (lf 7315234859) (lf 7315234859)) (lf 1728595) (lf 3309861)) (node (node (lf 43432789794827) (lf 116560715481146) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638307680295) (lf 127554087125096) (lf 34638307680295) (lf 34638307680295)) (lf 137453047988378) (lf 3178861)) (node (node (lf 117110136283283) (lf 112158642372672) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592305) (lf 8781695118660283990078) (lf 4362592305) (lf 4362592305)) (lf 66528037642313) (lf 13087752250)) (node (node (lf 720663361889681550) (lf 7674638242969750470664) (lf 720663361889681550) (lf 720663361889681550)) (lf 13758980235) (lf 134705544077493) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 10603724830) (lf 13356032135) (lf 13356032135)) (node (lf 792728653582860428) (lf 801722104780570644) (lf 792728653582860428) (lf 792728653582860428)) (lf 972894631594852500) (lf 3359031)) (node (node (lf 26939175854089) (lf 14227996756) (lf 26939175854089) (lf 26939175854089)) (node (lf 12215287960) (lf 8781505953182282924068) (lf 12215287960) (lf 12215287960)) (lf 1892581) (lf 3424633)) (node (node (lf 10268893331) (lf 116009886548010) (lf 10268893331) (lf 10268893331)) (lf 125908377215173) (lf 1126030764498567338) (lf 107214866989114)) (node (node (lf 1466531) (lf 8781695088973470040072) (lf 1466531) (lf 1466531)) (lf 114912724033677) (lf 8523833459) (lf 810731503327019032))) (node (node (node (lf 10268778629) (lf 837756396404949022) (lf 10268778629) (lf 10268778629)) (node (lf 92487031319405306755432466) (lf 936839992696242214) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1728663) (lf 3408201)) (node (node (lf 114908697059465) (lf 918833285130879028) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126002723126591642) (lf 792727000153718826) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047258181) (lf 107212047613968)) (node (node (lf 88520954929301) (lf 950373882396278832) (lf 88520954929301) (lf 88520954929301)) (lf 15503843527) (lf 16040902862) (lf 9663905808)) (node (node (lf 15503646887) (lf 738667311950757900) (lf 15503646887) (lf 15503646887)) (lf 131405666967695) (lf 3187075) (lf 11543085084))))))
set_option maxRecDepth 524288 in
private def p17847 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275c2c7811d114d09be4c9811d041626fc4cd811701b61e320dec201136a075408e82b50566276c4ce859b023e09fa003c21113aa08044da852303aa196c3008645000e271c15f81f6800f08044da821113aa148c32d86010c8a075400382bd03ed001e10089b504222754291865b0c02191432c85ff0ca609dc0ea8801023a082c4df81db12a607e4024804f1336025400389db056a226c39b888305de07b401289d70b1e2eec137812d01ae06f40664007840226d432d86010c8a075410889d50a4607e4027899b012a001c32e86050d6a19642ff86bf0cce194c400811d041626fc0ed84fd0b3613742a5822d04ae275c4c9858f063615ac04f826e89b7156c25f44d98db21b0a1b7c6e90cb109f6305862284f312e41f2426d8a9a14742b284dd0d7e1ba43584249868e0dba02fc05f090d08863758654823b09b4110811d05c20a640ed82490a2a07cc00780411756267414e89c4849309b4110811d03b6276c13c89c509b20a9c4dc8249133909e610889d509fa08044da852304da088408e829903b609f413c82a1133a01040f9851713ae27441a182491372153c0fb840589ba191437586b284930a645aa80410442047417081db045e023c124873284db088408e81db04da26e420289c509b30b8414c82e5138e0b1c148828f0b42049c4ed82a71339101613689b904420b9c08e426d83da08cc110811d041626fc12b89d7132609b44e2829d053e09e44ce89db0402084433489b513aa148c0fb84fb0b1e192c2b583198c121b12136c221023a0c0c1708299041626fc0ed8319024e267415389db0b4208041088291136a275415e826c8633088408e830305c20a6410589bf03b60a3c15e8201042226d44ea826d8a46163c301826c85031ba4321422183aa08044da411d8632271414c820b137e080410889b513aa148c400864703da088412b89d7053a0a7c27d858f133a276c140811d000e0d0c26d81f913a2190c2aa85ff078e1afc2b3428189b209ec0fb814f8c8617fc35f8564823b082c4df821113aa275c2c784fb132608044da852312a62efc0fb86430c8a17fc30086531776196c359826d04de0b6c14084dd067e036c08e854d138e266c0a789d9059e0b4420242218c8e200410889d5040226d42918319138a26e45b48ba504f6193c300864503f2001c4eb84fb0441191e18c89c50c8e010414e899c8c8f0c644e2829903b607cc28a829f13b5180e32b81f70c06191a399c1db03e6145c4e889d7041626fc4c983e9079e1ccc3c542218442153c32886b989ba182435c4801841626fc12389d68493082c4df808f132609244eb4669878e0f3c2aa89d0880b116422d8487075e0d2402e84050a620e1218cc29903b60c644ce8041100207cc2718b53024e0a6433442218a9e0882400c319133a0a644008b69177f0af45ddc9a5030e0b7a5d2c233177d2da65e089b890030c644ce812700820a640ed88010cd20a3a400c9d70466049c020820b137e076c1758225138e0cfc40084f5004a01241008211136a2754291858f03f209b432186e90ca5200609380410532076c5a9866985b6052218cc299041626fc5b489b9100208cc12b89d71326069c15389db042227542c78ba505d6271c19f826d0caa18043348318974b168410589bf03b60a4416389c7067e20ca5d1c01b044a0a52400cba50532076c0f9800d001e200414a84ef045d20060ed829903e62e8c01e8993041626fc17589c7034e0cfc4004ba3807a264c1058245137d2da65dd82bd16d20a645d181db0a2a16840f9800f05252da610589bf046608444ea89d70a9e13ec2c782210c9a17fc35f8b68978308cc1008211136a275429181f70c8a18043278bbf84422ef62a789d69777082c4df8201042226d44ea852303ee1914300864f13ae153c11b822097731914375864e976f181432e4bb5868e011428b836a97670d1c022851706d92ec6374864c975f1914375865a975b1b6433d4bab8b420a525d4c6c30c771b6431d4ba78a0a00c40f44ba58a2a2e8e15389da8e67025439981f309c208b25d0c55904591e2e4c982671336045c06d878a973f12542694b9d83ae013c0fc46138c262e6e379862c9733143c2a440d588e618bc37086a281a7034c00a80d4972f168415785c0972b0ab416382de97270a941538a4e9723013429181f8971f026c25f4b8d8b8a17645c5c3410dbe1b8433a4b898da21a0a5c3c49b0876134a43bc87110ee14fc43a4b858032002c289836c970709ac3e94b81888e125424343a9885a0eec204439f87520e7c2434b7f8ab215ea5bec55b045917be2f785ed09ed155e5b381c7076b067401243af876a11dc1d74555868e116c289836e8a8b155c2aa84be8a871bbc34c44d58a8a13542a14b7b898611540d5869b8d3618a6370862896ef126c217837916ee2dec1d983c10a5215e25bdc42f16f30de42064b7786f210bc2044b758bd617ca2bfc559046115f62bf84e90af92dce31686f30c312dc626581990bc606cc5b7c5f716db18cc35786fa96d7121c2e684f685f3157425f42f785f212f417b4b698a9e15925b3c1670336071a5b2c50d0a912d8e265819516b52d860cf81c096bf09e41604b5d8926175a5adc32516b10206040819096b305740d84b57811a024425f4b5589e6138402081f296a7049c1494b5183a6079a5a7c03b0165) (ReplayFast.packedGroup 6 0xe2c22a4bf38a260daa03ec07d08a52f561dd840684e3178c1958b6e81732d4405c82708dd3059c09646ab898a04d45aa834f0dd1002600486aa974f143c1b54ba38b020fba5bdc9c70d5a124c5ea8b5496e31b140ba46ef8dde174a379c0450a2e07ca377c46d072d1bb61dc83ee8dd7010c1b546e98d8a1152370c57307dd1b7e28783668da300dc01c845e8d93015c24346c182d2009235ec4c717e51ade2208b7a8d6b0cbc5b840338a1600ca2ffc4fb0bfd02260ea80888d5f00745d1427f83a62e9a0d9c4cb036507d60ea81f48447076413f41f983aa07e20fbc1d503ed075e0eb8222843f075c10f435586860d521abc34306ad07960e981e483d3074c0f443f1898e0fc222bc44108ad114e22084528bef13242fb41af899606ba0dac4cb036917e626485f88beb13242fa45fd899217f21fbc4c707ed0fd626383f487df131c1f743f3898e0fca352c6af0d491a1635786848d531bac35446b38dd61b02345c6d10d15185e36886168d471b8435146ad8dc21b7a344c6ef0d111a9e37986a68cdf19bc35e467d8cde19f234ac6ad0d29183e356860e8bcb1b242f246b18dd21ac22f2c6ed0bc9137635a84dc8d631ac426e46ab8d6e1372354c6b309b912c635584b08d4f1aa425844738d4e11ca351c6a308e51a96352847297ff17145dfc5e303322efa5fec52303f707540fd4bfb82ba06c626581b097f30ab42d0812905920a4a367c4970d9d17ee26485fa9757171c5ae4b5b89962d6a4cec1df133914de0ee8536972f14545cb4b7f83be2eaa299c53316fd2df60ee8b7c8aff07742bf41f383b607ca1b3c34706cd0db61a3836c8b4f112c2d3412d889a04b2114c1dd0451118e223846288bf111c22f43c586960f121b4c34706d12d3e0468b4e86d70d1c1b5438586920e12118c1dd046108ae0ee822a845f0774117422d83ba08b214ac1df05290a5e0ef82968527077c149428f83be0a3a148c1df05212d4e0ef8b528cf7126c33d4bc986662f225fbc15f03212fd61bd848697e706bc25683f097e30de421883b297df0eec1f24bed977a175a1afc4470b720d7a5ecc13717b119ee21a84d289b3136433d467f8cfe0e5a341c6d108da1a0c1cd4beb82f618e42ec4be9877610b41f04be783961b620f3c1cb03cd2f962658157036119a6334834097c704bc4e246818bd2179c27b44bd897a17ca33cc6e10d0118ae33c862a8de3176436d86f309921bc42fb4be18bc6132419685c90bed2f7e2e385d8828b12640a24bdd8156009222ac44108a92f6e09984c317b316bc36b4bd7826a1b5a336c4cb0cd918b626583410ce219d437986e10c5a1b7c0d88bd588e217625e9c37307352f162628bc48c0f073c5c3400980121ab430341458b7a05125d0c1dd17412f460ab817696b3132c1988b58979f2e2430f468d8de61a32141c5eb050505f601a80b082e705f423481729373110424581390b5e130c22b46cf888e26e2333c4470ccd117636886ce86bf0d7c22e4bcd8ce20d025aac48d16a905162238144977f0cbc5b7c4c916dd18a62498bbe8c3b131404f861d0c5206aa5e5c07d0bad04fe0a3813f00492f260b6819f038d2f1e29f839a978b027c0d54bc3877612fa5e0c5d7054e05da5dfc1770c72175a4ebc9d70ba52dbe5b781b08cdb06c4336834080fb150c36e407380fa01cc012426f84de0b0232fc6f30cbd09be137865e977b200436d4bbb86e61a8637986a108e52e96257873296e716a42eb46778cf219da5b4c6f90d231b443484b5f80d205ea5aac13502ed11862e38b5e828b051423049db891e14fc2ec49d996ae00924ebc46d073518d633c863493a310e426946618dc219824e3c6e10c3919a633486f0938b111c23049b986b211724dac44708b92676093828e9337189c30d499396e605da141c28305f5254e0ce80c3037d1b5e24684410dad199633c866490031bcc378478b81b206aa39bc4c90b920c9c2fb4735833e2d8417d816702da0a4a399c4c90b920cc42fb46d9866605b45b0469986f20eca33fc6990dde19fa36bc45702ee1b1634c86ef0c3518ce35786328c4f1bbc313466d8c5a19a6379867083cf05845b040338066079a333c35908bd1976249817a8a6f023c5d045358a6e14d4243465b8ab215e232cc4ef09e604ac14a4657807602da31cc6e50c431abc3104221811e02c205cc2210c7102d605a800d0171194e0ef86528cab1b243364653824e0ac45d540898112088a327c1b9066919362828b508c8f12fc5ab83dd016d19160ef82ad0b420a4a321c2810c6d188e1bd83b28c17049c304c03b029118162a785688bff16042ff426d8b0209b2301c37d004918060e98509054a07922ffc54d0ac915ae24b848683c7074c0f1455580861552003c201000d0aa630486d684ef068c0d08024800f200400389b9136a082c10889d50a460aa413b85ff0d7e26fc4eb858f09f61592154c007177a26e213bc1d70c8619340fc8005044509be37986da837b17ac17f411d83420bea003c1db000e0b8408e8559046209dc12b811d0ab206f404a826e84ef04742ac81bd000e0b8440081db045e00340478732823b08044da81d504222754400820b137e27642c4811d03d60ad415489db138a13f42cd89d70e6a09b20dec00703d60b840ed822a800f001c4e282a90239001e00381bd023b082c4df821113aa)) (q (ReplayFast.packedGroup 6 0x58c03044dd921a15cc48543d186fa0182038c32110f901be5db84dc800301bc000807086a3107c2b0835107a1119e2ea84670bb5325e2b985fb16d2325a03ec4c1091614fc1a7807d0bb533ee0b1807903212f2e24784c1069e16bc5e54cf98b8a178c2b98c1099ef126c21784d29907124c09b8c8299eb11dc2694cf3899220043508cf1894e3032677c43309a611dc23d8409097606fa676c4c1190121f618f832310f919fe244867e99b7124c5ef4caf8a26336a141c08f195d074e19982828067074c0194c87892a117a15cc2b9190d0d7e24b835e99d7178c1918c0c99d315cc1f785f88ad7111c2b54ce7833e3372672c19f037d2c165828235163d338e24a89b48e9b0d2c278834909da10cc3a64bfb868e0d2424d843b17f52d1e5a38b1d0b0a2d223a6c579080d103e2bc840e8e931d242b9874c99c311c40d84cdf83c2093456e42ef85de12fa66ec5eb097d0f0e06283c308111a2e1b984c509220d3c09a84550cfe1a5c346868a99b7116c1b641998656066266cc36d07c1335e0ef81dd05fd2e460ea8b908453023c1144cd5867a0bea154c2a90c8107d632181f499a7153c0eb4beb82ae2faa668c573101d159e2a68566999f0ca419888ae84e31724138487b86520c9c191887a999b22e442f832f11a5332e0268cbe83f701340fd4cc981ae034a663c2d70679331606b80b299870b5c42d4cc185ae22da027c04f03f132fe29281f8997b013c29181f88aff02542bf4cbb8a8219bc32549df9382277c2c289dc997300ac5a8402f805e2d424e8c49d039e274265bc5a10525328e01a80f5194532d61b183e081270494049802484db13ec1364cb38ae61b842e486f8845708ac118808f04c932c65618a990b1e2b02657c257007a02da656c3870a9132ae28a82b50b8132a600780b295bb2b7411e824b158d2b76501823913fd2b265648241048e2b72564cac9049a2c3a612cb57184900ee01d81508a5714ac2e74ca78756086c1d64ca5807e328e04580b29933023c05946a98d5215025f1c041008a117a161c6ad138e2f8a0ecc1d503b20b0a61fc49302ed302e2498c0a97c7124c5f18baa87df12ac1f74be397c605da4c9c9b5132627125b9c9c5136a049c4c9c043029106662e38493187e066431789930d5a04bc5b94c6f866231bc5ac4667892e199a1dac4e90a91070e01d803f08bd05ae64c81c5038605ac1da4ca18116034264fc66f0c81327625c83e099370e04064840897f7020c1d64a6f8a022d4432181f8947713bc2e0446188c20a745fd446194760a8c537432d97c211841964c998336059c0e046e983361ba264bc3b907e526e624589b8992b1bf42fd4c058ae617ea5d1c16b18091b8620f83b906e61b82345c41f07722e8c3454bbb82ba2eea52dc29b14b5324e2e385c51061317662e85d8992310cc51f4c8f893610ec1d94c8d8876020c24d83b297af130c0ad8bd697972f2c2294bfb853628d2514c0df1451264e0ae899317f5322e64582410472092c5004c8b991627e411e8ac4991708d412289f6991313ac2e04c87808207ce28a81f297db055c4c98be48a5b14b42958486954b2a9414f8bec98fb056c0bb4aa598fa2a92642c48b190716bc2608c3699030d3c22a4c7f89261ab44e385d908e205da63ec29b14f12fb61528a6e8ccb089c27b44618cca1bf2196c32d08c12ef65d58bbd17c12dc624585c717da2f823c5c9e1132e039450e41538632159a0a6c153001e053234fc00d010d18ae0ab8195091a04d42618b7108ae1a5c34f8b9b0c561e2c0d74c7b89121a2a63cc03d016131de04a802498eb023c1164c738582197c30c4c71869612fa637cb6d0bf5302e034853f181531b62ae809b045931ae33186610c662e9637b8ba48507067c1414c69807a07ca633c5c50bad30d60cc8c3498cb14fc24785c518c70ee41b9857307de317c3474b59832a2d62630c385090d09c60ae8270983f1a3c37b8c1e98bf1ab42ec4c5d8d4a1b9262dc6a30ded310662081ae98b30a8c4fd4c578c6a1b9a62ac379080d314e03b816303211bbe25583d4890b1ab433c86ee88f311e4242819098a300fc1b44c4f89760f92626c03f1897144c1b64c4986e61bb2623cc330be531161fa80df0b2d0a2e14585a69887145c1244c4188de0fc261fc32b03322fea61ec34d0b5226d261dc15b16a930e625c85f287a70d341e946f98d221be42fd46b5817a1ad261bcbcb08ad30d61978be498230fbc5b485f48d7b271c35e4b7196e2115a1ccc4910b52118c1a68c11073130ce25c83e683ff07fc2e6853896e72dcc4e24271833209c2618c053010d30be00b8148985b1a0425f40ef817603ba615c34d07c130a61f0803f06d9309e26286270d1206ac25683d2984b00ec0584c238d8a05ca4dcc9b90b5e2f2a610c3bd07c1307e1f78c1d895617d22fbc4af0bed306e5cd8801174b2e945ac4c198b5e04dc31446bb8a9a13ec2a085670d671acc35d4c178b8a17d217ac2f5097d302e605863917bd305600d8148982702545d046bd8c5e1a3c35e4c1188de05ea607c5e3181b17142fb4be38b522f8a605c15b02f51aa635486ba981300e41b449d78a7e275a360c16f0d81301e1ac83e88d3b055c0ca81ae8d170d3c22a83d10d161a7233fc4c1069e19fc22a4bc786e62f1a602c1670049300e0e28c01837e067c19b438b8d46) (ReplayFast.packedGroup 6 0x12862e2846288e72e1c09d88c688d704ec3e540a1898a065430c861b1736189c0d781ab017602740504463883e1b842b983b906e61a3c60884a70d4510164e28463092e2ed21bbc94b17fe24aa1bac13b101109ee41f813b827609ec1ba8377080a0c4462b846b11e2274424e88eb09a6107c632843311d911ae16d8374880b0ddc1ba827b032a04ec24784cb06220b6c24e84d311de248c489843302ba0c945b1891116de18d41b984a708e50e36020815086ef0b741bac27b02760c441ba87c506220e34455437584f604ec247819506ea0ddc29f862d04ce10143eb85c50de2276c36d86dd0dc62e6c40085710d122e240d885fb017611bc2b9858b0b0a0e6c0318119022610e4219809d0dde1fda202c195091e0e345f6812f026a3544471437786ea0ddc3dc8195091e0e345f6813312250dde1ba87d3032a123c1c68bed025e04d46a8894c86eb0dd41888d3886eb0ca41928cc083cb14140f2427b8276123c352865d1032274424e82db09a635542088433103e05742e389db0db6197c160827b06ea212c424837319e50dd60ae85c713b61b6c32f82c503b21b8c5c486dd0d12200429f848f080a1bc467985fb094612ac2f0834506a30ddc1ba8351197d101629f848f09961c9446a884f0952129c25084a508d62f4c1a8856f0a4a1014665481982761a9432e89d1093a0b6c2698d550866208c40c481f906220a4632882a9033209440c881f19662082411c2dd0d49197624784cb10a612742e2832905b6134c416843302ba21341b98cf30cba1b6c1608d0905ba0a7c4114c3d808632ba606c1fd00c11a963d7813b102e0e360ab848f099617141948d0509ba1b6c30c84a9095e0e342ec46638b8a341461e46618c72276a23bc477081119762e286630cc21a9437b8cf0871b1974606838d18b5315e2e38b6318ae276a64ac45f17e62712474c3071189235624784cb106234cc42746f18b8a1bc2317c311114d13760ab848f09961714682832916de1b6c30c8be5094e176432e8d0f0c5d04ee46a849d170e134c21982db1aae356409d85c5065223a45b183110c6a137464a48e9862223a26acc2dd11a9355e5c3880a82770c44487412d827604b26aac325065220c26a9c3111131235e183830310050c86194832091ab2e1c3e68b8711aa354c5e0889e91ab124c5c388d7101606545f6812f026a354446a48d78652235a6a9c90f0622211a6a8c5bd1a4d34de2d48d269a0306540998bec979f16d414547b98f720c443ef4571973634040d981950f7911160fe83d08887077c0ee82f684df2d6c317826f1a6d03062de85f2817f16f45ba400998920fc4221844506a20e5c2b8856f017e0304004438b90fa00920bcc179179e2f4a0bac2a117ca186434b862f071605d26a7c6ad19b50d4e0f5827304c900261a9800898bb124c2e38c5c87a70ee41e940a182260284139888887c70d941f14c81883e3202029c053004932fe2028cbe825b06840964c5187be3142336c32502ba19b26a6c439173d1ac635886d481e303c40d94d3782ae34da6a5c11f0c5d35260e180b2808f0d8436881c317c6011a624c4131891351e05683e89a8b0d641d74cf5885a33d45ea4d43885a134a6a0c49d09a534fe1b18ce29a7b1ab42334d338b8e05746994d0d887234325c1cb830ef9176e29f848f0d5a176c23689da9a77200c09a87c49a730ca44554d378b8e0c9408f4d3598ca2502699c37318b92fd62e68bf49a6316ec2db84f69a5f34a43f74b8b9716175a696c55d078934ae33c83969a530d3c36f42c98592121a693c4951389349624d8379085e0eb2301c3490c05343e1c686a29903130429f8c810cfe150c23686dd13b530f636d89da8bb71ab433c85db187a0e5a309c675068117de24985c5065217da078c61301e11b7e55786df156d1a0e5f586830c3d326e2198c9a98e7250c29f8936987f23cc5ff8908975f19d408fc6ad138e198466d8bab187e197416082c50b36047c1118baf172109be19285c702ae09bc153829f18e630fa137c5c702ae2eac1378d0e9a47020c08b4d038b7217ca150cb9b1002340a0bbc5c7092619c433a865f0d5a271c1608bab054205da5bcc43116f111ae1dc868d0d4e11ac3764d2189da13d42e78bf689cb139427685489a3f14b42a4440f89da0d24278834b081d30de2458c3684df0a741374c43808a310a68ecc6b06620b022fbc5d70db62e6c40085f717c9346e04580cc9a33049c14a4d17813608c22b5c37d0ad534560ed81dd04b52e9e1d28ba69a27049c15582929a230fec25f4d0f82ae18a2686c4330789248e2e389229a17089417e406f85820b14111852700dd2e963178ba49103171444041f183e20992491c5c512450f0e1bc83c29a13171c2eb4a3b89c228ea641c5a90be52efe36881909103055c5df487b8a7e317a190c3250642245a038c87b00e222025eccc8308e22f6234cc49b085e1a625e0c1570b8a2f04682cb9b10023412377c4a30ddd2f662608bd89a0f17341bf8b809783124c36d8619178134161948d03981a12bc5f24669864619a46754d01973620040d984af181933fe24985d897d7124c5f54cf987720dcc67c4cfd95a208e457f498b8b8e171449049879306261c2c4898a97ef0d242248486976f028c054802490fb126409e8bf6825b0a140af812c8bab2b2c1268b188ac3))) (q (q (ReplayFast.packedGroup 6 0x1ffc44488970622220c44a813b02aa215c44481cd0f121ffc2e2830704de22140ad8327023e19d437c834084df055442b88890ffe0c1c0e9888682ab1ffc44a8195112e22240ab8bff178209bc44182d7110904ee449889502761f0c2318896827722540aa813b0f1105564e8815482770b6c44288931112225c193813b07f6222a09dc26b02762244245853f171906760ce81be911f009413b8d0a8c87063c0c18486849f00ac0fd864316a100be282824f005d22360b081cb19c921ee01b81508da31b4464a4853814e02bc01244258a1e0db21aac3cb07220d521f5c58307d6109213fc24d04fd0b9e17182e715112136600833c9097212c15182a505362982425c84b053a0a9c56c484b94920a7c528484995ba094411f89f68acf16142b346518b3e168c15d41d78c9619440fc800503ad20c659d84d1155920b62488b5e80f3127c301802500f20eb207fc0ff1057066c0df4829984612220d7c68d173606540d748238b923472410c415192d181611d8604851f0b1c14742b185622d4a40fc01700360342250c41509412066147899d025206423fbc25d0be62dd42f48230843f07345c341f7843e2ee40fb47f1889a111c0a8476f8932050c5df476b8b420a42392c4fb0a460e542c685408cc70254118413f827e349a251c76f0ed511a6234846f0735011e24b804688c722241fd888b0cc6215c23187fe87f722245c38cf707f5118e2e28307110e1b64442832708c604ec448446382b63064251811f111619d45c3834104d61e2209dcb9f111204ec445843b085e0fee3c4827504d6118a09dc889173e104424a84470b8a123c29f87f10f86176c37b8ceb110e17ac1fd885702760ca43c4826b17190fee0b0819f0e4a339425f85fb07f615cc44747f1973e104424a85c50cc6176c42b86f719d6221c36c8885064e17ec2b9888f0866302c3c4422f8ab608ba3f4c12f1a6d1ee6203840b070203323b7c241049a092c505476b8ed6091c12889f88ed72b4412289fe8ecb14d463042c58b920b123b1c12502911cd60e5816118020712377c0850d310fce1fa83f308da30720dac0cb0ddd06ce0da81b308de11c425684af07ee2da42fe41c582c2072c0e2473387260d52231c8970e66224a0aac893112e22345c3888b083e14fc3b187c302aa223c219873482ab123c20f85c5099233e41b98463110e12840aa8157063a2d8442b4763970e222c24e819909a610cc4474735911622345cf8d2911211cce447857d0ae62a62392c31d06462d8444346f984d6224a190c13517d901c619080708ddf0734677428b8b960a2a244c48919d91b8624f8cfa8abb157468b46df891e317a358c41d1889121624784848d57110c39a46a5877a157a316c15d0c591a2e5cd88010bf217ec2578ce08cc327940728a2c8cbb1ac42d846398bf611b4674462d8b922dba218c52f0b9d0f0e21883c28ae309ac460456f889231c2252c44b0b8111ce1f483e508b630e2235c06913ad10ae1dd842b18a906be1dc80bd1881028623781ae801302844e880a1027611cc2478009093a134c49f893d082210cc2e2893b06e615cc43d8c1e801311cc00480a1027611ac24e84d31316104421984a51796252469a8946894b028424e847309a61044219813b094a15bc63282dd120115be16e8908894b028409d82dd12090d46097867e865b16bc03e427b88fe058c4ec4009814204ec24c846b08e6002448c8b9f127e24f420884330662176c49d868f0dee0dcc674400988e6123c235813b014212945cf898b082210cc13d84c5065a1b6c36e86e30d5a197c4008689171200242b78c650ec6246c3b2815d06621ccc67982c50bf612ac2f085df06a115be5d2891e80131a344c5848f0ede1dac4a589450ade14fc1b983b900110cb64c5857113b6123c48f815d1a120cb42d48b75125515c64c589db129515be26589211776251213dc13b04f6210c632883a89530dfc24344a5828a23fc5c38b9f1212241447e84110866319448044a18ae61be4376446b85b602821bac17510110d3e480830b125105d644e830b1171028623580a106ea04ec21c8b9f02ea23341a7889c82eb028421c8b9f170e0dd40ca813b118e2334261813505ae12846678174894719845aa44a19296248429f8c3b0c72336a0bac5c50882124c0ab84cb02e9115e09a845686ef16a45ba434f82ae2f6a008c01100420522050c13b170e02843f587f10fd2107c29f87f503321fb42198b9f1a5d06662e2848f0a7e107c63141798bba1ab464185d2814304ec464813b06ea2e1c05088c70926055c26588cf083e14fc0cc85c508c605e41bb82d7094210cc36f834f123a353c5d244a189261aac4a04377829a240c48081351921066620f8949069e1a2c36f8433128902861ba8157027611cc050893f127a17145ff892702f202fc47f4179892604cc3308bd0814311cc1ba8199017e04ec0ab8493173e10cc1ba8b8702f224046398945026617145e880a117d505e6265813b02ae124c5cf849506ea10441b983770a7e05e4250890882f3124c0ab817886ef124c0ab84cb129624142e2813317a218a430c85a90d422dcc14f896083332e7c21984950926055c09d84cb06ee1294251898b08c624b40cc8920894b25145ff8928894704ec0ab83770a7e124c5cf841105ae30fc0bcc13317a205e4050c0630141) (ReplayFast.packedGroup 6 0x1424280829912fa13d44bc44ff89a2257a278c44709e10f2e1e5813a89eb112c223850d0b8113b602784ec89e30e1c1c9839512ea31444bb404b8096037c03544ed8c9e255a224c4ed12bd014e01a8449089a022c02944ed888e11340c2814a8797093411c897a803f03841e5801e847b08f4128823f140108f6505823d15fd13960c38d2689bb06e408081d105b60cf2207c4df09c215e21f5c47d080612fa1aac01700360332178c3190ad10bbe17882ee803f0d541c88bad0d260faa00cc7450942006400f840f019a1c642b783070e7d0afe27d851d0bfe1acc2a0407180e20afa26cc49318f91156246845486ab140c1aa44c18a0a181207dc0fb09fd115e246845684ff0a8c13f43578bda0d5a03dc16f00f5103e207800889431d34004409b813634b2037c46f00dd11ae247846a893f122c64044458b8a33ca1fac15d10450e162608c7a86af172c5e7407b80f61112145c5f516d20fd20fac7e1026a2092002c5ed0515000e002800303ea2d420f4c6bf0d862ec431d8cd3000607a21a5c50519710d1e28184d906ad06c665881b10b0a162455f41b1952e160454a40cf870e0e12011cd4d0cf63362009caab155a160c5534009804613c4276857700261d9c1a381ad0e961d1c00f80190ee215cc00480cf0e0a02f45134013868e1d2c3a380130e3e1c9c00481b30dfd004e27884ed0aee0d1c0d6874b0e8e007c00c80130012033c38480bd1251004e1a384f109da15dc0d6874b0e8e004c00f80190012033c0d8890301660d2c385876512450d2e0d987008363002427289190a7e1ddc0d9870680471c3449d8347035a1d2c3a384f1003e13b400c857700461dec1a5819309a2127c3ba84dd0e26073c06784f50e1202f43a4402389a21d1c3a5834712761c3427884ed0aee06c42b98727035a004c011849f09ca1ddc20c853f094218d448e871502961de409a8a6489430d1c0d68747003e006406789210e1506c60d681b109a21c0c24f87768363171419481b3180a1bec31985c5035a13441a58703032606c45f2846f0942127c388870713a21dca386c347035a1d2c3a384f109da1d9c3b885770ae613443818761093f2fec24f81d08e070e1c20c853f09ca2d221a3c34711221d3c386871d123a1d6409a80130046052c3a3872f0ebe13c4276875b0aee15cc52181cd125610743814755990e0adc671474f8ade1cba27ac41908361c221a3c72f02c20d1c24e8be71a410d1e397874711221d7c3ad857309e213b42bb874b02c212745fb84f50b9e072c1a387570eaa1c7464382d90eb21d3c3c4c4c302721e223abc161093a2fdc0e582d103811d563ad87570eaa1394477493f8d1e1bdc1f74757843e19ec3818b4f0eae27d21a5c34b0892337249ec563152d1d5e38e809f0ead1d263a48a329277224439f449f893e0d1c1a48085075924ae2688a6692531d24513492784d60d02491c90311b5248605e8a30923f056c62e491d868e004c0118c8719c6246e2de814892332b045128573017a1c2a448c8910e8924160e68d4c92070d1c1a5843507c11ac620e848f0a7e0dcc35848ff85ce2a72424ccdf10911d9605e87648bf3178c2b985f891230c1c38c456f8bd615ba445c49908bd15be0cf856e8d73222c44840b5821202d2358c6b117a5036e06d898e83ab075429286b88de314fc378449182b61242416c32702b620b4679861883ef148c0fb42718b8e0c940ae8271174a2f0408f449180d212440bdc61302f50fce135832707e62f320bbc15b0b8e0c9c334817706810fbe1b984190ae60fbc60b48f180d214fc21189db0dc61b945c4862108d10a8615086db19fd23be29f8ac08cbb115c22a85070cb923b62688b0c91d712ec1f0463982ba31ac16241b3883a06ca1f9c8010d1a15cc20e863883670ca42b983f3017a06ca46ac32906411aa62d685ab0d5118960ca8625178903c605d80f08d7b02f420d837302ae1af44164765813e2782180cbe303e5017e02f876485f30be418042b18b420ac244bc99b16a9135e01684d6912b10dc1f24321832a123419048938316060424347b9832a2fb233ec7b901a5191e01f86468c2312644da4563847e222c535820b048e2a1226cc4d90ac501b633e861100d92246535823f14e9222e1268239151d07ee29181fa8dfb2afc1c98ab28d2308cc05a4087870e021a341c157092614fc21180690d0620b20bbc177175d18d60e780088c6301a4211853f068219d433c89c708d311a4416417782b605da244c1cd0db10b0e0ad82c287e718d437e86310d2202f42b983f285eb0bd424448899746121a1fac37308360fd2443c5850b1e262222ac13508a90bd634b868d18910bce17982f488af130c22b4885806a021c00a80b29107130c09a81aa87330e64097817290af05840e48ce48e670bdc17e81a1196d03fe0b081c912a603fc0394625835e1892309c9c70c2513fe1ef8ca489af13fc399408985022ec45ce84d701111ffe2e285fa8f870d641f047898b8a1be62d78c368cdb04bc6934463832a19b2046c08d01650fee0ef81dd06010e8622582948657025c06842e993d603644d040578742015c1c242bf9172217c19588ae84f70ba415f88ac8377057c13d41558376344209dc15502761f0a137c4230a7e2c7209dc13b0ffe22240e58857032a073c3c4889304d619b416d888482ab)) (q (ReplayFast.packedGroup 6 0x1156261845480df11b4037411f82b6047a235c42308d5008e21c80228c6309ac31842e9826e1be2167c51d059d017e33d8d4300bd036e3c582e901be036a32ec26b10d1194630183b283c32d5c6a440fd80e6124c0ca85f7065216a43368bec800b12542238b7303c2001469f81a102d203f2173c493105903f617385cd01f9193e3568c7f0fd2119a178c2f10c8116fe2df8d3e865f2db4197454597860e0413b43e38872111c1dd8bc3193606842b183e304ed01ce03988e1060e0c4446180bf115112a62e684a887fb0cac1de85b916d507261fe8486810305840e4808085f309ac3cb42e78bde0be427b42e399c610cc21d843905c62e9c26f84e105cd141e40f8b6687ef19642a24343864e32ca162c47b037d01ce1fb82dd053201cc16b88b482430b6419b4009825a215c0cf80c719ae0022039c8e702421f52004c1cf02c2254c0da800900e50b062168c2a8283122416f407380e600940a084ec82430c1c09041d980320092090c4c9091a11045eb815b1876172419386330c32186c4e386a10686141c32f88010a860b140ec81210581192618388c08bfb0c1c44d45b1864e333c42d459b8b9231ba2a9c31110b10e8618383a08a4f0c443e244b1815a311a090c52702410dbe183831111f5088e2168bd48243166c24684c90986110432e85b10bc21b542fe836f0aa6088c09084b08c270c9c3098c3a88a310e46a3415d864e1f1a06ac5c909922d640ae80d487af11441eb4313862604ea321c373082619fa31fc42d17dd18ce2618b550d8a115230ec3db097d183e00b815f18c1169e22785a68c1b2ea42604605860e0c443ec45cb860e1f222d3c139084d1486183885c89230c9c2484325919a0c9416e85a6864b237c3e888e10c1a233430282e1064a171c0ad88e3064e05dc188811f04d61bdc3ca87ff036a172a192c867032a171c0ad831116b60c94290460d8fa2238446686050c1a22c40e985a68c1b22c446688e310ce2f0416b88a48c0b233418388be8bff108c49f8679092601a45e345f9993209722f6c58f156d172e47188dd0ae6237a2d9c4b909760bea145c573051513d62e2853f09e907c605781f08b4f0c444524563814a2f722a4c3df04c914861838d4a8a3f147c126825113f9147e50b824b15d9142604d82ee845308a425144ff80be14d42e744f58dbe24fa197c32f0bf113c6579829b166113b624e81cb02c20642195c05d08fa12fc1f5832a831b0a4c425406b831a01ac3d944d58932062436844b78b3e173a259c00b002a02da23ac475096608d41238ac689672b4411f8ac488eb09041268cfc850f17ac14385b70ca2169a224c19502ae225c441423d847a08d41238245140510fe22384be8603126418044298ac62a3a213cd3b11490c06379830113690aa615485b2884b1454634438587720e121ffc26701d6037c33042e78aee06c20fbc01b1951000e00181f685cb23fc17382e5150d06660cc886487ef0c4445443cb826a18745aa43a18622226a1cfc53f0846165a1c6c5830b162a5a171cce30dd6349a167c5810d750b3616680e301d6265a166c9a101c2287212fca93134a03944f7425b8a1e0e7c2a44209859e121a0f1c4b91969078624a8992834f002c617418d827204cc3f74159801a305207ec53505a903d61bd864280d704dc41e404f8a1e14344da404d8f1a09ac453404b82c2072c0e04037889a0e82018c42d077630a45f7402987fe15f2000c00112ca00a425a82b50be500a6226844b096a12dc01482ff05260b1c17e4029806225bc225844d052a25c40148973067e0b8c01b804f12a200044b2821112f201ac2788924806f11340008965088e0e344aa844b089a0a544b8802912e60b8c4ad81a7053a206a014c04b057a0134166896d12aa00c44b7800112ca0844107897912a203940148036809b013c4a8800112ca25ec15e803112de0844166897912da163c27d84f1009a148c65d8bfc8097112c226829512e200044b2844700960a7c655897c8097012c4aa804f12a200044b2897b006225bc108897900d6163c278890c80d7111c23e847507620ecc1ef8c42809f00041078964809700044b2804b041e2542025c00112ca012c100896c809700a4018896f01ca0274018800112ca012c02782610de5013e4bc8523009a25d41c9806b0c1a257c14084ec809700041088964806f01340008965088e2ff4324860f00d60e1c1c98bb312e900c6000820b12c90006000803712b50006000804f12ae00c4025897903c618dc1408cbd01f9013e00083cb03c211f423a80f5009e257c0c6815904b600d461884d1194d056610a8000809f000401882150002078c02780fd840e25b207ac0fd01ea096a027c04b12f2148c00080390c8219bc31b828107960784223896f009e255c104836d070e0e9c0ac859312ed0826273805304bd056628085230a8100de00080370891012e025821712dd012e13383cb03c20972000c4f512a225bc27f802b03c61904337863f0d2a183c4a784b3087e111c4bb800112f2012c1c3839112ea143c2128367007e0f92025c0eb0056078c31f860f00d60134104896c800303ac01585010b260e54025854109aa109c035800108521474290851f09260ee40ac86a30d1e0fda27ac9510056085c10181e312f225b4320866f09fe25dc392897a83c70f2c1198b5103c6) (q (ReplayFast.packedGroup 6 0xca400283250642014445982d90fa50146220832900e606542cd83f50c5a15442ce8050809b130c26288d88063103c018401191d21e5c026836f000a0c9400882d90fad013600488e504d6118c45b401180120ddc3154009817e00242908081093a01cc00880bf0012013430389d1039e134c21988610332218a026c313046603cc0408079025a02fc03985eb000a0c9426180090f0a197400c88610e5a1ca4395804d10c6048416c885a809b10d402640f380f2020400880bf001201cc2e289db0dce19dc3c2892705b216c2040c079017e0024002832506221efc3968729023e330a03cc0bf0012154a026c48b0be616a463386dd0a86114c1a683e107d20efc0578078802302fc4348009860e0024008831105ba226a004c00500220c9424e80730b8a0c440f3888d063a02ec026821f036a27440048081025e229c450849f1042242a026c07300220014192831103ce0c7424585c516ea16a45c582dd009900460798005064a0044183831111361cf439c811f05ae22b2079c005064a07e4008c01101e6087c3e640f38b962e0c0398005064a122c18887c503a61f1c0ae81d481ab106407e401181aa06d40398005064a004418380f301fe14fc5bd893f117903fe32480f3800a0c940fc801181aa06d403987d30b8a276c356801081ab001419280730b8a03fc09a830703ea16a406a80f30f5614fc4ed849f16f61b743d3893f0a8617cc3d4845509720b02079c0ff000a07e419240d5800a0c9403980ff03ea16a4183813501aa1714478806902e620a430d861f04fa150c30b86e708aa33fc1a6838f07120b9c45981d31262311c04e857101e503f629f80fc81ff172c06a81d3000a0c94039848b16ea2e0c0ae85a904da1f1a06ac0730b8a0c44293830701aa1e6c478860481ab001419281f90a4d02fe18880bf01aa03fc16e887881ff181c18880ff121e002431c40ff800a27440398311064a073c46d814109421274269853f11560024183843308221d7449980ff06e60d4427640098bd600220a0c2dd122503564358307017e06d410f8005064a1104039814101aa24d43f3892f126614fc2638373123e0b5c48b41f986ee07d20a0c311028223ea05fc0bf11d107d6261832b00e502fe05f82f911c902fe18881f9017e2f9c16c8878817f07e416b80bf098617ac18880730fc207d464182e283f303540fc831d03ce21aa136c5c7171507e605f88b700e6122c0eac5c706ee2e2a06ac0bf098601cc3eb813506ee0b8a028c59b08da14945d286ad0b8a122c2eb80d50b5a0d1402881d50c9607e2090c09f064e130c039848b0b8a2e2c5c683410b5619c433988010c4e1a2439b87ff095e12ac13683d71789047e039813509860b8c183848b0b8a0c9c3098c3b02b6047c30c827d088a18cc37b86e70e6e1ffc2ec85e10b1214741c486a880970484025435f80e6122c09a8bd0865704d4171c6d708e230da05fc325000b0c4405f8005028a17f205fc00505b602fa078c1951142228c04f8421010a03c45bb41a7966e134455440fd8ae6165c365868d10020fba05fc073000a03f431a8145017e0c443cc804d08c502fe07e80bf04d6118c00281451aa503f6002814501fa154a0a3c3d3190d03f62f58005028a1254223856f02c2067c0e58be703ce22343b784bf173e0c7405d802902aa025c1db841101fa34341e2832b0cf60f6424389b50b5216d429580bf0b8601cc0d8826706822e2c3388465091e1a341f88311121503f622384e909e613bc2e7848700ba015c1c540bf800a0514317400587f6122418380fd034e21740d38073092a00146a8812f07f602fc24485fb060e2474223814706be22b40b68bf50e76056634080c0828f02fc0028d51028e16f40ac81cd173e0b8c139831282b3069c03983fb017e122418385c502b117ee2e2849302ee0c9c1618c7d0dee09f42fd86e70b1233fa31cc307125d12260d388e8817f0c1c00280bf11810fee2e581a7817e001618881a70622001448e85270c5e17f4039821f06be1254223819f0bd622ac3c6826b02ee0c4c66b889902da0ccc1ab8bf507c7199417e4005800a0c440d3c52706de03f442c400580e618bc1888527000a069c1b785c5060e197c47889db0f361ab40da893f11ed0dbe18888aa834f01cc45585c5034e06d424488a3113e22841a18898834f227c03988f10f1905663c888f11175004649f87ce800b247424a8447000a10d41af86670d9e0d646038159034e00442da83e1038600941de812306dd001631c8005123a01cc293831107f619b4455830701fa21b443b88750e6217ac32783e3127e21ca336c78701fa1e9231cc073000a24143be844706221e8c3cf87a50a7e0c1c327879b127e067c2f58bc30f41001648e8495088e035c002867b086a0d7c33386cf06b207446038159002216d41f081c3077a2e8c1b7c4f706f614b41d54005892a035c00281d11a8601cc31c831107f60dbc34188f10b8a21e21fdc87101fa243a1b7c8750d7a2442002c2df00e60fec002836e8cbf0c1c47a4605860e23e21fec3bb095230b21fdc60505be00160b680d7123a1254223819f0bd62f24199835719ce0fec1fe80048c730c443e087df0fba06cc3f0436f86de1714183831111ea23c447c41e9847607a2312c4170c490afe2c082be88db0cc431c401f805a007a0d7c417035d) (ReplayFast.packedGroup 6 0x12ec21282b9055e06fc37480c70ac511964828bb287df0fbc232858f08d5154627483bd0aa1169e16b83368b4b0ad42124445947608b2119c5450be504ee222813a845308cc114443d887a04ea244c489027508861198220804b009409d445188a204ea2b7c56f027507c60f8813a87e30fc409d45498a9204ea1fbc3f70275090e121813a8b4708cc323435386a604ea0bec23302f90c06119830087db0fb409d44b3846612ca2cec2331849109611984248b3708cc63c40b5846602d22ccc2330de516563fb813a8b2708cc63641f3846607ca2abc557027516261198c128aeb08cc5d042b984660ae22b8c2330cad14de119853689fb1abc09d44c984662df20f6c1ed0275095e12b813a84b3096409d40af815e04ea129c2530275095612a813a844f089c09d40a7814e04ea0f5c1eb027502de11980b684cb099409d41ef83de04ea139c2730275028e051813a815302a409d4225844a04ea253c16d17e902b6056813a833b06740ec44418242023c12e4331848a091c50b419593d6091c4f94131847e2bea07fc55909ed01be440819502ae124c2e284c9066203fc60d8ba518d61ee425385e10bbe1b6c09886a30bae176427e806e80330064220448980321222012c0190049109e00c84268adf006442943f780320fda2b3c0191111071e00c81c682b300640ac43fd80320ff22b1c0190ac5157600c8d308ab700645d141bb803206ea09fc019027d155e00c8bb68aa700643604551803230b213bc01904ed05ae00c816a8a8b00643404541803217ba29ec0190aad13de00c84f68a3b1474126825113f514ae1f3810b07c1149e2938241049a2c92293caed048e2b3a292cb2504a22822290cb05047e091c57e412d806e04b228ecae904962852265c1dd03be132a28cc0050e41136e3a180050e2d132e0cf81bc88eb07740ed8d15191604ea12ec25d08ea04ea263c01903ba31da008c011100512e63298d190b4a17ca258c82f106a2f8442a426193860e4c58c423d847a098409d426384c6212409d44ab90ba231419488b889531714478446584ce119423543638b72013c1b18518894319a4391449f85a20b2c17b441b883a106c49c448983ba1992238c2fd058e06f2184c31506120c3c419446d814a0efc1f243ef87de2c745928583164d0fbe1f7858d0b0e2caa1f7c3ef163d11ae5a3858b0b222d32232c5890b262d2a231c463049a092c4f9446393d2094453a4429927a08d42144449889209041268a96889329b41238a748443128c1108474845308a423a40038a02000a222c1a3044a06f2220c4b50a5a1a0221ecbe303860992146c5c50b8e22da091c123046102062d983e0804b17bc13b802505f60a340404427896a1a04298888885670acc20243fb8b46344a08ecb73023a264a1fbc443111d0fd603081d887e317e413243ef8b022c82049c01901250fb600c808087c72d9c14a4175800a05d2121cbb504c904de227813683f3090c0fc434582de30320f4c50503d10c060a2830080df0d140374349869215121ebc44d0c1d0f4e01b83f68733108c03486ad0cf2271c1cc846a879b171c4dc43c989be32221dac4931a010e866058826873704d43e5438b800a201a1c4c00510050dde3d680050f010dbe2be89a886bf13841da40bf817e234a1a8c48f0de10cbe1978c34869710d46a24173800a05ca19fc005101908261688208865714fc034842308d10c8607180e913190c7e07389e286271f2c03488c68623001440a430786521fe217cc32510790b9e002880a826f109c2d381370f5d059e0b3882a85c7005434f423b8952026a116c2330459022611d808885b30d645cc42c3811e095c63c42c18696327c392428b8f2600143bf4089811218dc1a5405180a2204a02ac0550d9102c611980b084eb041c35c426d89be1702127c5290cb5071e5d181c6817b02f43fc422f870e10f20fcc5050acd07d61c3836a83c3035c06641d784aa31d20a9c54f02a6075a0eac5230a8219bc0eb41b58a46093a0d9c809100e0c7c4024199901205ce4038323102d057666888168283156c33140bd8efe02f4407412d8cb212fa091c55d09b504861198b750be608bc23a411f846609d207fc3310c5903f622381e081e702741a686b681e324fc29f8d2a817f233c2b988ca810317bc1f1407d8246264a03ccbe105861bda039c53f091e108c2e2828b127e0dcc07e867901be0e6a028c005119d0046002889c801316042ec400580e6001400484cb032a004419284410916130c03c805102ae0c1c1af832103ea112446a86330c32187c19f85a90b560c4c1a68b9b08ba12c434e88db079e0f241e686a70b2a16642a885e50a7a174436386a107da15d2028c05100e60c4400480110c6a0b5c3e2405180fa00240398005002218d419280510f8d01f60048073002218d43eb4079800a01cc00480110c6a0c94472832906421f4a008c011001201f400280790f2a014419483210f1e0b643be407d80f20c443c64079801200441948005064a0c84183807900fa0b743e4407d874201e603c82d700f200440048005064a0144194832105ba1f1a03cc011001201cc03c8005064a130c189826b06520c840d9831101021f1445080f1113e0ddc03e408189160ca45ba85a9114610b41dd863f07c202bc1a68c4b08a610ac34b856d0d1501e631780090022))))) (q (q (q (ReplayFast.packedGroup 6 0xbf45e182890252012c2ef8d1b1099012e02580030bd6136c13180af002e0bfc1448b750b4211340d08bc30042097430e84bf07ba222c0c78217042a17041d784df04da0f5a025c5eb0006068417e84db04c602bc00b82ff172a2dd2001c4db16ea008413180ad04ba15bc01d804b00f207442d482e1042e0b7c05f82bd03fa000c09c8136817f11c426b83890f3a0c94315886e80f30b6c5ba803b0bd601e2025cb75007617ac0258079867a1cca025c26316ea008401d82db015a074464383df173d00ee2f5819f037d0086025803b04c6097401084db0ade0124057860902a2072c6a083df029216d405787f1039635041ed8ce70932029c26d855b06c619ec68f83df006200440b8821505b6014405380af09b6156c13383c709fe15f419b81e3066e02fc03c89cd166a00b459f407983662344185834f125a0354492404b8076008413180af014e02b412e80790ab615bc15b82ab0be62dd425e8625096a012c0a587550b7e12541ac815907be00641c18535170217342188bd5042a0cdc0f18793017e06bc57c8b07165e09ec41841e3800a05cc0ae8af516862b7c4188b3f0582273203cc03b0042098c12e84cb015e1464066876d09961d4c16e82d702961c3c3a8849500f1033628c8267000a128438d403b84c600840668b7503c60adc01d41e384c602bc01080cd16ea191c0a285b50bb20b6c19e82f68113268c53d8a8914e2022451040cd84c602b419c80cd055612e2066c263004207a416b82db0c11008613180af014e02b404e825d002e00842268125024e06f422982e5085a0eec5e181e3019a092a0f1c0310396179c5f4834d085a0eec028812f04ce133c12580bb084e088c1bf84f703c6053416b842b01db03b40cc880703560d04338867510021ab42588c930cd2276c42341ab8f261ecc42083a1107103b600283250f2606ac30a831301d906ae26180050c4e150c0d58455032e1f92213c40f0af214bc213434b863611c41c4879d069e21bc35a890885cb12ac1728125024e06f413180ad04ba061c16b8051029a05d42388215042e0d2c40383030f261ecc4208843107217fc41d44ab85ca049409381bd04c602b419b85070673061c0e841e9878e07a2172c3390822098c05685df024a049c0de857d06760b9425588070c5a20c219cc263015a177c0288125024e06f45cf8d41029a0b5c19c80710afa004a0f4c33900e22a245388aab153a130414d81e88c8f246c0a540318cf600c228cc5190ed118e61c38c3c8c6b143411b4633959a0a6c585434f800a0d3a317c4c90be5034e33e83bb01a514ae24c81c303750d561de852a834b0d5406981a5178518461e381f48293052430881508c5b001405f44fd8b4213f2312c4eb09c608ca1bbc433085e0dda30fca59049a291a309c12b097d183e21d843906d5182e4c38887130216044c246058b6a16e427b45fd848a26522fdc24704a226422fcc23f15f908d611a89ba832b065454b824513e5065612881948bdf310c33d8bb289fb13f411845e59436293c529899f01122952001ca35146e29040018a38827304e41924137826e20422f0c8c917de232a2efc0171942059a2eccd130ba30b6c30545878ba216342c38af28ba32ba42c08aea894b111c252446b828611aa2e5c3fb08f116ce092803a868f15341a343e397920f8a20bc41714ba0a8c56b4417853a0a6c5264147882e051a2d8c901083a1e722c5c5910b1609045794425884a08f2136c4b70b3e09b204cc1d901322e3a2d6c55305a9115e22b869b110516ae14f8b08857f273415f89ca836b2bdc5a08ae1036a273a262cb750971106e0ed81dd04b910563e987ed082a1faa18fc31f048e090457441af8836250c2118936828f131404f8625035e04bc34381468b370e0c2b045958b2a257415189688b2b0a7414d89588b1f156412e4563884a0962225c563088e112c6554563896a17ca2a8cc8d03a114a63f780050f6d135e1c487da88170aac68c424b8812102c1bf8578806310b467a8b9f006101b62c68587049500b61c984d7005a01b21f3c59307cd08e6545823914e511f6539824d15710fd623f847d089a0fd2251c67b0d21092e50c824b15e511c61c4881c88a713842a844518bd611c205ec0d70179104e1838808845708ac12e438588260e12203c4db0a8903fe0ee80fe87f70b2c1fd423783be168427b4153846e054a090c1210b290fb622183ec869311f41a4415d82ba0142132c4a304c900060008235047e260a190c0af06410a16142828905bd0c265ab859a859b0b344b3824712d50b36120824d130506e6203840d037216ca070c48b08a503761668a931446037c4d2400781c2001c18480dd13310c1e0028307102d0c860f68264863f0c8458f40e181c20c7a1ffc3ff048e09344d643ff938609044d94321849a2b32186ca15048e281a17fc27705fd0c2618483ff000d0c261ff832081ff14a407f430586120c6c186830510390cce4f7824b14e5062e0c0818b0a69038e0b6833305a9037607180dd132103860708450863f1984075831e88d704f40ec4465800a1ef21f3c59907cd0c6e40d800511e50c5e18d8005062d11461ff866101b2281a098c131161e08d45814131848e04c215ccb2d1646163459441bf837a0bf41998cb6818f087c2328451039a10e4269847b03b60fa41f08c9d0be6) (ReplayFast.packedGroup 6 0x3fe12589a281830f7c124401f803e047c0608107021603e6105847c8183047c00f820b02221472036c0ff00a1008e15781f2803f047c00f80c10272014420f81c0803f0304208846d041a043431785750202007c28f806d00a1007e09c8107020a03e4055801f0a26008a080c41108da043431780c102020fa41aa81d6841b104423680c1045a08340014101976616f42cc40c181820404086c20b000504060608593023e22540838b868183047c5c38107021a0404028857d042e10441d780c100da147a060c1db1886166428b827f0181040624d83c302022fc42ba820d04c509461988524848f09141c8804b809617ec2fe4245848e09141288b18850f0a0c224424d863e0a0c2904247940a091c5084223875e088a114c5f9160908862178138839f073c145404f8cf612540278d1e80f70df403d856105bd086e4d58a2915350096221802483532ae455d85851525068610d8ab6816b099412e80b507fe023c126817c81ff14fc0b940e184ba099429b83ee816b0974132808f0992030405a813901c209041c8831f09a21122070cc4d0be502d6114825d04ca023c2648063059a02d41a6803f016e0d6c1ee85a305de339c0d0841b04ba09940478603099202dc2f98173159216dc2d48221086e0c7c02880c10c0e323c323853b01fe162c30f84670dba150c20983250352038205ac22904ba099404784c90182018c166829d0d2215c40288287016a0c7c1d782a70b7603fc2c5861f0c0e3494284821f1592104c1838325026a1052153c25d04ca023c31740b5816a099214ec435046a0972126c103089109062ea82470baa0904572401f803e0e541c789af049a274a00fc29d049a2b8c57789b1003e28aa14ec9dd07222d12130c26116490a5e58a839316390a3e407800511950a2625180cd04ff09fc2a3854484ff133c311854480470f7401141118222118a0aec62d02b909ee1d8813884d309a4028422d86be08b20a7c54d09f6053c5c84275856a0aca136c29b1541044e08980db0515078e2918a6e833b0054045816782ce0672080c38716f204040f1424b944203644f6423f857e272211ac59307c1088e1c9813883fb07ac16f41e986f204e20f1ccf70271077e29d853f0dde04e20e3c49b0271071642780051289070619f88c8837f09740828262837b0b8411541b583963502059c0f7016506be0d78a79054e28d20d7c2a5054629120d5c64508c106960c88bf908c1066e1c282f50b02190a0c7c3af027105ce18888d082d723b4548414b98aa04e20a4c38b117102d605a844882730b9c46341379076107441f40ed82ca057c14940d384ca0ad41f3823c819b076c0ee8002815f16ac589408987de014203cc3c90b3611aa035c06b046a270a035c23f048e26da025c5fb138500c60188251061900c658f82451429004e16e814a8007004c001826304ea0972009c01304b9008618783888027047c001c0130be6179c03580030042098c05683c70062012c0e88159026d012e13180ad0042000c0358013097a17cc2f3825d00a200c413380af014e02741e380890576085c16b821503be349c14b81c7103e02ec5f48699069a03b402582f9073606aa025c25d04ce00140b98079100e012c334853f108d022625e85f30bce014401885e9096a136c0e3855b0382133c2688011084e212c1018217042a0b7c14a82bd103e0ff427c8089036a05cc1ba4089854a161c5c9403185ba004442582db0521004e001802104c6029c05685f10026022401884d10396034c0d2840f05ba1292018c49d0062314c0684089811216f42d4800304c6027406682f905ae04e43f987e50fea2dc43f14139827221044198843177a209a09cc45717ae065c48a40cd811216f412e85a90006099c0b9800505ae0d04338867510021ab42588c9316ba2e2c24587b68113004c2f8806b0006008413180a7015a00441ba8173027200dc5bf81a5103e066c5e1401384ba01ac001802104c602bc05380ad0292004c04484db0406085416f85ad0aa612042e18345075214f40e88461069502260a4825d0b5201ac0018263015e029c05685bd05ae080c10b821501122d9c0b584cf09a203340e3856f0ca2063a066c0cd0a321db43a8870f177a1d4a0b5c0af02d603343a1408983a201c40448aaa802705242f8806b0006098c05682ad0025063e5c288ea8027168402880370ed62dfc1f1812b03a22f0c2be861d002605660b98ccc829301ac00180210292056416d876a82b30084001806b055a052616e81c505b601c409c801080972b6c5808b3d0096298a09cc13914960a7456a41398546296a09bcaab147a29c40258a8881ab1534178406b80d6000c2d3406b800601ac19d40bf90fe0c2c3fe406b89b60c74001802104c602b404e806b0062177c2b780d5017e098c010806b000602b401885df051e118206ac49d18a501ae0db825d09ba098c05380af09b60c740018021015a027402881cb09a2133c05f82df042e085410182d1058e0fd42b386e91096105c229856f07020e0c2be860502ea057440384f10606163403585e4817f014423883890f3a0c6c26b81971212241c60786f50dee189c44183250cce0e6447e4079800a1e0c42a8845105e12443dd400380062dd415681bd033e331c17b404b8c1a09fa001c5eb04c602bc05684db0006005c22681a105fe)) (q (ReplayFast.packedGroup 6 0xfec0ec887b08b2015207cc0f904a9065651180dd0002095c5398ab903ca18dc140820714fe32f40d0418f84be04420bec5910bd905e60a48a7315720c0c28281e50c820c642b2854b045505be0d4838d1532164456140e9931e268408880e9134900c60188110821b023c66240dd81ba04320b4c1e906ee037a0b3c217031d0566070802101c905160e3804509a5050600080ad07d104fe310868508d1047e0e3811e82772d5c662413983d20ddc20640f186e6106424780f0826f042c5d340c38186059a098c51301e9048e0f480de823f01f4269411b815e02fc22f4119936a007c55240d780c609ea043c0d7010d045e06b822e81a3035c068411581ae0742088c11b0515043e08a828a821b0464145408381060a2a056c0ad0515042e21c828a821310cc145410782120a2a07bc0f7051504160e6828a820709cc14540c981920a2a065c0cb0515030e061828a815302a414540c5818a0a2a080c4f308a5030601f80c081fb000409d40fb870e0d9a07ac38706d9039e1c3836881cb0ecc09c40e1875604e206fc3ad0271036e1b0813881a70e9409c40c7874e04e205fc359027102de1ae8138816b0e7409c4083810604e2059c547027102c61d18138815f125c09c40ab86fa04e2051c37b02710266151829b14bd02363f680050f69022e23287f4810b04e410f828a80fb04e421d828a80eb17141b9853f091e24fc0bc8c1080e305cc0358bab0fd21362035c00518760be2022c4350271007e0228c430a2e01c45da84970896076c00081fd003e0d5c035849f08a2068c13b85530ad501ae0ed8001091208942a98bf4803f000403881fd188601141058211176a125c22581db004201ac00f840500ea0dec2538bf50aa205bc0b4807a80eb1a64302823d00a215640ae83ef08761344145807d1531007e621851704ea01c45da84970896076c2aa801f17ea08ca035c0210a2e310c5da804500e209d4108820104160214000869903fa125c0ed817300a201ac3078c8f170e188c1f7848300ea15dc1e985a905aa0c7410f808b011a135c18d890912020cbc437408d817e023418587b31102210a046c833076a1f92045c00507120c0c05b4085800207f424b81db09021734647854501f9001e0038117051501c6105802103b601142258c43176a01c42028085011608f42da82db01321564218808c8133021410884d10111023607a86048117023404580b2811b060c100840503b60f44046860703ed024640383031011023600081d90aae023404880958be210fa042c021008a310c5da8071092e10140ed86e110fa0644105807b0be214aa03dc23d098e044a038c18700e101d62f984d104fd01c6621813d0aaa05140228bb5092e076c0108071002a0844100820b00f6194407d80750be501f64d480e513e901d60a2807b0bd6050411e4071988605140228517176a0b6c2aa83870896076c010800108d60844105818100ea028c652819d098a17cc5ba828b04360cd403885e70a8a0dec4498431047e0044057829f01be287a03ac113012a08f2011c4470a56057c04c826280430084042802109aa3022010c20f00720004011802080d703f40fb85f11325008e011820f00720004041827306d62fcc12184e316ea040c0088aa5081606ba011c20f00720004011836b17e630242738d03097a111c2f5806b037e0d4c03a808f027d01ae44282e30246098a025c2cb0591008e10780390002020c010c21507e1007e03e84048003007c000802104c90006025808f0002008c0be404b8002007c107825c8043083c000c04b0002008c145801f016a0974047806b01620144010803f17d202ac21a831f0b620c5409b40ab8002012c00f8441016a008c12e808f016200fc2f882cd0b3a321c1e4813916ca01b4293406b8156012e000801f04c900c64d0825f01ce27aa000c00100460a2c00f823d009601ac2c480c70062039c0758a0b141a160c02840c78002007c268819480d70004011828b003e001c26880da8003008c34880c70046007c000806b0be20c22035c023051609a42f9806b02721b3c06984351939034e01e80230a2e0304144406b818e007c035802305160e1c03480d317660f7c180822908461f4a069c5f3018e007c64e84d11279031e01182c28157008c3484047875e04e402380ab052e26fa055c38f072a26f2023c3af02722c744e08391162d008e055801f0046011c11e843b00a20fbc2c48d228157007c01180a584220992023c01f0046099402380ab02722ed412280a504a2007c09c8265176a084c12384d1006102961c783930062043c02540478046011c2f9843904f1011e00f80d28047007c023825d00460ad421240238046007c023825d16ea031c08040478046029431785a5008d02de3fd88370bee1ec2023c0ab0212007c02380e100a1011e055801f004602943178109008e0f7411680b50f861112023c0230156042411a40238156040c084801f049a008c04784c9050602dc2b885f3016a0ffc01f8241072204e402384448047007c05584b304ba00f401181cd02030cec0ac81308157007c05584288047007c12e841b0bd62dd401182fe81570404055801f050d02ae082801f020202ac05a80a5056a18ba082c01f085102ae080801f0156029408381050c5d041e00f825d084a2dd4182410583e61122080c01f0329) (ReplayFast.packedGroup 6 0xb6c043830313be01a43d9403b972629a41518af08013002401d84b916fe321c09583d9012900ee0028009092a111c2d4842d021613440b9803b190e049c15886d9009a000c175857d02ba02f42098cc9145d01365f182db0c8d00ee022806d00a210b4208834d07be0f6424282f30d9a08f4133815d0b2d00262d080090a261702004cb970002000c00483bd0bd2089c0964009800a000c2d0842d008a00041e486350aee002461984d100da13f4175815d0d56104c59f400980a200041ed82550c160bcc2f8861316fd0016004803b000a233400888d30f1205ca01dc04d007605cc2f8807502160114268803b00a202bc04f4075809a00ec26d8173011e0f841de860500760f841db814117d20144000800511a615f40ae828f083a01d405280b30111023e02685a90076136c0b9844700a20f1c0008005069a02fc1b2853f091e023c46985c501e2174c14785e10db61b8c1dd8bc3069202b45cd8b8919ce064c2048423072e217c05d80a0811f00240ba404d80122dd40ba403b800a232400480110076039c0478105009a00240b98495000a0c2c0a485eb0f96217c469813302ae0ed42e28629063a16a408e408f81ce01345cf811f0822042404740e78076039c08a804d00121254223800102ea17ac0cf8d03087e0b7c228835702da08ec24440e781d200ec0268009173e0884185814905be1b6407340e980a200ec0b9809f800a234c25487ca80770144026803b013e04240e78b9e813f00ec026817303be1254223809f08420c2c0a485eb1a0603e407480eb09a2284c079845b02fe06142968cad024503ce64389e7003e3162075c30b0292013424a80eb190e008400f81a481d701340b98b9f0442123c2d485eb01f2340c00288d30b8a174c36d8b9b01d605946838cad13e103ae00288d3009a2e7c2f584470012136c00d88af08d62d640b1885f16c2055439a40e9809a03cc0748221173d00ee02680eb0076072c073401b803632dc07e40f9809a125422381c3027503ce272804c807703ac0268495088e2e7c08b830b029200ec6938ce3004202d40c084870b96046201dc5eb009a125426d803b190e008400f80db0322058c011403b809a111c004813d01ce05845b08509007503ae02681cf173e047c208808e81d3349c671814303e9039e002828f028e217a072cbe30386098a026c00900220014466804d000a05cc1e688d3115e171417482db0f9500f601e8cc4817325fc4c185831309029602283e900e3095412c800280130b74004406f844201442108026801300143e580050012217c4698741053205cc03782d7115d00562b980748013001400481050002029400a80ad028a0fa431f8051069a234c14780f102e5005600480a5002a01c4000810505ae001405c80a900a2136c2ad80e50f9604d46018005119201c408280cb051e066c08f40e5820a350205cc0010172030e0f582648173002400ec001020500560828015001a0074061847b09a502960048411021601f408480051192023e14783b900a20014469815d00ea05ca038c105173e0c92035c10509a50026052800511920024002806b025e023a035c2d700a20b74210806b069a1d54004832480d7027c61386dd0c3600143e58071115d002605281c10986113c02882d7000a108404f80b9091a22bc0ad88d30796172425684af02e601ac30c861b04fa200434486e70bea00241ea40dd817e338a05cc2dd000a1f2a052c2dd05ae00140b9898b0172037419284c301ca2dd43e580a501cd03960b982dd01720374192804505ae00140a487cb032e130c002898b092604d40728c3901cf16a461b40e587c203cc1f240dd817e1d5205cc17300a20b7416b80050f96302c45740af893a350c1478d41008a00140b984f511a50296002812f026a023e6a888cc80ab0b74008402f81460392014c02f022601540148a9880ab02942b681b100a100c6028803104ca08440d84031805e00a4089402f804e03a401880eb0221009e0138a93011e085c10a8054804f00bc013826704b9023e017802704ba085c017802704c6009c01780031572014455b85811576103c01f808f049202bc2be81e902b1023e0178a730a02009c11c853f011e00fc05c81f501ce144c2278abd054a0aa430040b9804e00bc001408f804e098c017c20b005d015655b89a504462aba017c02715162a4c00081ef03da083c4d28ab90a9e08441008ab702fa29fc27d81d50a460e4c0a98611155d009e028805514e6009c4f78ab9005e014402a802704ca023c4d289ef0172288c55c86370c7a0a0432a80dd0afe2aec2c08ab7040a332c53f40dd866629cc1708317054a0a6c1518abd153e28fc1588203042e0af453f81fb156d02e605d80d9021d023e0288055004e08541324055804e00041298a93031e2ae4109817c806b084c0444027806a03e4000825714e62ae404780270c9a015431e865500a200040ca816e811f06840ce80f91526000455c825714e6141401a808f1946331402a89a503ca00ac31e80b90caa03740bc41a181f22a4c55c816f049e05f20cec0f91526000455c825714e600d41e3805503ca18f43208655063207e455d81958afe0376170831680ab0a64152829b05462af454f8a3f0ba20ac201ac0f9011e07744b180dd032a000401a829904ae29cc152829b05462af454f8a3f024e))) (q (q (ReplayFast.packedGroup 6 0xac216815d06dd00ae216804500561344036815d0afa2b02015c2130432099200bc001002e02b408180c28047089c0a44013838e037a007c05507d1003600782210afa003c03380c701a6003400984d100fa08840ae802180b22b0453b89a90056019410181e31505004e007802100f900360078045016a031c03382db05ba00440068043030e155400988930b962a92006c0c7016200342688190801b00440af800d09c6144c0c6400d8306008c23f807d0442031c2768cc90022136c02280b100ee349c425824901822064076800d0a8213bc1e284bf05da018407f40778306057c0d5402382c6057c00884db09d60a4c42583c901b617c401140738db2052200cc55b0031004e226801280ab019c1324013888e004c3f8402180ce152403a400f80ce01440078549004201d4132825d021202a409b810700e500fe289813103ea16f4001400f801e099c0288411069a040c01f805103ea144c5ba817300b6017c0a4863106060152007c10304ce0144208834d001e00fe001842d02e6123c29f815d073e1b4c3108685072e0cac1b982dd0119003e033803f04c6003400784e10a262dd4118400f822e019c01f8263008600e4007826700a210441a680fb1aa2349c0b985a90b6a14fc24286cd073e15b4268807709120dfc10b81ff04060b7c23c853880ef004414a846080eb099412e803f0219015602a805880e7087429981b080e302cc017406783d6000c00f406380be2c440ae81e917aa0702002c00501790186002841280bf00140cc405d800a201202cc0050f5d015e0028850809f001440b4049800a204201ac0050ff1009601a8006803301640f04009838e125407a4003800a0024028847102e6005c0268019000609bc02780490049013e002805102e62dd415c81490b5e0c0c06e883c8093002400c8003011214c40288173002e013413783c9017e046c22c80e0804b002400c80030112136c0128031881e08ca012c00900a205cc00b8019009a000c13784db004a181405f8c20804b002400c8003011228ec2bc400384160014004802d07ca30e41f48019002e05cc238805100060f2405f84730a7e108c57382a314c9000e0028009005a0fa41f28c390a260ef400b847100a208dc00184230c72105a001c005001200b41f283bf077a000c1188c4f04f20fa461c8513046e0bec18e8bef0af616a400b817308e201440248587004a105c2c68098804b00140288173002e000c004802d07ca30e42d483bf077a08c4627827907d2144c11b82fb063a2fbc02484db0c0a15ec2388001078e05340c380248033085c108800500020c840288017009a11c400482650062029c211812112fe18cc566850d0b4200641518cad0b8214b422c8a56809b001402640318002029c090850d094a16a4190853b002e002426d80b30a8a00c451d85c1045608dc2cf804f04b606ec2a982de809f05cc0288081063a012623386e70cee249c02d40318c0a0b64610402d800201c200bc009000202b45f7857d020609941088088801300b40008009020616a40b98267002d0096012826d059e0a6c551402594ee160453a401780a20114216806d02ba0e7c69e86cc8013001401685f1006209941ed84710012013c2ca84bf00020c8405680a702e616a420884db008a10b426684d100da123c23386db0dc61b944008b89002e143401282df0092314c13b40258aa60b6c012821d00c62f4c09f808c804b0b4c02f4017800a05cc01685a9001200c413280010642029c1ed804500da119c36d8801085a013c2a48c870792134426684710b2a005c26d85c1195a167c0128553090e017c02b821c804b00140b9847105be012462982ef0049013e016803104ca000419083db0be2136c3f884bf0b661d8c22c852b05b606240c3804f043a062c25b805e8063083c00b800104ae094c268803080771344629819102be01ea016c0050be617745ba814902160114216805102e611c4181803a802f0014016801680b70014404403b800a210c039883a805b000c28a802d008a28ec1e4842d09a2014465685770076158c0d8404d84d62022024c005029206cc1818c0f108500b624a8003005a021c4da402d888e0114001800109b61454026803b014e0f7c22f846b02c60124016852d195901261008002805b0014016804d0002136c022803b014e0f7c22f846b00ee17c40b1817300ea16a4208806100f20e0430286a50ada014429f85db08ce1a3c36686e3073e2e2413586b1107500b6223804d0002136c072803b014e0f7c22f846b02c601d402e802d0ace0724664402d8006013426d80450076158c00080a707be117c235807700b60b6c0c385b5009202740b9848f00ea16a42e185d70dc6185c2e78171089e104400083c70a3614bc0d8806701de00b437e8a7d029e2ad2033c9a700ce023c5408ab1151a2afc2818152811f098458b8347164d00ee01d8002809b000c026845f010f0f7c01d4075800202b4081823c809b03943b18003088e00ec2f8861c8077082c11e4037816618d200cc4db0252154c65b401788e22dd40484009800a136c0858045085a00243128b750be6131414a8d27099a1344036800f08e2005c62380f50bde143c01d4017852a04a40078017052200dc0a484c500a2006426f80cf0095006600284710002136c11980190b9a121c298803b04b2) (ReplayFast.packedGroup 5 0xac0e38001088e00bc5b985b90b6a0b7c0258b95015607a40518407004210f4181809d011d008600c853b002e0004105821502ba15f40108831022a017c0348086805f004418180771a06004400c81730056071c29d8017007a0b7c0178037004e024431981150902080404a4037844205742be84d1153100be00880190056071c29d80170002082c10a8037005e08840ae857d09a20082017c4db02ce00bc01f8232806f321c00684168033005c03a805902e600642e2804e803305cc004803d00aa33fc37186e708ba19dc0408019068215b40e3815d00c2088403781e90296026404883c1006d01d601e817311ae016402f83410cea1ab467f82d70519014e0f48090808705cc2e3803d009e0c9c0bb805300c601641478675036a1ab402182208007000c03a405183be014204dc0031989005600a80508123000c0ac401f8006007a044c35100a101b627a805080cb0d0c0284063924e014202ac8f100a1014e1f98050809b000c04d4045865a0142021c9db00a100fe0018554807b09ac028403980060f12018c41f00a100b62108050805714fc02840198b2e014200bc05108420022007c07900c1002e001825d007a08f2004c1c10007003c10b80510056003c01683e518720efc5f783e9002e05cc0018423007e14fc00580391426275406c80d11461000e001802b001e00b41f28c39019a0ef42ae83e9016e144c0048215005d003e02880010056000c14c8017009a006400784e903d606f418b866b0c7602cc2118b1f03ca2b32007c019000200ac00780a7019a00c40908511046500c6028802b0002005c02680310172006400180cd0b6e010c2ae8cad0a8a0ef4080855f012200ac0288017009a0f1c0a28063036e0152018c0cd000600040184019819a000c000802b01120064018c0310aba07ac2c7401980560224000800f00a2005c02680a7000607c4066852f0a6205cc2be826f0752071c00c802f00a6121a019ccc9000a018419e815d0afa28ba015c02b002e0134028402b8002000c0f5802b005a097414c80a7013e0f1c0908043085a0114036857d02ba0284569850b006618f43208655063201945928317195a13a40de40658ad2152c032831681432c645658b1b03ca141406a409f80020032031c2e100c5006e00d8148813b0a140a440998372052204ac0e3029102462448148811f0fdc0a4405f85c2017a043c3ed029102065ba814880fb33540a4407b83a6052203cc1e7029101de2f5814880d3067c0a4406585c208c202ac2e10675010e2dd8002805713440158045002e01a4028842d02ba05cc026848f0a7e0e7c36686ad17be016416d805c8057)) (q (ReplayFast.packedGroup 4 0x64104807c804700140e3808302d10086004801b804e00c40e384d2803300245998b39079e283a00bc031004d003e065800f0976042423b806a801f042406582c500d5002e2f18088800b016c001c02f0022002c017801106060004001802f004200240168005007a0b6c10a820b001e13b400d87f10046005c131400f801e006200dc1b509da1cd403c80690fe2055425f80970071003e18e800e800700bc008800300170c0c03b4003805200bc0088021000a000401e85f300060b6c181801a8007000c24e809b001609940f784a50b82167c0128211041e00ec023402582a2057c0928487097e0134200840307f20092014c001000a000c6718c8705b600a2001c067000500a60028187031200bc0088021007a0c0c00d809b005100be16e80048043001403f8009004205840e582dd09da1dbc16d8011025e05cc1468c85009100861838009005a001401e801985b605cc019833d00a2069c10b816a802f2d5c04d4005800a0162006c2d700b9001600c853b02e600ac0178021001200f424981c7002e0004002866900be018c338803706e211bc048817b001a035a01bc1c50d1a0574376402f838e08840294005801205cc00c802b000a01ec021805c800b0454037857d000a33240ae8a26804300240b9801117b2012400881730032) (q (ReplayFast.packedGroup 3 0x5cc045808d0026005200ec005023e073c02c401b82120002004c00900ca016a00cc27100b5005e5e0805a80270ee4004400780620022001c32300b5000602d8003000e041400040078012005c0428001806a0004002801c800300240008031000a009c0e7804f00b605cc01583290b8a0a8402c4001800200140e3808302d201c400f84d301ee04e42c785788003099400f80090036002402d8007000a000464381cf02e6004c0f58011008a14a45e08056802707a40418012800f00240118031008200840008475000a073c1078007018a032404981d9089a049c0f5805b035a00440a6849519c617c4183830307d6) (ReplayFast.packedGroup 2 0x4f000600d40b980010032005c00680108007013c002810502e6003c042800300e60174004828e8007000c0054001800a000424e801b000d000600e8005000204240b9828f00da013a003c01d000e004a000c007000a000426981cf0027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17847 : (runProg 6 (evenMask 217) (s17847,get4 s17847 0) p17847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h112 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u96 := (R u128 (R u126 (R u112 Z3306 112) 126) 128)
  have good : Claims4 f s17847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5092 u78 78) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z6959,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,Z2034,Z3320⟩,⟨⟨(R u84 Z184 84),(R Z5267 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1280,(R Z7315 u16 16),Z1280,Z1280⟩,(R u107 Z2238 107),Z3654⟩,⟨⟨Z387,(R Z5610 u96 96),Z387,Z387⟩,⟨Z1518,Z7607,Z1518,Z1518⟩,(R u49 Z2526 49),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R u92 Z594 92),Z6474,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u107 Z1828 107),Z2841,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5120 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1064 u23 23),(R Z7060 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,Z2065,Z3437⟩,⟨⟨Z267,(R (R Z5513 u23 23) u87 87),Z267,Z267⟩,⟨Z1317,(R (R Z7349 u16 16) u118 118),Z1317,Z1317⟩,(R u45 Z2298 45),Z3716⟩,⟨⟨(R u1 Z423 1),(R (R Z5671 u96 96) u127 127),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1575,Z7675,Z1575,Z1575⟩,(R u49 Z2578 49),(R (R Z4178 u78 78) u124 124)⟩,⟨⟨(R u109 Z663 109),(R Z6767 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1870,(R u113 Z2928 113),Z4831⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5154 u78 78) u96 96) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1106 30),(R Z7183 u16 16),(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u45 (R u43 Z2103 43) 45),Z3496⟩,⟨⟨Z318,(R (R (R Z5538 u23 23) u87 87) u120 120),Z318,Z318⟩,⟨(R Z1383 u28 28),(R Z7389 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2334 45),Z3811⟩,⟨⟨Z499,(R Z5768 u96 96),Z499,Z499⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z7810,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R Z2651 u20 20),(R (R (R Z4381 u23 23) u87 87) u96 96)⟩,⟨⟨(R Z773 u111 111),Z6824,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u109 Z1930 109),(R Z2996 u124 124),Z4924⟩⟩,⟨⟨⟨Z139,(R (R Z5226 u23 23) u87 87),Z139,Z139⟩,⟨(R (R Z1145 u94 94) u118 118),Z7246,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,(R Z2204 u110 110),Z3575⟩,⟨⟨Z360,(R (R (R Z5574 u23 23) u87 87) u124 124),Z360,Z360⟩,⟨Z1466,Z7466,Z1466,Z1466⟩,(R u113 Z2507 113),Z3861⟩,⟨⟨(R u107 Z545 107),(R Z6249 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1772,Z2746,(R Z4556 u96 96)⟩,⟨⟨Z883,(R Z6885 u16 16),Z883,Z883⟩,(R (R Z1990 u110 110) u118 118),(R u45 Z3119 45),(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z6977,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R Z2044 u111 111),Z3328⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5421 u23 23) u87 87) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1292,(R Z7324 u16 16),Z1292,Z1292⟩,(R u43 Z2244 43),Z3672⟩,⟨⟨Z394,(R (R Z5616 u96 96) u127 127),Z394,Z394⟩,⟨(R u30 Z1524 30),Z7635,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u49 Z2531 49),(R Z4036 u120 120)⟩,⟨⟨(R u92 Z605 92),Z6678,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1840,Z2847,(R (R Z4799 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5130 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1089 u87 87),(R Z7066 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R Z2075 u48 48),Z3454⟩,⟨⟨Z285,(R (R (R Z5518 u23 23) u87 87) u124 124),Z285,Z285⟩,⟨(R u92 Z1335 92),(R Z7372 u16 16),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u45 Z2308 45),Z3733⟩,⟨⟨(R u65 Z446 65),(R Z5710 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1582,Z7680,Z1582,Z1582⟩,(R u113 Z2602 113),(R (R Z4197 u23 23) u87 87)⟩,⟨⟨(R u30 Z690 30),(R Z6776 u16 16),(R u30 Z690 30),(R u30 Z690 30)⟩,Z1877,Z2946,Z4852⟩⟩,⟨⟨⟨Z88,(R Z5165 u78 78),Z88,Z88⟩,⟨Z1111,Z7191,Z1111,Z1111⟩,(R u109 (R u107 Z2139 107) 109),Z3505⟩,⟨⟨Z333,(R (R (R Z5543 u23 23) u87 87) u96 96),Z333,Z333⟩,⟨(R u92 Z1389 92),Z7426,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3823⟩,⟨⟨(R Z506 u78 78),(R (R Z5778 u96 96) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7834,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2675 u120 120) u124 124),(R (R (R Z4408 u23 23) u87 87) u120 120)⟩,⟨⟨Z808,Z6858,Z808,Z808⟩,Z1950,(R u43 Z3018 43),(R (R Z4968 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5231 u23 23) u87 87) u120 120),Z159,Z159⟩,⟨Z1217,Z7285,Z1217,Z1217⟩,(R u43 Z2214 43),Z3599⟩,⟨⟨Z369,Z5589,Z369,Z369⟩,⟨Z1477,(R Z7475 u118 118),Z1477,Z1477⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨(R u107 Z554 107),Z6306,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1779,(R Z2759 u62 62),(R (R Z4578 u96 96) u124 124)⟩,⟨⟨Z908,(R Z6917 u16 16),Z908,Z908⟩,(R (R Z1995 u110 110) u118 118),(R u126 (R u109 Z3139 109) 126),(R Z5012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z7018 u118 118),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,Z2049,Z3359⟩,⟨⟨(R u65 Z227 65),(R (R Z5425 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1302,(R Z7335 u16 16),Z1302,Z1302⟩,(R u43 Z2251 43),Z3684⟩,⟨⟨Z399,(R Z5634 u120 120),Z399,Z399⟩,⟨(R u30 Z1531 30),Z7664,(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R u113 Z2552 113),Z4088⟩,⟨⟨Z613,Z6719,Z613,Z613⟩,Z1850,Z2856,(R (R Z4815 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5137 u78 78) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1094 u87 87),Z7158,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2082,Z3464⟩,⟨⟨(R Z294 u78 78),(R (R Z5526 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1343,(R Z7378 u16 16),Z1343,Z1343⟩,(R u45 Z2312 45),Z3765⟩,⟨⟨Z460,(R Z5728 u120 120),Z460,Z460⟩,⟨Z1591,(R Z7727 u118 118),Z1591,Z1591⟩,(R u113 Z2613 113),Z4202⟩,⟨⟨(R Z747 u16 16),Z6788,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1887,(R Z2968 u62 62),(R Z4910 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5182 u78 78) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1115 30),Z7200,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2175,Z3525⟩,⟨⟨(R Z349 u87 87),(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1393 92),(R Z7430 u118 118),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u128 (R u112 Z2481 112) 128),Z3830⟩,⟨⟨(R Z510 u78 78),Z5978,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1743,(R u49 Z2692 49),(R Z4474 u96 96)⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z6863,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z1964,Z3054,(R (R Z4973 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5238,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1227 u20 20),(R Z7299 u16 16),(R Z1227 u20 20),(R Z1227 u20 20)⟩,(R u43 Z2224 43),Z3614⟩,⟨⟨(R Z377 u16 16),(R Z5597 u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1507,Z7481,Z1507,Z1507⟩,(R u113 Z2516 113),Z3880⟩,⟨⟨Z565,Z6406,Z565,Z565⟩,Z1784,Z2793,(R (R Z4588 u96 96) u127 127)⟩,⟨⟨Z926,(R Z6927 u16 16),Z926,Z926⟩,Z2018,(R u128 (R u126 Z3185 126) 128),(R (R Z5017 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5115 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1034 84),(R Z7031 u118 118),(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2055,Z3432⟩,⟨⟨(R u65 Z237 65),(R (R Z5509 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R Z7340 u16 16),Z1307,Z1307⟩,(R u107 Z2272 107),Z3708⟩,⟨⟨Z404,(R Z5664 u96 96),Z404,Z404⟩,⟨(R (R u30 Z1543 30) u62 62),(R Z7669 u118 118),(R (R u30 Z1543 30) u62 62),(R (R u30 Z1543 30) u62 62)⟩,(R Z2574 u118 118),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u45 Z634 45),Z6736,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1859,(R Z2866 u64 64),Z4826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5148 u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1100 30),(R Z7175 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u112 Z2090 112),Z3489⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5532 u23 23) u87 87) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1353,(R (R Z7384 u16 16) u118 118),Z1353,Z1353⟩,(R u109 Z2325 109),Z3774⟩,⟨⟨Z478,(R (R Z5757 u96 96) u120 120),Z478,Z478⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z7804 u118 118),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,Z2626,(R (R Z4377 u23 23) u87 87)⟩,⟨⟨Z758,Z6812,Z758,Z758⟩,(R u45 Z1892 45),(R u126 Z2989 126),(R (R Z4917 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5222 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R Z7234 u118 118),Z1133,Z1133⟩,Z2197,Z3553⟩,⟨⟨Z354,(R (R Z5560 u23 23) u87 87),Z354,Z354⟩,⟨(R u92 Z1442 92),Z7442,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u49 Z2499 49),Z3854⟩,⟨⟨(R u43 Z521 43),Z6174,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1768,(R u113 Z2720 113),Z4532⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6871,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1970,(R (R Z3077 u28 28) u64 64),Z4980⟩⟩,⟨⟨⟨Z176,(R Z5246 u127 127),Z176,Z176⟩,⟨Z1255,(R Z7305 u16 16),Z1255,Z1255⟩,(R u107 Z2229 107),Z3620⟩,⟨⟨Z382,(R Z5604 u120 120),Z382,Z382⟩,⟨(R Z1514 u94 94),Z7554,(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2522,Z3884⟩,⟨⟨(R Z589 u28 28),Z6430,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u107 Z1815 107),(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4692 u127 127)⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z6934,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z2023,(R Z3235 u64 64),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z6967 u118 118),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,Z2035,Z3322⟩,⟨⟨(R u84 Z186 84),(R (R Z5418 u23 23) u87 87),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1281,(R Z7317 u16 16),Z1281,Z1281⟩,(R u107 Z2239 107),Z3656⟩,⟨⟨Z390,(R Z5611 u96 96),Z390,Z390⟩,⟨(R u30 Z1520 30),(R Z7608 u118 118),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u49 Z2528 49),Z4008⟩,⟨⟨(R u92 Z597 92),(R Z6478 u118 118),(R u92 Z597 92),(R u92 Z597 92)⟩,(R u107 Z1830 107),Z2843,(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5123 u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1065 u23 23),(R Z7062 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2068,Z3439⟩,⟨⟨Z276,(R (R Z5514 u23 23) u87 87),Z276,Z276⟩,⟨(R u30 Z1324 30),(R Z7350 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u45 Z2300 45),Z3719⟩,⟨⟨(R u65 Z434 65),(R (R Z5704 u120 120) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1576,Z7676,Z1576,Z1576⟩,(R u49 Z2579 49),(R (R Z4186 u78 78) u127 127)⟩,⟨⟨(R u109 Z664 109),(R Z6771 u16 16),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1874,(R u113 Z2934 113),(R Z4834 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5156 u78 78) u96 96) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z7185 u16 16),Z1108,Z1108⟩,(R u45 (R u43 Z2114 43) 45),Z3498⟩,⟨⟨Z328,(R (R (R Z5539 u23 23) u87 87) u124 124),Z328,Z328⟩,⟨(R Z1384 u28 28),(R (R Z7392 u16 16) u118 118),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2336 45),Z3813⟩,⟨⟨Z500,(R (R Z5770 u96 96) u120 120),Z500,Z500⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7812 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2653 u20 20),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨(R Z774 u111 111),(R Z6825 u118 118),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u109 Z1931 109),Z2999,(R (R Z4952 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5227 u23 23) u87 87),Z141,Z141⟩,⟨(R (R Z1146 u94 94) u118 118),Z7267,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R Z2206 u110 110),Z3578⟩,⟨⟨Z363,(R (R (R Z5576 u23 23) u87 87) u127 127),Z363,Z363⟩,⟨(R u30 Z1467 30),Z7469,(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u113 Z2508 113),Z3862⟩,⟨⟨(R u107 Z547 107),(R Z6270 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1774,(R Z2755 u62 62),(R Z4561 u96 96)⟩,⟨⟨(R Z904 u20 20),Z6889,(R Z904 u20 20),(R Z904 u20 20)⟩,(R Z1991 u110 110),(R u45 Z3121 45),(R Z4992 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z6978 u118 118),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R Z2046 u111 111),Z3339⟩,⟨⟨(R u65 Z221 65),(R (R Z5422 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1293,(R Z7326 u16 16),Z1293,Z1293⟩,(R u43 Z2245 43),Z3675⟩,⟨⟨Z395,Z5618,Z395,Z395⟩,⟨(R u30 Z1525 30),Z7637,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u49 Z2532 49),(R Z4048 u127 127)⟩,⟨⟨(R u92 Z607 92),(R Z6690 u118 118),(R u92 Z607 92),(R u92 Z607 92)⟩,Z1841,Z2850,Z4805⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5131 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1090 u87 87),Z7077,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2076,Z3458⟩,⟨⟨Z286,(R (R (R Z5520 u23 23) u87 87) u127 127),Z286,Z286⟩,⟨(R u92 Z1336 92),(R (R Z7373 u16 16) u118 118),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u45 Z2309 45),Z3737⟩,⟨⟨(R u65 Z449 65),(R (R Z5713 u96 96) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1584,(R Z7682 u118 118),Z1584,Z1584⟩,(R u113 Z2603 113),(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R Z693 u16 16),(R Z6777 u16 16),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1884,Z2949,(R Z4855 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5171 u78 78) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1112 30),Z7194,(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u109 (R u107 Z2140 107) 109),Z3506⟩,⟨⟨Z335,(R (R (R Z5544 u23 23) u87 87) u96 96),Z335,Z335⟩,⟨(R u92 Z1390 92),Z7427,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3826⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5785 u96 96) u120 120) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7837 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2681,(R (R (R Z4412 u23 23) u87 87) u124 124)⟩,⟨⟨(R u112 Z810 112),(R Z6859 u118 118),(R u112 Z810 112),(R u112 Z810 112)⟩,Z1955,(R u107 Z3041 107),(R (R (R Z4969 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5234 u23 23) u87 87) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1221,(R Z7294 u16 16),Z1221,Z1221⟩,(R u43 Z2216 43),Z3601⟩,⟨⟨Z372,Z5590,Z372,Z372⟩,⟨Z1503,Z7476,Z1503,Z1503⟩,(R u113 Z2512 113),Z3868⟩,⟨⟨(R u107 Z556 107),(R Z6334 u118 118),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1780,(R Z2760 u62 62),(R (R Z4585 u96 96) u127 127)⟩,⟨⟨(R u84 Z920 84),(R Z6920 u16 16),(R u84 Z920 84),(R u84 Z920 84)⟩,Z2006,(R u126 (R u109 Z3141 109) 126),(R Z5013 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1031 84),Z7022,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2050,Z3392⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5427 u23 23) u87 87) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1304,(R Z7337 u16 16),Z1304,Z1304⟩,(R u43 Z2252 43),Z3691⟩,⟨⟨Z400,(R (R Z5649 u120 120) u127 127),Z400,Z400⟩,⟨(R u30 Z1533 30),Z7665,(R u30 Z1533 30),(R u30 Z1533 30)⟩,(R u113 Z2556 113),(R Z4108 u120 120)⟩,⟨⟨Z618,Z6725,Z618,Z618⟩,Z1853,Z2859,(R (R (R Z4816 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5138 u78 78) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z7160,Z1095,Z1095⟩,(R u112 Z2084 112),Z3465⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5528 u23 23) u87 87) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1347 92),(R (R Z7379 u16 16) u118 118),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u109 Z2322 109),Z3767⟩,⟨⟨Z471,(R Z5737 u127 127),Z471,Z471⟩,⟨Z1610,Z7797,Z1610,Z1610⟩,(R u113 Z2614 113),Z4338⟩,⟨⟨(R Z748 u16 16),(R Z6789 u118 118),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1888,(R Z2972 u62 62),(R (R Z4911 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5189 u78 78) u120 120) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z7210,Z1122,Z1122⟩,Z2176,Z3545⟩,⟨⟨(R Z350 u87 87),(R (R (R (R Z5550 u23 23) u87 87) u96 96) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1395 92),Z7431,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3831⟩,⟨⟨(R Z511 u78 78),Z6006,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1744,(R u49 Z2693 49),(R Z4514 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6865 u118 118),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1965,(R Z3073 u64 64),(R (R (R Z4975 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨Z172,Z5240,Z172,Z172⟩,⟨(R u84 Z1239 84),(R Z7301 u16 16),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u43 Z2225 43),Z3615⟩,⟨⟨(R Z379 u16 16),(R Z5598 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1509,(R Z7483 u118 118),Z1509,Z1509⟩,(R u113 Z2517 113),Z3881⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z6418,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u43 Z1789 43),Z2795,Z4592⟩,⟨⟨Z934,(R (R Z6928 u16 16) u118 118),Z934,Z934⟩,Z2020,(R u126 (R (R (R Z3209 u94 94) u110 110) u118 118) 126),(R (R Z5018 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5116 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z7048,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,Z2056,Z3433⟩,⟨⟨(R u65 Z239 65),(R (R Z5510 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1312 30),(R Z7341 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u112 (R u107 Z2273 107) 112),Z3710⟩,⟨⟨Z405,(R Z5665 u96 96),Z405,Z405⟩,⟨(R (R u30 Z1544 30) u62 62),Z7670,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,Z2575,(R Z4146 u78 78)⟩,⟨⟨(R u109 Z657 109),Z6742,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1862,(R u49 Z2902 49),Z4827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5150 u78 78) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,(R Z7177 u16 16),Z1102,Z1102⟩,(R u112 Z2093 112),Z3491⟩,⟨⟨Z300,(R (R Z5533 u23 23) u87 87),Z300,Z300⟩,⟨(R Z1358 u94 94),(R Z7385 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2326 109),Z3794⟩,⟨⟨Z488,(R Z5761 u96 96),Z488,Z488⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),Z7805,(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,Z2628,(R (R Z4378 u23 23) u87 87)⟩,⟨⟨Z764,(R Z6814 u118 118),Z764,Z764⟩,(R u109 Z1918 109),(R u126 Z2990 126),(R (R Z4918 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5223 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u94 94),Z7240,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2201,Z3555⟩,⟨⟨Z356,(R (R (R Z5565 u23 23) u87 87) u127 127),Z356,Z356⟩,⟨(R u92 (R u84 Z1447 84) 92),Z7463,(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,(R u49 Z2500 49),Z3858⟩,⟨⟨(R u43 Z522 43),Z6182,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1769,(R u113 Z2725 113),(R Z4540 u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6872,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1973,(R (R Z3078 u28 28) u64 64),(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5247,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1258,(R Z7312 u16 16),Z1258,Z1258⟩,(R u107 Z2230 107),Z3635⟩,⟨⟨Z383,(R Z5607 u127 127),Z383,Z383⟩,⟨(R Z1515 u94 94),Z7570,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2523 49),Z3885⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z6434 u118 118),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u107 Z1818 107),(R (R Z2836 u87 87) u120 120),(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R Z960 u20 20),Z6940,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2026,(R Z3236 u64 64),(R Z5062 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1022 84),Z6975,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2041,Z3324⟩,⟨⟨(R u84 Z187 84),(R (R Z5419 u23 23) u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1286,(R Z7320 u16 16),Z1286,Z1286⟩,(R u107 Z2240 107),Z3658⟩,⟨⟨Z391,(R (R Z5613 u96 96) u120 120),Z391,Z391⟩,⟨(R u30 Z1521 30),(R Z7619 u118 118),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u49 Z2529 49),(R Z4012 u96 96)⟩,⟨⟨Z602,Z6482,Z602,Z602⟩,Z1833,Z2844,(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5126 u78 78) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z7063 u16 16),Z1076,Z1076⟩,Z2072,Z3451⟩,⟨⟨Z277,(R (R Z5515 u23 23) u87 87),Z277,Z277⟩,⟨(R u30 Z1325 30),(R Z7351 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u45 Z2306 45),Z3722⟩,⟨⟨(R u65 Z437 65),(R Z5708 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1578,(R Z7678 u118 118),Z1578,Z1578⟩,(R u49 Z2588 49),(R (R Z4187 u78 78) u127 127)⟩,⟨⟨(R Z665 u78 78),(R Z6773 u16 16),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1875,(R u113 Z2937 113),(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5162 u78 78) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1109 30),(R Z7186 u16 16),(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u45 (R u43 Z2115 43) 45),Z3500⟩,⟨⟨Z330,(R (R (R Z5541 u23 23) u87 87) u127 127),Z330,Z330⟩,⟨(R Z1385 u28 28),Z7411,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2338 45),Z3817⟩,⟨⟨Z501,(R (R Z5773 u96 96) u127 127),Z501,Z501⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7823 u118 118),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2654 u20 20),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨(R Z775 u111 111),Z6833,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1939,(R u43 Z3005 43),(R (R Z4966 u23 23) u87 87)⟩⟩,⟨⟨⟨Z146,(R (R Z5228 u23 23) u87 87),Z146,Z146⟩,⟨(R (R Z1147 u94 94) u118 118),Z7278,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R u43 Z2212 43),Z3579⟩,⟨⟨Z365,(R (R (R (R Z5583 u23 23) u87 87) u120 120) u127 127),Z365,Z365⟩,⟨(R u30 Z1468 30),(R Z7470 u118 118),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u113 Z2509 113),Z3863⟩,⟨⟨(R u107 Z548 107),Z6298,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1775,(R Z2756 u62 62),(R Z4563 u96 96)⟩,⟨⟨(R Z905 u20 20),Z6895,(R Z905 u20 20),(R Z905 u20 20)⟩,(R (R Z1993 u110 110) u118 118),(R Z3127 u62 62),(R Z5002 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1028 84),Z6979,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R Z2047 u111 111),Z3351⟩,⟨⟨(R u65 Z225 65),(R (R Z5423 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1299,(R Z7327 u16 16),Z1299,Z1299⟩,(R u43 Z2246 43),Z3680⟩,⟨⟨Z396,(R Z5621 u120 120),Z396,Z396⟩,⟨(R u30 Z1527 30),Z7661,(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R u113 Z2550 113),Z4080⟩,⟨⟨(R u92 Z608 92),Z6713,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1847,Z2852,(R (R Z4813 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5134 u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1091 u87 87),Z7112,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u112 Z2077 112),Z3460⟩,⟨⟨Z289,(R (R Z5521 u23 23) u87 87),Z289,Z289⟩,⟨(R u92 Z1337 92),(R Z7374 u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u45 Z2310 45),Z3756⟩,⟨⟨Z455,(R (R Z5716 u96 96) u127 127),Z455,Z455⟩,⟨Z1585,(R Z7683 u118 118),Z1585,Z1585⟩,(R u113 Z2604 113),(R (R Z4199 u23 23) u87 87)⟩,⟨⟨Z724,Z6781,Z724,Z724⟩,Z1885,Z2960,(R Z4859 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5174 u78 78) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1113 30),Z7196,(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u109 (R u107 Z2141 107) 109),Z3517⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5545 u23 23) u87 87) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1391 92),Z7428,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u128 (R u112 Z2478 112) 128),Z3828⟩,⟨⟨(R Z508 u78 78),(R (R Z5859 u120 120) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1731,(R Z7843 u118 118),Z1731,Z1731⟩,(R u49 Z2682 49),(R (R (R Z4420 u23 23) u87 87) u127 127)⟩,⟨⟨(R u112 Z812 112),Z6860,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1956,(R u107 Z3045 107),(R (R Z4970 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5236,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z7295 u16 16),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,(R u43 Z2222 43),Z3602⟩,⟨⟨(R Z374 u16 16),Z5591,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1504,(R Z7479 u118 118),Z1504,Z1504⟩,(R u113 Z2513 113),Z3870⟩,⟨⟨(R u107 Z557 107),Z6350,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1781,Z2787,(R (R Z4586 u96 96) u127 127)⟩,⟨⟨(R u84 Z921 84),(R Z6924 u16 16),(R u84 Z921 84),(R u84 Z921 84)⟩,Z2015,(R u109 Z3150 109),(R Z5014 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z7023 u118 118),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,Z2052,Z3393⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5428 u23 23) u87 87) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1305,(R Z7338 u16 16),Z1305,Z1305⟩,(R u112 (R u107 Z2269 107) 112),Z3694⟩,⟨⟨Z401,(R Z5653 u96 96),Z401,Z401⟩,⟨(R u30 Z1536 30),Z7667,(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R u113 Z2557 113),(R Z4120 u127 127)⟩,⟨⟨(R u45 Z622 45),(R Z6727 u118 118),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1856,(R Z2864 u64 64),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5145 u78 78) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1097 30),(R Z7173 u16 16),(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R u112 Z2086 112),Z3467⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5529 u23 23) u87 87) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1348 92),(R Z7380 u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u109 Z2323 109),Z3771⟩,⟨⟨Z472,(R (R Z5749 u120 120) u127 127),Z472,Z472⟩,⟨(R (R Z1619 u87 87) u96 96),Z7800,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2616 113),(R Z4355 u120 120)⟩,⟨⟨(R Z749 u16 16),Z6800,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1889,(R u126 Z2978 126),(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5191 u78 78) u124 124) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1124,Z7222,Z1124,Z1124⟩,Z2177,Z3546⟩,⟨⟨(R Z351 u87 87),(R (R Z5553 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1412,Z7436,Z1412,Z1412⟩,(R u49 Z2490 49),Z3842⟩,⟨⟨Z512,Z6050,Z512,Z512⟩,Z1754,(R u113 Z2718 113),Z4520⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6869,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1967,(R (R Z3074 u28 28) u64 64),(R (R (R Z4976 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5243 u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z7303 u16 16) u118 118),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u107 Z2226 107),Z3616⟩,⟨⟨Z380,Z5599,Z380,Z380⟩,⟨Z1510,Z7543,Z1510,Z1510⟩,(R u113 Z2518 113),Z3882⟩,⟨⟨(R Z587 u16 16),Z6422,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u43 Z1792 43),(R Z2813 u23 23),(R Z4608 u120 120)⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z6929 u16 16),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,Z2021,(R Z3232 u64 64),(R (R Z5020 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5117 u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1038 84),(R Z7056 u16 16),(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z2059,Z3434⟩,⟨⟨Z247,(R (R (R Z5511 u23 23) u87 87) u96 96),Z247,Z247⟩,⟨(R u30 Z1313 30),(R Z7345 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u112 (R u107 Z2275 107) 112),Z3712⟩,⟨⟨Z406,(R Z5666 u96 96),Z406,Z406⟩,⟨Z1572,Z7673,Z1572,Z1572⟩,(R u49 Z2576 49),(R Z4148 u78 78)⟩,⟨⟨(R u109 Z659 109),Z6758,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1864,(R u49 Z2911 49),(R Z4828 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5151 u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1103 30),(R Z7180 u16 16),(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R Z2098 u120 120),Z3493⟩,⟨⟨Z309,(R (R Z5535 u23 23) u87 87),Z309,Z309⟩,⟨Z1360,(R Z7386 u16 16),Z1360,Z1360⟩,(R u109 Z2327 109),Z3800⟩,⟨⟨Z489,(R (R Z5764 u96 96) u120 120),Z489,Z489⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z7808 u118 118),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,Z2633,(R (R Z4379 u23 23) u87 87)⟩,⟨⟨Z767,Z6822,Z767,Z767⟩,(R u109 Z1924 109),(R u126 Z2991 126),(R (R Z4920 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5224 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1143 u94 94) u118 118),Z7242,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R Z2202 u110 110),Z3559⟩,⟨⟨Z357,(R (R Z5566 u23 23) u87 87),Z357,Z357⟩,⟨(R u92 (R u84 Z1453 84) 92),(R Z7464 u118 118),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,(R u49 Z2505 49),Z3859⟩,⟨⟨(R u43 Z531 43),Z6190,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1770,(R u113 Z2726 113),(R Z4550 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6874 u118 118),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1976,Z3105,Z4984⟩⟩,⟨⟨⟨Z178,(R Z5257 u127 127),Z178,Z178⟩,⟨Z1261,(R Z7313 u16 16),Z1261,Z1261⟩,(R u107 Z2232 107),Z3641⟩,⟨⟨Z385,(R Z5608 u96 96),Z385,Z385⟩,⟨(R Z1516 u94 94),Z7572,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2524 49),Z3886⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6442,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R u107 Z1819 107),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z4737 u23 23) u87 87)⟩,⟨⟨(R u84 Z970 84),Z6941,(R u84 Z970 84),(R u84 Z970 84)⟩,Z2029,Z3237,(R (R Z5063 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z6976,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R Z2043 u111 111),Z3325⟩,⟨⟨Z189,(R (R Z5420 u23 23) u87 87),Z189,Z189⟩,⟨Z1287,(R Z7321 u16 16),Z1287,Z1287⟩,(R (R u107 Z2241 107) u111 111),Z3671⟩,⟨⟨Z393,(R (R Z5614 u96 96) u124 124),Z393,Z393⟩,⟨(R u30 Z1522 30),Z7620,(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u49 Z2530 49),Z4016⟩,⟨⟨(R u92 Z603 92),(R Z6674 u118 118),(R u92 Z603 92),(R u92 Z603 92)⟩,Z1837,Z2846,Z4771⟩⟩,⟨⟨⟨Z35,(R (R Z5128 u78 78) u96 96),Z35,Z35⟩,⟨Z1077,(R Z7065 u16 16),Z1077,Z1077⟩,(R Z2074 u48 48),Z3452⟩,⟨⟨Z283,(R (R (R Z5517 u23 23) u87 87) u120 120),Z283,Z283⟩,⟨(R u30 Z1326 30),(R Z7371 u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u45 Z2307 45),Z3724⟩,⟨⟨(R u65 Z440 65),(R Z5709 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1579,Z7679,Z1579,Z1579⟩,(R u49 Z2591 49),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R u30 Z688 30),(R Z6774 u16 16),(R u30 Z688 30),(R u30 Z688 30)⟩,Z1876,Z2942,Z4851⟩⟩,⟨⟨⟨Z87,(R (R Z5164 u78 78) u127 127),Z87,Z87⟩,⟨(R u30 Z1110 30),Z7190,(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R u109 (R u107 Z2129 107) 109),Z3501⟩,⟨⟨Z331,(R (R (R Z5542 u23 23) u87 87) u96 96),Z331,Z331⟩,⟨(R u92 Z1387 92),(R Z7419 u118 118),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3822⟩,⟨⟨Z505,(R (R Z5775 u96 96) u120 120),Z505,Z505⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7833 u118 118),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u84 Z2664 84),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R Z776 u111 111),Z6857,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1943,(R u43 Z3009 43),(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨Z154,(R (R Z5229 u23 23) u87 87),Z154,Z154⟩,⟨Z1201,Z7280,Z1201,Z1201⟩,(R u43 Z2213 43),Z3598⟩,⟨⟨Z366,(R (R (R (R Z5585 u23 23) u87 87) u124 124) u127 127),Z366,Z366⟩,⟨(R u30 Z1471 30),Z7474,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u113 Z2510 113),Z3864⟩,⟨⟨(R u107 Z551 107),Z6302,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1778,Z2757,(R (R Z4576 u96 96) u120 120)⟩,⟨⟨(R Z906 u20 20),Z6911,(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R Z1994 u110 110) u118 118),(R u126 (R u109 Z3137 109) 126),(R Z5011 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z7010,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R Z2048 u111 111),Z3357⟩,⟨⟨(R u65 Z226 65),(R (R Z5424 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R (R Z7328 u16 16) u118 118),Z1301,Z1301⟩,(R u43 Z2250 43),Z3683⟩,⟨⟨Z397,(R Z5624 u127 127),Z397,Z397⟩,⟨(R u30 Z1530 30),(R Z7663 u118 118),(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u113 Z2551 113),(R Z4082 u96 96)⟩,⟨⟨(R u92 Z610 92),(R Z6715 u16 16),(R u92 Z610 92),(R u92 Z610 92)⟩,Z1849,Z2853,(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5135 u78 78) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,Z7149,Z1093,Z1093⟩,(R u112 Z2080 112),Z3463⟩,⟨⟨Z292,(R (R (R Z5522 u23 23) u87 87) u96 96),Z292,Z292⟩,⟨Z1342,(R Z7377 u16 16),Z1342,Z1342⟩,(R u45 Z2311 45),Z3763⟩,⟨⟨Z459,(R Z5724 u127 127),Z459,Z459⟩,⟨Z1588,Z7720,Z1588,Z1588⟩,(R u113 Z2612 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R Z746 u16 16),Z6786,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1886,Z2962,(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5177 u78 78) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z7197,Z1114,Z1114⟩,Z2155,Z3519⟩,⟨⟨Z348,(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120),Z348,Z348⟩,⟨(R u92 Z1392 92),Z7429,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u128 (R u112 Z2480 112) 128),Z3829⟩,⟨⟨Z509,Z5903,Z509,Z509⟩,Z1742,(R u49 Z2688 49),Z4428⟩,⟨⟨(R u112 Z821 112),Z6861,(R u112 Z821 112),(R u112 Z821 112)⟩,Z1962,(R (R Z3047 u124 124) u127 127),(R (R Z4972 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5237 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1224 u20 20) u23 23),(R Z7296 u16 16),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,(R u43 Z2223 43),Z3613⟩,⟨⟨(R Z375 u16 16),(R Z5594 u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1506,Z7480,Z1506,Z1506⟩,(R u113 Z2515 113),Z3875⟩,⟨⟨(R u107 Z558 107),Z6402,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1782,Z2790,(R (R Z4587 u96 96) u127 127)⟩,⟨⟨(R u84 Z922 84),(R Z6926 u16 16),(R u84 Z922 84),(R u84 Z922 84)⟩,Z2017,(R u109 Z3151 109),(R Z5015 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z7027 u118 118),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,Z2053,Z3395⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5430 u23 23) u87 87) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1306,(R (R Z7339 u16 16) u118 118),Z1306,Z1306⟩,(R u107 Z2270 107),Z3707⟩,⟨⟨Z402,(R Z5662 u127 127),Z402,Z402⟩,⟨(R (R u30 Z1541 30) u62 62),Z7668,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,(R u113 Z2558 113),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u45 Z628 45),(R Z6732 u16 16),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1858,(R Z2865 u64 64),(R (R (R Z4825 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5147 u78 78) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R Z7174 u16 16),Z1099,Z1099⟩,Z2088,Z3488⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5531 u23 23) u87 87) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1349 92),(R Z7383 u16 16),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u109 Z2324 109),Z3773⟩,⟨⟨Z475,(R Z5754 u96 96),Z475,Z475⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z7803,(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,(R u113 Z2617 113),(R (R Z4372 u23 23) u87 87)⟩,⟨⟨Z753,Z6806,Z753,Z753⟩,Z1890,(R u126 Z2979 126),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5208 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z7232,Z1127,Z1127⟩,Z2178,Z3547⟩,⟨⟨Z353,(R (R (R Z5558 u23 23) u87 87) u127 127),Z353,Z353⟩,⟨(R u92 (R u84 Z1441 84) 92),Z7438,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,(R u49 Z2495 49),Z3849⟩,⟨⟨(R u43 Z519 43),Z6118,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1756,(R u113 Z2719 113),Z4524⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6870 u118 118),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1968,(R (R Z3075 u28 28) u64 64),(R (R (R Z4978 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5244 u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1254,(R Z7304 u16 16),Z1254,Z1254⟩,(R u107 Z2228 107),Z3619⟩,⟨⟨Z381,Z5601,Z381,Z381⟩,⟨(R Z1513 u94 94),Z7544,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2521 113),Z3883⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6426,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u43 Z1793 43),(R (R Z2834 u120 120) u127 127),(R Z4620 u127 127)⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z6933,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,Z2022,(R Z3234 u64 64),Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5119 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),(R Z7057 u16 16),(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2061,Z3436⟩,⟨⟨Z262,(R (R Z5512 u23 23) u87 87),Z262,Z262⟩,⟨(R u30 Z1314 30),(R Z7347 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2277 107),Z3715⟩,⟨⟨(R u1 Z414 1),(R (R Z5668 u96 96) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1573,(R Z7674 u118 118),Z1573,Z1573⟩,(R u49 Z2577 49),(R (R Z4176 u78 78) u120 120)⟩,⟨⟨(R u109 Z660 109),Z6759,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1866,(R u113 Z2921 113),Z4829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1104 30),(R Z7182 u16 16),(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2102,Z3495⟩,⟨⟨Z315,(R (R Z5536 u23 23) u87 87),Z315,Z315⟩,⟨Z1371,(R (R Z7388 u16 16) u118 118),Z1371,Z1371⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3810⟩,⟨⟨Z495,(R (R Z5767 u96 96) u127 127),Z495,Z495⟩,⟨(R u30 Z1627 30),Z7809,(R u30 Z1627 30),(R u30 Z1627 30)⟩,Z2645,(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R Z772 u111 111),Z6823,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u109 Z1925 109),Z2992,(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5225 u23 23) u87 87) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u118 118),(R Z7244 u118 118),(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R Z2203 u110 110),Z3572⟩,⟨⟨Z359,(R (R (R Z5573 u23 23) u87 87) u120 120),Z359,Z359⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z7465,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,(R u113 Z2506 113),Z3860⟩,⟨⟨(R u107 Z542 107),(R Z6242 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1771,(R Z2731 u118 118),(R Z4552 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6875,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1982,(R u45 Z3117 45),(R Z4987 u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5258 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1279,(R Z7314 u16 16),Z1279,Z1279⟩,(R u107 Z2234 107),Z3653⟩,⟨⟨Z386,(R Z5609 u96 96),Z386,Z386⟩,⟨(R Z1517 u94 94),(R Z7574 u118 118),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2525 49),(R Z3980 u78 78)⟩,⟨⟨Z592,Z6470,Z592,Z592⟩,(R u107 Z1827 107),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨(R u84 Z971 84),(R Z6942 u118 118),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2032,Z3318,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17847 ok17847)
