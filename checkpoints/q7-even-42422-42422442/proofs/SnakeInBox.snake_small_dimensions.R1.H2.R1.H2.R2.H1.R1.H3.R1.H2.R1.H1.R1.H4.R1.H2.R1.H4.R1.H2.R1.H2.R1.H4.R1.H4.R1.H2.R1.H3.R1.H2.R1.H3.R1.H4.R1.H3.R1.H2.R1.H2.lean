import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s14679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102261024309300) (lf 57349) (lf 57349)) (lf 26941189333009) (lf 7449944167) (lf 1080971125435793466)) (node (node (lf 10403045515) (lf 950356289404665892) (lf 10403045515) (lf 10403045515)) (lf 94905178124558541550665770) (lf 16175194289) (lf 954865381221548048)) (node (node (lf 12550627467) (lf 6494019602851450667020) (lf 12550627467) (lf 12550627467)) (lf 7969930299079227113608) (lf 3309861) (lf 954875276826345496)) (node (node (lf 128104984289447) (lf 8560081973902582349860) (lf 128104984289447) (lf 128104984289447)) (lf 12544200349672429731908) (lf 3277185) (lf 94564442816556))) (node (node (node (lf 2483101701) (lf 8855337975369133785142) (lf 2483101701) (lf 2483101701)) (lf 32439284424723) (lf 136904835915977) (lf 100059182202896)) (node (node (lf 9597698182) (lf 116010825252920) (lf 9597698182) (lf 9597698182)) (lf 34638576082975) (lf 16712130791) (lf 1080980466318344208)) (node (node (lf 88253503491431971867082756) (lf 882782497342455820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 936861435992506508) (lf 3227955) (lf 3490037790)) (node (node (lf 32438747488267) (lf 8560118003799113007142) (lf 32438747488267) (lf 32438747488267)) (lf 6510288981) (lf 13086605336) (lf 9150422824656682041388))) (node (node (node (lf 1006706695) (lf 9150512904345811009594) (lf 1006706695) (lf 1006706695)) (lf 33538930286629) (lf 16040943787) (lf 92365419511824)) (node (node (lf 10035389073414974177288) (lf 7674593206973476683784) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1663171) (lf 1949886) (lf 94561087356952)) (node (node (lf 88859811120682653817520134) (lf 882783596854083598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1712209) (lf 3195205) (lf 1116994970222805022)) (node (node (lf 26941055131685) (lf 6789203556619568693296) (lf 26941055131685) (lf 26941055131685)) (lf 1007643) (lf 136352529055774) (lf 1116987273641721900))) (node (node (node (lf 79791760605869320014209030) (lf 1080976068271931468) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 31339772813353) (lf 16175194319) (lf 136347495284752)) (node (node (lf 3691192343) (lf 1071931485487333384) (lf 3691192343) (lf 3691192343)) (lf 57729796874309) (lf 3522833) (lf 112155286732824)) (node (node (lf 57728185999399) (lf 7674647256766074994708) (lf 57728185999399) (lf 57728185999399)) (lf 62127843418129) (lf 3195235) (lf 1080956277062221864)) (node (node (lf 26941189349415) (lf 936856480001851452) (lf 26941189349415) (lf 26941189349415)) (lf 876647) (lf 112163272884276) (lf 927853678659469358)))) (node (node (node (node (lf 1138821) (lf 954875276826345524) (lf 1138821) (lf 1138821)) (lf 62125695672337) (lf 16577798375) (lf 927853678659469379)) (node (node (lf 13624500363) (lf 950356289807319082) (lf 13624500363) (lf 13624500363)) (lf 102816351084699) (lf 16174948529) (lf 918844280247222288)) (node (node (lf 1220749) (lf 7674611223571009454092) (lf 1220749) (lf 1220749)) (lf 8560262142083443753096) (lf 3260711) (lf 1117024657037197336)) (node (node (lf 101716705222821) (lf 7674674287159932289060) (lf 101716705222821) (lf 101716705222821)) (lf 729159) (lf 13086605328) (lf 918828887084269612))) (node (node (node (lf 2483200005) (lf 9150503894947532996662) (lf 2483200005) (lf 2483200005)) (lf 92487031319405306755432466) (lf 136905372803241) (lf 131948911722512)) (node (node (lf 13825597574) (lf 6272523563778688778248) (lf 13825597574) (lf 13825597574)) (lf 1564859) (lf 16577781943) (lf 1117024657037197328)) (node (node (lf 95119098552453) (lf 666610814203101198) (lf 95119098552453) (lf 95119098552453)) (lf 100948774286038799349235726) (lf 3506487) (lf 100059182432286)) (node (node (lf 90068884532267570048622626) (lf 6567833617236861780010) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 6510288921) (lf 13087014936) (lf 7600977387255553949740))) (node (node (node (lf 10134560903) (lf 7600977402648716738632) (lf 10134560903) (lf 10134560903)) (lf 1499191) (lf 1925293) (lf 837764092583575568)) (node (node (lf 10134659219) (lf 7674611221371986198536) (lf 10134659219) (lf 10134659219)) (lf 97926681115941660810297348) (lf 3162371) (lf 900814488306286616)) (node (node (lf 126455112851590) (lf 7674728318260832927758) (lf 126455112851590) (lf 126455112851590)) (lf 44535523155985) (lf 3359055) (lf 131948912312350)) (node (node (lf 24741897609229) (lf 8560118009296671146032) (lf 24741897609229) (lf 24741897609229)) (lf 14094516378) (lf 878304193461829676) (lf 113254932578350))) (node (node (node (lf 109960357789828) (lf 9150666037728258162766) (lf 109960357789828) (lf 109960357789828)) (lf 66524279136281) (lf 1974385) (lf 113254932578320)) (node (node (lf 31337759285257) (lf 8781587002582412951560) (lf 31337759285257) (lf 31337759285257)) (lf 128106595147973) (lf 3375385) (lf 131948911951896)) (node (node (lf 57727649128485) (lf 6494001601647080685604) (lf 57727649128485) (lf 57727649128485)) (lf 62128917192721) (lf 3342697) (lf 837761896110571560)) (node (node (lf 26941189316623) (lf 1071971067906097212) (lf 26941189316623) (lf 26941189316623)) (lf 106994141370981130044981282) (lf 13087014964) (lf 954876376337989678)))) (node (node (node (node (lf 1204359) (lf 1117005965339246644) (lf 1204359) (lf 1204359)) (lf 91882494582086001678942224) (lf 16577781927) (lf 954876383787122766)) (node (node (lf 9887652990688889487364) (lf 950363986388828202) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 33539064504365) (lf 1990835) (lf 927853678659469328)) (node (node (lf 10551960982613777399822) (lf 6789194529629104635916) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8634004080183119200394) (lf 3244331) (lf 1116985074618007582)) (node (node (lf 128105521160329) (lf 1071946878650122276) (lf 128105521160329) (lf 128105521160329)) (lf 1777875) (lf 109964249595920) (lf 6863008545114027376684))) (node (node (node (lf 10000343173) (lf 7822320309438543102010) (lf 10000343173) (lf 10000343173)) (lf 133053390676114) (lf 1117024664621465768) (lf 116553869934608)) (node (node (lf 44531361898509) (lf 6493893499862860808200) (lf 44531361898509) (lf 44531361898509)) (lf 1564857) (lf 136905775456441) (lf 102258473943064)) (node (node (lf 11275640964) (lf 765690006005432334) (lf 11275640964) (lf 11275640964)) (lf 131405666967751) (lf 3178813) (lf 6442876958)) (node (node (lf 102815948431499) (lf 7674638261661448142890) (lf 102815948431499) (lf 102815948431499)) (lf 16711885013) (lf 13086605342) (lf 7822347323339725979692))) (node (node (node (lf 11208417415) (lf 1080973869248675912) (lf 11208417415) (lf 11208417415)) (lf 93696104703966975552176150) (lf 1679533) (lf 1116987273641295888)) (node (node (lf 46730922074131) (lf 8560081958509419560968) (lf 46730922074131) (lf 46730922074131)) (lf 954873085387358340) (lf 3252619) (lf 1080958476085461016)) (node (node (lf 26940786663461) (lf 6789140490831622602772) (lf 26940786663461) (lf 26940786663461)) (lf 62128917192783) (lf 3424599) (lf 6715389554328785485864)) (node (node (lf 33538393350157) (lf 1071953475719888944) (lf 33538393350157) (lf 33538393350157)) (lf 778319) (lf 1116999921515298860) (lf 136347495333934))) (node (node (node (lf 1006739467) (lf 950373879711924232) (lf 1006739467) (lf 1006739467)) (lf 11511308765289750364200) (lf 7584210993) (lf 136347495333904)) (node (node (lf 10330573028832560988168) (lf 7674485122781442850828) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114912455598217) (lf 3408159) (lf 100062001020952)) (node (node (lf 57728186064937) (lf 6494019616045590200356) (lf 57728186064937) (lf 57728186064937)) (lf 131955422773448) (lf 3252619) (lf 9150503887250951602216)) (node (lf 34637770743847) (lf 1990891) (lf 107214598307894) (lf 1117009263874179118)))) (node (node (node (node (lf 1597587) (lf 1117024657037197364) (lf 1597587) (lf 1597587)) (lf 16174686377) (lf 108807456308923179341512744) (lf 1117024662070427760)) (node (node (lf 25840603766799) (lf 1071972721200316458) (lf 25840603766799) (lf 25840603766799)) (lf 173726931255340) (lf 16644980948) (lf 1117004865827602448)) (node (node (lf 319523) (lf 8560081960708442816524) (lf 319523) (lf 319523)) (lf 14027432133) (lf 3244337) (lf 954857684640038942)) (node (node (lf 8560118009301034123400) (lf 792724797909237798) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 2023623) (lf 131954482479120) (lf 9150404810258172526636))) (node (node (node (lf 13221601413) (lf 7822338323837052616762) (lf 13221601413) (lf 13221601413)) (lf 31339638579221) (lf 1958123) (lf 774711497837576208)) (node (node (lf 26939175837705) (lf 738665109706276872) (lf 26939175837705) (lf 26939175837705)) (lf 565315) (lf 1121531562716496056) (lf 774711497837576216)) (node (node (lf 56628540203047) (lf 792711603769704462) (lf 56628540203047) (lf 56628540203047)) (lf 936862535504150670) (lf 3211583) (lf 1080963973643681822)) (node (node (lf 128654404575370) (lf 882798990016872490) (lf 128654404575370) (lf 128654404575370)) (lf 1007709) (lf 112163272884254) (lf 954857685445673004))) (node (node (node (lf 13745036271621) (lf 8855365009061525962828) (lf 13745036271621) (lf 13745036271621)) (lf 105015642841255) (lf 13503521126143666995246) (lf 113254932529168)) (node (node (lf 14295408787) (lf 8560117987306438590472) (lf 14295408787) (lf 14295408787)) (lf 13893181639) (lf 3293449) (lf 131948911902744)) (node (node (lf 31339370061863) (lf 6789194534027151147028) (lf 31339370061863) (lf 31339370061863)) (lf 62127843418185) (lf 3440993) (lf 8855211866882985787432)) (node (node (lf 11879686309) (lf 936846584397135922) (lf 11879686309) (lf 11879686309)) (lf 12986944728738600517712) (lf 13087014958) (lf 102261024309294))) (node (node (node (lf 9597722763) (lf 116008006680590) (lf 9597722763) (lf 9597722763)) (lf 1531963) (lf 62129454063665) (lf 100062001020944)) (node (node (lf 3959676955) (lf 6493992581253686394892) (lf 3959676955) (lf 3959676955)) (lf 119311039013001) (lf 3522847) (lf 1080966172666970136)) (node (node (lf 101716168335525) (lf 6567833613938326896676) (lf 101716168335525) (lf 101716168335525)) (lf 1728707) (lf 3219847) (lf 94561490026540)) (node (lf 61026049777679) (lf 7047258181) (lf 918841538850160698) (lf 100062001020980))))) (node (node (node (node (node (lf 155655) (lf 1080966172666970164) (lf 155655) (lf 155655)) (lf 62125695688745) (lf 7047274535) (lf 1116999922454822970)) (node (node (lf 11476787339) (lf 116009483075620) (lf 11476787339) (lf 11476787339)) (lf 94905178124558541550600218) (lf 132507192074449) (lf 102261024309264)) (node (node (lf 1269909) (lf 6567806579146423091212) (lf 1269909) (lf 1269909)) (lf 8560226109437932765320) (lf 3326245) (lf 1080976068271767576)) (node (node (lf 101716168335497) (lf 6789203550022498926628) (lf 101716168335497) (lf 101716168335497)) (lf 12544200349672429731860) (lf 3342721) (lf 1116987273641312300))) (node (node (node (lf 4630585349) (lf 7600977392753112088630) (lf 4630585349) (lf 4630585349)) (lf 92484965266054652776169490) (lf 136904835915945) (lf 102258473893904)) (node (node (lf 113259295359110) (lf 116012436029500) (lf 113259295359110) (lf 113259295359110)) (lf 34638307647519) (lf 2023667) (lf 1117009263874179088)) (node (node (lf 88255274414894044227608610) (lf 936825693676208140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1695823) (lf 3359031) (lf 6442827806)) (node (node (lf 58827831894059) (lf 936839987327369254) (lf 58827831894059) (lf 58827831894059)) (lf 5973385241) (lf 13086654488) (lf 7600959372857044434988))) (node (node (node (lf 2617319431) (lf 8855392020763685584954) (lf 2617319431) (lf 2617319431)) (lf 33538930286613) (lf 15772246187) (lf 1080956277062172688)) (node (node (lf 10035389090457605750792) (lf 8560036922513145774088) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1613893) (lf 8121098337) (lf 94561490010136)) (node (node (lf 127005875298439) (lf 936826793187835918) (lf 127005875298439) (lf 127005875298439)) (lf 44535523156041) (lf 3227973) (lf 954875276826345502)) (node (node (lf 33538393350187) (lf 801737494722134064) (lf 33538393350187) (lf 33538393350187)) (lf 1728715) (lf 878296496611885096) (lf 9150666019036560490540))) (node (node (node (lf 79791760605869320014209028) (lf 9150666036628746534988) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 31339772813337) (lf 16040943823) (lf 100059182432272)) (node (node (lf 3691241495) (lf 7674701293364533772296) (lf 3691241495) (lf 3691241495)) (lf 44535120437257) (lf 3178773) (lf 113254932578328)) (node (node (lf 57727112241161) (lf 828743699323617300) (lf 57727112241161) (lf 57727112241161)) (lf 62128917192777) (lf 3211625) (lf 1116985074618056744)) (node (node (lf 34637904994347) (lf 1044942872669356092) (lf 34637904994347) (lf 34637904994347)) (lf 942183) (lf 113262784528436) (lf 954875276826345518)))) (node (node (node (node (lf 1204357) (lf 112156629106740) (lf 1204357) (lf 1204357)) (lf 62125695639569) (lf 15638257863) (lf 927853686511222860)) (node (node (lf 1155085) (lf 950357389318963242) (lf 1155085) (lf 1155085)) (lf 104466155454634) (lf 1085498367650955440) (lf 927851479636181008)) (node (node (lf 10335977612) (lf 8560054939110678544396) (lf 10335977612) (lf 10335977612)) (lf 5302231115) (lf 3326247) (lf 774711497837576222)) (node (node (lf 101716168319113) (lf 8560118002699601379364) (lf 101716168319113) (lf 101716168319113)) (lf 729111) (lf 13086654480) (lf 954857684640104492))) (node (node (node (lf 4630683653) (lf 8855364996966898057270) (lf 4630683653) (lf 4630683653)) (lf 102266796662930) (lf 132506789159081) (lf 136347495104528)) (node (node (lf 113259295359110) (lf 6493884492663606050824) (lf 113259295359110) (lf 113259295359110)) (lf 1564855) (lf 2039929) (lf 92361661333528)) (node (node (lf 94569275629700) (lf 738668408241160206) (lf 94569275629700) (lf 94569275629700)) (lf 100949364644900102929465358) (lf 3178809) (lf 109955995041822)) (node (node (lf 90068884478223274941366282) (lf 6789194546121779052586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5973286937) (lf 136352529055768) (lf 7822338316140471222316))) (node (node (node (lf 11208302727) (lf 918844281589432392) (lf 11208302727) (lf 11208302727)) (lf 31339772796967) (lf 1974477) (lf 918828887084204048)) (node (node (lf 12013707411) (lf 6789194527430081380360) (lf 12013707411) (lf 12013707411)) (lf 117111747322053) (lf 3187075) (lf 918828887084204056)) (node (node (lf 1035927981128999046) (lf 6272631656766815633428) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 53331750412361) (lf 3457359) (lf 1117024657037197342)) (node (node (lf 33538124898317) (lf 882802288551755824) (lf 33538124898317) (lf 33538124898317)) (lf 6510321749) (lf 954870334929666092) (lf 116553870114862))) (node (node (node (lf 900812293645844612) (lf 9150666041026793046100) (lf 900812293645844612) (lf 900812293645844612)) (lf 31339638497305) (lf 7584211049) (lf 116553870114832)) (node (node (lf 10330573011789929414664) (lf 6272532573176966791180) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 128107132035271) (lf 3408153) (lf 136347495333912)) (node (node (lf 57728185999397) (lf 6789149506826970382372) (lf 57728185999397) (lf 57728185999397)) (lf 114912858317001) (lf 3285391) (lf 8855274917277769089064)) (node (node (lf 61026184060967) (lf 1071984262045827132) (lf 61026184060967) (lf 61026184060967)) (lf 1925351) (lf 131954482479156) (lf 1080977167783411758)))) (node (node (node (node (lf 1597575) (lf 1117009263874179124) (lf 1597575) (lf 1597575)) (lf 11216124826914795094032) (lf 15503777959) (lf 1117005970372755534)) (node (node (lf 13758472331) (lf 950367284923760682) (lf 13758472331) (lf 13758472331)) (lf 1423171021246464044) (lf 2040051) (lf 954875276826345488)) (node (node (lf 10551960982613777367054) (lf 792710504258076684) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1679437) (lf 3457327) (lf 94561087356958)) (node (node (lf 6789194545579406164104) (lf 6494019617145101828134) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1777863) (lf 112163272884240) (lf 7822239236948668891180))) (node (node (node (lf 11074084997) (lf 8855337977568157040698) (lf 11074084997) (lf 11074084997)) (lf 1089973376620322962) (lf 1080992019110232232) (lf 6442696720)) (node (node (lf 26939175854089) (lf 639585917903945736) (lf 26939175854089) (lf 26939175854089)) (lf 1564849) (lf 16712016089) (lf 6442696728)) (node (node (lf 11544076420) (lf 7674611224670521081870) (lf 11544076420) (lf 11544076420)) (lf 131405666967695) (lf 3244349) (lf 131948911951902)) (node (node (lf 129205167038635) (lf 8781442906086034505770) (lf 129205167038635) (lf 129205167038635)) (lf 16711885001) (lf 13086654494) (lf 927836087681400876))) (node (node (node (lf 13356032135) (lf 9150666034429723279432) (lf 13356032135) (lf 13356032135)) (lf 93696104730989123407757334) (lf 131957100478636) (lf 3490037776)) (node (node (lf 46732801155093) (lf 7674647250169005228040) (lf 46732801155093) (lf 46732801155093)) (lf 954875284410613892) (lf 3326211) (lf 1116987273641295896)) (node (node (lf 31338833174565) (lf 7674584206371291693076) (lf 31338833174565) (lf 31338833174565)) (lf 53331750412305) (lf 3318163) (lf 6862963506918730334248)) (node (node (lf 33538124849165) (lf 828760191998033970) (lf 33538124849165) (lf 33538124849165)) (lf 778271) (lf 13086654510) (lf 100062001020974))) (node (node (node (lf 2885787659) (lf 950352989259120652) (lf 2885787659) (lf 2885787659)) (lf 12416639145) (lf 62129856716849) (lf 918834384642424848)) (node (node (lf 1269787) (lf 6272559594774731063308) (lf 1269787) (lf 1269787)) (lf 128107668906181) (lf 3440927) (lf 1080963973643681816)) (node (node (lf 57727649128457) (lf 6567806592340562624548) (lf 57727649128457) (lf 57727649128457)) (lf 131955422757064) (lf 3424633) (lf 1080956277062631464)) (node (lf 25841409253391) (lf 1925315) (lf 1080971125167358006) (lf 131948912312366)))) (node (node (node (node (lf 873778601320824964) (lf 837769592691966006) (lf 873778601320824964) (lf 873778601320824964)) (lf 131953275011240) (lf 108807751488355205487591464) (lf 2013462544)) (node (node (lf 43432789811215) (lf 950357389721616432) (lf 43432789811215) (lf 43432789811215)) (lf 1564735) (lf 8121147447) (lf 113256140750864)) (node (node (lf 352291) (lf 8781442889593360089100) (lf 352291) (lf 352291)) (lf 114912724033677) (lf 3260721) (lf 94564442800158)) (node (node (lf 8560118009301034107016) (lf 8560081975002093977638) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 2023575) (lf 136352529055760) (lf 7822257251347178405932))) (node (node (node (lf 11074183301) (lf 8855355991966666555450) (lf 11074183301) (lf 11074183301)) (lf 33538661834789) (lf 1925323) (lf 92362064068624)) (node (node (lf 44531361882121) (lf 6494001586253917896712) (lf 44531361882121) (lf 44531361882121)) (lf 581699) (lf 16577847487) (lf 92365419511832)) (node (node (lf 88858040197222780681601030) (lf 7674638246268285353998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1071971074416656526) (lf 3350935) (lf 1116992771199516702)) (node (node (lf 1053944578930204810) (lf 936842186350624810) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 761883) (lf 113262784528414) (lf 8855392013067104190508))) (node (node (node (lf 22541666230281) (lf 954875277631717452) (lf 22541666230281) (lf 22541666230281)) (lf 105015642742935) (lf 13503516619794991923246) (lf 116553870065680)) (node (node (lf 14295408773) (lf 882780298319200264) (lf 14295408773) (lf 14295408773)) (lf 15503794375) (lf 3391755) (lf 136347495284760)) (node (node (lf 26940786663433) (lf 792714902304587796) (lf 26940786663433) (lf 26940786663433)) (lf 44535388905489) (lf 3473761) (lf 9150359772062875484200)) (node (node (lf 11879686285) (lf 936849882932019256) (lf 11879686285) (lf 11879686285)) (lf 843877) (lf 131954482479150) (lf 1080966172666970158))) (node (node (node (lf 10403029131) (lf 950373880114577422) (lf 10403029131) (lf 10403029131)) (lf 34638710399019) (lf 7583965233) (lf 1080963973643681808)) (node (node (lf 1269907) (lf 738667308729532428) (lf 1269907) (lf 1269907)) (lf 128107132035209) (lf 3178789) (lf 1116994970222805016)) (node (node (lf 92919941079177) (lf 6789194542823244169252) (lf 92919941079177) (lf 92919941079177)) (lf 1990867) (lf 3416479) (lf 819749693805674540)) (node (lf 91277957943850287122169870) (lf 7047258149) (lf 927848738104918074) (lf 1080963973643681844))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109957605818420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 62125695688721) (lf 7449927719) (lf 109964249792584)) (node (node (lf 13624270987) (lf 950352991003951142) (lf 13624270987) (lf 13624270987)) (lf 105015911276715) (lf 16175145169) (lf 1080966172666970128)) (node (node (lf 1269901) (lf 6789167508031340363788) (lf 1269901) (lf 1269901)) (lf 8560262138234951729288) (lf 3162407) (lf 1080977167783411736)) (node (node (lf 128105521160359) (lf 7674647265562168016932) (lf 128105521160359) (lf 128105521160359)) (lf 12544182333624451366932) (lf 13086425104) (lf 819749693805723692))) (node (node (node (lf 1409392645) (lf 7822338321638029361206) (lf 1409392645) (lf 1409392645)) (lf 92487031319406406334308386) (lf 128108608430249) (lf 112155286503440)) (node (node (lf 113259295359110) (lf 130856044576828) (lf 113259295359110) (lf 113259295359110)) (lf 1432179320012849198) (lf 2023655) (lf 131948912312336)) (node (node (lf 88255274378863047984037892) (lf 1044912086343712780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 61028331806735) (lf 3408183) (lf 131948911902750)) (node (node (lf 58827831861259) (lf 1044926379994873894) (lf 58827831861259) (lf 58827831861259)) (lf 6510288969) (lf 107214597963800) (lf 8855337969871575646252))) (node (node (node (lf 2617368583) (lf 9150539925943575281722) (lf 2617368583) (lf 2617368583)) (lf 31339638464533) (lf 1974507) (lf 1116985074618007568)) (node (node (lf 1204243) (lf 6494019600652427411464) (lf 1204243) (lf 1204243)) (lf 46734412161093) (lf 25770786928) (lf 819749693805658136)) (node (node (lf 100066833784966) (lf 1044913185855340558) (lf 100066833784966) (lf 100066833784966)) (lf 53331750412365) (lf 3342661) (lf 1080976068271767582)) (node (node (lf 26941055131661) (lf 828759092486406192) (lf 26941055131661) (lf 26941055131661)) (lf 1728667) (lf 107213926858796) (lf 100059182432302))) (node (node (node (lf 110512261111943) (lf 8855392031758801862734) (lf 110512261111943) (lf 110512261111943)) (lf 66524279136309) (lf 16040911055) (lf 102258474123280)) (node (node (lf 12282159239) (lf 7674728314962298044424) (lf 12282159239) (lf 12282159239)) (lf 57729259970569) (lf 3195157) (lf 116553870114840)) (node (node (lf 31339370061861) (lf 7674674278363839266836) (lf 31339370061861) (lf 31339370061861)) (lf 53331750363153) (lf 3228009) (lf 92365419610152)) (node (node (lf 26941189349391) (lf 1071964470836232252) (lf 26941189349391) (lf 26941189349391)) (lf 843843) (lf 6442876963) (lf 1080976068271767598)))) (node (node (node (node (lf 1597573) (lf 1080976068271767604) (lf 1597573) (lf 1597573)) (lf 11215841098488869093392) (lf 15638257831) (lf 954875284275494988)) (node (node (lf 42332338626571) (lf 950360687853895722) (lf 42332338626571) (lf 42332338626571)) (lf 104466155389082) (lf 1990771) (lf 109957605818384)) (node (node (lf 10551960965571011592206) (lf 8781415867995595816972) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 5167996939) (lf 3162411) (lf 92362466721822)) (node (node (lf 128105521160357) (lf 936838887815741476) (lf 128105521160357) (lf 128105521160357)) (lf 581655) (lf 107214597963792) (lf 94564442865708))) (node (node (node (lf 4630814725) (lf 1080963973644025910) (lf 4630814725) (lf 4630814725)) (lf 133053390700723) (lf 136904835670185) (lf 94560953024528)) (node (node (lf 9346855575561) (lf 630578718649188360) (lf 9346855575561) (lf 9346855575561)) (lf 12819325111) (lf 8121032761) (lf 94560953024536)) (node (node (lf 11544101029) (lf 747675607495917582) (lf 11544101029) (lf 11544101029)) (lf 100949364644900102929432590) (lf 3277113) (lf 112155286732830)) (node (node (lf 90068884532266470469812234) (lf 792726996932493354) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8120901657) (lf 107213658325022) (lf 918828888426643500))) (node (node (node (lf 11208351879) (lf 8855355999663247949896) (lf 11208351879) (lf 11208351879)) (lf 34638441930791) (lf 1974445) (lf 954857684640038928)) (node (node (lf 12013723795) (lf 792708305234821128) (lf 12013723795) (lf 12013723795)) (lf 954875284611965122) (lf 3195139) (lf 954857684640038936)) (node (node (lf 126456052375686) (lf 6493992585651732906004) (lf 126456052375686) (lf 126456052375686)) (lf 62127843434569) (lf 3539279) (lf 774711497971826728)) (node (node (lf 33538393350181) (lf 936845484885508144) (lf 33538393350181) (lf 33538393350181)) (lf 6510321741) (lf 107213927219244) (lf 6442876974))) (node (node (node (lf 109962438189190) (lf 1117024657037197408) (lf 109962438189190) (lf 109962438189190)) (lf 66524279119897) (lf 62129856913457) (lf 6442876944)) (node (node (lf 10330573028832560988180) (lf 6493893502061884063756) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 128106595147913) (lf 3424537) (lf 837769590141796376)) (node (node (lf 57727112224777) (lf 747687702123823140) (lf 57727112224777) (lf 57727112224777)) (lf 114912791199944) (lf 3342703) (lf 9150422822457658785832)) (node (lf 61027123601455) (lf 1990887) (lf 136352529055796) (lf 1117005965339246638)))) (node (node (node (node (lf 1204363) (lf 131948912312372) (lf 1204363) (lf 1204363)) (lf 11216124826914660876304) (lf 1908841) (lf 1080980471888609364)) (node (node (lf 918828891447050372) (lf 950373881993625642) (lf 918828891447050372) (lf 918828891447050372)) (lf 173726931304500) (lf 1990869) (lf 112156629106704)) (node (node (lf 86441664369572064459407374) (lf 7231916387398939181068) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 14027432139) (lf 3178801) (lf 94561490010142)) (node (node (lf 8560118009301034123428) (lf 765703200144965670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 2023641) (lf 116561319460880) (lf 819749696624312364))) (node (node (node (lf 13221568645) (lf 9150485882748046737466) (lf 13221568645) (lf 13221568645)) (lf 33538930286643) (lf 1117024664621220008) (lf 131948911771664)) (node (node (lf 44531361898505) (lf 7674485120582419595272) (lf 44531361898505) (lf 44531361898505)) (lf 1515697) (lf 16712016057) (lf 131948911771672)) (node (node (lf 1368103) (lf 6567833601843698991118) (lf 1368103) (lf 1368103)) (lf 131405532717199) (lf 3277117) (lf 136347495333918)) (node (node (lf 102266125508746) (lf 801734196187250730) (lf 102266125508746) (lf 102266125508746)) (lf 136354006204616) (lf 107214597963806) (lf 8855364991469339918380))) (node (node (node (lf 1122313) (lf 7822347340931912024140) (lf 1122313) (lf 1122313)) (lf 105015777091763) (lf 1957999) (lf 102258474074128)) (node (node (lf 10182836929063844724740) (lf 828737102253850632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 5302198343) (lf 3211529) (lf 3490037784)) (node (node (lf 22542605918217) (lf 6494019607249497178132) (lf 22542605918217) (lf 22542605918217)) (lf 62127843434513) (lf 3375457) (lf 7822194198753371848744)) (node (node (lf 11611234469) (lf 7674674294856513683506) (lf 11611234469) (lf 11611234469)) (lf 6510321753) (lf 107214866432046) (lf 1080963973643681838))) (node (node (node (lf 2885804043) (lf 116007872462860) (lf 2885804043) (lf 2885804043)) (lf 16711622839) (lf 7584161873) (lf 927841584031383568)) (node (node (lf 2080595987) (lf 6493920523659648335884) (lf 2080595987) (lf 2080595987)) (lf 128106595131529) (lf 3473695) (lf 1116992771199516696)) (node (node (lf 57728185999369) (lf 765702100633337892) (lf 57728185999369) (lf 57728185999369)) (lf 696403) (lf 3449251) (lf 1116985074618466344)) (node (lf 61026049810471) (lf 1990851) (lf 1116999922186387510) (lf 136347495694382)))) (node (node (node (node (lf 872488965) (lf 8855274924974350483510) (lf 872488965) (lf 872488965)) (lf 1466419) (lf 108807751488355205353373736) (lf 94560952975376)) (node (node (lf 43433863553039) (lf 116010288382000) (lf 43433863553039) (lf 43433863553039)) (lf 34638576148527) (lf 16712130803) (lf 1080977167783411728)) (node (node (lf 417827) (lf 6789203536828359393292) (lf 417827) (lf 417827)) (lf 14027432077) (lf 3162419) (lf 1080958476085461022)) (node (node (lf 1400875) (lf 6789203551122010554406) (lf 1400875) (lf 1400875)) (lf 1108004269683425430) (lf 13086474264) (lf 837764095133827116))) (node (node (node (lf 13221798021) (lf 9150503897146556252218) (lf 13221798021) (lf 13221798021)) (lf 33538661834773) (lf 1925291) (lf 918826688060915728)) (node (node (lf 44533509398541) (lf 6789149491433807593480) (lf 44533509398541) (lf 44533509398541)) (lf 1614019) (lf 2015470) (lf 1080956277062172696)) (node (node (lf 88859811120685952419553314) (lf 828740400788733966) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1071971074416623758) (lf 3547567) (lf 102261024309278)) (node (node (lf 128655344099466) (lf 1044928579018129450) (lf 128655344099466) (lf 128655344099466)) (lf 679963) (lf 13087014942) (lf 9150539918246993887276))) (node (node (node (lf 40133852274697) (lf 8855392030659290234956) (lf 40133852274697) (lf 40133852274697)) (lf 9076653869361651826838) (lf 16175194347) (lf 6442827792)) (node (node (lf 116558232961156) (lf 936823494652952584) (lf 116558232961156) (lf 116558232961156)) (lf 8486430125394151096454) (lf 3195149) (lf 102258474123288)) (node (node (lf 57727649128487) (lf 6789203541226405904404) (lf 57727649128487) (lf 57727649128487)) (lf 62128917192781) (lf 3514795) (lf 927833887449923624)) (node (node (lf 11611185293) (lf 1044936275599523896) (lf 11611185293) (lf 11611185293)) (lf 876645) (lf 136352529055790) (lf 1116994970222805038))) (node (node (node (lf 11476770955) (lf 950352989795991572) (lf 11476770955) (lf 11476770955)) (lf 33539064487979) (lf 16175194345) (lf 918836583665713168)) (node (node (lf 1269899) (lf 7674584201973245181964) (lf 1269899) (lf 1269899)) (lf 128107668906121) (lf 3195173) (lf 1080973869248479256)) (node (node (lf 128104447402149) (lf 792723698397610020) (lf 128104447402149) (lf 128104447402149)) (lf 1728659) (lf 3383707) (lf 837764092583591980)) (node (lf 1450033) (lf 6778560549) (lf 954870335869190202) (lf 1116992771199516724))))) (node (node (node (node (node (lf 1106053) (lf 1117002666804314164) (lf 1106053) (lf 1106053)) (lf 26941055115281) (lf 16040927463) (lf 927853678659469347)) (node (node (lf 11476885643) (lf 116009617293350) (lf 11476885643) (lf 11476885643)) (lf 105015911211163) (lf 16175145137) (lf 1116994970222805008)) (node (node (lf 10403094669) (lf 765688906493804556) (lf 10403094669) (lf 10403094669)) (lf 8560262142083443769480) (lf 3211559) (lf 1117005965339246616)) (node (node (lf 128104447402121) (lf 828752495416639524) (lf 128104447402121) (lf 128104447402121)) (lf 972894631594852500) (lf 13086474256) (lf 837764092583641132))) (node (node (node (lf 2483134469) (lf 8855355989767643299894) (lf 2483134469) (lf 2483134469)) (lf 92487031301390908245950482) (lf 136905372803273) (lf 116553869885456)) (node (node (lf 13825597578) (lf 5239505895649074839560) (lf 13825597578) (lf 13825597578)) (lf 12819325111) (lf 2023607) (lf 136347495694352)) (node (node (lf 88255274414891845003001860) (lf 1071933684510588940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100949364644900102929465414) (lf 3424567) (lf 136347495284766)) (node (node (lf 90067113590792198824411146) (lf 1071947978161750054) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120967257) (lf 113262784528408) (lf 9150485875051465343020))) (node (node (node (lf 9597689991) (lf 1116994970223116346) (lf 9597689991) (lf 9597689991)) (lf 33538661720085) (lf 1925325) (lf 94561490010128)) (node (node (lf 3422724115) (lf 765686707470549000) (lf 3422724115) (lf 3422724115)) (lf 97926681079912863791333380) (lf 25770786912) (lf 837764092583575576)) (node (node (lf 126456052383911) (lf 1071934784022216718) (lf 126456052383911) (lf 126456052383911)) (lf 62127843434573) (lf 3342663) (lf 1117004865827602462)) (node (node (lf 33538124898341) (lf 7674674293757002055728) (lf 33538124898341) (lf 33538124898341)) (lf 1663131) (lf 878301994438541356) (lf 102258474123310))) (node (node (node (lf 92368171745412) (lf 1080977167783559246) (lf 92368171745412) (lf 92368171745412)) (lf 31339772715033) (lf 1080995317913796814) (lf 112155286732816)) (node (node (lf 100065692762246) (lf 8560226073697495678984) (lf 100065692762246) (lf 100065692762246)) (lf 57729796874249) (lf 3227925) (lf 6442876952)) (node (node (lf 26940786647049) (lf 6272640672762163413028) (lf 26940786647049) (lf 26940786647049)) (lf 62127843385361) (lf 3309929) (lf 819747497601056808)) (node (node (lf 61026184060971) (lf 1044949469739221052) (lf 61026184060971) (lf 61026184060971)) (lf 942187) (lf 6442999860) (lf 1117004865827602478)))) (node (node (node (node (lf 1138823) (lf 1117004865827602484) (lf 1138823) (lf 1138823)) (lf 11216124826914795126824) (lf 16040911015) (lf 1117004870861127756)) (node (node (lf 42334217707533) (lf 116009885728810) (lf 42334217707533) (lf 42334217707533)) (lf 102816283967642) (lf 2023667) (lf 1080973869248479248)) (node (node (lf 10551960982613777399830) (lf 6567833600744187363340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 13893214411) (lf 3195179) (lf 1080956277062172702)) (node (node (lf 128104447385737) (lf 1044925280483246116) (lf 128104447385737) (lf 128104447385737)) (lf 103367511432038938879508502) (lf 107214866432016) (lf 1080958476085526572))) (node (node (node (lf 9463472261) (lf 1116992771199860790) (lf 9463472261) (lf 9463472261)) (lf 133053122240658) (lf 1117024664621465800) (lf 3489906704)) (node (node (lf 26939175854093) (lf 7674476113383164837896) (lf 26939175854093) (lf 26939175854093)) (lf 12819308721) (lf 13872496543862660726840) (lf 3489906712)) (node (node (lf 94569275629700) (lf 6789167509130851991566) (lf 94569275629700) (lf 94569275629700)) (lf 131405666967755) (lf 3391803) (lf 116553870114846)) (node (node (lf 90068884532267569981440010) (lf 7231916403891613597738) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14564368585) (lf 107213926793246) (lf 9150503889449974857772))) (node (node (node (lf 13355835527) (lf 8855365006862502707272) (lf 13355835527) (lf 13355835527)) (lf 93696104730989123407855638) (lf 16174915757) (lf 94564442800144)) (node (node (lf 1220629) (lf 7674638242969750470664) (lf 1220629) (lf 1220629)) (lf 918844288368394372) (lf 3219847) (lf 94564442800152)) (node (node (lf 1384489) (lf 6567779561946705330196) (lf 1384489) (lf 1384489)) (lf 44535523123217) (lf 3391829) (lf 774711498374479912)) (node (node (lf 26941055082509) (lf 1044931877553012784) (lf 26941055082509) (lf 26941055082509)) (lf 794719) (lf 1080971124496269356) (lf 131948911951918))) (node (node (node (lf 109962438189188) (lf 950352988990685192) (lf 109962438189188) (lf 109962438189188)) (lf 11511025036863824265240) (lf 7584211025) (lf 131948911951888)) (node (node (lf 84628054252196339615170568) (lf 639588116927201292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 128107132035269) (lf 3359007) (lf 927841584031383576)) (node (node (lf 31339370061833) (lf 8560036937906308562980) (lf 31339370061833) (lf 31339370061833)) (lf 131955422773452) (lf 3482023) (lf 8855355982071061905448)) (node (lf 61026184060943) (lf 1892547) (lf 927848737836482614) (lf 1080980466318344238)))) (node (node (node (node (lf 1597579) (lf 136347495694388) (lf 1597579) (lf 1597579)) (lf 11879686313) (lf 108807751488355205487820840) (lf 136352529055840)) (node (node (lf 1171471) (lf 1044951123436044330) (lf 1171471) (lf 1171471)) (lf 173726931304492) (lf 2040021) (lf 1080976068271767568)) (node (node (lf 303139) (lf 7674638245168773726220) (lf 303139) (lf 303139)) (lf 13758980237) (lf 3211569) (lf 819749693805658142)) (node (node (lf 8560081976655523119240) (lf 6789194543922755797030) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 2023635) (lf 13087014928) (lf 8855256905078282829868))) (node (node (node (lf 11074117765) (lf 7600977394952135344186) (lf 11074117765) (lf 11074117765)) (lf 31339638579237) (lf 7449960491) (lf 136347495153680)) (node (node (lf 44533509398543) (lf 7674512142180183867400) (lf 44533509398543) (lf 44533509398543)) (lf 12752191664) (lf 136904835801273) (lf 136347495153688)) (node (node (lf 30239724216359) (lf 6789194530728616263694) (lf 30239724216359) (lf 30239724216359)) (lf 1071971074416656582) (lf 3326269) (lf 100062001020958)) (node (node (lf 128655344107691) (lf 828755793951522858) (lf 128655344107691) (lf 128655344107691)) (lf 761931) (lf 107214866432030) (lf 9150512896649229615148))) (node (node (node (lf 13745036271623) (lf 927853679867445324) (lf 13745036271623) (lf 13745036271623)) (lf 105015777091751) (lf 62129856700463) (lf 112155286683664)) (node (node (lf 10182981059645083369476) (lf 7674674271766769500168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 98531217785703672605851654) (lf 3227913) (lf 100059182383128)) (node (node (lf 57727112241189) (lf 6567833605142233874452) (lf 57727112241189) (lf 57727112241189)) (lf 53331750395977) (lf 3408225) (lf 774711501327269928)) (node (node (lf 11611234445) (lf 8560118010396182773810) (lf 11611234445) (lf 11611234445)) (lf 6510321745) (lf 112163272884270) (lf 927843783054671918))) (node (node (node (lf 80396297311661228071944203) (lf 950352989393338382) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 16711622825) (lf 7584161841) (lf 954863182198259728)) (node (node (lf 2080595979) (lf 6272631652368769122316) (lf 2080595979) (lf 2080595979)) (lf 128107668971721) (lf 3490079) (lf 102261024309272)) (node (node (lf 97318121824421) (lf 7674611236765148987428) (lf 97318121824421) (lf 97318121824421)) (lf 1745107) (lf 3187075) (lf 9150666016837537234984)) (node (lf 61026049810447) (lf 133056612319426) (lf 900827140340645946) (lf 1117024657037197358)))) (node (node (node (node (lf 1409359877) (lf 9150422830154240180278) (lf 1409359877) (lf 1409359877)) (lf 32439284441139) (lf 132506789404873) (lf 3489857552)) (node (node (lf 43433863667727) (lf 950373882396278832) (lf 43433863667727) (lf 43433863667727)) (lf 34638576148511) (lf 2040055) (lf 116554675683344)) (node (node (lf 1351717) (lf 828739301277106188) (lf 1351717) (lf 1351717)) (lf 13758931085) (lf 3195187) (lf 1116987273641295902)) (node (node (lf 32438747504683) (lf 828753594928267302) (lf 32438747504683) (lf 32438747504683)) (lf 1777753) (lf 107213926793240) (lf 8855274919476792344620))) (node (node (node (lf 1105927) (lf 8855364999165921312826) (lf 1105927) (lf 1105927)) (lf 29140480991253) (lf 16040943819) (lf 927833887449874448)) (node (node (lf 44533509398537) (lf 747672308961034248) (lf 44533509398537) (lf 44533509398537)) (lf 1630403) (lf 2015422) (lf 1116985074618007576)) (node (node (lf 88859811084653856798556166) (lf 7674674275065304383502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1071970524325265550) (lf 3178821) (lf 1080966172666970142)) (node (node (lf 1417261) (lf 1071950177185005610) (lf 1417261) (lf 1417261)) (lf 614427) (lf 131954482479134) (lf 1080958476085887020))) (node (node (node (lf 79791760605864921497911300) (lf 9150539935839179931724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1515577) (lf 16175194343) (lf 131948911902736)) (node (node (lf 2080579607) (lf 1044909887320457224) (lf 2080579607) (lf 2080579607)) (lf 1646665) (lf 3457297) (lf 109955995041816)) (node (node (lf 31338833174537) (lf 801722101559345172) (lf 31338833174537) (lf 31338833174537)) (lf 53331750395921) (lf 3539297) (lf 92365419561000)) (node (node (lf 792728653582860428) (lf 1071957873766400056) (lf 792728653582860428) (lf 792728653582860428)) (lf 942181) (lf 107214597963828) (lf 1080973869248479278))) (node (node (node (lf 13624254603) (lf 950352990869733412) (lf 13624254603) (lf 13624254603)) (lf 94902964506261946789871642) (lf 16175194321) (lf 927843783054671888)) (node (node (lf 1532059) (lf 747674507984289804) (lf 1532059) (lf 1532059)) (lf 8560262142083443769540) (lf 3260709) (lf 927853678659469336)) (node (node (lf 97318121824393) (lf 7674638258362913259556) (lf 97318121824393) (lf 97318121824393)) (lf 1744981) (lf 3244417) (lf 954857684640055340)) (node (lf 26941189365777) (lf 1892455) (lf 107214866743354) (lf 954865381221548084))))))
set_option maxRecDepth 524288 in
private def p14679 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x143c522853904f62372012c1d9099a0c2452380e50ef20aac0ec84cd0612232408d83e50a7200940d28270804b069c26681d90612232408d83e50a7209e411580cb116e291c0a788cf03ba22bc01282c9041a07c404843ff8af21372164ca4303b2233c05782c887cb069c0018a43099a2304464814f0a1e133c2838a1905930b2445a400383b2133418483e1148a09c428684cb0a2a000a138c4cd1192046c52382710355000e46b88c100060934471824b11a609240d38a45148613340ec8309148e053c467820d059222d40578a2085930b2400880a085930aa41154003948a1334464800304e301cc5104003834e291409488c107fe0f941f083db11ae290c26681d90612232408d8a47029e039446784d10356234c286850f0996133c28a852b0a7e141c09d8001007e000c1078271116e11a425580cb01ba284c00d837f05be0af41644003918213340ec83091192046c0d3814f148e0f840d5850f099e141c09d800300021434265852b09c6134446988d701ca09c4255849114821262268c4cd03b20c2446088c90236291c0d3814f01ca0f841f184030356239c2878511031a133c26888d70a0e14841258a270275292626688c9023606cc29c4a4391ba293c52488d7148a005426681d90612232408d8a4b0a7209e413d8a430455292e0d38a4911ae063447384cd03b20c240728a47029e233c28684cb0a2a292c23b87ce949f13340ec83091192039446988dd04fa1f1c080828e949313340ec8309118223240728a4911a6092c3e288dd04fa1f1c153828a949b143426585318a620a4a524c4cd03b20c2446e8015099a23240728a490f8e08ac13d82ab11c5292608082a90519291626681d906122912264c4c90009291652380e50ef128e60f6820e899b075451b81d514710c7e266800485a70af418f82d294830dfc06b4871857a0b4a142c053073904ae01b81dd0255069e14b81a684ab01340a441f189ba15e428b4083810628020d3c12d119223740d3827904fa234c511800b0261069e0ee88af11ba232408d80e50262001c51a88c903b2233c18481e70292103c47440e583e203940d382790266002c01d8a23116e292446941f181ca069c0ea88c903e2234c14288d711ba09e413d88e304aa0a26248822c850b07c446980e5034e09e446e824310e107c607281d5034e23240d9c27d11b906c62bb850481cb046408d811d118223244698a4102f2235c0f888dd048622dc0658a23092206c40d98285051203920f8c11d11a6046c46481f11489290608d88c9052f075409641a7834e0a5c514c1bf02590a5e0d381d9025a04c40ea800b0076237446488b7047a234c248822f095214e428684cb052d069e0d381d51482069c46485390a1a132c5238a28852f14c414b4a4b88d2083a0d3c1a711a604cc01d88b7149308f446e4a47837e04cc0ec88cf006e22bc0e888dc948b27c445b4a41834e234c0ec8a45061205e452088d6948b07644678a4111ae05e446081eb03d223a445a8441010607540dc4a41846a23720d3c1a7116e00ec5208132948709544714a41834e22dc520849113dd29060ea88c9037e076425485390a1a132c514c531052e2372472c43b07910b2616488e48a73076451488ce854b14e415244a9919212a44674871916e032c51144a98612078c12c88e287e3083c12ec5050aee1452072c9ef019600ec43883f101ca050e16083c881cb0fdc00d814307ee006c25480e504b90fc613989ee834f069c46481d503e304cc004800b03e208c41f881ba83e304cc01b80cf0512042a0d3c1f10492069c51ec4910266002c11741a7833a053c0ec8a3d11ae05e40c6830911ce06fc0ec88cf03ba22bc0d38a3f8a1a132c28a8477041d07c60ce814f03b2233c0f88a3d11ae05e40c688c10612239c201813d0a0e133c2878a29834e28860ee88ae83e307c451e88d683e306740a781d9119e05e40c688c10612239c201813d0a0e133c2878a33034f01cc0e281a683b3076451088d7145222dc0f88a3d8486237251dc5790a1d07c60f8817703b204b20f8c1f111b9088e063822283e307640f888c9146e076451cc009026528de21e81b883e3076415988e3118204640f8827b146628d603981cb0526069c5158530946722bc01b813294630af401e82d0945f10f40dd4a2d807a04ca515c5770a1928a60ec89f0944f000c1134a25940e042a2a1c5710a85288e2488230944306240964a1d892228741184a1f8456287600581329433046c02281f3027d1a2e1ca84bc815315f427740a7814e003c054434d8d1628641a6835906861a72345ca1d069a1a3c1a3868a943b28744268349109d28761b083551091286e07d80ff046128661b3835b069e216250bc6710dd60174403434d8d221a5c1a68688942b010c201813e942710bc0cc4a1181120f22507c083141b10f40de4a0b87220f224b3c6c10ef2034c3bf43099182233c0f088c885e7046408b811b12cd0ba617982e907390c0e18483930605282621f83c8940f03ec07e801a883b15ec2a7441b883a0f6c20d4a0585b20c3c1b5833894070b6419e48bb9176232c0b088d0940311040de49ff81e227f6277857d09d127ee22383f693f311241fb49f7843e093a077c0e101a603ba4fac5ed07ed27ce071810e80f701ec03f83c893e300ec09949ef819608ba4f6c1170249) (q (ReplayFast.packedGroup 6 0x1e141b4826691930c2415485d10a792306210827a884b10941fb48bb815203e429848b78a4617443cc853d05360aa42be80f90f4114f625f853d098122d621c83f6915f00240498a248f1710b425c40c18182043404580f302151e1e06f87168d87026c06043a387461b341d487b887470e8c1d086ce84cf1b0c3c6805b80b6099a296c52d0a051536232846307ed13de25e84bf08aa0a6c27b832c85bb0b741ce44f78a9a13dc088474d8e9a04323adc55d0eb3153c25e475785b20cda193c2d5064d15b6170841505ca15b23aac4a907b11d4e24f84bc8ea30d7c1ec455b8a22156a3a7c383083a155c1ec474d871a0ca2385c29f01f215f235cc2d906dd13b616584ec8c7301e404a45c3894e12f22c1c4bf097a0a6c22a81130656160628884f48af7034c1ed4579879210ec22945778aa60c122bac07b012915ce5048335062115c624f84b88adf038413480f08adb000c0cd456b877e0ca22b4c4c909c5158623084bc864f0c2c1934553873212e227cc42d060513b616c82fe84cf099c27642c987960b221f3c3a907cd03be1d180ee87a30f3c27c412587fa0492111c11d044508a60b18a1482230f4c088413b823204ea0d5c11d045104fe08c813e8237046c0d541af823606ba163c2b9058d0e161ba838486530f44194438386ea0e0a1c0c375070104561e98114821b0f4c086411387a6044a196c3d106590c9e1e8832686570f441954127822e049a090c1170241139e2b884e689af15c426b43e98af20fa218fc579063d15062bc854089cb15e427244fd8af213f226fc56f09bd0e3e2ba838e8a7715d42b940778af601da16bc53b05ad154629d85828a8f14ec2b645458a7615a2296c53b0a8913662a984d889b715ac2c044d38ad614b2264c57709910fa62b083e8871f15441c742d78a8e0b5a03bc4db00ed00162698004828304640a0457d81c6043e1e9810e8acb0ea41ecc3cf07b109361bb824c859b0af416642d1857a0b421c3c377070d0c461608310859f0af416742dd857e0b72276c0e104b30ea41e780f109da0962152c4a50549157624a84ca8a9f111428e454b85b20e72176c2ed0739152613380e107b514fe1e980df021d14862b885208a7b10e428e4539892e1e2a29ac4f309de094a298c3d3054627ca270c53d09c114be2be8548844f0ddc113452b933605d445d45138ade144a293c333014d0ab61568523894e0aac25f451f8af614ba287c57d0a450ab63ab8751055a1d6c2e184c30eb21114385851d0a1e12fc07c82a90ea5147625184a507ed145621c84528a2315bc2a5450f81c60f4c156875b097e0a6c15489f30ea613cc2ba85270e9e099624d826513ed14361bd83c88a0b11141fb44f9874a0d941ec44f78a7a13e2277c5750a4d13b62ac84a18aea13b224ec4a1093a0fda275c461066d1376070829f09b90f9e1e780f907b215542be80df05420f9a254c4a909dd13761d483cf01f201bc08744d183ee2742266c43908fa114a037c9fd01d901b6036800700dd0f7624f849309990ab624f84bd0e160c243a985c307a61d5c35c863901be1344277857d0aaa0ab41ee8758855b0da412c83cb0559134607c83d3021e0a843a644cf893e12fa266c4bd0997117422f83f685930e841ba80df01a6043c1648382895315f42aa43e789de043a1edc3a306ea0f6a1f2c3b3084e12e21f0c0f1048603aa156c4970ea9083e156820e87bb117c22e827a87b70e0c076854f0af613aa184c49f055212fa164c54f0af613c2152c407097909ee24983f684e3157427b425987520f62092c02d024909361d78386844f0b2c1c34225882610441ce420f894e12fa106c04b029107c604383c883c710340a341d9887a06da0d6c441036d069e243840d030210c2091c04503e6045c0ec813f07b60f8409181a70359076608b85050a0e15dc2bc84fb0a1e048c1ee81ac836715ac29a41ad80ea07cc0d541a7945613ea0d1c491045d04f621e8a11037103960d884fa81970c5c1e4400383b2233c0d3814f148e1334464811b000605f4473813d0196237407288e304f614e4286850f0996133c28a820f041a11b4474840f03ba22bc05788b5009a053412482a481cb076446781a70006032c0be88e7148e053c51f80cb027a000c26688c90236292429c88d304f20964115822d00220fb40a640cb899a23240ec80cb0952234c0d981d9099a032c25488d31192092408d8a4701ca068c1f382250a3a132c29888dc8347133409e88c90236291c07281dd11ba22bc0398a4d035904f600184cd1192291c07281d9119e04f421b88e9081e04cc003814d0ef2068c0f18787054e238a09ec13d11b906a628c81a58ae21592065c003099a23240ec80cb119d04f60ec88cf000613344648a4701ca04f4469827d0f0e0a2c15380cb0ef104f60ec88cf099a232408d8a4701ca04f447181e304f629340d4413d800613344648a4701ca0764467877904b2032e0f381e511d222d4012c40f009a0532001c4cd03b20c2452380e50ef2077445788dd099a076418488c90236039400188e304f628d2001c2b1099a076418488c11192046c0d3814f11ae000c01288d3049604f428384cf0a1e147c52484cd1192046c52380e513e222dc063822707ce06ac0398a32804b000c46b84cd03b20c2446088c90236069c0a7802511c6093409e8507099e) (ReplayFast.packedGroup 6 0x8ee11e823b12a1096e1cd84bd097e103c12d814c89cb13944b28989047e275217ac2f5109a0d2c42c44e589ca2584122898489cb08dc11c895289c70d741a8836310910bd61a28357109d0b3e1a486c2806b00d417a82ce899710f40ea8452899313244c681c9124513260e581c711f912a64dd890903a625da215c15702ba25f2210c47d08610f3e04080a0877b004c28e43b787421d3a1d5c4ad123d0c361d084a885ef0f240818386853b133c17b829d097e0e5c08183c9058214f214ec4bf072a0e1c15e853c85170a7c14e872084b303d409942518be2130c2f9424f8e6a14b439d4227902e211c10f882e84431ccc261873080ef03e4132829f00ed08763ea84c30fa5047640e84c3103503de00c851c81eb003428e40778a4a147c13f401f803e01dc38b82770e6a16cc261875b0e6503c619580ed876e0f6206bc03b007a0e1a046c3ef07e6119a00fc07701da0944261828b0e2e089c0768077029e0234078807705160f3411380e301da126c1d383cf0e2e0dfc12f82210aca09642aa85590152143c250811d033a007c14d82a3097e13042e9821c803f007c29f8113077a03dc07a8041071e035c15d856884431c5c24a80770516089c1bb8341068a093c27982210a7e03cc1e482c10eb5088614d82a304421302127c0ed044e126c03b83a704be14ec25784150619088623087c881e317ac3278802811b0f34071849b074e0dfc12f84dd053e1c2c27980a9094213bc2aa80f104a6093c1ec801f008608841af835700be023426a430d8432122c23085e309950a2e03b83cd044e03b41d385a30c9e1b7438580a90aaa0f6426186e904321e8a128c0ed00ee130c128880d0bd6114421042518e2e112c2f0875a844f03b403b871704e6177c261875b0ff5087622e851c823b046408e825081db01dc13b86eb04e61b143fe871704be19c4186828b043a0ebc1d484f3015212842aa80ed0aca033c1e68227101d0c361a0835f06d20d941a9880f1032201c408842b075e13b2145c6710e6a1bac4038a17075603c427480a9043b09ac3e8419d875a03b203bc0770f99023627280d680ef0ac43dd866d0dce09cc3fc80e104ee205c24d83ad0bce179438b837f04be1cc404c826b09e213cc25084ef01da03c412780cf018e017402c8057043a201406b83af044e138c40584c9011a03dc1868077033a0684145880091770dc41b788b7875e089a3ddc2730ff20a8c39847ab80f202923d3c4190a8a140a3d1c341068a0d5c37186df08c210ac245479b89861ba2364c0370d9114b610f87408a5314b41634271853e038c13280f90a5209c408a456789b2159a3c9c33306dd1e46185832a8f0b09943c2870a8f13038406f87288d8b03843624787875a01742b7426581c6099207dc0fb06220f223c2c2710a510b26164811484cb0a7c132471784ee0ac417b46d1945e1b3636687170da226b40e989008e2f07040e781cd120d1c5622681328da3071c0e489128d9b1b344be88f9039625c2366c6cd11ee07444ba46cd838a070c47d40c98192039a247c009002a037217bc4bf091e1262037c0df00de14fa175c2f705d60e72204c40b08120e72365c44b089a0252364c1dd02651b1e07082648d8b037c39d41d783ae28da360ca3b0a2d1ab61a283e6895312a429c42ff8766109c17f464f855214f2210c2b1084212fc324c4470a39191e10280c285931604196426784ce148c164462d80aa187609a81988b3f27bc117810b002a002c04a42c98746173c16486cd0d9e187436886ad0d8a1b1c225870b0d9602a41af85550a710b262e7859f05921c6c3ca87c10f3a037c14f870b09e613bc132878c8593173c164864d0e321eec3cd844b0f561dfc2bdc3cd06be0f9a164c5cf0b3e0e8c1e5849907ea14f414d82c90c5a1c7c38b871501c209a42bd462d8796037c324862d0a7213c41af841d0706034c3c7844b0f1118b606f87848b9f03fc15484c1097e10e41cb8143828614722cfc3a3093e0c242678493097a0a6c15884390b9e191c327862d0b3e132c368464f8b9a0f743df46478b960f743dd462d87960b24323862c8b9f0ecc1f284b90b9e2302324c5550aae02a420e8113070602644b3464786ca0d4c3d284610f4514e61e583d888430ac428a84c084cf0e8c21082670a460e8c29c86c90d9a1874362836307960f64356855501c602a413586c08a7314e432384c30f79191e1e584c30ca21c7c3d383d1095222da29cc4ab119211a424f84cf092612f414d82b1045a191c2e5864d0a721e4c3cd854d06d2098c10f837113a9191e1e582c906d218b61ec85550aae02a420e864f0706034c38a42c9879e18b4324864701f20b223c2c53f022603e404c877c8c9f037c327879107ce1dea327c26b0e161df2135c2a30132044a133c267074610841d984c304d51526150811084cf0e8c13384218d9e193c38d80df0b9a148c29e879505360ac415482b30f021e7404c8205022613cc27a853b09de144c21087c104d2126c25789c5049e11ac13e81fa88431e743ca84930f1a08b41edc263043e2702133c4c30a460e8c13386cd0c3a1ab436283cb06d223241ec86c70d8222ec2aa42678746099c135c6510f7a1c7c1b483cb0eaa22da133c4cf093e0ac425e84b9087210b421082ad04ce172c13d42678796099c069826b0a921e1c1ed42678c8e))) (q (ReplayFast.packedGroup 6 0x2a42aa83d9079a04f64138785101904e629185cf0faa1f6c3c287ce81f70a7414d85230b9e001426180fb0576044c06f86f881f70a742e7845103b20acc158829b0a46011c00284c309e613d405484a109be144c2aa852d01a204e407d811d0f0e20ca09cc5230b9e176207dc0f700ba0b5c061879703fe087207bc8210fbe1e9413481ff033e26aa068c30f06d60b2c3ab88430fde099c22a87fa808f001426183a70b9e148c14e829b05620acc06886290cbe1a74342867b01be1794134809f01f2126c2798047054614ec27780550c86105425740d1853a029c15982b10a46173c00284c3074e03441a9883f0e0a20ac3f580f904d2026402380bf126d034614e80a705660ac429185cf000a130c1d380d108a203d4382882b0fd61ed413487d281eb111c04d810d072e050c22380f7077a03d414e85cf08a2076414d852301e603f40818105022217cc07680e305aa043c07d88b7117604cc25487a481f7185428e40d1814e0dbc068883f0e0a21643f583cd07cd03461d3809b021a21ec49f84a3094a03ec06880f309d627e42bc40fb904e09a438140ed89ea02a4288855501da0ca202cc2a10ff50016255800501fe083c1e0844b089a193c3ad844501f612640d1837b0279001609c8059074e148c14e844b05360acc00281a1079a0d7c1ec8555015207ec04c826b0226037c37641fb8fae175432741a1853a20dc0d08560800b0a7414d8523074e0aec054855500ae0a742258523034207ec2b084bd0dfe1f8441186070c12182c22a855d0132001442a42bb81f21c2c2f2811101321b5a0fdc29d089a112c0d08561097a029c3f087a908fe02640ff893a834311141cc84bb077a153c00b82c10992182a09cc059074e0d4c04d810d072e0a74225829b027203cc2da4139872e0e5404d835301a2044405485550a5a153c16082bd05ee1832086c4bd097e115414d80f102220eec1df83d90ab60caa068c353079a0f642aa80a90a5e0c2a02cc5cf00b2148c14e829b0272043406885610b0a153a09cc58f0c9e19fa068c0d1079a0e9c2f280a90aaa0f641a0810d0846193a086c6750f0a19a2068c44b0b26193c3484059874e148c14e844b089a111414d82b1036e01641e6834507b2155405480d10c461c2c31040d181be179426a811280b30c8c053867d0ce61894325865704d2187202bc3cd0ea1001606f80f9021a13d428984f309de1284150837506ca0e9c1e9849b04d20b5c1c784dd04a6015c02c80bf01a204e40fd82bb034200123a6c3bb07b10c2e185809b0e990b2e16588b702120c823fdc1ff033e07ea078c4f5015214442aa80f08fa702640ff89368c3b027c0cf892e8a9302642a445b587920b042a7438387020e0c16180cf0b6a0c8220ac4150c3a094a09ec13d051d14d62a3850a8a63056c29c42a381c60a8c29881370a69011e06f89ff0219006e023801a80f701ec188432786860c9a3e4c1bf0ae91eee07f810a8cab0e5c25e44d5813e19521ffc3ff09a916d61e3810a8b030d1c04f81150b0216d23d3ca010d8a03f41e4423b8476261c4e9823f12c51e8e207833e8f2301e4177c047014100f617882ef033600f4438474f854a10c2398c793126d1bc617d84348dbb01e40504051828a051c02882248d8b02240de46c38dee1e1437846c1938a08f44e0428d81fe0a32316c4150c591ae615484c08d370a842f2464f88c21d622f9c5f30035191e18286b906050cee19d833f05b20dca1abc3570d1d0a0e148819f0505176637486f90f0a1bca2dac4570f2115ce00380090141036e1cb84be81b3036406d801a8adf0afc1bc839c81f700541be80fa80c70ddc03d406186c20d741a3869a80030184000806289c716d400d425d82ba097203bc21f00ed12be1d684ae884309dc2ec42f589c60bd21dbc3cb076d09ae071826a85af0eb42b742bb85760b5a077c26301dd096e2038420824b014412d40c98092032208bc117024902161e480850ae512be24d8269095d17d602e86468993028419f44a9899212a22ecc21908520662143c2870791166e4e5894103ca26e2275c2c106f203cc1e4442385820afc27542ff857a0afc17f430d81f2043a138c3f704e20fdc00c830d084627d42cd85ab0a460a742e785f5045e0ac4159860304c6087c2ee84b3840a2702211c00d05820de415f80170026127c184839d07620ecc0348523099e0ac415983c9096606f40a68105033204c40ef86cd04cd0c361fb80190026148c073410f861a043a1e0c2c106f20a0607f83c884e3130c2ec85bd04e202642cb427189860a7415485ff0b7a11a4291825104e217a213fc281078209fa169c42307ed08a6003800f0129075e01c82d28157001c00480aa80fb01f40eb4119823208a231ec04b00cd0fae1f581b88bcf064c156425784ae078a2f2c0f90a7d17860c78033025d177e26c85008ba70fac2294073838a01ca0a5c40f029516ce2078146812302b404840e581ca14f229cc0430a71168e20781488283010c0a0456988da100420c453d808a07e429cc405027d14b61d085388a4b0f343aa44ed868a18f212ac40f04a9048601381208737014c0268338823710041cd407380e6046a1cdc3fb0f4e0e6a274c439081e11fc19984668737009c4f6411b886e079c10886c102350976022840303d2084412e813e847708ec4ae82471305) (q (ReplayFast.packedGroup 6 0x1744194854d0f6e0d441f386d2845b1c7c29187990f5e024c328407787b2173c29180770eb504561e6809280ef10542e2405d81de1d4c22a84cf0536124c24b85cb0a9a1dfc3d885cf0e32027c02e807681df173c3c680ef0f82148c1df40ef8b9e1e7438d80f90b9a127c26787530536124c3c0854d0f66027c07783d30f7e16041a3838d09ed03be2e687530f021c6c249854d0f66027c24b87b9099e0a6c255878d0b9e1e7407c841f0f5a112c3df86cf0746037c1e584c7022a148c2bf84f109e61e541168543083a1284131821f01de0d3c1c289d70187008c061449b80260064073856e88af26840b489968887266449c81f3135900c601880dc887f051c2d984a50979016e1af805a883f0ac414e44158b5e17243c285c687b317443ad43d7877e130c1cb871d0f0a1e7a1e9c5cd07b90f461e683d88797034c24b87b8877f1e5438d87850f390ef602082e500be159c20d43bb887212042294067837e28b2024c04900cd0ee60df89f0874306fc099411d823a106a1ccc3b30aed0c1e21683068197032c1af875480df034c0374311887e0c421cbc67b105a1ce4379829d05360aa440e85e50152155416d8047104d0e2e1d984b8860f0ecc18340c387f2030a1c4c72b058a1cba1a7c407087209c2164c2d5069e026c164436b8b9e01da196c30900ef148c34086310cee0a7c07c86270cd6165434f853f075202a43c285550d4601dc34983dd079a1a841ae83d88657153c24084bc835b0dec1ce40f786f6153203bc65b0656173c29186310d0219dc228864d035a067c07b86a30cd60a4403b40f78cee1a04249822d01ee19aa195c5950653111c16e4127837e114a072c0e5024d0c9605b83250cb10c36007800900cd0986011826100bd0c2e0a9812685bb147425e42db879a0d7c2b242cb810a12f206ac0c701a90b1e13f864706e50aee16d83048507005c006809484ff0ecc1b9426b85ce1a3a130c5df022d0896261874483ff066c0ca804b029907ee28f827e812f1e0c04b8712827b038c186413786a60caa088c261026e087c4ce40fb8bd603de0cf8291043e26d207ac033026103c602281e9027d03ae4bd898b02ba25aa068c22505b9024e1af875504d501761a981fb00ba155404940c385ca0b1a060c4430371025e04b85cf0ef9025e3bc85230f0a1dea049c11302220e2c3a6405980b2127c02385cf0126148c267844b01ee1d4c14d82b10566125c0718439012d024e24f830b0ea5017627a80f10a220e241964059808e00142d587070896111c36d87090a3a115c08640478b9e037c023849f0a46133c225875305360ac4159849708aa10e40868097061e1194049805906820172049c30f06d6017610e827a80b3011c3a985cf01be127c291844b099e0a6c15882b3092e10e422a810d012e119422882670926024c27a80a909be144c2aa852d018202640ff80590186017441840c184e21fba049c5cf01be011c24f852308961d4c267829b05620acc24b843908aa043404b8493075214fc15d83bb01260f6204bc0a708ce101c25c83b306e20cac04b80a90aaa14b43f480fb10c9025e08982bb01321f5a049c0470ea60e042e7855f09c203442a640478752173c0028523053a0a6c225845101ea0c3c04b834106d203ac165886b008e1fdc1e580990125025e14e844701ea0c3c19484bd08aa114414d80df0b9e00140608a05027a025c133811309ea02a428985550a5a211402c87f0818303d414e8447061e0ca425e846508a2112c14d80df000a030407c85e5021e13c4054851f0aaa15941dc828307ee09c430c4283892a1ef43f882831025030607a829d088e0c3c19484bd08ca173c002860301820fdc1e5849510890ca61cb8399077a12ec1e483cf067d03d6228829d0536037c2e780050652044c27a851301ea12f422a810d0f6e210402c87ec81eb00142258447094a128c1d0835301e90e86138886881eb128c252844b088e0ea413880f482870e840a1438f88861b121c1ca1b0b3d034630085f701a217521c0c49f0ac10cae1b48365109d03ae1b4836510a5030606f85cf000a20d4195836507a215542ac855f0152128427080eb019e030404c87dc86eb0e4c2a940eb8df60cac06f83a901d50cae41a805d0df50ca604d80990fd90c2e22a810d897e0a6c04d8353021a0e2c1c48583077e0b220fdc35303f50c0604f810c85ef034c1db42d78262077a169c019001a0372161c8f1017224ea151c2d30331094e1a8809f08ae03c4089421d8026005c15f80a1067107ee29780a90136044c088838d0ad5068e06787ba8343107c1fb414387960e0209ec30f06d60b2a09cc31d062e0cda08ec5410ac503ee1028099127503de29186ee81a302642fa40cb81f21522023c047103a09ac3ed404785761c2c15087d4800b001426185cf0a460a7414d82b10566011c314865f0d0a19ec06f85e501f2126c13484f3054614ec25084ef0c8612bc16b862d04a5011e14e82b305620a6c29185cf008e001426183a701f60d041af83d706ca032c09e883a819711440658097013228143ef40cb819604743ed8833012609aa065c1d90576024c07b86fc812713d428984f1083a281416c80d107020e0c1618093020a032c1778391060103ee29185cf000a130c1d38139013203ec0a1811d107614941354143853a0a6c29183a70576) (ReplayFast.packedGroup 6 0x2fc05982c28367127c1c541b18d1601420cec2af053903c60788764820306e404481b702020f220b2c5cf036d058e174839d085e0ec4168413b880e09ea09ac15f04f5047e1458729053e0a843e2411b857e059402a411984da0672078c767043e1da206dc1f303ee269a069c1df0d9a0172052c8cd02c6273a051c37b06f210f41fb403182ba034a014c00f1401009e207814c8043009c43980210d9221fa013c08b004221fc1e2810b06ee0df401d80dc80430ddc1be8021004e00c443e4027804e223415a8027111a008405288770052028c44b8135023e22240ef8169005e074c27d81b101a622140c1863c81a7100c07840a5804204d408f81b30036077a051c02702762232010c02103662222010c86f004204d40df8027111a059c0e984fb0a0613f40d885450a2e028c44a80bf014a2264239825f042222140f6889101a6225c1fd82e70ad1029643780a3112a02fc010816703a613f428b8135037e048444b84790429028e43780a3049202940908896814b21bc0518249112e0b7c1498898814721bc010816703a6140426c81fd008221dc05188730172017c0218885023613a444c84710231028e43781670042074c28084d9008221dc05288970146036c08c84830f25046644b886f058a226206dc4690f26036a051c135037e028a052c1670042074c28084d9008221dc281854509f606c41fd85691132029444280430806046402f82050831046e4448135037e21cc274889908da046a051c3130636028c44942c58042059c0e984fd0a2e13ec0d88135037e009c446825f147222140698890852700840b381d309f606c4013888d04be22140c2840d090a10ca12fc1eb0a6109261bb82df05ca224c18c82cc83a704d40df8027111a27b41fd813b112d04862038120826b04d40d9c027056a223209dc37b06ee12d424c41359112223c0e6805c82430dec1bc88b481b711c444c4027804e22141bd837901b6226420788b481df120407740db88aa1952020c0410166017a013c0270482223a013c0270242092c445837b04920df4119888f04f213fc0d980db1112073414940db8566036a090c13510e6009c27f84d309f606c406d815304de042443e80e910de006c43b8045027607a40904135826a022c1e2837706fa00c4085413581b6054c09a825f0116047c44781d30566077c2f3412185662222013c02702a60ddc1fe889303ae21cc09081d3111d009e1858029004e21f40848872803700bc1bc837d00f2006a142c36506d22132131c3770791095e0098017014108b6116836106ba1a32116c68906d2212a008c011002a028204ec17f013908764a189bb1346048c4c641a38a9a1d4a0afc05502be0b0415f8165802e004c0508461067d057e14285da814b01e4199804d014905660f78324814700b40514117802e22ba069c18504ad030616080d281130224060410d88460152075c4410f4d00f601e82cc81a7087402a40a387fa14a408b409d8096168a04dc09b013a14ac0b8816f1185027604d88bd132e05cc4d0409b813602740ad815d11b1027604d88cb02c6272204dc15902c2057c46840938136024c075815902c2260204dc09b08ae05940b5899a813725ac4b4817112dd024e0a881570459016e1a2869c80ab0f0402d85ff0126001402a409380b6068a02ac05b00aa0f042ff408d874a0c9c297826280ab024c046810d0026005c051809d00b6034c15e82bf01360db41d98427060a01540d1849707820d4c2fc85fd0a5a157c27082cf011e11342e4409b857a125c1a982ff0346026c4a483c10bf217f416285f683470f042db410d80b60fcc1fa83ef04e20f0430040ed87660c1204ec593050a1664069805b0b1e0d1424b832d001a005c36581a3076d024e1e0805b07ea0fcc1f7844b04e21802046c05b0782180a02dc05b011a024c14286188127023402d80d3012616ac30b844b0c1e17741e686ac8127023402d85c0811b024c04e8523011902760028093812609e4069800d07e60de400b80130b0e028c225844d0b7215d40de85b10b5e023c04e819f11d503864dd89b1039a25da049c5bd098616fa046c5f10f0a17a2037c3b304ee1e2a02dc49f00de034c26787530536115402d85a90a4617c42de849b01c203e41d982c90c09016e3a98455093e01bc069800d07de004c07683cd0a4602340a6849b073e0ecc034842100b616942d080930b39016e1e6800d0032005c009810d09c6016c2d640ed81a60d4c3a9849f0a46023424d839f089616e418085d680df16142cb83a9093e03b412f82750b1a162c2c3849b01f20a7c1d8806f06d503b62c280d30b0e165c1f983f507de0d1c24f83a907ca16242c8869b013e0b541a580ec84c71554131434784e21662131c34507a1034e2e785e30bf6098c06986130f0a16ea069c0d304c7148c2f7422f831e03d2069c01907ea092411785e3092e184400683090bf6087c2d380dd01a6098c20f895c850b0fd41f983ef04e1099e45c815b12d908b60a989c881af035c09940ef8872119a068c125050a034204bc2fb06e5017602e837f04cd01de13184b280bb03bc02e80770f7a001438c4077892a01dc29180970b9e03bc11684c307ae1e3a116c29d0536148c2e887990e3e1f0c071822d079a0f5412987af0f6e1534194422d8f860d1c11683a90da50d1e2e787a10e3e)))) (q (q (ReplayFast.packedGroup 6 0x1ae0228039012a017c01a801b025600b40354095933226b44e888cd139e0294235813e80c711c423b89ea80bf02940314039807201140a38035005a036404b847100bd00b60ae802d04ae0ab402e4039808a02540a78035097a0a942518999135a27440fa88cd0072101429c8437018a09c428589cd088e151c0ba836e828f195400d803503ba054c072831d042103960ee8655097a19240a9409782e6249a04ac0350e9d018e0b888be8073025c4cc4035803611142268259097900b60fa8147038a26540f589be80371d4c022801b01a60c74108832880370114069801b00f215cc12b82ad0129006e25e84a509461304022803501a6006c11c80db005a065438b806313f200e2016c15d029e064401640db8562064a06cc2e10cbd025e4d689d1027e233201ac44b008a099c069402d806a025c01680c505c500e604a82290506174c06c8039005e09340cb407580ea0316237847b13a101d64e6847113d1011615984c0805b036c17989a3131a26ec4f4894313c2276c20284370a7a011403a82b9005a0ff428380e514760fa418f8237035e123406289d904f208c20aac8a302a504e623a846f13d5013e18e84530876094a00dc2e701a6006c03f806b02ba095c36e80a7009e04e4156822882a7114c08288e482a3220c44e81c1004101fe08d875880d71d7c3b084c30ea61d8a021c98f124a07244de401b80fe034c021802f01ee01ac0248153003605540ad888702a2220a00dc0f7008610c437881a10816079c00d8879113a229419e815882a701fc069804301ee00bc024806b02ae054c0d0815508e21e440ae865f040e0174228809705c6079a0d0c431086a0bf4204407f8ea601fa0a9c9a71322054c4ef4157910e220c0a988a080ff055c3a7806b88961114226829301a6010c07b8283045200bc503806b0d96068403f850c8527121c0ab415581ee010c44e899912fa056c0aa4267888a113414182dc83eb26644d681f513a1079e4e68293134503de07b89990856273a021c04304ce26620bac32308b505be0f382a082db05bc4e789c502ea23320b3c16712fa23340b689ce8047233449c89c51396273c256802283f30c9c46641f3860a07cc4664083810600920f4c1e903f10b56253843e859f27144e181fd0496198a059c0b305a908fe40b82690dcd07ce16789cc823b270c11f897c81870b9408e80c283d307a449180ad128507a605d80b511dd00c60f483f1006105760f9844282b712c425b804905da01b2052c0a502ba056c46f415582a605444e2404384ce05544be401d808600720abc2b502ad0c1e2b9813085cf0acc14e41b18b8606c2171c31b0fc90b8633084c30cb908b61b3822c848b0c3c1cd416b86ea0c1a0abc16b02ae27740a9898e83f3237445680b1116507de0fb89e305ce236a0fbc2e105c6237a0b0c237048a257a0abc16b02c2055c4c34147924e23fc0fa8906828b05140a3800f07d505ae4d2896d02d6267a076c33f01da0db206dc0db134e26540fb892c81b707e406d81f5128d07e64df81f912610bbe0828a0900f505560aa88cc849b093421742d585aa244a167c0b5127108fe11f895a850f231c0f088be82d30bbc0cc40f781ee05440ae898e81ef25b40b489a4810b029c07b808481d726ec0f089a28107083c04140d1850e03aa02ac46100aa1174167851d06f6034203dc07b060107ce0f9893103c224b20f9c1e503e50c9e45981e5118d0c9605f80b912450a16272823b016e0a14122892a860b0c1446e80b7116507be0ca840f03fd017e39287f3000a1fda00ec01d00bd0106020893c816702cc45680af116502ce05980b911dd05ce05c88e082e305cc0ad89a482df05c446f816f13b905c60b9817111a9079e0f781e703ca251a0b3c167117205cc4c7416782d2059c46f426784ce059c0a888be850b02dc142431b8cbe0d7c3f9430b897a10440a64305817e02cc4a14301820a0f22142c1091251069e0d3840d087a09ea04bc485012d0246048807186be0a1202dc05b0d2d010600e807107fe0102048c09106ba0d5a048c69706c61a22038c07101210bfe0df8094805300a401341f186b21a520dec43d071e07c40de42e98ebe1904102877285ab23340568938827f10dc021840503ea04fc29a845885a30eac49240cb879a032a08bc00f022d0b3e22f845d08c201541fb42cd8ea6117422f838100aa09ea164c32b0912043211cc2bf058208e2162c33900a90abe1c4872c837306e4004812e855b12f4224851c854324e426889ac811b1b8c36f808d0dc1046e160811a853f1534053429382a22632129c33b06dd0926228805c83f71c2c0cf81fb09e108e619f805483bf076c10d40e381c6173c41c40e38e86148c412829d0536038c3f1885b0c1a1c041d4823910be077c3a9885d04a62154232846304f508e63a180f90a46209414e829b0afa13cc27782651011077e30683dc81371b340ef82ac8127024c07a809a81c3038412481c704710926124898c848f24ac4be81e512e907360e381cd048e25520f7c9bf03de24c2145c8f5115603a4488402380460ef212fc3ef0299084e4e58915039626ba0d4c1a90425092607081c312fd08e64dd81c11399084615f82c1066e01520fec21103fa2562108c6c103fb07f41218239138507f64ad823512ad07ce0f4899483db00cc09941d383fa) (q (ReplayFast.packedGroup 6 0xb2035c2770002012424b80b303360dac035813f02d61a94347866f146207dc17b862880d709dc0cd849706ea01ac2238451062a0c640998399001a0dc43d1827a80d700f41634049881a06040be842d01a610f4051804906e611440354087892a1c5c0cd4085847201ba040c05b0d4901e611c8758809f07cc156804e80eb0c741b94069885a08e40008181081a09ec223843b08920dcc19d815500ea01a2031c06300d900fe01f80c280e7025c069406f888a09ea01ac43d034e28dc0448087006901b616a84bc80c7148c2d9404b84ea0b5c003814a807f04e423589e8806b127450584b88063018c4564023804605bc0628031006a12b40d483f90836105c172840111c100c60188920806b277c48f8073136d00c64f28073137100be4a281e5137900b600980268037091c207814f004e07bc01f804b085e0b7c13081f88003006c0008461005a00bc3d58079000e1b2a017c01b000211f4240803501ee00b403e846108fe11a40ae802f0c761d7c3ae8353139a250c4f380e10062268a017c01b00021204016807d006a11f40cb802f00de01740a8844b0ae900d6364802d803600042408081000200b40198714805b000400d847f08c211f42408035005a02140cb80d3014e006c00084610c7e190423f847d090210e40b28469037e113c276806c810b006c0008461014e006c000848108fa00b423f80350872021431d815d03aa06e2042c01b000211f4240819908fe04343ad87168103034c037809700b901be226800080db27344a189e704ba268a034c2f510a221841a188668093029413d4041938a2354020891e803b10e413d4011863a0eea000c2e70022000400d843908a2041c02e806908a204b2008c001003610e4228810700ba01a40248001003610e40838451003a1b2400880a7066a048a00ec0010092006c21c827708a2041c02e849301820074034c0d302a2017e18b8300803b07b41514001809201a400d800104b604fc2918397003a03dc07a86430eee1dcc3b7870f074e045200ec04900d2000409584cb060e0042000c01b0a46000400e841f03dd007600d8049018201a421c8407085e007438b84950849007600d84cd037e10e4203846700d210bc000829d0976012406085230b9e053c0c982fd00ca00741e78084803b0b6419c83c3071e152c069815d0192039c06680d9023a0a143e7847b0439000600d829d09760124060806909961b240008011014e15341bd84950e2e0b2c04081688023057402f80d88003006c28a8129037e10e436484cb0092030429185cf029e01a4203842f084a063c0c682df092a00d403680d90022000411580dd059e2662000c287015e01bc1cb82150a32146c26b84db003a00042628269133d01be23d80ea80d3012400d830900de01a404d813f01ee1d843b986bd0ed61dbc32183a901961c3a04dc439080e030413d406f8092006c21c8277018201bc09d819480df012413b82b701820aac00d843906121b2413d8497080e1194053813c80d304ac265851500d204fc06b82d700de1d84055815c80d310e4203806f08cd012600d80690202012418e80db0872149c06880f7020e026a068c451020e04bc0ae8033005a03d2024c41f00360dbc19784650f26040403480db08720adc25d82a9009203dc07a815d036e280400b89f906f60342024c01b06de0cc4232879306e60404034812b099614540ae80d902be02cc4fc803300920be40d64101883e0402083c45102c90406083801b00d2036c0cc819500660402083c01b00d2036c1b783730f260cbc0988717075e04d40cb82f106ee0a7413180d1070e041c0694135831601b2098c36f065e11941b98439056e06640ca84bb055600cc17c806509360fdc503850c8203114409940f58ec61d84261875e81b710e42038431085e119c17d8333140a0a7406d806d89961b240ae80b301b101a600d8439061204d4034810106320c74036846706e20ecc15d80d701ea0c34500809a80db0c7421c8333140a01b401680b30c76057422881b68203127c21c836f04fe1194291849b04f501be2328439026101a609a849f003610e413b806f03320654019837100d2119408041318262003413d4135803610e420384670666006c21c8407061204840de815d026904f613b82b70536029402f813f093a0dac35286850c6a0e5c03780910279048e51683210a2904764cc893912fa26b408e8122827f04fc23d8475139d04fe4e6847713cd0406009827a81cb02cc0f98095863a0b1c24b81d680c7231c0e488b880bf018c02f809481af03dc07a802c818b26f40e28924815f23fc0f08906814b0afc16082c480c7018c47740978112076401c82808037006c35c8a0f003610f435c81b704720ab204ac93901622732047c43d05b901ae21e810080c7244c05b892280bf02f405789428073220c44e81cf10e900d601a8039139a0c9446e4039817602f4466403592260c94456401b8ea6006a016c0a500be266200dc0450072006c06b818b018a170c0358035097a00b404a84a3094a03640af809700ba27ec03187e50fee023c16840d7818a011400d8039006604bc04ac02d0129031601c803500361e4411c80e4812f26644e889cf138a11ac1cb824b147a270a035c039045e006a01cc039008a006c03581990e2e1b2425e8395005a035c04ac15f0559) (ReplayFast.packedGroup 6 0xb6c023880c802f0acc366400d801a005c1e086030bda004402e82910001005e1f983f500320fbc138811b002201742e7852302ca057c3008251046603ea006c011001a0a0c18e80c0801b0f04008805d001a005c09986d10566133a008c44d0a460042009c04101221a340f886a480230b9c20f82b70536008c0098001095606fc22887530926125c14480490022009414c85370aa2131c262801d0dca1ffc1b580e30f9615ec397401d88921d4c22a803504e20e441d98465003a0234177852d0f12042c2ab80f3083a043c157814280231d4c08182d3091e068c0088034804b006c0ee803502160e4c1d9827f078e0ce41a68025048608f44ea402592c208d44b2401b8476006c1218235129d008e1848012803b0104048866c80271134012829d0536173c291828908a2107c00e8013042e008c01388170e6a1ff440780390fa1009e0118029004e1c9c3a5873b049e01da014c86d044e20bc03b87f4804f00a42f280a90aaa0b6c43187e7105208141ed4023805e1a9a009c025003a114414e85230b9e107c3a7843f00460acc00940238eea1c443b687710c8a15ec3b1401d804a0a7414d85cf0a460a24228841f005a085c00e8221000a20543fc87cd0cda17a4405820506c208fc04c82ad0e62271a00ec001083e09b401e801d00461c8c39e87370e92087c2594023875a008c2618027072e00c402b401d803a18ca01ec26d075a037c002803f09e61284277811907c2033c11e81fd0476077448e80b90cf200f4341402d853a148c20f874f087e00b415980130e1a00143b2402d8a4610fc3a780250b9e0a2414e841f04da0acc009802d000a130c387402d805a03c44e04025804a1bac3cd86e6804b009422485cf0a460a24228841f009e085c028862b0b561bec36d804b0dea147404c81fd043e24d4081889b0595014600286c2809f173c2918289083e1d3c21f804f0df61b6c35f81110de9013e291843f053a107c15980130d760014355404b8db61c24102862a806b127c2b8849b054a27e2016c02d05d100a60028029006900be0178686808301c4020404984ae0a7a021c2a705190106116885106b6218201fc5e502261f6434180990e7900be31586990d5218dc0178660807b1b1c132861a80530ea401440398752045201ac6fb000a1ac2012c0250d6500c62aa850f0d8d00be1e6835d07cd00b6016865d04161fca016c20104061a92014c7dd107a045440f402788a208943a340258d6a130c35b40238e7e130c3a0401d8c6e130c31a401b84820582009c14f012500461888a0a801f02dc05e88a6800f02ec4764001801e000425382b3097d00060008007009a0042007c001001e001c12a806c801f0004003804d0dba003a008c0250615003e003800f01a6283c000804d041e020c12f808e801f00040038179009a0adc00782ab0615003e1558024800f0004003800f02fe0274036400f8002001c00780350419003e00780070002060c0bd8187097a170c20881fe801f001c000818302f6061c29181ee800f001c164800f000e1114226844b0002004414182290292103c16e4011801e00b4003400f800e0b24003807f000e113400e8001081e11f423f80a50a0a125438b819b145a0c0c1da8054800f001c0318000800f0004007800703b6004411c8523097a1044251814d13f608a2008c1db0872103c233852300220eec1228026800f003c003807d003a08e40b7804f01b1001e007807d003a000421c840f08ce148c14e8125004e004c003801b04520c74122401b83ba021c4fc4007804e014c0038439081e12ec233842f02fa06140908a0505d6058c22981f3037e036400d859a801f0b9c00e80b301b2173c007823902de0ab40ec400f8002007405985230b9e003c06c8439081e119c0138029000e004c06981790a9a12541b58023026611440178871027e0c0c2cd856d0d1d00be1a080b3029e06fc228837305be010425686a70ce20bdc3154023805e273a007c40d02fa0534069800f14190076000801d0896113401180310452052401ac40f00d900c600e82c900460074016c001005a05242078078805b1134003800f0e2a28dc0694023803a1114226844b0002008c141804280470074164801d0852000401180a50916103c0374023803a10a4226805d0002125c225846908fe0214209802302f201ca011c0b3029e017401e80ed0112008a00ec02d003a077c000802d003a00d404a812b02ce039409f8642803b00b42558001029e09dc364801d06ea066c2498497042e075c04b84f9014a00c419e8039062600fc09c81f7009204dc428403f93c2237401f89e6809304e40fb868e80730d340aa4031881e1534077401d800210342168075014a0074034402d800200c401a802d00720ad40188001006a00b401c821b014a112424e84b904f60e4420781b0807307a409f865f0c86059c0b68297025a012c0b7402d800200c401a802d0436114422482c704fe0dbc15e827b093a103c25c833b04ea0f0c028402d800200c401a802d0766012402e812d012e00e413a8050809300042288449058e0af4021c27b093a103c25e402d86e600b42288275025a051406940358a46078a018c00104ee0124035821702ee017404b80a503d205ac01a8043095200c423a826a812f06cc016c37506e60dc42238315067e103c13d84cf0556))) (q (q (ReplayFast.packedGroup 5 0x14840d284e7044606ac06a826907be0f8c0288071082e0052014c0110092010c02340218022072c000401b81a600440e881cb004200bc4d98993080a006a010c1d1039626aa00dc011005208d412581410a12134c13783b90059002e005890c802b242c00a89248017246c0e18926800f00940114005800e0674084807d000e1b240088005020a0ac40108001051a000c51181cd001608f44bc81c312e5002e4a681c31295001e0088045020a01f40108445021200d43e4800b006e00040258007051e006a025c045056e01f40088105004200d43e480370002002c08483ed0036012c147402180b6049c02a802100c600dc01e83c88043015412980610002239401081c3113d011600880570089006e0018a23003501861a0801d1406004a02ac43b024d013e48289110386247a00ac1c31231001600a800b05fd000e0018027002201fc164844b088a1184069803500f5000e008800514521b241d08219006615cc001847f00fd009e008805500fa014c02780ff0f76098c24740058c5e00442e7844b000a1994333819f0cda009c029807f0cd2029c23f8345013e24ca01ac6c9007900163e68721006a0b340024035803201ac3e880350f8e03e432983690daa037c24b85230f96047c087403580d60c243e84005800a1f42012c0350021003e0308010800f12440124003800e000c007806d1161001e0348006801f003c0e98002801f074c007405187720144037828a80e311a4093805b122610f448d86cd08d60ee448c8051005a01be0c68a2880db02dc05888aa80d302d40344007858602fc003406b89860062034c1d3058602b448b405d8d6a006429183970022173c14e86f90db20a6c148821f03f5012e153804a8023004402e4063837e18e2030c1bf02c9016e0df851480af06fc1dd4055837e0222029c1bf03b101460df85e0809f06fc51b404b837e0e0a024c1bf1439011e0df8a3c808306fc0da403f837e06ea01ec021007a070c0e08882807b22740e38880806b062400f8273037e287c0df8001006a0ee40998009145e00dc01cc02f047a25540e588f4806b00040e181d1037e04cc0048037007628bc017823d11e500c6011801100ba022c366843d02c900be017890f0386240a017c1d1039626a2016c02d005300a40e881c3115100b601781d1039600b2017c28b0386241407488f2805b26ac0748954805322ac0e588c4801b00340d14027801a193a012c00d07ed008e008812c803b008c00e802506920d4c43040258102008e030802306a20d5434a402380c21a441b48856803b219c02d835f10b1006640a87330dd2148c33785cf10060e5c38580a90aaa) (ReplayFast.packedGroup 3 0x92417380d3007a017a007c0110b9e188c00082910c3d002e2258002800b000c2238011001e005c14e4003804e001417380d300220ee40148001005e005400988f3047a000c17380110026001406983b900520004017801511e608f4480805b001611c400c401380020054173800501a600441dc802903a200e4010812700b600c421d810b003e03f4009825300360282009c9b100261d5c00e401b829e0dcc1298065009a006a010c01105ce001406983b9005200040e880390005005600880150386000200ac02105ce00140698011077200a448988f50072243c063827d0046019c14a814f003e084c299804f0056)) (q (ReplayFast.packedGroup 2 0x1401b83a0800b004400582e7000e00141d0800900760e8402080330059001637382910ded000e00280110006111c08b803f00250016084800480170b9c0088001002a005c5148025074200dc01d8033005a000c024800f0016017410484c300721bac249800d00b21aba00bc0130005005602980108027) (ReplayFast.packedGroup 0 0x173c00180010022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14679 : (runProg 6 (evenMask 217) (s14679,get4 s14679 0) p14679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h81 h87 h90 h96 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u94 := (R u126 (R u96 (R u78 Z1561 78) 96) 126)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s14679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5603 u90 90) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1207,(R u49 Z2576 49),Z4540⟩,⟨⟨(R u65 Z231 65),Z6302,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1488,(R u118 Z2870 118),(R Z4853 u72 72)⟩,⟨⟨(R u109 Z664 109),Z6959,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1885,Z3495,(R Z5030 u76 76)⟩,⟨⟨Z1022,Z7429,Z1022,Z1022⟩,(R Z2176 u58 58),Z3890,(R (R Z5426 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5676,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1266,Z2662,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z6534 u94 94),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,Z1586,(R u107 Z3033 107),(R Z4890 u72 72)⟩,⟨⟨Z904,(R Z7002 u94 94),Z904,Z904⟩,(R Z1991 u110 110),Z3557,(R (R (R Z5222 u79 79) u87 87) u90 90)⟩,⟨⟨Z1056,Z7526,Z1056,Z1056⟩,(R u43 Z2243 43),(R (R Z4068 u76 76) u87 87),Z5461⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5735,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1318,(R u113 Z2720 113),(R (R Z4794 u72 72) u112 112)⟩,⟨⟨(R Z375 u16 16),Z6800,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u113 (R u65 Z1723 65) 113),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z4952 u76 76) u87 87)⟩,⟨⟨Z960,(R Z7138 u94 94),Z960,Z960⟩,Z2049,Z3633,(R Z5265 u79 79)⟩,⟨⟨Z1096,Z7633,Z1096,Z1096⟩,(R u45 Z2311 45),(R Z4244 u79 79),(R Z5500 u112 112)⟩⟩,⟨⟨⟨Z166,(R Z5828 u112 112),Z166,Z166⟩,Z1415,(R u127 Z2821 127),(R (R Z4823 u72 72) u87 87)⟩,⟨⟨(R u43 Z522 43),(R Z6853 u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1849,Z3399,(R (R Z4983 u76 76) u90 90)⟩,⟨⟨Z998,Z7242,Z998,Z998⟩,Z2065,Z3767,(R Z5336 u87 87)⟩,⟨⟨Z1149,(R Z7776 u94 94),Z1149,Z1149⟩,(R u49 Z2495 49),(R Z4440 u90 90),(R Z5559 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5626 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1217,(R u113 Z2603 113),Z4623⟩,⟨⟨(R u65 Z239 65),Z6402,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1509,(R u118 Z2882 118),(R Z4868 u72 72)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z6965,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1889,Z3503,(R Z5051 u76 76)⟩,⟨⟨Z1026,Z7447,Z1026,Z1026⟩,(R u43 Z2212 43),(R (R Z3996 u72 72) u87 87),(R Z5435 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5684,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1279,Z2672,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z6718,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,(R u127 (R u96 Z1602 96) 127),(R u107 Z3045 107),(R Z4898 u72 72)⟩,⟨⟨Z921,(R Z7044 u94 94),Z921,Z921⟩,Z2018,Z3578,(R (R Z5235 u79 79) u90 90)⟩,⟨⟨Z1064,Z7567,Z1064,Z1064⟩,(R u43 Z2249 43),(R (R Z4104 u76 76) u112 112),Z5481⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5789,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1360,(R u126 (R u118 Z2769 118) 126),(R Z4802 u72 72)⟩,⟨⟨(R u65 Z434 65),Z6812,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1755,Z3317,(R Z4957 u76 76)⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z7152,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2053,Z3680,(R (R Z5303 u79 79) u112 112)⟩,⟨⟨Z1101,Z7647,Z1101,Z1101⟩,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z4328,(R (R Z5514 u87 87) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5847,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1423,Z2840,(R (R Z4831 u72 72) u90 90)⟩,⟨⟨Z579,Z6871,Z579,Z579⟩,Z1866,Z3432,(R (R Z4987 u76 76) u90 90)⟩,⟨⟨Z1002,Z7399,Z1002,Z1002⟩,Z2069,Z3800,(R Z5368 u112 112)⟩,⟨⟨Z1154,(R Z7784 u94 94),Z1154,Z1154⟩,(R u49 Z2505 49),(R (R Z4452 u90 90) u112 112),(R Z5566 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5635 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R u113 Z2616 113),Z4652⟩,⟨⟨(R Z268 u14 14),Z6418,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1524,(R u122 (R u113 Z2928 113) 122),(R Z4876 u72 72)⟩,⟨⟨(R Z748 u16 16),Z6972,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1939,Z3521,(R Z5205 u79 79)⟩,⟨⟨Z1035,(R Z7458 u94 94),Z1035,Z1035⟩,(R u107 Z2226 107),(R Z4016 u72 72),Z5443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5719,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1305 u81 81) u90 90),(R Z2676 u114 114),(R (R Z4778 u72 72) u79 79)⟩,⟨⟨Z357,Z6736,Z357,Z357⟩,(R u96 (R u80 Z1657 80) 96),Z3087,(R (R Z4926 u76 76) u79 79)⟩,⟨⟨(R (R (R Z933 u81 81) u90 90) u114 114),(R Z7098 u94 94),(R (R (R Z933 u81 81) u90 90) u114 114),(R (R (R Z933 u81 81) u90 90) u114 114)⟩,Z2028,Z3598,(R (R (R Z5242 u79 79) u90 90) u112 112)⟩,⟨⟨Z1076,Z7572,Z1076,Z1076⟩,(R u107 Z2271 107),(R (R Z4200 u79 79) u87 87),Z5488⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5807 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1384,(R u126 (R u118 Z2780 118) 126),(R Z4810 u72 72)⟩,⟨⟨Z463,Z6824,Z463,Z463⟩,(R Z1781 u114 114),Z3322,(R Z4962 u76 76)⟩,⟨⟨Z990,Z7192,Z990,Z990⟩,Z2057,Z3719,Z5315⟩,⟨⟨Z1109,(R Z7657 u94 94),Z1109,Z1109⟩,(R u45 (R u43 Z2393 43) 45),Z4360,(R (R Z5518 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6006,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1435 u32 32),(R u64 Z2849 64),(R (R Z4835 u72 72) u90 90)⟩,⟨⟨(R Z590 u16 16),Z6895,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1876,Z3462,(R (R Z4997 u76 76) u112 112)⟩,⟨⟨Z1007,Z7411,Z1007,Z1007⟩,(R (R Z2100 u72 72) u112 112),Z3854,Z5394⟩,⟨Z1159,(R u113 Z2515 113),(R Z4496 u112 112),(R Z5574 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5647 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1245 96),Z2651,Z4712⟩,⟨⟨Z308,Z6438,Z308,Z308⟩,(R (R (R Z1545 u14 14) u32 32) u62 62),(R u122 (R (R Z2996 u90 90) u114 114) 122),(R Z4880 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6977,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u118 Z1981 118),Z3547,(R Z5216 u79 79)⟩,⟨⟨Z1040,(R Z7503 u94 94),Z1040,Z1040⟩,(R u107 Z2238 107),(R Z4036 u72 72),Z5451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5726,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1310,(R u118 (R u113 Z2708 113) 118),(R Z4784 u72 72)⟩,⟨⟨Z365,(R Z6784 u94 94),Z365,Z365⟩,(R u49 (R u1 Z1688 1) 49),(R Z3103 u128 128),(R Z4937 u76 76)⟩,⟨⟨Z954,(R Z7109 u94 94),Z954,Z954⟩,(R Z2044 u111 111),Z3608,(R Z5254 u79 79)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7598 u94 94),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u45 Z2300 45),(R Z4224 u79 79),(R Z5494 u112 112)⟩⟩,⟨⟨⟨Z152,Z5819,Z152,Z152⟩,Z1397,(R Z2809 u63 63),(R (R Z4819 u72 72) u87 87)⟩,⟨⟨(R u78 Z492 78),Z6843,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u107 Z1815 107),Z3357,(R (R Z4975 u76 76) u87 87)⟩,⟨⟨Z994,Z7228,Z994,Z994⟩,Z2061,Z3760,Z5323⟩,⟨⟨(R u118 Z1134 118),(R Z7699 u94 94),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2457 u16 16),(R (R Z4404 u87 87) u112 112),(R (R Z5537 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6134 u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1466,Z2859,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R u45 Z634 45),Z6934,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1881,Z3467,(R Z5008 u76 76)⟩,⟨⟨Z1017,Z7423,Z1017,Z1017⟩,(R u109 (R u107 Z2139 107) 109),Z3868,(R (R Z5418 u87 87) u90 90)⟩,⟨Z1167,(R u49 Z2525 49),Z4524,(R (R Z5593 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5604 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1208,(R u49 Z2579 49),Z4544⟩,⟨⟨(R u65 Z232 65),(R Z6314 u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1490,Z2872,(R (R Z4854 u72 72) u112 112)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z6960,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,Z1886,Z3496,(R Z5032 u76 76)⟩,⟨⟨Z1023,Z7434,Z1023,Z1023⟩,(R Z2178 u58 58),Z3892,(R Z5428 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5680,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1275,Z2663,(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z6578 u94 94),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,Z1589,(R u127 (R u107 Z3037 107) 127),(R Z4891 u72 72)⟩,⟨⟨Z905,(R Z7003 u94 94),Z905,Z905⟩,Z1996,Z3572,(R (R (R Z5230 u79 79) u87 87) u112 112)⟩,⟨⟨Z1057,(R Z7533 u94 94),Z1057,Z1057⟩,(R u43 Z2246 43),(R (R Z4072 u76 76) u90 90),Z5474⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5739,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1319,(R u113 Z2726 113),(R Z4795 u72 72)⟩,⟨⟨(R Z378 u16 16),Z6801,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1731,(R u64 Z3281 64),(R (R Z4953 u76 76) u90 90)⟩,⟨⟨Z982,(R Z7139 u94 94),Z982,Z982⟩,Z2050,Z3635,(R Z5286 u79 79)⟩,⟨⟨Z1097,(R Z7634 u94 94),Z1097,Z1097⟩,(R u109 Z2322 109),Z4256,Z5503⟩⟩,⟨⟨⟨Z167,Z5832,Z167,Z167⟩,Z1416,(R u127 Z2827 127),(R (R Z4826 u72 72) u90 90)⟩,⟨⟨(R u43 Z531 43),Z6857,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1850,Z3412,(R (R Z4984 u76 76) u90 90)⟩,⟨⟨Z999,(R Z7248 u94 94),Z999,Z999⟩,Z2066,Z3794,(R Z5337 u87 87)⟩,⟨⟨Z1150,(R Z7777 u94 94),Z1150,Z1150⟩,(R u49 Z2496 49),(R Z4444 u90 90),(R Z5560 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5627 u90 90) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1220,(R u113 Z2604 113),Z4624⟩,⟨⟨Z247,Z6406,Z247,Z247⟩,(R (R Z1514 u94 94) u125 125),(R Z2891 u128 128),(R Z4869 u72 72)⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z6966,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,(R u45 Z1892 45),Z3506,(R Z5193 u79 79)⟩,⟨⟨Z1029,Z7448,Z1029,Z1029⟩,(R u43 Z2214 43),(R (R Z4000 u72 72) u90 90),(R Z5437 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5689,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1301 u81 81) u90 90),Z2673,(R (R Z4748 u72 72) u76 76)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z6719,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u127 (R u96 Z1605 96) 127),Z3052,(R (R Z4921 u76 76) u79 79)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z7073 u94 94),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z2020,Z3581,(R (R Z5238 u79 79) u90 90)⟩,⟨⟨Z1065,Z7568,Z1065,Z1065⟩,(R u43 Z2251 43),(R Z4112 u76 76),Z5482⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5791 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1362,(R u126 (R u118 Z2774 118) 126),(R Z4805 u72 72)⟩,⟨⟨(R u65 Z440 65),Z6819,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1768,Z3318,(R Z4958 u76 76)⟩,⟨⟨(R Z986 u81 81),Z7189,(R Z986 u81 81),(R Z986 u81 81)⟩,Z2054,Z3684,(R Z5307 u79 79)⟩,⟨⟨Z1103,(R Z7653 u94 94),Z1103,Z1103⟩,(R u45 Z2330 45),Z4348,(R (R Z5515 u87 87) u90 90)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5857,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1427,(R u64 Z2845 64),(R (R Z4832 u72 72) u90 90)⟩,⟨⟨(R Z587 u16 16),Z6888,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1869,Z3433,(R (R Z4988 u76 76) u90 90)⟩,⟨⟨Z1004,Z7401,Z1004,Z1004⟩,Z2076,Z3823,Z5369⟩,⟨⟨Z1155,(R Z7788 u94 94),Z1155,Z1155⟩,(R u113 Z2511 113),(R Z4456 u90 90),(R Z5568 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5640 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1226 u32 32),(R u113 Z2617 113),Z4664⟩,⟨⟨(R u78 Z282 78),Z6422,(R u78 Z282 78),(R u78 Z282 78)⟩,(R (R Z1540 u14 14) u32 32),(R u126 (R u122 Z2973 122) 126),(R Z4877 u72 72)⟩,⟨⟨(R Z749 u16 16),(R Z6973 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1943,Z3540,(R (R Z5208 u79 79) u87 87)⟩,⟨⟨Z1036,Z7489,Z1036,Z1036⟩,(R u107 Z2228 107),(R Z4020 u72 72),Z5448⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5721,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1306 u81 81),(R Z2677 u114 114),(R (R (R Z4779 u72 72) u79 79) u112 112)⟩,⟨⟨Z359,(R Z6739 u94 94),Z359,Z359⟩,(R u96 (R u80 Z1659 80) 96),(R u122 Z3092 122),(R (R (R Z4932 u76 76) u79 79) u112 112)⟩,⟨⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z7101,(R (R (R Z934 u81 81) u90 90) u114 114),(R (R (R Z934 u81 81) u90 90) u114 114)⟩,Z2032,Z3601,(R (R Z5243 u79 79) u90 90)⟩,⟨⟨Z1077,Z7575,Z1077,Z1077⟩,(R u107 Z2276 107),(R (R Z4204 u79 79) u90 90),(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5811,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1385,(R u118 (R Z2783 u114 114) 118),(R (R (R Z4813 u72 72) u87 87) u90 90)⟩,⟨⟨Z475,Z6833,Z475,Z475⟩,(R Z1782 u114 114),Z3327,(R Z4963 u76 76)⟩,⟨⟨Z991,Z7196,Z991,Z991⟩,Z2058,Z3756,Z5316⟩,⟨⟨Z1112,(R Z7688 u94 94),Z1112,Z1112⟩,(R u45 (R u43 Z2395 43) 45),(R (R Z4372 u87 87) u90 90),(R (R Z5527 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6050,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 Z1444 96),Z2850,(R Z4841 u72 72)⟩,⟨⟨Z618,Z6904,Z618,Z618⟩,Z1877,Z3463,(R Z4998 u76 76)⟩,⟨⟨Z1008,Z7412,Z1008,Z1008⟩,(R (R Z2101 u72 72) u112 112),Z3860,(R Z5408 u112 112)⟩,⟨Z1160,(R u113 Z2516 113),Z4500,(R (R Z5577 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5658 u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,(R (R Z1250 u72 72) u87 87),Z2653,(R (R (R Z4734 u72 72) u76 76) u79 79)⟩,⟨⟨Z309,Z6450,Z309,Z309⟩,Z1572,(R u43 Z3009 43),(R (R Z4884 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6979,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1982,Z3548,(R (R Z5217 u79 79) u112 112)⟩,⟨⟨Z1041,Z7507,Z1041,Z1041⟩,(R u107 Z2240 107),(R Z4040 u72 72),Z5458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5728,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1312,(R u118 (R u113 Z2713 113) 118),(R (R Z4785 u72 72) u87 87)⟩,⟨⟨Z366,Z6794,Z366,Z366⟩,(R u49 (R u1 Z1694 1) 49),(R u127 Z3255 127),(R (R Z4947 u76 76) u112 112)⟩,⟨⟨Z957,Z7112,Z957,Z957⟩,(R Z2046 u111 111),Z3613,(R Z5255 u79 79)⟩,⟨⟨(R Z1093 u81 81),(R Z7599 u94 94),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u45 Z2301 45),(R Z4228 u79 79),Z5495⟩⟩,⟨⟨⟨Z158,(R Z5823 u112 112),Z158,Z158⟩,Z1403,(R Z2813 u63 63),(R (R Z4820 u72 72) u87 87)⟩,⟨⟨(R u78 Z503 78),(R Z6849 u94 94),(R u78 Z503 78),(R u78 Z503 78)⟩,(R u107 Z1818 107),Z3363,(R (R Z4976 u76 76) u87 87)⟩,⟨⟨Z995,(R Z7229 u94 94),Z995,Z995⟩,Z2062,Z3761,Z5324⟩,⟨⟨(R u118 Z1137 118),(R Z7735 u94 94),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u49 Z2490 49),(R Z4408 u87 87),(R Z5538 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6146,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1468,(R u64 Z2860 64),(R Z4845 u72 72)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z6937 u94 94),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1882,Z3488,(R Z5009 u76 76)⟩,⟨⟨Z1018,Z7424,Z1018,Z1018⟩,(R u109 (R u107 Z2140 107) 109),Z3875,(R Z5419 u87 87)⟩,⟨Z1172,(R u49 Z2526 49),Z4528,(R Z5594 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5620 u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1211,(R u49 Z2588 49),(R Z4604 u112 112)⟩,⟨⟨(R u65 Z233 65),Z6350,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1503,(R u118 Z2878 118),(R Z4855 u72 72)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z6961,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,Z1887,Z3498,(R Z5038 u76 76)⟩,⟨⟨Z1024,Z7438,Z1024,Z1024⟩,(R Z2179 u58 58),(R (R Z3976 u72 72) u76 76),(R Z5431 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5681,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1276,Z2664,(R (R Z4743 u72 72) u76 76)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z6590 u94 94),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R (R Z1594 u32 32) u63 63),(R u127 (R u107 Z3042 107) 127),(R (R Z4894 u72 72) u112 112)⟩,⟨⟨Z906,(R Z7004 u94 94),Z906,Z906⟩,Z2006,Z3574,(R (R Z5231 u79 79) u87 87)⟩,⟨⟨Z1062,(R Z7534 u94 94),Z1062,Z1062⟩,(R u43 Z2247 43),(R Z4076 u76 76),Z5477⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5740,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1321,(R u126 (R u118 Z2762 118) 126),(R Z4796 u72 72)⟩,⟨⟨Z406,Z6806,Z406,Z406⟩,Z1742,(R u64 (R (R (R Z3286 u32 32) u62 62) u63 63) 64),(R Z4954 u76 76)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z7140 u94 94),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,Z2051,Z3641,(R Z5288 u79 79)⟩,⟨⟨Z1098,(R Z7643 u94 94),Z1098,Z1098⟩,(R u109 Z2324 109),(R Z4320 u90 90),(R (R Z5509 u87 87) u90 90)⟩⟩,⟨⟨⟨Z177,Z5839,Z177,Z177⟩,Z1417,(R u127 Z2830 127),(R (R Z4827 u72 72) u90 90)⟩,⟨⟨(R u107 Z558 107),Z6863,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1853,Z3413,(R (R Z4985 u76 76) u90 90)⟩,⟨⟨Z1000,Z7251,Z1000,Z1000⟩,Z2067,Z3795,(R (R Z5347 u90 90) u112 112)⟩,⟨⟨Z1151,(R Z7779 u94 94),Z1151,Z1151⟩,(R u49 Z2497 49),(R (R Z4449 u90 90) u112 112),(R Z5562 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5628 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1222 u32 32),(R u113 Z2605 113),Z4628⟩,⟨⟨Z251,Z6410,Z251,Z251⟩,(R (R Z1516 u94 94) u125 125),Z2893,(R (R Z4871 u72 72) u112 112)⟩,⟨⟨(R Z746 u16 16),Z6968,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u45 Z1899 45),Z3517,(R (R Z5195 u79 79) u90 90)⟩,⟨⟨Z1030,(R Z7455 u94 94),Z1030,Z1030⟩,(R u43 Z2223 43),(R Z4004 u72 72),(R (R Z5438 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5698 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1302 u81 81) u90 90),Z2674,(R (R Z4769 u72 72) u79 79)⟩,⟨⟨Z354,(R Z6722 u94 94),Z354,Z354⟩,(R u127 Z1611 127),(R u64 Z3070 64),(R (R Z4922 u76 76) u79 79)⟩,⟨⟨(R (R (R Z931 u81 81) u90 90) u114 114),(R Z7086 u94 94),(R (R (R Z931 u81 81) u90 90) u114 114),(R (R (R Z931 u81 81) u90 90) u114 114)⟩,Z2021,Z3585,(R (R Z5239 u79 79) u90 90)⟩,⟨⟨Z1067,(R Z7569 u94 94),Z1067,Z1067⟩,(R u43 Z2252 43),(R Z4192 u79 79),(R Z5483 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5792,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1365,(R u126 (R u118 Z2775 118) 126),(R Z4807 u72 72)⟩,⟨⟨(R u65 Z446 65),(R Z6820 u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1778 u114 114),Z3319,(R Z4960 u76 76)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z7190,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2055,Z3688,(R Z5313 u87 87)⟩,⟨⟨Z1106,(R Z7654 u94 94),Z1106,Z1106⟩,(R u45 Z2331 45),(R Z4352 u112 112),(R (R (R Z5516 u87 87) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z5863 u112 112),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1429,Z2847,(R (R (R Z4833 u72 72) u90 90) u112 112)⟩,⟨⟨(R Z588 u16 16),Z6889,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1873,Z3434,(R Z4991 u76 76)⟩,⟨⟨Z1005,(R Z7402 u94 94),Z1005,Z1005⟩,(R (R Z2097 u72 72) u112 112),Z3825,Z5370⟩,⟨Z1157,(R u113 Z2512 113),(R Z4460 u90 90),(R Z5569 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5643 u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1227 u32 32),Z2628,Z4680⟩,⟨⟨(R Z296 u72 72),Z6426,(R Z296 u72 72),(R Z296 u72 72)⟩,(R (R (R Z1542 u14 14) u32 32) u62 62),(R u126 (R u122 Z2978 122) 126),(R (R Z4878 u72 72) u112 112)⟩,⟨⟨Z750,Z6975,Z750,Z750⟩,(R u118 Z1972 118),Z3545,(R (R Z5209 u79 79) u90 90)⟩,⟨⟨Z1037,(R Z7492 u94 94),Z1037,Z1037⟩,(R u107 Z2229 107),(R Z4028 u72 72),(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1308,(R Z2680 u114 114),(R (R Z4780 u72 72) u79 79)⟩,⟨⟨Z360,Z6742,Z360,Z360⟩,(R u96 (R u80 Z1668 80) 96),(R u122 Z3093 122),(R (R Z4933 u76 76) u79 79)⟩,⟨⟨Z936,Z7107,Z936,Z936⟩,Z2038,Z3602,(R (R Z5244 u79 79) u90 90)⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R Z7579 u94 94),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,(R (R Z2294 u76 76) u112 112),(R Z4208 u79 79),Z5490⟩⟩,⟨⟨⟨Z141,Z5817,Z141,Z141⟩,Z1387,Z2787,(R (R Z4815 u72 72) u87 87)⟩,⟨⟨(R Z480 u14 14),(R Z6839 u94 94),(R Z480 u14 14),(R Z480 u14 14)⟩,(R u43 Z1789 43),Z3352,(R (R (R Z4966 u76 76) u87 87) u90 90)⟩,⟨⟨Z992,Z7215,Z992,Z992⟩,Z2059,Z3758,Z5321⟩,⟨⟨(R u118 Z1128 118),Z7691,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u64 Z2447 64),(R Z4380 u87 87),(R Z5528 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6066 u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1446 96),(R u64 Z2857 64),(R Z4842 u72 72)⟩,⟨⟨(R u45 Z631 45),Z6905,(R u45 Z631 45),(R u45 Z631 45)⟩,Z1879,Z3464,(R Z4999 u76 76)⟩,⟨⟨Z1009,(R Z7414 u94 94),Z1009,Z1009⟩,(R u45 (R u43 Z2103 43) 45),Z3861,(R Z5409 u112 112)⟩,⟨Z1161,(R u113 Z2518 113),Z4504,(R (R Z5578 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5659,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1254,Z2654,(R (R Z4736 u72 72) u76 76)⟩,⟨⟨Z310,(R Z6458 u94 94),Z310,Z310⟩,Z1583,(R u107 Z3028 107),(R Z4885 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6982,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u118 Z1985 118),Z3553,(R Z5218 u79 79)⟩,⟨⟨Z1042,Z7512,Z1042,Z1042⟩,(R (R u107 Z2241 107) u111 111),(R (R Z4056 u76 76) u79 79),(R Z5459 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5729,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1313,(R u118 (R u113 Z2714 113) 118),(R Z4791 u72 72)⟩,⟨⟨Z369,Z6796,Z369,Z369⟩,(R u113 (R u65 Z1714 65) 113),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z4948 u76 76)⟩,⟨⟨Z958,(R Z7128 u94 94),Z958,Z958⟩,(R Z2047 u111 111),Z3620,(R (R Z5263 u79 79) u112 112)⟩,⟨⟨(R (R Z1094 u81 81) u87 87),(R Z7600 u94 94),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,(R u45 Z2308 45),(R (R Z4236 u79 79) u112 112),Z5496⟩⟩,⟨⟨⟨Z159,Z5824,Z159,Z159⟩,Z1411,(R u127 Z2815 127),(R (R (R Z4821 u72 72) u87 87) u112 112)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6850 u94 94),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1833,Z3373,(R (R Z4980 u76 76) u90 90)⟩,⟨⟨Z996,Z7238,Z996,Z996⟩,Z2063,Z3763,(R Z5333 u87 87)⟩,⟨⟨(R u118 Z1140 118),(R Z7736 u94 94),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u49 Z2491 49),(R Z4412 u87 87),(R Z5539 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6182,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1471,(R u118 Z2867 118),(R Z4851 u72 72)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6940,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1883,Z3489,(R Z5025 u76 76)⟩,⟨⟨Z1019,(R Z7425 u94 94),Z1019,Z1019⟩,(R u109 (R u107 Z2141 107) 109),Z3881,(R Z5420 u87 87)⟩,⟨Z1201,(R u49 Z2532 49),Z4532,(R Z5595 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5622 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1213,(R u113 Z2602 113),Z4621⟩,⟨⟨(R u65 Z237 65),(R Z6366 u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1506,(R u118 Z2879 118),(R Z4856 u72 72)⟩,⟨⟨(R u78 Z702 78),(R Z6962 u94 94),(R u78 Z702 78),(R u78 Z702 78)⟩,Z1888,Z3500,(R Z5039 u76 76)⟩,⟨⟨Z1025,(R Z7444 u94 94),Z1025,Z1025⟩,(R Z2203 u110 110),(R (R Z3984 u72 72) u79 79),(R Z5432 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5683,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1278,Z2671,(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z6713,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,(R u96 Z1599 96),(R u127 (R u107 Z3044 107) 127),(R (R Z4895 u72 72) u112 112)⟩,⟨⟨Z907,(R Z7006 u94 94),Z907,Z907⟩,Z2017,Z3575,(R (R Z5232 u79 79) u87 87)⟩,⟨⟨Z1063,(R Z7536 u94 94),Z1063,Z1063⟩,(R u43 Z2248 43),(R Z4096 u76 76),Z5478⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5744 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1324,(R u126 (R u118 Z2768 118) 126),(R (R Z4800 u72 72) u90 90)⟩,⟨⟨(R u1 Z414 1),(R Z6809 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1754,(R u64 (R (R (R Z3287 u32 32) u62 62) u63 63) 64),(R Z4955 u76 76)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z7142 u94 94),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z2052,Z3651,(R Z5289 u79 79)⟩,⟨⟨Z1100,Z7646,Z1100,Z1100⟩,(R u109 Z2326 109),Z4324,(R (R Z5510 u87 87) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5843 u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,Z1421,(R Z2836 u87 87),(R (R Z4830 u72 72) u90 90)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6869,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1856,Z3415,(R (R (R Z4986 u76 76) u90 90) u112 112)⟩,⟨⟨Z1001,Z7398,Z1001,Z1001⟩,Z2068,Z3799,(R Z5358 u112 112)⟩,⟨⟨Z1152,(R Z7782 u94 94),Z1152,Z1152⟩,(R u49 Z2499 49),(R (R Z4451 u90 90) u112 112),(R Z5563 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5629 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1223 u32 32),(R u113 Z2614 113),Z4640⟩,⟨⟨Z263,(R Z6414 u94 94),Z263,Z263⟩,(R (R Z1517 u94 94) u125 125),(R u122 (R u113 Z2921 113) 122),(R Z4872 u72 72)⟩,⟨⟨(R Z747 u16 16),Z6971,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z1918 109),Z3519,(R Z5204 u79 79)⟩,⟨⟨Z1031,(R Z7456 u94 94),Z1031,Z1031⟩,(R u43 Z2225 43),(R Z4008 u72 72),(R Z5439 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5699 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1304 u81 81) u90 90),(R Z2675 u114 114),(R (R (R Z4771 u72 72) u79 79) u90 90)⟩,⟨⟨Z356,Z6725,Z356,Z356⟩,(R u96 Z1656 96),(R Z3076 u58 58),(R (R (R Z4924 u76 76) u79 79) u90 90)⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7097,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z2025,Z3591,(R (R Z5241 u79 79) u90 90)⟩,⟨⟨Z1068,Z7571,Z1068,Z1068⟩,(R u107 Z2270 107),(R Z4196 u79 79),Z5485⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5798,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1383,(R u118 Z2776 118),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z459,Z6823,Z459,Z459⟩,(R Z1780 u114 114),Z3320,(R (R Z4961 u76 76) u112 112)⟩,⟨⟨Z989,Z7191,Z989,Z989⟩,Z2056,Z3708,(R Z5314 u90 90)⟩,⟨⟨Z1107,(R Z7655 u94 94),Z1107,Z1107⟩,(R u45 (R u43 Z2383 43) 45),Z4356,(R (R Z5517 u87 87) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z5978,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R Z1434 u32 32),(R u64 Z2848 64),(R (R Z4834 u72 72) u90 90)⟩,⟨⟨Z589,(R Z6892 u94 94),Z589,Z589⟩,Z1875,Z3460,(R Z4995 u76 76)⟩,⟨⟨Z1006,Z7406,Z1006,Z1006⟩,(R (R Z2099 u72 72) u112 112),Z3830,Z5393⟩,⟨Z1158,(R u113 Z2513 113),Z4488,(R Z5573 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5644 u90 90) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1238 96),Z2650,(R Z4700 u112 112)⟩,⟨⟨Z300,Z6430,Z300,Z300⟩,(R (R (R Z1543 u14 14) u32 32) u62 62),(R u126 (R u122 Z2984 122) 126),(R Z4879 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6976,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u118 Z1979 118),Z3546,(R Z5210 u79 79)⟩,⟨⟨Z1038,Z7502,Z1038,Z1038⟩,(R u107 Z2233 107),(R (R Z4032 u72 72) u112 112),Z5450⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5725,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1309,(R u49 Z2694 49),(R (R Z4781 u72 72) u79 79)⟩,⟨⟨Z363,Z6758,Z363,Z363⟩,(R (R u96 (R Z1673 u94 94) 96) u128 128),Z3098,(R (R Z4934 u76 76) u79 79)⟩,⟨⟨Z941,Z7108,Z941,Z941⟩,(R Z2043 u111 111),Z3604,(R (R Z5253 u79 79) u112 112)⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(R Z7588 u94 94),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,(R u45 Z2299 45),(R Z4212 u79 79),Z5491⟩⟩,⟨⟨⟨Z146,(R Z5818 u112 112),Z146,Z146⟩,Z1391,Z2797,(R (R Z4818 u72 72) u87 87)⟩,⟨⟨(R Z484 u14 14),Z6842,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1807,Z3353,(R (R Z4967 u76 76) u87 87)⟩,⟨⟨Z993,Z7227,Z993,Z993⟩,Z2060,Z3759,(R Z5322 u112 112)⟩,⟨⟨(R u118 Z1131 118),Z7692,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u64 Z2449 64),(R Z4392 u87 87),(R Z5535 u87 87)⟩⟩,⟨⟨⟨Z218,Z6118,Z218,Z218⟩,(R u96 Z1457 96),(R u64 Z2858 64),(R Z4843 u72 72)⟩,⟨⟨(R u45 Z633 45),Z6933,(R u45 Z633 45),(R u45 Z633 45)⟩,Z1880,Z3465,(R (R Z5007 u76 76) u112 112)⟩,⟨⟨Z1016,Z7417,Z1016,Z1016⟩,(R u109 (R u107 Z2129 107) 109),Z3866,Z5412⟩,⟨Z1164,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z4520,(R Z5581 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5660,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1255,Z2660,(R (R (R Z4738 u72 72) u76 76) u90 90)⟩,⟨⟨Z320,Z6470,Z320,Z320⟩,Z1584,(R u127 (R u107 Z3031 107) 127),(R (R Z4889 u72 72) u112 112)⟩,⟨⟨Z883,(R Z6992 u94 94),Z883,Z883⟩,(R u118 Z1988 118),Z3555,(R Z5219 u79 79)⟩,⟨⟨Z1044,(R Z7522 u94 94),Z1044,Z1044⟩,Z2242,(R Z4064 u76 76),Z5460⟩⟩,⟨⟨⟨Z88,Z5734,Z88,Z88⟩,Z1315,(R u113 Z2719 113),(R Z4792 u72 72)⟩,⟨⟨Z372,(R Z6797 u94 94),Z372,Z372⟩,(R u113 (R u65 Z1720 65) 113),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z4949 u76 76)⟩,⟨⟨Z959,Z7131,Z959,Z959⟩,(R Z2048 u111 111),Z3632,(R Z5264 u79 79)⟩,⟨⟨Z1095,(R Z7602 u94 94),Z1095,Z1095⟩,(R u45 Z2310 45),(R Z4240 u79 79),(R Z5499 u112 112)⟩⟩,⟨⟨⟨Z164,Z5825,Z164,Z164⟩,Z1413,(R u127 Z2818 127),(R (R Z4822 u72 72) u87 87)⟩,⟨⟨(R u43 Z519 43),(R Z6851 u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1837,Z3395,(R (R Z4982 u76 76) u90 90)⟩,⟨⟨Z997,(R Z7239 u94 94),Z997,Z997⟩,Z2064,Z3764,(R (R Z5335 u87 87) u112 112)⟩,⟨⟨(R Z1142 u94 94),(R Z7738 u94 94),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u49 Z2492 49),(R Z4424 u90 90),(R Z5555 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6298,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1487,(R u118 Z2869 118),(R Z4852 u72 72)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z6950 u94 94),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1884,Z3493,(R Z5029 u76 76)⟩,⟨⟨Z1021,Z7428,Z1021,Z1021⟩,Z2155,Z3889,(R Z5425 u87 87)⟩,⟨Z1204,Z2575,(R Z4536 u112 112),(R Z5602 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14679 ok14679)
